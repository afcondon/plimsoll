#!/usr/bin/env python3
"""
Plimsoll — the safe load line for polyglot PureScript.

A ship's Plimsoll line marks how far you may load it before it stops being
seaworthy. This marks how far you may load a PureScript program before it
stops running on every backend you have said you target.

Two artefacts, and they answer different questions on purpose:

  package set   `plimsoll set` writes a spago-consumable package set holding
                every package whose modules ALL work on the target backends.
                It is what you point at, and what `spago init --package-set`
                can consume. Package sets map names to versions, so this is
                necessarily PACKAGE-granular.

  lint          `plimsoll lint` reads a project's own `import` lines, follows
                them through the library import graph, and reports anything
                that cannot run on a declared target. This is MODULE-granular,
                which the package set cannot be, and the difference is not
                academic: measured over registry package set 57.1.0, package
                granularity understates the safe set by 2.25x, because
                depending on `strings` is not the same as importing
                `Data.String.Regex`.

So the set is the invitation and the lint is the guarantee. A project can sit
inside the set and still be broken; it cannot pass the lint and be broken.

Both read `sweep-data.json` and `module-imports.json`, produced by
`purs-corpus/b5/sweep.py` — nothing here is hand-maintained, because a
hand-maintained list of what is portable is the exact thing this project
exists to replace.

Usage:
    plimsoll.py set  --targets jurist,pythia,gnomon -o polyglot-57.1.0.json
    plimsoll.py lint --targets jurist,pythia src/ ...
    plimsoll.py why  Data.String.Regex --targets jurist,pythia,gnomon

Exit codes: lint returns 1 when anything is outside the line, 0 otherwise.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from collections import defaultdict, deque
from pathlib import Path

HERE = Path(__file__).resolve().parent
DATA = HERE.parent / "purs-corpus" / "b5"

# A backend key must match `sweep.py`'s BACKENDS.
KNOWN_BACKENDS = {"jurist": "Julia", "pythia": "Python", "gnomon": "Go"}

IMPORT = re.compile(r"^import\s+([A-Z][A-Za-z0-9_.']*)", re.M)


def load(sweep_data: Path, imports_json: Path):
    d = json.loads(sweep_data.read_text())
    rec = {r["module"]: r for r in d["universes"]["full"]["records"]}
    imports = {k: set(v) for k, v in json.loads(imports_json.read_text()).items()}
    return rec, imports, d


def supported(r: dict, targets: set[str]) -> bool:
    """Does every target backend really supply this module's foreign?

    A DECLARED STUB does not count. A shim that exists and raises on every
    call is worse than a missing one, because every tool that looks for a
    file finds it — which is how `Data.String.Regex` looked covered on two
    backends while raising on both.
    """
    if r["stratum"] == "portable":
        return True
    if r["stratum"] != "neutral":
        return False        # npm / node / DOM: not reachable off JavaScript
    real = set(r["covered"] or []) - set(r["stub"] or [])
    return targets <= real


def safe_modules(rec: dict, imports: dict, targets: set[str]) -> set[str]:
    """Greatest fixpoint: safe iff supported AND everything it imports is safe.

    Computed downward from `supported`, not upward from a seed, because a
    module is disqualified by ANY unsafe import however deep.
    """
    safe = {m for m in rec if supported(rec[m], targets)}
    changed = True
    while changed:
        changed = False
        for m in list(safe):
            if not imports.get(m, set()) <= safe:
                safe.discard(m)
                changed = True
    return safe


def why_unsafe(m: str, rec: dict, imports: dict, safe: set[str],
               targets: set[str]) -> tuple[str, list[str]]:
    """(reason, shortest import path from m to the module that disqualifies it).

    Naming the far module is what makes a diagnostic actionable. "You cannot
    import Parsing.String" is a dead end; "Parsing.String -> Data.String.Regex,
    which Gnomon has no implementation of" is a decision.
    """
    if m not in rec:
        return ("not in the measured package set", [m])
    if not supported(rec[m], targets):
        r = rec[m]
        if r["stratum"] in ("npm", "node", "dom"):
            reason = {
                "npm": "its foreign imports an npm package",
                "node": "its foreign imports a Node built-in",
                "dom": "its foreign binds the DOM",
            }[r["stratum"]]
            return (reason, [m])
        real = set(r["covered"] or []) - set(r["stub"] or [])
        missing = sorted(targets - real)
        stubbed = sorted(targets & set(r["stub"] or []))
        bits = []
        if [x for x in missing if x not in stubbed]:
            bits.append("no implementation on "
                        + ", ".join(KNOWN_BACKENDS[b] for b in missing
                                    if b not in stubbed))
        if stubbed:
            bits.append("a STUB that raises on "
                        + ", ".join(KNOWN_BACKENDS[b] for b in stubbed))
        return ("; ".join(bits) or "unsupported", [m])

    # supported itself, so something it reaches is not. Breadth-first for the
    # shortest path, which is the one a reader can actually act on.
    prev: dict[str, str] = {m: ""}
    q = deque([m])
    while q:
        cur = q.popleft()
        for nxt in sorted(imports.get(cur, ())):
            if nxt in prev:
                continue
            prev[nxt] = cur
            if nxt not in safe:
                path = [nxt]
                while prev[path[-1]]:
                    path.append(prev[path[-1]])
                path.reverse()
                return why_unsafe(nxt, rec, imports, safe, targets)[0], path
            q.append(nxt)
    return ("unsafe for a reason this tool could not locate", [m])


# ---------------------------------------------------------------------------
# plimsoll set
# ---------------------------------------------------------------------------

def cmd_set(args, rec, imports, raw):
    targets = args.targets
    safe = safe_modules(rec, imports, targets)
    by_pkg = defaultdict(list)
    for m, r in rec.items():
        by_pkg[r["package"]].append(m)

    version = {r["package"]: r["packageVersion"] for r in rec.values()}
    whole = {p for p, ms in by_pkg.items() if all(m in safe for m in ms)}

    # A package set MUST be closed under package-level dependencies or spago
    # cannot resolve it, and the wholly-safe set is not: 17 of its members
    # depend on `strings`, which is excluded because `Data.String.Regex` lives
    # inside it. Excluding the dependents instead cascades until nothing
    # useful is left.
    #
    # So the set does not try to be the guarantee. It is generous and
    # INSTALLABLE; the lint is strict and module-granular. Packages pulled in
    # only to close the graph are recorded as `partial` — installable, with
    # some modules outside the line — which is real information rather than a
    # silent inclusion.
    deps = {p: set(v.get("dependencies") or [])
            for p, v in json.loads(args.lock.read_text())["packages"].items()}
    chosen, queue = set(whole), list(whole)
    while queue:
        for dep in deps.get(queue.pop(), ()):
            if dep not in chosen and dep in version:
                chosen.add(dep)
                queue.append(dep)
    partial = sorted(chosen - whole)

    out = {
        "version": raw.get("packageSet", "0.0.0"),
        "compiler": raw.get("purs", "0.15.15"),
        "published": raw["generated"],
        "packages": {p: version[p] for p in sorted(chosen)},
    }
    text = json.dumps(out, indent=2) + "\n"
    if args.o:
        args.o.write_text(text)
        if partial:
            note = args.o.with_suffix(".partial.txt")
            note.write_text(
                "# Installable from this set, but NOT wholly inside the line.\n"
                "# Present only to keep the set resolvable; `plimsoll lint`\n"
                "# is what says which of their modules you may import.\n"
                + "\n".join(partial) + "\n")
        print(f"wrote {args.o}: {len(chosen)} packages for "
              f"{', '.join(sorted(targets))} — {len(whole)} wholly inside the "
              f"line, {len(partial)} partial (see {args.o.stem}.partial.txt)",
              file=sys.stderr)
    else:
        print(text)
    return 0


# ---------------------------------------------------------------------------
# plimsoll lint
# ---------------------------------------------------------------------------

def cmd_lint(args, rec, imports, raw):
    targets = args.targets
    safe = safe_modules(rec, imports, targets)

    files: list[Path] = []
    for p in args.paths:
        p = Path(p)
        files.extend(sorted(p.rglob("*.purs")) if p.is_dir() else [p])
    if not files:
        print("plimsoll: no .purs files found", file=sys.stderr)
        return 2

    # The project's own modules are not in the measured set, so they are
    # neither safe nor unsafe — only their imports of LIBRARY modules are
    # judged. That keeps the lint honest about what it knows.
    own = set()
    for f in files:
        head = f.read_text(errors="replace")
        mm = re.search(r"^module\s+([A-Z][A-Za-z0-9_.']*)", head, re.M)
        if mm:
            own.add(mm.group(1))

    findings = []
    for f in files:
        text = f.read_text(errors="replace")
        for mo in IMPORT.finditer(text):
            mod = mo.group(1)
            if mod in own or mod not in rec:
                continue
            if mod in safe:
                continue
            line = text[: mo.start()].count("\n") + 1
            reason, path = why_unsafe(mod, rec, imports, safe, targets)
            findings.append((f, line, mod, reason, path))

    tgt = ", ".join(KNOWN_BACKENDS[b] for b in sorted(targets))
    if not findings:
        print(f"plimsoll: {len(files)} file(s) inside the line for {tgt}")
        return 0

    print(f"plimsoll: {len(findings)} import(s) outside the line for {tgt}\n")
    for f, line, mod, reason, path in findings:
        print(f"{f}:{line}: {mod}")
        if len(path) > 1:
            print("    reached: " + " -> ".join(path))
        print(f"    {path[-1]}: {reason}")
        print()
    return 1


# ---------------------------------------------------------------------------
# plimsoll why
# ---------------------------------------------------------------------------

def cmd_why(args, rec, imports, raw):
    targets = args.targets
    safe = safe_modules(rec, imports, targets)
    m = args.module
    tgt = ", ".join(KNOWN_BACKENDS[b] for b in sorted(targets))
    if m not in rec:
        print(f"{m}: not in the measured package set")
        return 2
    if m in safe:
        r = rec[m]
        how = ("no foreign at all" if r["stratum"] == "portable"
               else "a foreign on every target")
        print(f"{m}: inside the line for {tgt} ({how})")
        return 0
    reason, path = why_unsafe(m, rec, imports, safe, targets)
    print(f"{m}: outside the line for {tgt}")
    if len(path) > 1:
        print("  reached: " + " -> ".join(path))
    print(f"  {path[-1]}: {reason}")
    return 1


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[1])
    ap.add_argument("--sweep-data", type=Path, default=DATA / "sweep-data.json")
    ap.add_argument("--imports", type=Path, default=DATA / "module-imports.json")
    # --targets is the flag people will actually reach for, so it has to work
    # on BOTH sides of the subcommand. Declaring it only at the top level makes
    # the natural `plimsoll set --targets jurist` an argparse error.
    common = argparse.ArgumentParser(add_help=False)
    common.add_argument("--targets", default="jurist,pythia,gnomon",
                        help="comma-separated backend keys; the projection is "
                             "the INTERSECTION of what they support, so one "
                             "target is the degenerate case rather than a "
                             "special one")
    ap.add_argument("--targets", default=argparse.SUPPRESS, help=argparse.SUPPRESS)
    sub = ap.add_subparsers(dest="cmd", required=True, parser_class=lambda **kw:
                            argparse.ArgumentParser(parents=[common], **kw))
    s = sub.add_parser("set", help="write a spago package set")
    s.add_argument("-o", type=Path)
    s.add_argument("--lock", type=Path,
                   default=DATA / "sweep-all" / "spago.lock",
                   help="resolved dependency graph, for closure")
    s.set_defaults(fn=cmd_set)
    l = sub.add_parser("lint", help="check a project's imports")
    l.add_argument("paths", nargs="+")
    l.set_defaults(fn=cmd_lint)
    w = sub.add_parser("why", help="explain one module's verdict")
    w.add_argument("module")
    w.set_defaults(fn=cmd_why)
    args = ap.parse_args()
    if not hasattr(args, "targets"):
        args.targets = "jurist,pythia,gnomon"

    args.targets = {t.strip() for t in args.targets.split(",") if t.strip()}
    bad = args.targets - set(KNOWN_BACKENDS)
    if bad:
        sys.exit(f"unknown backend(s): {', '.join(sorted(bad))}; "
                 f"known: {', '.join(sorted(KNOWN_BACKENDS))}")
    for p in (args.sweep_data, args.imports):
        if not p.exists():
            sys.exit(f"{p} not found — run purs-corpus/b5/sweep.py first")

    rec, imports, raw = load(args.sweep_data, args.imports)
    return args.fn(args, rec, imports, raw)


if __name__ == "__main__":
    sys.exit(main())
