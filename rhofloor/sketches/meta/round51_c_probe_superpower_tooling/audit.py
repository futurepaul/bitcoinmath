"""Recount the separate 40–50 worktrees without importing or running any probe."""
import ast
from collections import Counter
from pathlib import Path
import re
from subprocess import check_output
import sys


# Manually classified, one representative elimination per applicable probe.
DENSE = """40i 40k 40l 41k 42i 42l 42o 42p 43i 43p 44i 45s 46i
           46p 46s 47i 47p 47s 48i 48s 49i 49s 49w 50i 50s 50w""".split()
SPECIAL = dict(zip("40l 42p 43p 46p 46s 47s 48i 50w".split(),
                   "rank_prime consistent rank_mod rank_p ternary_rank field_rank eliminate solve".split(),
                   strict=True))
TERMS = re.compile(r"\b(exponent|slack|budget|asymptotic|ceiling|parameter)\w*\b", re.I)


def census():
    root = Path(__file__).resolve().parents[4]
    history = (root / "HISTORY.md").read_text()
    pins = re.findall(r"\| \*\*((?:4\d|50)[A-Z])\*\* \| `([a-f0-9]+)`", history)
    if len(set(i for i, _ in pins)) != 55 or len(pins) != 55:
        raise ValueError("expected the 55 separate ledger entries at 465ed31")
    counts = Counter()
    imports = Counter()
    for label, rev in pins:
        tag = label.lower()
        wt = root.parent / ("bitcoinmath-wt-seam" + tag)
        path, = wt.glob(f"rhofloor/sketches/**/probe_seam{tag}.py")
        raw = path.read_bytes()
        if raw != check_output(["git", "show", f"{rev}:{path.relative_to(wt)}"], cwd=root):
            raise ValueError(f"changed probe {label}")
        nodes = list(ast.walk(ast.parse(raw)))
        funcs = [f for f in nodes if isinstance(f, ast.FunctionDef)]
        calls = [c.func.id if isinstance(c.func, ast.Name) else getattr(c.func, "attr", "")
                 for c in nodes if isinstance(c, ast.Call)]
        modules = {f.module if isinstance(f, ast.ImportFrom) else a.name.split(".")[0]
                   for f in nodes if isinstance(f, (ast.Import, ast.ImportFrom)) for a in f.names}
        imports.update(modules)
        names = {f.name for f in funcs}
        counts.update(files=1, lines=len(raw.splitlines()), guards=bool(names & {"check","require","equal"}),
                      assertions=any(isinstance(x, ast.Assert) for x in nodes),
                      handlers=any(isinstance(x, ast.ExceptHandler) for x in nodes),
                      products="product" in calls, bits="bit_count" in calls, rank_def="rank" in names,
                      third_party=bool(modules - sys.stdlib_module_names),
                      terms=any(isinstance(x, ast.Constant) and type(x.value) is str and TERMS.search(x.value)
                                for x in nodes))
        if tag in DENSE:
            f, = (f for f in funcs if f.name == SPECIAL.get(tag, "rank"))
            zips = [x for x in ast.walk(f) if isinstance(x, ast.Call) and
                    isinstance(x.func, ast.Name) and x.func.id == "zip"]
            counts.update(dense=1, recent=tag >= "48", reduction_lines=f.end_lineno-f.lineno+1,
                          bare_zip=any(not x.keywords for x in zips))
    print(dict(sorted(counts.items())))
    print(dict(sorted(imports.items())))


if __name__ == "__main__":
    census()
