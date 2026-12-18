"""Audit the merged 52–56 probes and referee evidence. --legacy replays 40–50."""
import argparse
from hashlib import sha256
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


# Manually inspected representatives, one per file and family. Resolve each
# name in the AST, including nested functions. Graph traversal "rank" is out.
PRIMITIVES = {
    "elimination": """52s.rank 52w.modular_rank 52x.rank 53s.rank 53w.eliminate
        53x.rank 54w.rank 54x.rank 55w.rank 55x.rank 56s.rank 56w.binary_rank""",
    "LP or dual": """52f.barriers 52n.sp 52s.dual 52w.verify_lp 52x.flags
        53f.lp 53n.stored_sp 53s.dual 54f.lp 54n.stored_sp 54s.dual
        54w.budget 55f.prices 55n.margins 55s.certificate 56f.prices
        56n.arithmetic 56s.certificate""",
    "polynomial": """52x.__mul__ 53w.interpolate 53x.convolution
        55w.poly_mul 56w.mul 56x.polynomial""",
    "Walsh": "54w.fwht 55w.walsh 56s.predictions 56x.walsh",
    "Chebyshev": "55w.kernel 56w.cheb",
    "SAT or implication": """52n.peel 53n.closure 54n.trial 55n.trial 56n.trial""",
    "parameter budgets": """52f.barriers 52n.budgets 52s.budgets 52w.budget
        53f.repairs 53n.budget 53s.budgets 54f.cut_checks 54n.budget 54s.budgets
        54w.budget 55f.budgets 55n.budgets 55s.programs 55w.transfer 56f.branch_suite
        56n.arithmetic 56s.programs""",
}

CLASSES = dict(A="scalar, cost or exponent", D="domain, coverage or multiplicity",
               G="predicate, threshold or guard", I="index, operand or wiring",
               L="sign, logic or set operation", H="test harness or fault manifest")

# One code per matching record in file order. Lowercase marks cases explicitly
# designated control / alternative input / alternative potential by the referee.
# '=' compares an actual pair of stdout files. Avoid counting a replay twice.
LOGS = [
    ("52f", "mutations.txt", r" identical$", "HHHH AAA GI"),
    ("52n", "survive.out", r" 0 [a-f0-9]{64} True$", "GGGG"),
    ("52s", "mutations.log", r"SURVIVED byte identical", "LLDDADH"),
    ("52s", "mut20.stdout", "=std", "A"),
    ("52w", "survivors-all.out", r"^0 .* same True$", "AIALIA"),
    ("52x", "mutation_results.txt", r"\(0, True,", "IILAL"),
    ("53f", "mutation.log", r"accepted same output$", "HHH"),
    ("53n", "mutations.log", r" byte-identical$", "DDDL"),
    ("53n", "closure_mut.log", r" byte-identical$", "IID"),
    ("53n", "extra_checks.log", r" byte-identical$", "I"),
    ("53s", "blind.log", r"digest identical\? True", "IIAD"),
    ("53w", "mut.out", r" SURVIVED$", ""),
    ("53x", "mutations.out", r"^SURVIVED .*byte-identical", "I"),
    ("54f", "mutants.tsv", r"\tLIVE\tLIVE\t", "AAAAA DD AAA"),
    ("54n", "mutations.log", r"PASS identical$", "DDDD LDDDD"),
    ("54s", "mutation_classes.tsv", r"\tsilent\t", "AAADLA aDIiD laALDA"),
    ("54w", "truncate_corner.stdout", "=regular.stdout", "I"),
    ("54x", "mutations.tsv", r"\tsilent\tsilent\t", "DIIII LIADAAA ADLI DAI I AAAL"),
    ("55f", "mutations.tsv", r"\tSURVIVED\t", "GADAI AAAA GAAG"),
    ("55n", "mutations.log", r" SILENT$", "AII GL GGG DGA"),
    ("55s", "mutants.tsv", r"\tIDENTICAL\t", "DDiAIG AAGAA IIGiA"),
    ("55w", "mutants.tsv", r"\tIDENTICAL\tIDENTICAL$", "GGAI LAAA DGG AIIA"),
    ("55x", "mutations.tsv", r"\tsame\tsame\t", "LLDGIA"),
    ("56f", "mutations.log", r"^  normal SURVIVED ", "LIAGAGA"),
    ("56n", "mutations.log", r"\| silent · identical bytes", "AAGGL AD AAA DDDD AGL"),
    ("56s", "mutations.tsv", r"\tSAME\t", "ALDDL LILL GGLL"),
    ("56w", "mutants.tsv", r"\tsurvived\tsurvived\t", "GGGAI AAGD"),
    ("56x", "mutants.tsv", r"\tSURVIVED\t", "AIALILL"),
]


def evidence(root, details):
    fingerprint = sha256()
    totals = Counter()
    tags = Counter()
    other = Counter()
    for tag, name, pattern, codes in LOGS:
        codes = codes.replace(" ", "")
        if root:
            folder = root / f"ref_seam{tag}_tmp"
            raw = (folder / name).read_bytes()
            if pattern.startswith("="):
                if raw != (folder / pattern[1:]).read_bytes() or not raw:
                    raise ValueError(f"{tag} {name} output mismatch")
                matches = [(1, sha256(raw).hexdigest())]
            else:
                if tag == "53w" and b"mutations 36 misses" not in raw:
                    raise ValueError("incomplete 53W log")
                matches = [(i, row) for i, row in enumerate(raw.decode().splitlines(), 1)
                           if re.search(pattern, row)]
            if len(matches) != len(codes):
                raise ValueError(f"{tag} {name} expected {len(codes)}, found {len(matches)}")
            for (line, record), code in zip(matches, codes, strict=True):
                fingerprint.update(f"{tag} {name} {line} {record}\n".encode())
                if details:
                    print(tag, f"{name}:{line}", code, record)
        tags[tag] += 0
        for code in codes:
            if code.upper() not in CLASSES:
                raise ValueError((tag, code))
            if code.isupper():
                totals[code] += 1
                tags[tag] += 1
            else:
                other[tag] += 1
    if root:
        if fingerprint.hexdigest() != "f798eb86738eff009803e85da1e8f37332c8d65c31394b8c2ef2c930832040ad":
            raise ValueError("matched records changed, recheck manual classifications")
        print("Evidence SHA-256", fingerprint.hexdigest())
    else:
        print("Using recorded classifications. Pass --refs DIR to verify the scratch logs.")
    print("Silent edits", totals.total(), "in", sum(bool(n) for n in tags.values()),
          "of", len(tags), "probes", dict(tags))
    print("Excluded alternatives and controls", dict(other))
    for key, count in totals.most_common():
        print(key, CLASSES[key], count)
    return set(tags)


def current(root, details):
    folder = Path(__file__).resolve().parents[2] / "blueprints"
    functions = {}
    corpus = sha256()
    counts = Counter()
    for path in sorted(folder.glob("seam_5[2-6]*/probe_seam5*.py")):
        tag = path.stem[-3:]
        if tag in functions or not path.parent.name.startswith("seam_"+tag+"_"):
            raise ValueError(f"ambiguous probe {tag}")
        raw = path.read_bytes()
        nodes = list(ast.walk(ast.parse(raw)))
        corpus.update(sha256(raw).digest())
        functions[tag] = [n for n in nodes if isinstance(n, ast.FunctionDef)]
        report = path.with_name("SEAM_REPORT.md").read_text()
        counts.update(files=1, lines=len(raw.splitlines()),
                      assertions=sum(isinstance(x, ast.Assert) for x in nodes),
                      **{name: bool(re.search(rf"\b{name}\b", report))
                         for name in ("peak", "echelon")})
        if details:
            print(tag, len(raw.splitlines()), sha256(raw).hexdigest())
    if corpus.hexdigest() != "39fb42a00987dcb862c866679202d970f7117839a8e7b1d37ea6c5ae355923d9":
        raise ValueError("probe inventory changed since e6d5d67, recheck the recorded sites")
    print(dict(counts))
    for family, entries in PRIMITIVES.items():
        sites = {}
        for entry in entries.split():
            tag, name = entry.split(".")
            fn, = (f for f in functions[tag] if f.name == name)
            if tag in sites:
                raise ValueError(entry)
            sites[tag] = fn.lineno
        print(family, len(sites), " ".join(f"{k}:{v}" for k, v in sites.items()))
    if len(functions) != 25 or functions.keys() != evidence(root, details):
        raise ValueError("probe and audit inventories differ")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--legacy", action="store_true")
    parser.add_argument("--refs", type=Path, help="parent of ref_seamNNx_tmp directories")
    parser.add_argument("--details", action="store_true", help="show source hashes and matched rows")
    args = parser.parse_args()
    if args.legacy:
        census()
    else:
        current(args.refs, args.details)
