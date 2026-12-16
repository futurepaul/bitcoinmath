"""Track 112 checks. Execute only the closed, trusted controls in this file.
Use the CPython trace of these two programs and Lean's elaborated terms.
"""
import ast
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from textwrap import indent

HERE = Path(__file__).absolute().parent
ROOT = HERE.parents[2]
DIR = HERE.relative_to(ROOT).as_posix()
FRONT = "RhoFloor/Frontier"
STAGE = "sketches/blueprints/seam_24c_universal_mixed_5n_oracle_and_nonlinear_cut_lists"
BASE = "9fce61a3bf03a1c7b85d96e2abc8e3f0d4da5384"
ORDER = "Wires Marks Diagonal Forcing Prices Interpreter Cuts Singleton Depth Fibers Occupancy Folding Capacity Counts Scale Consequences".split()
MODULES = [f"{FRONT}/Track112{m}.lean" for m in ORDER + [""]]
MASTER = MODULES[-1]
AUDIT = DIR + "/Audit.lean"
VERIFY = DIR + "/verify_track112.py"
SCAN = DIR + "/scan_track112.py"
BRIEF = DIR + "/TRACK112_BRIEF.md"
STATUS = DIR + "/TRACK112_LEAN_STATUS.md"
PROOF = DIR + "/TRACK112_PROOF_DRAFT.md"
TRACK_FILES = [AUDIT, VERIFY, SCAN, BRIEF, PROOF, STATUS]
FILES = MODULES + TRACK_FILES
BANNED = ("sorry admit axiom native_decide unsafe implemented_by extern maxHeartbeats maxRecDepth linter.").lower().split()
STRICT = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DwarningAsError=true"]


def check(ok, context):
    if not ok:
        raise ValueError(context)


def invoke(args, *, env=None, cwd=ROOT, rejection=None):
    result = subprocess.run(args, cwd=cwd, env=env, timeout=240, capture_output=True, text=True)
    diagnostic = result.stdout + result.stderr
    if rejection is None:
        check(result.returncode == 0 and not result.stderr, f"{args} {diagnostic[-2000:]}")
    else:
        check(result.returncode != 0 and rejection in diagnostic,
              f"expected {rejection}, got {diagnostic[-1800:]}")
    return result.stdout


def exact_files(actual, expected):
    check(len(actual) == len(expected) and set(actual) == set(expected), "qualified inventory")


def checked_path(key, root=ROOT):
    """Keep the lexical path until every component has been inspected."""
    path = root
    check(not path.is_symlink(), "symlink " + str(path))
    for part in Path(key).parts:
        path = path / part
        check(not path.is_symlink(), "symlink " + str(path))
    return path


def frontier_base():
    return set(invoke(["git", "ls-tree", "-r", "--name-only", BASE, "--", FRONT]).splitlines())


def directory_check(root=ROOT):
    checked_path(STAGE, root)
    here = checked_path(DIR, root)
    check([p for p in here.parent.iterdir() if p.name.lower().startswith("track112")] == [here],
          "second track directory")
    check(here.name == "track112_seam24c_mixed_2n_plus_nlogn_bare_cuts_and_total_evaluators", "wrong location")
    actual = []
    for path in here.iterdir():
        key = path.relative_to(root).as_posix()
        check(checked_path(key, root).is_file(), "unexpected track entry " + key)
        actual.append(key)
    exact_files(actual, TRACK_FILES)

    base = frontier_base()
    folders = {p.as_posix() for key in base for p in Path(key).parents}
    required = []
    pending = [checked_path(FRONT, root)]
    while pending:
        for path in pending.pop().iterdir():
            key = path.relative_to(root).as_posix()
            checked_path(key, root)
            if key in folders:
                check(path.is_dir(), "expected directory " + key)
                pending.append(path)
                continue
            check(path.is_file(), "unexpected Frontier entry " + key)
            if key in base or key in MODULES:
                required.append(key)
                continue
            # Independent tracks may arrive after the frozen base, each with its own master.
            other = re.fullmatch(r"RhoFloor/Frontier/Track([1-9]\d*)([A-Za-z][A-Za-z0-9_]*)?\.lean", key)
            check(other and not other[1].startswith("112") and int(other[1]) > 108, "unexpected Frontier file " + key)
            master = f"{FRONT}/Track{other[1]}.lean"
            check(checked_path(master, root).is_file(), "missing sibling master " + master)
    exact_files(required, base | set(MODULES))


def directory_controls():
    with TemporaryDirectory(prefix="track112-inventory-") as scratch:
        root = Path(scratch)
        for key in frontier_base() | set(FILES):
            path = root / key
            path.parent.mkdir(parents=True, exist_ok=True)
            path.touch()
        (root / STAGE).mkdir(parents=True)
        front = root / FRONT
        rejected = 0

        def reject(expected):
            nonlocal rejected
            try:
                directory_check(root)
            except ValueError as exc:
                check(str(exc).startswith(expected), f"{exc} expected {expected}")
                rejected += 1
            else:
                raise ValueError("directory control survived " + expected)

        for name, error in (("Track109Orphan.lean", "missing sibling master"),
                            ("Track112Extra.lean", "unexpected Frontier file"),
                            ("Track1120.lean", "unexpected Frontier file"),
                            ("Audit.lean", "unexpected Frontier file"),
                            ("Other.lean", "unexpected Frontier file")):
            path = front / name
            path.touch()
            reject(error)
            path.unlink()
        hidden = root / DIR / ".lake"
        hidden.mkdir()
        (hidden / "hidden").touch()
        reject("unexpected track entry")
        (hidden / "hidden").unlink()
        hidden.rmdir()
        for path in (root / "RhoFloor", root / STAGE):
            target = path.rename(root / "original")
            path.symlink_to(target, target_is_directory=True)
            reject("symlink " + str(path))
            path.unlink()
            target.rename(path)
        master = front / "Track109.lean"
        (front / "Track109Helper.lean").touch()
        master.symlink_to(root / MASTER)
        reject("symlink " + str(master))
        master.unlink()
        master.touch()
        directory_check(root)
        check(rejected == 9, "directory control count")
        return rejected


def lean_inventory(files):
    exact_files(list(files), MODULES + [AUDIT])
    for path, data in files.items():
        check(all(word not in data.lower() for word in BANNED), "banned token " + path)
    master = files[MASTER]
    imports = "".join(f"public import RhoFloor.Frontier.Track112{m}\n" for m in ORDER)
    header = "module\n" + imports + "\n@[expose] public section\nnamespace RhoFloor.Track112\n\n"
    check(master.startswith(header + "theorem track112_master_capstone :\n"), "import order")
    coverage = [n for path in MODULES[:-1] for n in re.findall(r"(?m)^theorem (\w+)", files[path])]
    check(len(set(coverage)) == len(coverage) == 165, "component inventory")
    ty, proof = master.split(" :=")
    check(re.findall(r"type_of% @(\w+)", ty) == coverage, "component order")
    check(re.findall(r"@(\w+)", proof) == coverage, "proof order")
    check(not re.sub(r"@\w+|[\s,⟨⟩]|end RhoFloor\.Track112", "", proof), "indirect proof")
    check(re.findall(r"\(" + chr(96) + r"RhoFloor\.Track112\.(\w+), ", files[AUDIT]) == coverage,
          "audit order")
    defs = sum(len(re.findall(r"(?m)^(?:def|abbrev|inductive) \w+", files[path])) for path in MODULES)
    check(defs == 69, "definitions")
    return len(coverage), defs


def source_controls(files):
    bad = []
    for key in MODULES + [AUDIT]:
        wrong = DIR + "/" + key.split("/")[-1] if key != AUDIT else FRONT + "/Audit.lean"
        bad.extend([({**files, wrong: files[key]}, "qualified"), ({k: v for k, v in files.items() if k != key}
                    | {wrong: files[key]}, "qualified")])
    for word in BANNED:
        bad.append(({**files, MASTER: files[MASTER] + "\n-- " + word.upper()}, "banned"))
    master = files[MASTER]
    imports = master.splitlines(keepends=True)[1:1+len(ORDER)]
    masked = "/-\n" + "".join(imports) + "-/\n" + "".join("/- real -/ " + s for s in reversed(imports))
    bad.append(({**files, MASTER: master.replace("".join(imports), masked)}, "import order"))
    for a, b, error in [("Track112Wires\npublic import RhoFloor.Frontier.Track112Marks",
                         "Track112Marks\npublic import RhoFloor.Frontier.Track112Wires", "import order"),
                        ("@four_responses,", "@two_responses,", "proof order"),
                        ("@four_responses)", "@two_responses)", "component order"),
                        ("@four_responses,", "(by exact @four_responses),", "indirect")]:
        bad.append(({**files, MASTER: master.replace(a, b)}, error))
    rejected = 0
    for alt, expected in bad:
        try:
            lean_inventory(alt)
        except ValueError as exc:
            check(str(exc).startswith(expected), f"{exc} expected {expected}")
            rejected += 1
        else:
            raise ValueError("inventory control survived " + expected)
    check(rejected == len(bad) == 51, "source control count")
    return rejected


def live_python(seen):
    """Reject every named Python function missing a call event, including nested definitions."""
    count = 0
    for key in (SCAN, VERIFY):
        path = checked_path(key)
        for node in ast.walk(ast.parse(path.read_text(), filename=key)):
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                line = min([node.lineno] + [d.lineno for d in node.decorator_list])
                check((str(path), line, node.name) in seen, f"unexecuted {key}:{line} {node.name}")
                count += 1
    return count


def exercise(body):
    """Observe entry to the original function, even across rebinding or wrappers."""
    source = compile(body, "<closed-control>", "exec")
    marker = next(n for n in ast.walk(ast.parse(body)) if isinstance(n, ast.FunctionDef) and n.name == "marker")
    entered = []
    parent = sys.getprofile()
    try:
        sys.setprofile(lambda frame, event, arg: entered.append(True)
                       if event == "call" and frame.f_code.co_filename == "<closed-control>"
                       and frame.f_code.co_name == "marker" and frame.f_code.co_firstlineno == marker.lineno else None)
        exec(source, {"__builtins__": {"range": range, "bool": bool, "slice": slice, "any": any,
                                      "list": list, "tuple": tuple, "sum": sum, "len": len}})
    finally:
        sys.setprofile(parent)
    return bool(entered)


def python_controls():
    marker = "def marker(): return 1\n"
    pairs = []
    for expr in ("not (True or False)", "2*3-6", "1>3", "not [1,0][0]", "()[0:1]",
                 "range(1)[1:]", "(True and 0)", "1 if 2 < 1 else 0", "(1,2)[-1]-2", "False and marker()"):
        pairs.append((marker + f"if {expr}: marker()", marker + f"if not ({expr}): marker()"))
    for zero, one in (("range(0)", "range(1)"), ("range(2,2)", "range(2,3)"), ("range(k-k)", "range(k)"),
                      ("range(1)[1:]", "range(2)[1:]"), ("[0][:0]", "[0]"), ("{1:0} if 0 else {}", "{1:0}")):
        for action in ("for i in xs: marker()", "[marker() for i in xs]", "any(marker() for i in xs)",
                       "{i: marker() for i in xs}", "if xs: marker()", "tuple(marker() for i in xs)"):
            pairs.append(tuple(marker + "k=2\nxs=" + seq + "\n" + action for seq in (zero, one)))
    for once, twice in (("range(1)", "range(2)"), ("[0]", "[0,1]"), ("(0,)", "(0,1)"),
                        ("{0,0}", "{0,1}"), ("{0:1,0:2}", "{0:1,1:2}"), ("list(range(1))", "list(range(2))")):
        for test in ("[marker() for i in xs if i]", "for i in xs:\n if 0 < i < 2: marker()",
                     "for i in xs:\n if 0.0 < i < marker(): pass", "[i and marker() for i in xs]",
                     "[i for i in xs if i if marker()]", "[marker() for i in xs for j in [i] if j]",
                     "did=False\nfor i in xs:\n if did: marker()\n did=True",
                     "for i in xs:\n if (i==1) is True == marker(): pass"):
            pairs.append(tuple(marker + "xs=" + seq + "\n" + test for seq in (once, twice)))
    for wrapper in ("return f", "return lambda: f()", "def inner(): return f()\nreturn inner",
                    "return (lambda g: lambda: g())(f)", "return (f,)[0]"):
        wrap = "def wrap(f):\n" + indent(wrapper, "    ") + "\n"
        for decorators in ("@wrap\n@replace", "@replace\n@wrap", "@wrap\n@wrap\n@replace\n@wrap"):
            body = marker + wrap + "def replace(f): return {}\n" + decorators + "\ndef run(): marker()\nrun()"
            pairs.append((body.format("lambda: 0"), body.format("f")))
    for choice in ("f", "bool(f)", "not not f", "(f or 0)", "(f and True)"):
        start = marker + "def wrap(f): return lambda: f()\ndef dec(f): return "
        end = "\n@dec\n@wrap\ndef f(): marker()\nf()"
        pairs.append((start + "(lambda: 0) if " + choice + " else f" + end,
                      start + "f if " + choice + " else (lambda: 0)" + end))
    for dec in ("def dec(f): f(); return lambda: 0",
                "def dec(f):\n global enabled\n enabled = flag\n return lambda: 0"):
        template = marker + "enabled={}\nflag={}\n" + dec + "\n@dec\ndef f():\n global enabled\n enabled=flag\nf()\nif enabled: marker()"
        pairs.append((template.format(True, False), template.format(False, True)))
    for scope in ("global", "nonlocal"):
        for call in ("reset()", "a, = (reset,)\na()", "i=-1\n(0,reset)[i]()",
                     "sl=slice(-1,None)\na,=(0,reset)[sl]\na()", "for a, in [(reset,)]: a()",
                     "a=([] or [reset])[0]\na()", "a=(lambda f:lambda:f())(reset)\na()",
                     "for [_, (*a, _)] in [(0, (reset, 1))]: a[0]()"):
            body = marker + f"def reset():\n {scope} marker\n marker=lambda:0\n" + call + "\nmarker()"
            if scope == "nonlocal":
                body = "def outer():\n" + indent(body, "  ") + "\nouter()"
            pairs.append((body, body.replace("marker=lambda:0", "marker=marker")))
    checked = 0
    for idx, (dead, live) in enumerate(pairs):
        check(not exercise(dead) and exercise(live), f"Python control {idx}")
        checked += 1
    check(checked == len(pairs) == 132, "Python control count")
    return checked


def lean_controls():
    """Compile binders instead of assigning scopes with a token heuristic."""
    pairs = []
    for kind in ("let", "have"):
        for sep in ("; ", "\n         "):
            pairs.append(tuple(f"({kind} {name} := 1{sep}candidate)" for name in ("candidate", "_other")))
        for guard in ("if b then 0 else candidate", "if b then if b then 1 else candidate else 0",
                      "match b with | true => candidate | false => 0", "(fun i : Nat => i) candidate",
                      "if let some x := v then x else candidate"):
            pairs.append(tuple(f"({kind} {name} := 1; {guard})" for name in ("candidate", "_other")))
    for term in ("if let some NAME := v then candidate else 0",
                 "if let some NAME := v then if b then 0 else candidate else 0",
                 "if b then if let some NAME := v then candidate else 0 else 0",
                 "match v with\n      | some NAME => candidate\n      | none => 0",
                 "match v with | some NAME => (let y := candidate; y) | none => 0",
                 "(fun\n      NAME : Nat =>\n        candidate) 2",
                 "(let y := (have NAME := 2; candidate); y)",
                 "(let NAME := 1; (let x := candidate; x))"):
        pairs.append(tuple("(" + term.replace("NAME", name) + ")" for name in ("candidate", "_other")))
    fixtures = [(f"theorem root (b : Bool) (v : Option Nat) :\n    0 ≤ {term} := Nat.zero_le _", live)
                for pair in pairs for live, term in enumerate(pair)]
    for head in ("theorem root\n    (NAME : Nat)\n    : candidate = candidate := rfl",
                 "theorem root : (∀\n    NAME : Nat,\n    candidate = candidate) := fun _ => rfl",
                 "theorem root : (∃\n    NAME : Nat,\n    candidate = candidate) := ⟨0,rfl⟩"):
        fixtures.extend((head.replace("NAME", name), live) for live, name in enumerate(("candidate", "_other")))
    for expr in ("(let candidate := candidate; candidate)", "(fun candidate => candidate) candidate",
                 "(if let some candidate := some 0 then candidate else candidate)",
                 "(match some 0 with | some candidate => candidate | none => candidate)"):
        fixtures.append((f"theorem root : {expr} = {expr} := rfl", 1))
    out = ["import Lean\nopen Lean Elab Command"]
    for idx, (head, live) in enumerate(fixtures):
        ns = f"Check{idx}"
        head = re.sub(r"\b(b|v)\b", r"_\1", head)
        out.append(f"""namespace {ns}
def candidate : Nat := 3
{head}
run_cmd do
  let some ci := (← getEnv).find? `{ns}.root | throwError "No root"
  let used := ci.type.getUsedConstants ++ (ci.value? true).get!.getUsedConstants
  unless (used.contains `{ns}.candidate) == {str(bool(live)).lower()} do throwError "Binding {idx}"
end {ns}""")
    return "\n".join(out) + "\n", len(fixtures)


def kernel(files, audit_checks):
    """Inherit the wrapper. The shadow tree never writes to the live build."""
    build = invoke(["lake", "build", "RhoFloor.Frontier.Track112"])
    check("warning:" not in build.lower(), "build warning")
    elaborated = 0
    for path in MODULES:
        check(not invoke(["lake", "env", "lean", *STRICT, path]), "strict " + path)
        elaborated += 1
    check(elaborated == 17, "strict module count")
    print(f"PASS targeted Lake build and {elaborated} strict library elaborations")
    lean = [invoke(["lake", "env", "which", "lean"]).strip(), *STRICT]
    env = dict(os.environ, LEAN_PATH=invoke(["lake", "env", "printenv", "LEAN_PATH"]).strip())
    with TemporaryDirectory(prefix="track112-") as scratch:
        work = Path(scratch)
        alt = work / AUDIT
        alt.parent.mkdir(parents=True)
        original = files[AUDIT]
        brief = checked_path(BRIEF).read_text()
        (work / BRIEF).write_text(brief)
        audit_checks(lean[0], env, work, original)
        code, controls = lean_controls()
        (work / "Bindings.lean").write_text(code)
        invoke(lean + ["Bindings.lean"], env=env, cwd=work)
        check(controls == 54, "Lean control count")
        print(f"PASS {controls} elaborated Lean scope controls")
        cases = 0

        def reject(text, error):
            nonlocal cases
            alt.write_text(text)
            for mode in ([], ["--run"]):
                invoke(lean + mode + [alt], env=env, cwd=work, rejection=error)
                cases += 1

        key = "RhoFloor.Track112.four_responses : "
        check(brief.count(key) == 1, "unique signature")
        for mutated in (brief.replace(key, key + "False → "), re.sub(re.escape(key) + r"[^\n]*\n", "", brief)):
            (work / BRIEF).write_text(mutated)
            reject(original, "Signature mismatch")
        (work / BRIEF).write_text(brief)
        for extra in ("#check Nat", "theorem unexpected : True := trivial"):
            closing = "run_cmd do\n  let some pos"
            reject(original.replace(closing, extra + "\n" + closing), "Unexpected command after main")
            reject(original + "\n" + extra + "\n", "Unexpected tail after audit")
        reject(original.replace("def main :", "private opaque extra : Nat := 0\ndef main :"), "Opaque audit")
        reject(original.replace("def main :", "def extra : Nat := 0\ndef main :"), "Audit changed")
        reject(original.replace("def main :", "axiom spareAssumption : False\ndef main :"),
               "Unexpected audit declaration spareAssumption")

        # One module changes its type while keeping a valid proof. Another adds
        # an unused forbidden assumption. Both must fail in the audit itself.
        library = work / FRONT
        library.mkdir(parents=True)
        built = ROOT / ".lake/build/lib/lean" / FRONT
        for item in built.iterdir():
            if item.is_file() and item.name.split(".", 1)[0] not in ("Track112Diagonal", "Track112"):
                (library/item.name).symlink_to(item)
        env["LEAN_PATH"] = str(work) + os.pathsep + env["LEAN_PATH"]
        name = FRONT + "/Track112Diagonal.lean"
        base = files[name]
        for change, error in [
            (base.replace("2*n+price+2", "2*n+price+1+1"), "Kernel type mismatch RhoFloor.Track112.parity_charge"),
            (base.replace("end RhoFloor.Track112", "axiom spare : False\nend RhoFloor.Track112"),
             "Unapproved dependency RhoFloor.Track112.spare"),
        ]:
            check(change != base, "missing mutation")
            for path, contents in ((name, change), (MASTER, files[MASTER])):
                source = work / path
                source.write_text(contents)
                invoke(lean + ["-R", work, "-o", source.with_suffix(".olean"), source], env=env, cwd=work)
            reject(original, error)
        check(cases == 22, "audit rejection count")
        print(f"PASS {cases} isolated audit rejections across strict and --run modes")
