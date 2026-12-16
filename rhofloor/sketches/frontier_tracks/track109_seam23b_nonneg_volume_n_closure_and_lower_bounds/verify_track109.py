#!/usr/bin/env python3
"""Replay Track 109 inside its CPU and memory scope. Python 3.14 and Lean 4.36.0."""
import ast
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, permutations, product
from math import comb, prod
import os
from pathlib import Path, PurePosixPath
import re
import resource
import stat
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FRONT = "RhoFloor/Frontier/"
TRACK = "sketches/frontier_tracks/track109_seam23b_nonneg_volume_n_closure_and_lower_bounds/"
STAGE = "sketches/blueprints/seam_23b_nonneg_volume_n_closure_and_lower_bounds/"
AUDIT = TRACK + "Audit.lean"
MASTER = FRONT + "Track109.lean"
STATUS = TRACK + "TRACK109_LEAN_STATUS.md"
VERIFIER = TRACK + "verify_track109.py"
TRACK_FILES = {AUDIT, STATUS, VERIFIER, TRACK + "BRIEF.md", TRACK + "PROOF_DRAFT.md"}
STRICT = ("-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DwarningAsError=true")
AUDIT_MODES = (STRICT, ("--run",), (*STRICT, "--run"))
HASHES = {
    STAGE + "SEAM_REPORT.md": "473fa7df507ed99f52535b34b2c38123e365371398f8bef054a20d9b314d5731",
    STAGE + "probe_seam23b.py": "504a941a9730d40a8c2f038e25dda447d284cc8d35c3b8546cb47102d195f294",
}
DIGESTS = {
    "RhoFloor/Frontier/Track109.lean": "10e944f7de9750026b5d9fa537ba66b11be7273d4b6bafde6d259ba1f6bc45fd",
    "RhoFloor/Frontier/Track109Counting.lean": "1f156e7ca8c451fc4be969a441edd657b66d0b09399f06162a34ca8454d24be1",
    "RhoFloor/Frontier/Track109Cycle.lean": "a7259bebdfc0a34c3690c850df41cacfccd1c4044822511efc8842b10812e998",
    "RhoFloor/Frontier/Track109Exterior.lean": "d15d67514f52d22f5fc122b66b910e4a5695b96acea45fb46bc626b201922e14",
    "RhoFloor/Frontier/Track109Finner.lean": "30a283656e6a86806cb614b44aa69cbd9d74bf1e53a8d127bd1be2fe8497a71a",
    "RhoFloor/Frontier/Track109Fusion.lean": "3a27d48c67546c163054f0f11c90949d8b9c331ae41da03040d3b6a76cb6e48c",
    "RhoFloor/Frontier/Track109Gadget.lean": "90cfc3aa005fbba36a6ebcc68f02c0fe9cc58a36cec80104bd010f7ec76849e0",
    "RhoFloor/Frontier/Track109Games.lean": "3699aa41c2520c21ccebe1f1a8cf85bb41c4f3ce7282be8d47cde442ecd9e68b",
    "RhoFloor/Frontier/Track109Grouping.lean": "556417d3b566e92b8b8f061884f0643424cbcc413683b321d94183b8e5f170b9",
    "RhoFloor/Frontier/Track109Information.lean": "73a15b47f3b338322616833471ef554b032a04f0a4cb23660727558797e2233d",
    "RhoFloor/Frontier/Track109Laws.lean": "76c6aea6483e1a01dade8120d3dae314251089c99f1819a2e632385ae3c02597",
    "RhoFloor/Frontier/Track109Layouts.lean": "d27e993e2996153ffe1f2d57126f1553907801962e146f66adf8acfbce60fd96",
    "RhoFloor/Frontier/Track109Moments.lean": "2d666c0a690fdfea43709049ee6f8984527ed94629858a133a45a6482154ac96",
    "RhoFloor/Frontier/Track109Oracle.lean": "fd086bf5d8cc9d16bae4111b675e5881311352580dd4da47f0b81b0448cfa59c",
    "RhoFloor/Frontier/Track109Precision.lean": "03a7b110d1d4addc3acc5b8912723697ecca24771c07b0ebc1f8ffe53b911490",
    "RhoFloor/Frontier/Track109Ranks.lean": "937b74121b6e1af4e8ff7c82fa6856b781c304f5e1e7d5a9897cb1d3667c3e50",
    "RhoFloor/Frontier/Track109Rectangles.lean": "a7f0c1c5bd23c1a18e9b1c51a4340a5f8f28e0a2ce7620c96915cf630d16e089",
    "RhoFloor/Frontier/Track109Scales.lean": "871114ddf6af240e8f4860807845e609eb70e9695d3b9d8d749c87ad4801b25d",
    "RhoFloor/Frontier/Track109Seeds.lean": "8c98e54e05be7062814bef6203ded18194fcf4d0ef659071b26f4b5cd16995b6",
    "RhoFloor/Frontier/Track109Separators.lean": "3bc5639215cd2ddb1a3be0d7befb626361f3a1e9736ca946e32bb8138cd199fd",
    "RhoFloor/Frontier/Track109Tables.lean": "a28e3fdf0486b42fcc0ed1d032da085f454460317b2c1fde1201ce74b9954cb7",
    "RhoFloor/Frontier/Track109Thinning.lean": "7ad7c42814d69d2dcdfb9002d1d85b1af0ad1931ae02d82bbcba5c849e74c552",
    "RhoFloor/Frontier/Track109Transmission.lean": "9ef67cc7556dec60731fdd8d79d22ef704ea3e70a897f336b768a5c345cf2532",
    "RhoFloor/Frontier/Track109Trees.lean": "93b1e2ede8f95b2106a533a62a2c25fc95c6760084599c31c79459fa0fbb321b",
    "RhoFloor/Frontier/Track109Triggers.lean": "21d486b206b18ec9d7ea58ac8dc518be56e8952dd2a6cdd2f6242a937a4adf18",
    "RhoFloor/Frontier/Track109Volume.lean": "a6b99b51675a78c3517cf60b3ecc7b2ee6c46cc6fcc289e755d7ac76ab4becd6",
    "RhoFloor/Frontier/Track109Width.lean": "4bb42b7a59416613acb472dc2ac22baeac82e7f619d49ca7d0cb9b8314f33a9c",
    "RhoFloor/Frontier/Track109Witnesses.lean": "e42d6fd8a94c3351036caa559fa4f511c186ac0b84b5501c5cd4e2f2adfe3f74",
    "sketches/frontier_tracks/track109_seam23b_nonneg_volume_n_closure_and_lower_bounds/Audit.lean": "4ca3fe265ae9b34a17e0cc5694e8f0c9875e36deca1ee972f176eee3b02f49e2",
    "sketches/frontier_tracks/track109_seam23b_nonneg_volume_n_closure_and_lower_bounds/BRIEF.md": "d629380ec3c8ac90dc50c3fc40d70e758086d7371dfd2da677da773ca3b20cf9",
    "sketches/frontier_tracks/track109_seam23b_nonneg_volume_n_closure_and_lower_bounds/PROOF_DRAFT.md": "7059edfc6bb163f8c7a5f53abad72fa8c1614ea51897edbe495de01d43eb89bd",
    "sketches/frontier_tracks/track109_seam23b_nonneg_volume_n_closure_and_lower_bounds/TRACK109_LEAN_STATUS.md": "6273df0e819cf5d2539d6219108477a895599c0fc93f5b7cca8ed9342d96e121",
}
SELF = "46760a0e4bf56c3753006bef63686fdf5dd1cbed9cdfc6101f5dc1c3936159d0"
FORBIDDEN = "sorry admit axiom native_decide unsafe implemented_by extern maxHeartbeats maxRecDepth linter.".lower().split()
URI = "file:" + "//"
BLOCK = chr(96) * 3
OUTPUT = []
CALLED = set()


def check(ok, message):
    if not ok:
        raise ValueError(message)


def resources():
    check(os.sched_getaffinity(0) == {3}, "CPU 3 required")
    check(os.getenv("LEAN_NUM_THREADS") == "1", "Lean threads")
    check(sys.dont_write_bytecode and "error" in sys.warnoptions and __debug__, "-W error -B")
    group = Path("/sys/fs/cgroup") / Path("/proc/self/cgroup").read_text().strip().split("::")[1].lstrip("/")
    check((group/"memory.max").read_text().strip() == str(8*1024**3), "8 GiB limit")
    check((group/"memory.swap.max").read_text().strip() == "0", "swap")
    check(HERE == ROOT / TRACK and Path(__file__).resolve() == ROOT / VERIFIER, "verifier location")


def verify_digests(raw, expected):
    names = set()
    for key in raw:
        path = PurePosixPath(key)
        check(len(path.parts) > 1 and path.as_posix() == key and not path.is_absolute()
              and ".." not in path.parts and "\\" not in key, "invalid path " + key)
        check(path.name not in names, "duplicate basename " + path.name)
        names.add(path.name)
    check(set(raw) == set(expected), "sealed inventory " + str(sorted(set(raw) ^ set(expected))))
    for name, digest in expected.items():
        check(sha256(raw[name]).hexdigest() == digest, "SHA-256 " + name)


def sealed_paths(root):
    basenames = {Path(p).name for p in TRACK_FILES}
    modules = {p for p in DIGESTS if p.startswith(FRONT)}
    check(len(modules) == 28, "module count")
    expected = TRACK_FILES | modules
    paths = set()

    def visit(folder):
        for path in folder.iterdir():
            rel = path.relative_to(root).as_posix()
            track = rel.startswith(TRACK)
            front = rel.startswith(FRONT)
            mode = path.lstat().st_mode
            if stat.S_ISDIR(mode):
                # Never prune hidden directories in either source tree.
                if track or front or path.name not in (".git", ".lake"):
                    visit(path)
                if track:
                    paths.add(rel)  # Even an empty subdirectory is unexpected.
            elif (track or (front and path.name in basenames) or path.name.startswith("Track109")
                  or path.name == "verify_track109.py" or rel.startswith("sketches/frontier_tracks/track109")):
                check(stat.S_ISREG(mode), "irregular file " + rel)
                paths.add(rel)

    visit(root)
    check(paths == expected, "sealed inventory " + str(sorted(paths ^ expected)))
    return sorted(paths)


def lean_tokens(name, text):
    check(not any(b in text.lower() for b in FORBIDDEN), "forbidden token " + name)
    if name == AUDIT:
        # An exit before the first guard can prevent every in-file check.
        check("#exit" not in text, "premature audit termination")


def inventory():
    raw = {name: (ROOT / name).read_bytes() for name in sealed_paths(ROOT)}
    src = raw.pop(VERIFIER)
    unsigned = re.sub(rb'(?m)^SELF = "[0-9a-f]{64}"$', b'SELF = "' + b'0'*64 + b'"', src)
    check(sha256(unsigned).hexdigest() == SELF, "verifier digest")
    verify_digests(raw, DIGESTS)
    verify_digests({key: (ROOT/key).read_bytes() for key in HASHES}, HASHES)
    for name, data in [*raw.items(), (VERIFIER, src)]:
        text = data.decode()
        check(len(text.splitlines()) < 1500 and text.endswith("\n"), "line policy " + name)
        check(URI not in text.lower() and "/home" + "/" not in text, "local path " + name)
        if name.endswith(".lean"):
            lean_tokens(name, text)
    return {n: v.decode() for n,v in raw.items() if n.endswith(".lean")}


def lean_code(src):
    # Preserve line boundaries and token separation while skipping non-code.
    chunks = []
    pos = 0
    # Lean 4.36 isIdFirst / isIdRest (Init.Meta.Defs). Consume identifiers
    # whole so foo!' keeps its prime but a standalone ! leaves the quote free.
    first = (r"A-Za-z_\u00c0-\u00d6\u00d8-\u00f6\u00f8-\u017f"
             r"\u0391-\u039f\u03a1-\u03a2\u03a4-\u03a9\u03b1-\u03ba\u03bc-\u03fb"
             r"\u1f00-\u1ffe\u2100-\u214f\U0001d49c-\U0001d59f")
    rest = first + r"0-9'!?\u2080-\u2089\u2090-\u209c\u1d62-\u1d6a\u2c7c"
    token = re.compile(
        r'''--[^\n]*|/-|r(?P<hashes>#*)"|«[^»]*»|'''
        rf'''(?P<ident>[{first}][{rest}]*)|'''
        r"""'(?:[^'\\]|\\(?:[\\'"rnt]|x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}))'|"""
        r'''"(?:\\.|[^"\\])*"''', re.S)
    while match := token.search(src, pos):
        chunks.append(src[pos:match.start()])
        pos = match.end()
        if match["ident"] is not None:
            chunks.append(match[0])
            continue
        if match[0] == "/-":
            depth = 1
            for delim in re.compile(r"/-|-/").finditer(src, pos):
                depth += 1 if delim[0] == "/-" else -1
                if depth == 0:
                    pos = delim.end()
                    break
            check(depth == 0, "unterminated block comment")
        elif match["hashes"] is not None:
            end = '"' + match["hashes"]
            at = src.find(end, pos)
            check(at >= 0, "unterminated raw string")
            pos = at + len(end)
        chunks.append(" " + "\n" * src.count("\n", match.start(), pos))
    return "".join(chunks) + src[pos:]


def lean_inventory(files):
    parts = sorted(p for p in files if p.startswith(FRONT) and p != MASTER)
    mods = ["RhoFloor.Frontier." + Path(p).stem for p in parts]
    header = ("module\n" + "".join(f"public import {mod}\n" for mod in mods)
              + "\n@[expose] public section\nnamespace RhoFloor.Track109\n\n")
    check(files[MASTER].startswith(header), "master import order")
    code = {name: lean_code(src) for name, src in files.items()}
    for name, src in code.items():
        check(not re.search(r"(?m)^\s*#|#(?:check|print|reduce|eval|guard|guard_msgs|synth|exit)\b", src),
              "diagnostic command " + name)
        check(not re.search(r"(?m)^\s*(?:(?:private|public|noncomputable)\s+)*opaque\b", src),
              "opaque declaration " + name)
    names = [t for p in parts for t in re.findall(r"(?m)^theorem\s+(\w+)", code[p])]
    check(len(names) == len(set(names)) and names, "duplicate or missing theorem")
    claims = " ∧\n    ".join("(type_of% @" + n + ")" for n in names)
    proofs = ",\n   ".join("@" + n for n in names)
    expected = ("theorem track109_master_capstone :\n    " + claims + " :=\n  ⟨" +
                proofs + "⟩\n\nend RhoFloor.Track109\n")
    check(code[MASTER].rstrip() == (header + expected).rstrip(), "direct capstone terms")
    pins = re.findall(r"\(" + chr(96) + r"RhoFloor\.Track109\.(\w+), (?:\d+, ){3}\d+\)", files[AUDIT])
    check(pins == names, "type pin order")
    return parts, names


def python_inventory(source, seen, filename):
    # Invocation is observed directly. Merely constructing, comparing, reading or
    # replacing a function cannot make it reachable. Use the earliest decorator
    # as CPython's co_firstlineno, including methods and nested functions.
    tree = ast.parse(source)
    declared = [(filename, min([n.lineno, *(d.lineno for d in n.decorator_list)]), n.name)
                for n in ast.walk(tree) if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))]
    missing = [name for key, line, name in declared if (key, line, name) not in seen]
    check(not missing, "unused Python function " + str(missing))
    return len(declared)


def reachability_controls():
    # Only these fixed, local fixtures execute. Never execute proposed source edits.
    dead = "def dead(): return 1\n"
    bad = [
        "if dead: pass", "x = dead", "dead or dead()", "False and dead()",
        "for i in range(3, 3): dead()", "zero = 0\nfor i in range(zero): dead()",
        "rs = range(1, 4, -1)\n[dead() for i in rs]",
        "x = False\nif x is True: dead()", "flag = True\nif flag == False: dead()",
        "x = False\nif x is not False: dead()", "t = True\nif t != True: dead()",
        "x = 9\nif 1 < x < 3: dead()", "x = 0\nif 1 < x < dead(): pass",
        "if 2 < 1 < dead(): pass", "if not dead: dead()", "f = dead\nif f: pass",
        "def live():\n    return\n    dead()\nlive()", "del dead",
    ]
    tests = [(dead + code, False) for code in bad]
    tests += [
        ("def replace(f): return lambda: 1\n@replace\n" + dead + "dead()", False),
        ("def identity(f): return f\n@identity\n" + dead + "dead()", True),
        (dead + "f = dead\nif f: f()", True),
        (dead + "flag = True\nif flag is True == True: dead()", True),
        (dead + "rs = range(2,1,-1)\nfor i in rs: dead()", True),
    ]
    for i, (source, live) in enumerate(tests):
        file = f"<track109-control-{i}>"
        exec(compile(source, file, "exec"), {})
        try:
            python_inventory(source, CALLED, file)
        except ValueError as e:
            check(not live and str(e) == "unused Python function ['dead']", "control " + str(i))
        else:
            check(live, "missed dead Python function " + str(i))
    return len(tests)


def source_controls(files):
    n = 0
    for key in (MASTER, AUDIT):
        sample = {key: b"core"}
        expected = {key: sha256(b"core").hexdigest()}
        other = "misplaced/" + Path(key).name
        for case in ({other: b"core"}, {**sample, other:b"core"}, {Path(key).name:b"core"}, {key:b"x"}):
            try:
                verify_digests(case, expected)
            except ValueError:
                n += 1
            else:
                raise ValueError("bad path or digest accepted")
    with TemporaryDirectory(prefix="track109-paths-") as tmp:
        root = Path(tmp)
        for key in sorted(set(DIGESTS) | {VERIFIER}):
            path = root / key
            path.parent.mkdir(parents=True, exist_ok=True)
            path.touch()
        sealed_paths(root)
        for extra in (FRONT + "Audit.lean", TRACK + ".lake/Track109Hidden.lean", TRACK + "link"):
            path = root / extra
            path.parent.mkdir(exist_ok=True)
            if path.name == "link":
                path.symlink_to(root / FRONT, target_is_directory=True)
            else:
                path.touch()
            try:
                sealed_paths(root)
            except ValueError as e:
                check(extra in str(e), "wrong inventory rejection")
                n += 1
            else:
                raise ValueError("unsealed path accepted " + extra)
            path.unlink()
            if path.parent.name == ".lake":
                path.parent.rmdir()
    for main in ("", "def main : IO Unit := pure ()\n"):
        changed = main + "#exit\n" + files[AUDIT]
        try:
            lean_tokens(AUDIT, changed)
        except ValueError as e:
            check(str(e) == "premature audit termination", "wrong early exit rejection")
            n += 1
        else:
            raise ValueError("pre-guard exit accepted")
    src = files[MASTER]
    lines = src.splitlines(keepends=True)
    imports = lines[1:lines.index("\n")]
    masked = ("module\n/-\n" + "".join(imports) + "-/\n"
              + "".join(reversed(imports)).replace("public import", "public  import")
              + "".join(lines[1+len(imports):]))
    lines[1], lines[2] = lines[2], lines[1]
    for changed in ("".join(lines), masked):
        try:
            lean_inventory({**files, MASTER: changed})
        except ValueError as e:
            check(str(e) == "master import order", "wrong header rejection")
            n += 1
        else:
            raise ValueError("master header bypass")
    quote_case = '''example : Char := '"'
#guard_msgs (drop info) in
#check Nat
example : Char := '"'
'''
    prefix_case = '''example : Bool := !'"'.isAlpha
#guard_msgs (drop info) in
#check Nat
example : Bool := !'"'.isAlpha
'''
    for fixture in (quote_case, prefix_case):
        check("\n#check Nat\n" in lean_code(fixture), "character literal masked #check")
    diagnostics = ["/- ok -/#" + cmd + " true\n"
                   for cmd in ("check", "print", "eval", "reduce", "exit", "guard_msgs", "synth")]
    for fixture in [*diagnostics, quote_case, prefix_case]:
        try:
            lean_inventory({**files, AUDIT: files[AUDIT] + fixture})
        except ValueError as e:
            check(str(e) == "diagnostic command " + AUDIT, "wrong diagnostic rejection")
            n += 1
        else:
            raise ValueError("diagnostic command bypass")
    literals = r'''example : List Char := ['\'', '\\', '\n', '\"', '\u0022', '\x22', '"']
example := r##" #check "-- /- "##
example := r" #print \"
example := " -- #eval \\ \" #check"
'''
    check("'" not in lean_code(literals), "character escapes")
    lean_inventory({**files, MASTER: src + "-- #check example here\n",
                    AUDIT: files[AUDIT] + '/- /- #print -/ #exit -/\n' + literals})
    n += 1
    string_case = '''example : Bool := !'"'.isAlpha
example : String := "#check example here"
example : Bool := !'"'.isAlpha
'''
    identifiers = "def foo! : Nat := 0\ndef foo!' : Nat := foo!\ndef α₁?' : Nat := foo!'\n"
    check(lean_code(identifiers) == identifiers, "identifier prime")
    escaped = "def «'\" #check» : Nat := 0\n"
    for fixture in (string_case, identifiers + escaped):
        lean_inventory({**files, AUDIT: files[AUDIT] + fixture})
        n += 1
    return n


def execute(cmd, *, env=None, reject=None, limit=False):
    result = subprocess.run(cmd, cwd=ROOT, capture_output=True, env=env,
                            preexec_fn=(lambda: resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))) if limit else None, timeout=480)
    stdout = result.stdout.decode()
    log = stdout + result.stderr.decode()
    if reject:
        check(result.returncode != 0 and any(s in log for s in reject),
              "mutation yielded wrong result " + str(cmd) + "\n" + log[-1600:])
        return log
    else:
        check(not result.returncode and not result.stderr and "warning:" not in log.lower(),
              str(cmd) + "\n" + log[-2400:])
    return stdout


def reject_audit(path, env, hints):
    for mode in AUDIT_MODES:
        execute(["lean", *mode, str(path)], env=env, reject=hints)
    return len(AUDIT_MODES)


def mutations(files, env, parts):
    with TemporaryDirectory(prefix="track109-") as tmp:
        root = Path(tmp)
        audit = root / "Audit.lean"
        marker = "-- Check the standalone program"
        source = files[AUDIT]
        check(source.count(marker) == 1, "audit guard location")
        rejected = 0
        hidden = "set_option warningAsError false\naxiom RhoFloor.Track109.Hidden : False\n"
        for location, prefix in (("def main :", ""), (marker, hidden)):
            audit.write_text(source.replace(location, prefix + "#exit\n" + location, 1))
            rejected += reject_audit(audit, env, ("Premature audit termination",))
        for changed in (source.replace(marker, "example : True := trivial\n" + marker),
                        source + "\nexample : True := trivial\n"):
            audit.write_text(changed)
            rejected += reject_audit(audit, env, ("Unexpected audit source", "Audit must be the final command",
                                                  "Unexpected command after main"))
        # Refresh each seal so all modes must reach the local declaration check.
        for decl in ("opaque extra : Nat := 0", "axiom RhoFloor.Track109.Hidden : False"):
            changed = source.replace("def main :", decl + "\n\ndef main :", 1)
            audit.write_text(changed)
            log = execute(["lean", *STRICT, str(audit)], env=env, reject=("Unexpected audit source",))
            seal = re.search(r"Unexpected audit source (\d+)", log)
            check(seal, "missing mutation seal")
            audit.write_text(re.sub(r"let auditSeal : UInt64 := \d+", "let auditSeal : UInt64 := " + seal[1], changed))
            rejected += reject_audit(audit, env, ("Unsupported audit declaration " + decl.split()[1],))
        # Re-elaborate two real library mutations and the same master against
        # their shadow import path. All outputs are isolated from the Lake build.
        name = FRONT + "Track109Scales.lean"
        check(name in parts, "mutation subject")
        shadow = dict(env, LEAN_PATH=tmp + os.pathsep + env["LEAN_PATH"])
        (root/FRONT).mkdir(parents=True)
        for obj in (ROOT/".lake/build/lib/lean"/FRONT).glob("Track*.*"):
            if obj.name.split(".")[0] not in (Path(name).stem, Path(MASTER).stem):
                (root/FRONT/obj.name).symlink_to(obj)
        original = files[name]
        for ty in ("Nat", "Real"):
            edit = original.replace("polynomial_window (C", "polynomial_window (_extra : " + ty + ") (C", 1)
            check(edit != original, "type control")
            for file, content in ((name, edit), (MASTER, files[MASTER])):
                path = root / file
                path.write_text(content)
                execute(["lean", *STRICT, "--root=" + tmp, "-o", str(path.with_suffix(".olean")), str(path)],
                        env=shadow)
            rejected += reject_audit(ROOT/AUDIT, shadow, ("Explicit kernel type mismatch",))
    return rejected


def audit_transcript(count, standalone):
    # Acceptance requires both the external SHA-256 and token checks in inventory()
    # and exact stdout. An exit before the first guard can even supply a dummy main.
    status = (ROOT / STATUS).read_bytes().decode()
    signature = f"PASS {count} kernel signatures match BRIEF.md and explicit type hashes\n"
    closure = "Closure 33477 constants, assumptions #[propext, Classical.choice, Quot.sound]\n"
    start = status.index(signature, status.index("### Verbatim stdout\n"))
    repeat = status.index(signature, start + len(signature))
    end = status.index(closure, repeat) + len(closure)
    return status[start:end] + (status[repeat:end] if standalone else "")


def lean_replay(files, parts, count):
    execute(["lake", "build", "RhoFloor.Frontier.Track109"])
    env = dict(os.environ, LEAN_PATH=execute(["lake", "env", "printenv", "LEAN_PATH"]).strip())
    for path in [*parts, MASTER]:
        check(not execute(["lean", *STRICT, path], env=env), "unexpected elaboration output " + path)
    OUTPUT.append(f"PASS strict elaboration of {len(parts)+1} library modules and exact audit stdout in all 3 modes")
    for mode in AUDIT_MODES:
        stdout = execute(["lean", *mode, AUDIT], env=env)
        check(stdout == audit_transcript(count, "--run" in mode), "audit transcript " + str(mode))
        if mode == STRICT:
            check(stdout.count(f"PASS direct proof constants and isDefEq {count}/{count}\n") == 2, "type coverage")
            OUTPUT.extend(stdout.splitlines())
    rejected = mutations(files, env, parts)
    OUTPUT.append(f"PASS {rejected} audit rejections across all 3 modes")


def independent_counts():
    # Exhaust a degree-three polynomial family on five points. Check the law
    # of each restriction, and the centered fourth moment including repeats.
    seeds = list(product(range(5), repeat=4))
    words = [tuple(sum(c * x**k for k, c in enumerate(a)) % 5 for x in range(5)) for a in seeds]
    for positions in combinations(range(5), 4):
        check(len({tuple(w[j] for j in positions) for w in words}) == len(seeds), "interpolation")
    for t in range(1, 5):
        lhs = sum((sum(y < t for y in w) - t)**4 for w in words) * 5
        rhs = sum(comb(5, i)*t**i*(5-t)**(5-i)*(i-t)**4 for i in range(6))
        check(lhs == rhs, "fourth moment")
    # The unconditioned per-group charge, even for overlapping triggers.
    bits = tuple(product(range(2), repeat=4))
    for order in permutations(range(4)):
        for cutoff in range(1, 5):
            counts = Counter()
            poison = Counter()
            for row in bits:
                for i in order[:cutoff]:
                    if row[i]:
                        counts[i] += 1
                        poison[i] += row[(i+1) % 4]
                        break
            check(all(2*poison[i] <= counts[i] for i in counts), "selected negative cell")
    for j in range(4, 65):
        q, s, b = 2**j, j*j, 3*j
        m, d, eps, delta = q**300, q**100, F(1, q**12), F(1, q**25)
        p = (1-delta)*d/m
        lost = 1/(delta**2*d)
        rows = (m*eps)//(1000*s)
        check((lost+2*s*delta)/eps <= F(3, q**12), "deletion ratio")
        check(3*eps*4**b < F(1, 2), "groups")
        check(F(1, 2**(b+1)) - lost - (b+1)*(s*p+F(s*d, m-d)) > 2*eps, "survivors")
        check(eps*rows >= F(q**275, 1000)-1, "row scale")
    OUTPUT.append("PASS 625 polynomial seeds, 96 first-trigger orders/prefixes, 61 dyadic scales")


def independent_cycles():
    # Bit r describes the three supports encoded by r, with the low bit
    # first. Compute the largest legal final table separately for each d.
    size = 1 << 24
    full = (1 << size) - 1
    masks = []
    for k in range(24):
        width = 1 << k
        mask = ((1 << width)-1) << width
        while 2*width < size:
            mask |= mask << (2*width)
            width *= 2
        masks.append(mask)
    two = tuple(product(range(2), repeat=2))
    reach = {}
    for a, b, c, i, j in product(range(2), repeat=5):
        z = 0
        for u, v in two:
            z |= masks[4*a + 2*i + u] & masks[8 + 4*b + 2*u + v] & masks[16 + 4*c + 2*v + j]
        reach[a, b, c, i, j] = z
    seen = set()
    for order in ((0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 1, 3)):
        for direction in (order, order[::-1]):
            seen.update(direction[k:]+direction[:k] for k in range(4))
        valid = {(d, i, j):full for d, i, j in product(range(2), repeat=3)}
        ones = []
        for x in product(range(2), repeat=4):
            a, b, c, d = (x[k] for k in order)
            if sum(y << (3-k) for k, y in enumerate(x)) in {0, 3, 5, 7, 8, 9, 10, 12}:
                ones.append((a, b, c, d))
            else:
                for i, j in two:
                    valid[d, i, j] &= full ^ reach[a, b, c, i, j]
        possible = full
        for a, b, c, d in ones:
            realization = 0
            for i, j in two:
                realization |= valid[d, i, j] & reach[a, b, c, i, j]
            possible &= realization
        check(possible == 0, "four-cycle support")
    check(seen == set(permutations(range(4))), "dihedral orbits")
    for t in range(1, 4097):
        q, u = divmod(t, 3)
        v = 12*t + 5*((2*t+2)//3)
        check(v == 46*q+17*u and F(v, 12*t) >= F(23, 18), "batch ratio")
    OUTPUT.append("PASS 3 x 16777216 support triples, 24 orders, 4096 batch comparisons")


def independent_laws():
    # A and C share a bit. The cut conditions both fixed wires to zero.
    law = {(a, b, c): F(a == c, 4) for a, b, c in product(range(2), repeat=3)}
    check(sum(law.values()) == 1, "path mass")
    for (a, b, c), p in law.items():
        ac = sum(law[a, y, c] for y in range(2))
        middle = sum(law[x, b, z] for x, z in product(range(2), repeat=2))
        check(ac*middle == p, "bipartite prior")
    joint = prod(sum(p for x, p in law.items() if not x[i]) for i in range(3))
    check(joint == F(1, 8) < law[0, 0, 0] == F(1, 4), "component prior")
    for a, b, c, d in product(range(2), repeat=4):
        check((a == c)*(b == d) == (a == d)*(b == c) + (b-a)*(d-c), "signed decomposition")
    check(sum(F(1, 2**h) for h in [2, 2]) == F(1, 2) < 1, "signed price")
    # Disjoint retention payments for nonnegative local summands.
    payments = 0
    for h in (10, 11, 20):
        for k in range(1, h//10+1):
            for read in combinations(range(2*h), k):
                for pivot in read:
                    opposite = range(h) if pivot >= h else range(h, 2*h)
                    check(10*sum(j not in read for j in opposite) >= 9*h, "retention")
                    payments += 1
    check(2*F(9, 10)*F(96, 100) > F(102, 100), "two-bank gap")
    OUTPUT.append(f"PASS path prior 1/4 vs 1/8, 16 signed identities, {payments} retention tests")


def main():
    resources()
    files = inventory()
    parts, names = lean_inventory(files)
    OUTPUT.append(f"PASS {len(DIGESTS)+1} sealed paths, 2 frozen SHA-256 digests, CPU 3, 8 GiB, no swap")
    OUTPUT.append(f"PASS {source_controls(files)} source controls and {reachability_controls()} Python controls")
    independent_counts()
    independent_cycles()
    independent_laws()
    probe = execute([sys.executable, "-W", "error", "-B", STAGE+"probe_seam23b.py"], limit=True)
    OUTPUT.extend(probe.splitlines())
    lean_replay(files, parts, len(names))
    n = python_inventory(Path(__file__).read_text(), CALLED, __file__)
    sys.setprofile(None)
    OUTPUT.append(f"PASS {n} verifier functions invoked")
    report = "\n".join(OUTPUT) + "\n"
    sys.stdout.write(report)
    marker = "### Verbatim stdout\n\n" + BLOCK + "text\n"
    status = (ROOT/STATUS).read_text()
    check(status.count(marker) == 1 and status.split(marker)[1] == report + BLOCK + "\n", "status transcript")


if __name__ == "__main__":
    sys.setprofile(lambda f, ev, arg: CALLED.add(
        (f.f_code.co_filename, f.f_code.co_firstlineno, f.f_code.co_name))
        if ev == "call" and (f.f_code.co_filename == __file__
                             or f.f_code.co_filename.startswith("<track109-control-")) else None)
    main()
