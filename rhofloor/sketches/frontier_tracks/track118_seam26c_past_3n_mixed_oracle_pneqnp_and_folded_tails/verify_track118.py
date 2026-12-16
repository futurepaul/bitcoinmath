#!/usr/bin/env python3
"""Closed byte inventory, independent finite checks and live Lean audit controls."""
import itertools as it
import math
import os
import re
import resource
import shutil
import warnings
import subprocess
import sys
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

BASE = Path(__file__).absolute().parents[3]
TRACK = "sketches/frontier_tracks/track118_seam26c_past_3n_mixed_oracle_pneqnp_and_folded_tails/"
LIB = "RhoFloor/Frontier/"
PAPER = "sketches/blueprints/seam_26c_mixed_oracle_past_3n_once_paid_cuts_and_rare_folded_counting/"
ORDER = "Suffix Mixed Search Separation Static Library Rank Support Histogram Parity Fallback Bootstrap Frontier Rates Mass Toeplitz Shifts Counting Cover".split()
CANONICAL = "Suffix Mixed Search Separation Static Library Rank Support Histogram Parity Fallback Bootstrap Frontier Rates Mass Toeplitz Shifts Counting Cover".split()
FROZEN = {
    "sketches/blueprints/seam_26c_mixed_oracle_past_3n_once_paid_cuts_and_rare_folded_counting/SEAM_REPORT.md": "0c9a1bcdc6873fa812b072cd8e3c23f55f4699a163c5a195092a9bc0a2b486eb",
    "sketches/blueprints/seam_26c_mixed_oracle_past_3n_once_paid_cuts_and_rare_folded_counting/probe_seam26c.py": "247a85f8789385c9bba4cff25d5de177558a0ef18dd6c7048a932bd56b137bd3",
}
PINS = {
    "RhoFloor/Frontier/Track118.lean": "86cd55ad68ef134ba4bed0a0fe6990e026fbf28918e63f21314e1b1a6acef245",
    "RhoFloor/Frontier/Track118Bootstrap.lean": "e69ba903743a7e5af82b29cff208686377b89202b09e968cf71e54476ac26219",
    "RhoFloor/Frontier/Track118Counting.lean": "85ca4bf17bd10b36d9082c40bd47d59f51f2de7f8baf1ff0f72fc998d0df9b09",
    "RhoFloor/Frontier/Track118Cover.lean": "31848dc99da10c942c3a16d23114cbedcec9766bd951b45f4eae2ed590757d72",
    "RhoFloor/Frontier/Track118Fallback.lean": "ce2adbc7dfd94884805c9b8005637ebb6c76fafe011f410b66b613a99473d2a3",
    "RhoFloor/Frontier/Track118Frontier.lean": "8ca624311249dabab032f68433af333f1ff8175413b677d5fba63f16ac59649a",
    "RhoFloor/Frontier/Track118Histogram.lean": "f4816e2087fc76f33cdb1070589f9db3db42c614057f67599906a6005fb65d9e",
    "RhoFloor/Frontier/Track118Library.lean": "fa7e28435f5766f9746bfea6eb28c79a410b72105e90024b8f994e90978a9d18",
    "RhoFloor/Frontier/Track118Mass.lean": "187a999833e8dabcbc552ee4b76a163457c1ca5f8f1cf276fd32494b9415ad8f",
    "RhoFloor/Frontier/Track118Mixed.lean": "e0122cae98baad1d884e7a58608792e5707fe9b3be041aa633c437f06822a3c6",
    "RhoFloor/Frontier/Track118Parity.lean": "28902e4b5198d153f71fa5fe1237057bc3ecf0fe0e9053ef7e39a0f5deb865a2",
    "RhoFloor/Frontier/Track118Rank.lean": "94df059ceceae467f598c74b23f03e2c3d9e9df0427cdf87b3bc0e91ed85b4d8",
    "RhoFloor/Frontier/Track118Rates.lean": "56d1b7d3834139310c1cb78d530320123ed6448e5bba09aa7630fbd280649a20",
    "RhoFloor/Frontier/Track118Search.lean": "aed5805fcc05e94de4c0afe93e1e5a1be595bbfd9ec1ea65170611e69094a070",
    "RhoFloor/Frontier/Track118Separation.lean": "0d8ee962d490fa3cbda4ff8e18b29cd646e2ca068484888114e56a8117a39dfc",
    "RhoFloor/Frontier/Track118Shifts.lean": "609644f45cc3f83f461ff2c5d3b64d717daecc7ca5bd113c98c937648ad24986",
    "RhoFloor/Frontier/Track118Static.lean": "9fb1f41fca13667b190d403263f84ff17e776965fb3cb673ea3d9db804351948",
    "RhoFloor/Frontier/Track118Suffix.lean": "559695d1467fca4920b000f53a29a4816caa81089d8c3061184c006fb61ddb0c",
    "RhoFloor/Frontier/Track118Support.lean": "6ef212be395c2781ff069c525b8305823774c00419cf2bef5cece85ad125fcf1",
    "RhoFloor/Frontier/Track118Toeplitz.lean": "1396c2592548210ac8b048535a133f1b53c08414b1bca21927df7eddc61f7a6f",
    "sketches/frontier_tracks/track118_seam26c_past_3n_mixed_oracle_pneqnp_and_folded_tails/Audit.lean": "2ab68d3846d71fff4ef8ccf835980d4ba17baa8eced7576b2150d02e73e016f3",
    "sketches/frontier_tracks/track118_seam26c_past_3n_mixed_oracle_pneqnp_and_folded_tails/TRACK118_BRIEF.md": "9b557d2a17e6d327d1cf7007d668edefe644f4d5251a68e05c9572275997c560",
    "sketches/frontier_tracks/track118_seam26c_past_3n_mixed_oracle_pneqnp_and_folded_tails/TRACK118_LEAN_STATUS.md": "a5f2f0982ee9f23be9cf2a0dbce20de6796cfd4c2fd6de8965eabdc2931714de",
    "sketches/frontier_tracks/track118_seam26c_past_3n_mixed_oracle_pneqnp_and_folded_tails/TRACK118_PROOF_DRAFT.md": "d823e31d00a7767495ce56ef1081ffc6022c183ae138f0424d0ef8a56f0d6103",
}
SELF = "25698d338f454662ac12033aca40c6da5d7b7005b0cd9b6fa1f7f64df4672b5a"
VERIFIER = TRACK + "verify_track118.py"
MASTER = LIB + "Track118.lean"
AUDIT = TRACK + "Audit.lean"
LEAN = ["lake", "env", "lean", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DwarningAsError=true"]
FORBIDDEN = ("sorry", "admit", "axiom", "native_decide", "unsafe", "implemented_by",
             "extern", "maxheartbeats", "maxrecdepth", "linter.")
TRANSCRIPT = b"""PASS 20 modules, 618 declarations (234 private)
PASS 166 ordered signatures, kernel types, body hashes and direct proofs
Closure 33059 constants, assumptions #[propext, Classical.choice, Quot.sound]
Closure 32952 constants, assumptions #[propext, Classical.choice, Quot.sound]
"""


def digest(data):
    return sha256(data).hexdigest()


def clean_lean(data):
    return not any(word in data.decode().lower() for word in FORBIDDEN) and b"#exit" not in data


def sealed_source(data):
    return digest(data) == PINS[AUDIT] and clean_lean(data)


def audit_pass(data, proc):
    return (sealed_source(data) and proc.returncode == 0 and proc.stdout == TRANSCRIPT
            and proc.stderr == b"")


def process(cmd, **kwargs):
    return subprocess.run(cmd, cwd=BASE, capture_output=True, timeout=300, **kwargs)


MODES = (LEAN, ["lake", "env", "lean", "--run"], LEAN + ["--run"])
# Keep the acceptance criteria independent of both LEAN and the execution plan.
EXPECTED_MODES = (
    ("lake", "env", "lean", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DwarningAsError=true"),
    ("lake", "env", "lean", "--run"),
    ("lake", "env", "lean", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DwarningAsError=true", "--run"),
)


def check_modes(ran_modes):
    ran_modes = tuple(ran_modes)
    assert len(set(ran_modes)) == 3 and tuple(ran_modes) == EXPECTED_MODES, ("audit modes", ran_modes)


def audit_mode(result, path):
    assert result.args[-1] == str(path), result.args
    return tuple(result.args[:-1])


def live_modes():
    check_modes(tuple(cmd) for cmd in MODES)
    passed = []
    source = (BASE / AUDIT).read_bytes()
    for cmd in MODES:
        result = process([*cmd, AUDIT])
        assert audit_pass(source, result), result
        passed.append(audit_mode(result, AUDIT))
    check_modes(passed)
    return result.stdout.decode()


def strict():
    result = process(["lake", "build", "RhoFloor.Frontier.Track118"])
    assert result.args == ["lake", "build", "RhoFloor.Frontier.Track118"]
    assert result.returncode == 0 and b"warning:" not in result.stdout+result.stderr, result
    done = []
    for stem in [*ORDER, ""]:
        path = LIB+"Track118"+stem+".lean"
        proc = process([*LEAN, path])
        assert proc.returncode == 0 and not proc.stdout and not proc.stderr, proc
        assert tuple(proc.args[:-1]) == EXPECTED_MODES[0]
        done.append(proc.args[-1])
    assert done == [LIB+"Track118"+x+".lean" for x in CANONICAL+[""]] and len(done) == 20
    print("Lean | targeted build, 20 strict modules, three sealed audit modes")
    print(live_modes(), end="")


def audit_controls():
    src = (BASE / AUDIT).read_bytes()
    row = next(x for x in src.splitlines(True) if x.startswith(b"  (" + bytes([96]) + b"RhoFloor.Track118."))
    sig, typ, proof = re.findall(rb"[0-9]+", row.split(b", ", 1)[1])
    mt, mb = re.search(rb"hash ci.type == ([0-9]+) && hash body == ([0-9]+)", src).groups()
    main = b"def main : IO Unit := do"
    guard = b"run_cmd do\n  let some pos :="
    first = b"run_cmd do\n  if"
    stamp = re.search(rb"let stamp : UInt64 := ([0-9]+)", src)[1]
    markers = (row, main, guard, first, mt, mb, stamp)
    assert len(set(markers)) == 7 and [src.count(key) for key in markers] == [1]*7
    early = b"axiom stray : False\nset_option warningAsError false\n#exit\n"
    substitute = b"def main : IO Unit := pure ()\n" + early
    with TemporaryDirectory(prefix="audit118-") as tmp:
        root = Path(tmp)
        test = root / "Audit.lean"
        helper = root / "Refresh.lean"
        helper.write_text('import Lean\n#eval do IO.println (hash (← IO.FS.readFile "' +
                          test.as_posix() + '"))\n')
        def refresh(data):
            test.write_bytes(data.replace(b"let stamp : UInt64 := "+stamp, b""))
            result = process([*LEAN, str(helper)])
            assert result.returncode == 0 and result.stdout.strip().isdigit() and not result.stderr, result
            assert stamp != result.stdout.strip()
            return data.replace(stamp, result.stdout.strip())
        guests = {
            "public": ("PublicGuest", "RhoFloor.Track118.outsidePublic"),
            "private": ("PrivateGuest", "_private.PrivateGuest.0.RhoFloor.Track118.outsidePrivate"),
        }
        outsiders = {}
        for label, qualifier in (("Public", "public"), ("Private", "private")):
            file = root / (label + "Guest.lean")
            file.write_text("module\n" + qualifier + " theorem RhoFloor.Track118.outside" +
                            label + " : True := True.intro\n")
            assert qualifier in guests and qualifier not in outsiders, "outsider visibility"
            module, kernel_name = guests[qualifier]
            assert file.stem == module and label == qualifier.capitalize(), "outsider module"
            declaration = kernel_name.removeprefix("_private.PrivateGuest.0.")
            assert file.read_text() == f"module\n{qualifier} theorem {declaration} : True := True.intro\n"
            proc = process([*LEAN, "-R", tmp, "-o", str(file.with_suffix(".olean")), str(file)])
            assert proc.returncode == 0 and not proc.stderr and not proc.stdout, proc
            assert proc.args[-1] == str(file) and file.with_suffix(".olean").is_file()
            outsiders[qualifier] = src.replace(
                b"import Lean\n", b"import Lean\nimport " + file.stem.encode() + b"\n")
        assert tuple(outsiders) == ("public", "private"), "outsider visibility"
        env = dict(os.environ, LEAN_PATH=str(root) + os.pathsep + os.getenv("LEAN_PATH", ""))
        mutants = {
            "missing": (src.replace(row, b""), b"Signature inventory"),
            "signature": (src.replace(row, row.replace(sig, b"17")), b"Signature mismatch"),
            "type": (src.replace(row, row.replace(typ, b"13")), b"Kernel type"),
            "body": (src.replace(row, row.replace(proof, b"11")), b"Kernel type"),
            "master-type": (src.replace(mt, b"83"), b"Master changed"),
            "master-body": (src.replace(mb, b"79"), b"Master changed"),
            "inventory": (src.replace(b"14094030670989909634", b"9"), b"Module inventory"),
            "public": (outsiders["public"], b"Outside inventory"),
            "private": (outsiders["private"], b"Outside inventory"),
            "local": (src.replace(main, b"axiom RhoFloor.Track118.stray : False\n"+main), b"Outside inventory"),
            "refreshed": (refresh(src.replace(main, b"axiom stray : False\n"+main)), b"Unexpected local declaration stray"),
            "opaque": (refresh(src.replace(main, b"opaque stray : Nat := 0\n"+main)), b"Unexpected local declaration stray"),
            "interposed": (src.replace(guard, b"theorem extra : True := True.intro\n"+guard), b"Interposed command"),
            "tail": (src+b"#check Nat\n", b"Final body"),
            "tail-assumption": (src+b"axiom stray : False\n", b"Final body"),
            "closure": (src.replace(b"32952", b"5"), b"Closure size changed"),
            "seal": (src.replace(stamp, b"1"), b"Audit source seal"),
        }
        exits = {
            "before-main": (src.replace(main, early+main), b"Unexpected early exit"),
            "before-final": (src.replace(guard, early+guard), b"Unexpected early exit"),
            "pre-guard": (src.replace(first, early+first), None),
            "substitute": (src.replace(first, substitute+first), None),
        }
        assert len({digest(bad) for bad, _ in (exits | mutants).values()} | {digest(src)}) == 22
        compiled, positives, rejections, transcripts = [], [], [], []
        corrupt = ((0,TRANSCRIPT[:-1],b""), (0,TRANSCRIPT+b"\n",b""),
                   (0,TRANSCRIPT.replace(b"166",b"140"),b""), (0,TRANSCRIPT*2,b""),
                   (0,TRANSCRIPT,b"unexpected"), (1,TRANSCRIPT,b""))
        assert len(set(corrupt)) == 6
        for mode in MODES:
            cmd = [*mode, str(test)]
            test.write_bytes(src)
            good = process(cmd)
            assert audit_pass(src, good), good
            positives.append(audit_mode(good, test))
            plan = exits | (mutants if tuple(mode) == EXPECTED_MODES[0] else {})
            for name, (bad, reason) in plan.items():
                test.write_bytes(bad)
                proc = process(cmd, env=env if name in guests else None)
                assert test.read_bytes() == bad
                if name in guests:
                    module, kernel_name = guests[name]
                    assert bad == src.replace(b"import Lean\n", f"import Lean\nimport {module}\n".encode())
                    diagnostic = proc.stdout.split(b"error: Outside inventory ")
                    assert len(diagnostic) == 2 and diagnostic[1] == kernel_name.encode()+b"\n", proc
                    compiled.append((name, diagnostic[1].startswith(b"_private.")))
                if reason is not None:
                    assert proc.returncode and reason in proc.stdout + proc.stderr, (name, proc)
                else:
                    assert b"PASS" not in proc.stdout and b"#exit" in bad
                    assert proc.returncode == int("--run" in mode and name == "pre-guard"), (name, proc)
                assert not audit_pass(bad, proc) and not audit_pass(bad, good), name
                assert not audit_pass(src, proc) and not sealed_source(bad), name
                rejections.append((audit_mode(proc, test), name))
            for status, stdout, stderr in corrupt:
                fake = subprocess.CompletedProcess(cmd, status, stdout, stderr)
                assert not audit_pass(src, fake)
                transcripts.append((audit_mode(fake, test), (fake.returncode,fake.stdout,fake.stderr)))
        assert compiled == [("public", False), ("private", True)], "compiled outsider visibility"
        check_modes(positives)
        families = ("missing signature type body master-type master-body inventory public private "
                    "local refreshed opaque interposed tail tail-assumption closure seal").split()
        early_names = ["before-main", "before-final", "pre-guard", "substitute"]
        assert rejections == [(mode, case) for mode in EXPECTED_MODES for case in
                              (early_names + (families if mode == EXPECTED_MODES[0] else []))]
        assert transcripts == list(it.product(EXPECTED_MODES, corrupt))
        print(f"Audit controls | {len(positives)} positives, {len(rejections)} hostile sources, "
              f"{len(transcripts)} bad process transcripts rejected")


def walk(root):
    # Report directory entries as well. A forbidden directory cannot disappear
    # because it is empty, hidden, unreadable or a symlink to a tree.
    assert root.is_dir() and not root.is_symlink(), root
    for item in root.iterdir():
        assert not item.is_symlink(), item
        yield item
        if item.is_dir():
            yield from walk(item)
        else:
            assert item.is_file(), item


def expected_header():
    return ("module\n" + "".join("public import RhoFloor.Frontier.Track118" + name + "\n"
                                  for name in CANONICAL) + "\n").encode()


def valid_header(data):
    head, marker, _ = data.partition(b"@[expose] public section\n")
    return bool(marker) and head == expected_header()


def sibling_master(rel):
    other = re.fullmatch(r"RhoFloor/Frontier/Track([1-9][0-9]*)([A-Za-z][A-Za-z0-9_]*)?\.lean", rel)
    if other and not other[1].startswith("118") and int(other[1]) > 105:
        return BASE / LIB / ("Track" + other[1] + ".lean")
    return None


DIRECTORIES = ("", "RhoFloor", LIB, "sketches", "sketches/frontier_tracks", TRACK,
               "sketches/blueprints", PAPER)


def check_paths():
    assert BASE.name == "rhofloor"
    checked_dirs = []
    for rel in DIRECTORIES:
        d = BASE / rel
        assert d.is_dir() and not d.is_symlink() and d == d.resolve(strict=True), rel
        checked_dirs.append(d)
    assert checked_dirs == [BASE / rel for rel in ("", "RhoFloor", "RhoFloor/Frontier", "sketches",
        "sketches/frontier_tracks", TRACK, "sketches/blueprints", PAPER)]
    this = Path(__file__).absolute()
    assert this == BASE / VERIFIER and this == this.resolve(strict=True) and not this.is_symlink()


def inventory():
    check_paths()
    assert ORDER == CANONICAL and len(set(ORDER)) == 19
    docs = {TRACK + name for name in ("Audit.lean", "verify_track118.py", "TRACK118_BRIEF.md",
                                      "TRACK118_PROOF_DRAFT.md", "TRACK118_LEAN_STATUS.md")}
    modules = {LIB + "Track118" + s + ".lean" for s in [*ORDER, ""]}
    allowed = docs | modules
    assert len(allowed) == 25 and allowed == set(PINS) | {VERIFIER}
    assert Path(__file__).absolute() == BASE / VERIFIER
    checked_paths = []
    for rel in [*allowed, *FROZEN]:
        path = BASE / rel
        assert path.is_file() and not path.is_symlink() and path == path.resolve(strict=True), rel
        assert all(not p.is_symlink() for p in path.parents if BASE in p.parents)
        checked_paths.append(rel)
    assert len(checked_paths) == 27 and set(checked_paths) == allowed | set(FROZEN)
    manifest = [p.relative_to(BASE).as_posix() for p in walk(BASE / TRACK)]
    assert len(manifest) == len(docs) and set(manifest) == docs, manifest
    sealed = {Path(rel).name for rel in allowed}
    assert sibling_master(LIB + "Track1180.lean") is None
    prior, found = [], set()
    for item in walk(BASE / LIB):
        rel = item.relative_to(BASE).as_posix()
        if rel in modules:
            assert item.is_file() and rel not in found
            found.add(rel)
            continue
        assert item.name not in sealed and not item.name.startswith("Track118"), rel
        if item.is_dir():
            assert rel in {LIB + "Track" + n for n in ("28", "38", "43", "51")}, rel
            continue
        if master := sibling_master(rel):
            assert master.is_file(), rel
        else:
            prior.append(rel)
    assert found == modules
    assert digest("".join(r + "\n" for r in sorted(prior)).encode()) == (
        "81a1d9d54f7b7a9a3d93a97786fd7e1352d7a8cf81e67b0e51c4f75f04a1887c")
    additions = inputs = 0
    verified = []
    for rel, pin in (PINS | FROZEN | {VERIFIER: SELF}).items():
        data = (BASE / rel).read_bytes()
        if rel == VERIFIER:
            line = ('SELF = "' + SELF + '"').encode()
            assert data.count(line) == 1
            data = data.replace(line, b'SELF = "' + b'0'*64 + b'"')
        assert digest(data) == pin, rel
        assert len(data.splitlines()) < 1500 and data.endswith(b"\n"), rel
        assert b"file" + b"://" not in data and b"/ho" + b"me/" not in data
        if rel.endswith(".lean"):
            assert clean_lean(data), rel
        verified.append(rel)
        additions += rel in allowed
        inputs += rel in FROZEN
    assert verified == [*PINS, *FROZEN, VERIFIER]
    assert (additions, inputs) == (25, 2)
    head = (BASE / MASTER).read_bytes()
    assert valid_header(head)
    assert not valid_header(head.replace(b"Track118Suffix", b"Track118Mixed", 1))
    assert not valid_header(head.replace(b"module\n", b"module\n-- extra\n", 1))
    print(f"Inventory | {additions} sealed additions, canonical header, {inputs} frozen inputs, CPU 0, 8 GiB, no swap")


def limits():
    os.nice(max(0, 10-os.nice(0)))
    resource.setrlimit(resource.RLIMIT_AS, (1 << 30, 1 << 30))


PROBE = "8223830a5aa0a591df5ae0faa8e07e977ef807eeda20855d7dbdef811715d4c8"
RECORDS = (
    'guarded 10 1 1073741824',
    "graph {'graphs': 1715, 'rounds': 4012, 'later': 2287}",
    "mixed {'bikes': 213, 'high': 581, 'nontrivial': 760, 'pays off': 228, 'pruned': 341, 'replays': 1259, 'tail to private': 2, 'tail to selected': 1, 'with oracle': 256}",
    'nested search 16',
    'static counts [(80, 1447, 12, 1007), (22, 358, 10, 246)] synthesis [(526, 722, 997), (575, 742, 997), (1039, 844, 998), (1139, 856, 998), (2064, 913, 999), (2266, 920, 999), (4113, 952, 999), (4520, 956, 999)]',
    'syndromes 1198 571 40 actual [(1024, 5120, 19, 512, 2557, 511), (1024, 2048, 17, 128, 637, 127)]',
    'rank walk 210 161280 0x7d8 [4, 3, 4]',
    'tail transitions 1008',
    'fold False all zero 3940784 3916096 discarded 60928',
    'fold True all zero 2732736 2677760 discarded 186368',
    'prefix counts checked 216',
    'placements 12',
    'cycle replay 38 cells 62 0x2026a',
    'biased sign systems 1860 replications 160 original crossings 43',
    'support [22, 32, 38, 152] restricted routes 32',
    'quantified tests 256 bias 3/256',
    'Seam 26C checks passed',
)


def valid_probe(data):
    reports = re.findall(rb"(?im)^cpu(?: time)?\s*[:=]\s*(\S+)", data)
    try:
        if not all(0 < float(cpu) < math.inf for cpu in reports):
            return False
    except (ValueError, OverflowError):
        return False
    return digest(data) == PROBE and tuple(data.decode().splitlines()) == RECORDS


def frozen():
    proc = process(["python3", "-W", "error", "-B", PAPER+"probe_seam26c.py"], preexec_fn=limits)
    assert proc.args == ["python3","-W","error","-B",PAPER+"probe_seam26c.py"]
    assert proc.returncode == 0 and not proc.stderr and valid_probe(proc.stdout), proc
    print(f"Frozen probe | exact stdout SHA-256 and {len(RECORDS)} anchored records")


def affine_reuse():
    # Observe returns without editing the probe. Replay the same RNG prelude.
    replay = """
import runpy, sys
m = runpy.run_path(sys.argv[1])
m['graph_checks']()
m['mixed']()
m['tiny_avoid']()
m['budgets']()
rows = []
def observe(frame, event, value):
    if event == 'return' and frame.f_code is m['realize'].__code__:
        assert frame.f_locals['w'] == 0 and value[1] == frame.f_locals['cross']
        rows.append((frame.f_locals['selectors'], value))
sys.setprofile(observe)
m['syndrome_tests']()
sys.setprofile(None)
print(len(rows),sum(v[1]>0 for _,v in rows),sum(v[1] for _,v in rows))
"""
    p = process(["python3","-W","error","-B","-c",replay,PAPER+"probe_seam26c.py"],preexec_fn=limits)
    assert not p.returncode and not p.stderr, p
    assert p.stdout.decode().splitlines() == [*RECORDS[1:6], "1198 571 1697"], p
    print("Affine reuse | 571 of 1198 realizations, 1697 affine gate IDs, zero nonlinear crossings")


def contracted(edges, mask):
    used = {v for i, pair in enumerate(edges) if mask >> i & 1 for v in pair}
    fresh = [e for i, e in enumerate(edges) if not (mask >> i & 1)]
    lifted = {v for e in fresh for v in e}
    quotient_edges = tuple(tuple(-1 if v in used else v for v in e) for e in fresh)
    quotient = {v for e in quotient_edges for v in e}

    # Consume the mask from the low end, assigning labels before mapping
    # either endpoint. Preserve loops, parallel edges and their order.
    bits, labels, remaining = mask, list(range(3)), []
    for u, v in edges:
        bits, paid = divmod(bits, 2)
        if paid:
            labels[u] = labels[v] = -1
        else:
            remaining.append((u, v))
    assert bits == 0 and fresh == remaining, "fresh edge sequence"
    assert quotient_edges == tuple((labels[u], labels[v]) for u, v in remaining), "quotient edges"
    assert len(lifted - used) <= len(quotient) <= len(lifted - used) + 1
    assert len(edges) - len(used | lifted) == (
        mask.bit_count() - len(used) + len(fresh) - len(quotient) + int(-1 in quotient))
    return edges, mask, quotient_edges


def graph(edges):
    seen = []
    for mask in range(1 << len(edges)):
        seen.append(contracted(edges, mask))
    return seen


def graphs():
    pairs = tuple(it.combinations_with_replacement(range(3), 2))
    completed = []
    for count in range(1, 7):
        for edges in it.combinations_with_replacement(pairs, count):
            completed.append(graph(edges))
    expected = [[(edges, mask) for mask in range(2**n)] for n in (1, 2, 3, 4, 5, 6) for edges in
                it.combinations_with_replacement(((0,0),(0,1),(0,2),(1,1),(1,2),(2,2)), n)]
    assert len(completed) == 923, "graph domain"
    assert [[(e, m) for e, m, _ in rows] for rows in completed] == expected, "graph mask sequence"
    assert sum(map(len, completed)) == 40192
    assert digest(repr(completed).encode("ascii")) == (
        "38ddb1d792aee5049649e558a3156546cf9e7d349bdd178619d7a892bb554138"), "quotient transcript"


def slice_case(seed):
    # Four descriptions, eight candidate words. Run all three prefix decisions.
    pairs = {x: (x << 1) | (seed >> x & 1) for x in range(4)}
    expected = [(i, 2*i + (seed // 2**i) % 2) for i in (0, 1, 2, 3)]
    assert list(pairs.items()) == expected, "oracle image pairs"
    image = set(pairs.values())
    true_image = {value for _, value in expected}
    assert type(image) is set and all(type(y) is int and 0 <= y < 8 for y in image), "oracle image type"
    assert image == true_image, "oracle image values"
    missing = set(range(8)) - true_image
    steps, pref = [], 0
    for bit in (2, 1, 0):
        can_zero = any(y >> bit == 2*pref and y not in image for y in range(8))
        pref = 2*pref + int(not can_zero)
        assert pref == min(missing) >> bit
        steps.append(bit)
    assert steps == [2, 1, 0] and pref not in image, "search steps"
    word = pref
    assert type(word) is int and 0 <= word < 8 and word not in true_image, "oracle missing word"
    return seed, word


def slices():
    cases = []
    for oracle in range(16):
        cases.append(slice_case(oracle))
    assert [seed for seed, _ in cases] == list(range(16)), "oracle sequence"
    # Only description zero can output 0 or 1. The least missing word
    # is therefore the complement of the low oracle bit.
    assert [word for _, word in cases] == [1, 0]*8, "oracle search results"


def toe_case(k, x):
    images, used = Counter(), []
    for seed in range(1 << (3+k)):
        columns = [sum(((seed >> (j+i)) & 1) << i for i in range(k)) for j in range(4)]
        value = 0
        terms = []
        for j in range(4):
            value ^= columns[j] * ((x >> j) & 1)
            assert columns[j] == (seed >> j) % (2**k)
            terms.append(j)
        assert terms == [0, 1, 2, 3], "Toeplitz terms"
        ref = sum((((seed >> i) & x).bit_count() % 2) << i for i in range(k))
        assert value == ref
        images[value] += 1
        used.append(seed)
    assert used == list(range(8*2**k)), "Toeplitz seeds"
    assert images == Counter({i: 8 for i in range(2**k)})
    return k, x, len(used)


def toeplitz():
    ran = []
    for k in range(1, 5):
        for x in range(1, 16):
            ran.append(toe_case(k, x))
    assert ran == [(k, x, 8*2**k) for k in (1,2,3,4) for x in range(1,16)], "Toeplitz domain"
    assert sum(row[2] for row in ran) == 3600


def gf_case(S, h):
    # ceil(2^96 sqrt(h/S)/1024), including correction for a non-square
    # or a nonzero division remainder. Check both sides of the ceiling.
    scale = 1 << 96
    numerator = (scale//1024)**2*h
    floor = math.isqrt(numerator//S)
    u = floor + int(floor*floor*S < numerator)
    assert (u-1)**2*S < numerator <= u*u*S, "initial ceiling"
    partial = [j*scale for j in range(h+1)]
    prev, done = scale, []
    for m in range(h, S):
        total = partial[m]
        # The modulo mean is bounded by the uniform mean on the earlier IDs.
        mod_sum = (S//m)*total + partial[S % m]
        assert mod_sum*m <= total*S
        a = scale*m
        num = (scale+u)*(2*a*a + 4*total*a + 10*total*total)
        den = 16*a*a
        val = (num+den-1)//den
        assert (val-1)*den < num <= val*den and val >= prev
        partial.append(total+val)
        t = m+1
        assert 0 <= partial[t]-scale*t
        assert (partial[t]-scale*t)**2*h <= 100*u*u*t**3
        assert val < 2*scale
        prev = val
        done.append((S, h, m))
    assert done == [(S,h,j) for j in range(h,S)], "generating steps"
    return S, h, len(done)


def generating():
    ran = []
    grid = [(S,h) for S in range(2,51) for h in range(1,S)] + [(64,16),(1024,32),(4096,64)]
    for S, h in grid:
        ran.append(gf_case(S, h))
    expected = [(n,r,n-r) for n in range(2,51) for r in range(1,n)]
    expected += [(64,16,48),(1024,32,992),(4096,64,4032)]
    assert ran == expected and sum(row[2] for row in ran) == 25897, "generating domain"


def frontier_case(D, m, u):
    # Compute the offspring law from the sixteen truth tables, then take
    # exact first and second moments against every binomial hit count.
    alpha = Q(m*(D//m), D)
    law, codes = Counter(), []
    for code in range(16):
        n = int(bool((code ^ (code >> 1)) & 5)) + int(bool((code ^ (code >> 2)) & 3))
        choices = []
        for j in range(n+1):
            term = math.comb(n,j)*alpha**j*(1-alpha)**(n-j)/16
            assert term >= 0
            law[j] += term
            choices.append(j)
        assert choices == list(range(1+n)), "thinning options"
        codes.append((code,n))
    assert codes == list(enumerate([0,2,2,1,2,1,2,2,2,2,1,2,1,2,2,0])), "essential pins"
    assert sum(law.values()) == 1
    mu = Q(3,2)*alpha
    assert sum(k*t for k,t in law.items()) == mu
    p, mean, square = Q(1,m+1), 0, 0
    pairs = []
    for b in range(u+1):
        prob = math.comb(u,b)*p**b*(1-p)**(u-b)
        for j in (0, 1, 2):
            v = u-b+(j if b else 0)
            assert 0 <= v <= u+1 and abs(v-u) <= b
            mean += prob*law[j]*v
            square += prob*law[j]*v*v
            pairs.append((b,j))
    assert pairs == list(it.product(range(1+u),range(3))), "collision pairs"
    assert (1+(mu-1)*p)*u-Q(3,4)*u*u*p*p <= mean <= (1+p/2)*u
    assert square <= (1+p+p*p)*u*u+p*u
    return D,m,u


def frontier():
    ran = []
    for D in (16, 32, 64):
        for m in range(1, D+1):
            for u in range(1, 10):
                ran.append(frontier_case(D, m, u))
    assert ran == [(d,i+1,v+1) for d in [16,32,64] for i in range(d) for v in range(9)], "moment domain"
    assert len(ran) == 1008, "moment domain"


def products(x, j):
    rising = math.prod(range(x,x+j))
    next_value = math.prod(range(x+1,x+j+1))
    return x, j, rising, next_value


def fallback():
    ran, total = [], 0
    for D in (8,16,32):
        for x in range(D+1):
            for j in range(1,8):
                start, length, rising, next_value = products(x, j)
                assert (start, length) == (x, j), "product arguments"
                # Reverse each interval to count ordered selections. At x=0
                # the first product contains zero and perm(j-1, j) is zero.
                assert rising == math.perm(x+j-1, j), "rising product"
                assert next_value == math.perm(x+j, j), "successor product"
                assert next_value > rising and (next_value == 1) == (x == 0 and j == 1)
                weight = min(D,2*x)
                weighted = (D-weight)*rising+weight*next_value
                # The forward difference of the j-th rising product is
                # j times the (j-1)-st rising product starting at x+1.
                delta = j*math.perm(x+j-1, j-1)
                reference = D*math.perm(x+j-1, j) + (2*x if 2*x < D else D)*delta
                assert type(weighted) is int and weighted == reference, "fallback weighted sum"
                assert weighted <= (D+2*j)*rising
                total += weighted
                ran.append((D,start,length))
    assert ran == [(d,i,k+1) for d in [8,16,32] for i in range(1+d) for k in range(7)], "rising domain"
    assert len(ran) == 413, "rising domain"
    assert total == 12_826_081_329_488, "fallback total"


def parity_names():
    seen = []
    for mode in (False, True):
        for pointer in range(16):
            index = pointer % 18 if mode else (pointer if pointer < 18 else 0)
            assert index == pointer and index < 10+6
            seen.append((mode,pointer))
    assert seen == list(it.product([False,True],range(16))), "parity names"
    rows = []
    for row in range(256):
        value, pins = row & 1, []
        for shift in range(1,8):
            value ^= (row >> shift) & 1
            assert value == (row % (2**(shift+1))).bit_count() % 2
            pins.append(shift)
        assert pins == [1,2,3,4,5,6,7], "parity circuit"
        assert value == row.bit_count() % 2
        rows.append(row)
    assert rows == list(range(256)), "parity rows"


def independent():
    called = []
    for test in (graphs, slices, toeplitz, generating, frontier, fallback, parity_names):
        test()
        called.append(test.__name__)
    assert called == "graphs slices toeplitz generating frontier fallback parity_names".split()
    print("Independent | 923 graphs, 40192 masks, 16 slices, 3600 Toeplitz seeds, 25897 generating transitions")
    print("Independent | 1008 frontier moments, 413 rising products, 32 output names, 256 parity rows")


def reseal(text):
    line = 'SELF = "' + SELF + '"'
    assert text.count(line) == 1
    zero = text.replace(line, 'SELF = "' + '0'*64 + '"')
    return text.replace(line, 'SELF = "' + digest(zero.encode()) + '"')


def disk_controls():
    with TemporaryDirectory(prefix="track118-") as root:
        base = Path(root) / "rhofloor"
        shutil.copytree(BASE / LIB, base / LIB)
        shutil.copytree(BASE / TRACK, base / TRACK)
        shutil.copytree(BASE / PAPER, base / PAPER)
        script = base / VERIFIER
        original = script.read_text()

        def replay(function=""):
            code = ('import runpy,sys; m=runpy.run_path(sys.argv[1]); m["inventory"]()'
                    + ('; m[sys.argv[2]]()' if function else ''))
            return process(["python3", "-W", "error", "-B", "-c", code, str(script), function])

        def clean():
            r = replay()
            assert not r.returncode and not r.stderr and r.stdout.startswith(b"Inventory |"), r

        def reject():
            r = replay()
            assert r.returncode and b"AssertionError" in r.stderr and not r.stdout, r

        clean()
        links = []
        for rel in (*DIRECTORIES, VERIFIER, AUDIT, MASTER, PAPER+"probe_seam26c.py"):
            path = base / rel
            target = Path(root) / "copy"
            path.rename(target)
            path.symlink_to(target)
            reject()
            path.unlink()
            target.rename(path)
            links.append(path.relative_to(base))
        assert len(links) == len(set(links)) == 12 and set(links) == {
            Path("."), Path("RhoFloor"), Path("RhoFloor/Frontier"), Path("sketches"),
            Path("sketches/frontier_tracks"), Path(TRACK), Path("sketches/blueprints"),
            Path(PAPER), Path(TRACK) / "verify_track118.py", Path(TRACK) / "Audit.lean",
            Path("RhoFloor/Frontier/Track118.lean"), Path(PAPER) / "probe_seam26c.py",
        }, ("symlink coverage", links)
        guarded = ("Track1180.lean", "Track1180Payload.lean", "Track118Stray.lean", "Track118.bak")
        checked = []
        for name in guarded:
            bad = base / LIB / name
            bad.write_text("def stray := 1\n")
            reject()
            bad.unlink()
            checked.append(bad.name)
        assert len(checked) == len(set(checked)) == 4 and set(checked) == {
            "Track1180.lean", "Track1180Payload.lean", "Track118Stray.lean", "Track118.bak",
        }, ("reserved names", checked)
        siblings = []
        for sibling in (109,110,111,112,113,114,115,116,117,119,211):
            master = base / LIB / f"Track{sibling}.lean"
            example = base / LIB / f"Track{sibling}Example.lean"
            master.touch()
            example.touch()
            clean()
            siblings.append((master.name, example.name))
        assert len(siblings) == len(set(siblings)) == 11 and set(siblings) == {
            (f"Track{n}.lean", f"Track{n}Example.lean") for n in (*range(109,118),119,211)
        }, ("sibling coverage", siblings)
        orphan = base / LIB / "Track212NoMaster.lean"
        orphan.touch()
        reject()
        orphan.unlink()
        (base / TRACK / "unlisted").mkdir()
        reject()
        (base / TRACK / "unlisted").rmdir()
        script.write_text(original+"\n")
        reject()
        script.write_text(original)
        altered = []
        for name in (AUDIT, MASTER, TRACK+"TRACK118_BRIEF.md", PAPER+"SEAM_REPORT.md"):
            path = base / name
            previous = path.read_bytes()
            path.write_bytes(previous+b"\n")
            reject()
            path.write_bytes(previous)
            altered.append(path.relative_to(base).as_posix())
        assert altered == [TRACK+"Audit.lean", LIB+"Track118.lean", TRACK+"TRACK118_BRIEF.md", PAPER+"SEAM_REPORT.md"]
        master = (base / MASTER).read_bytes()
        assert valid_header(master) and not valid_header(master.replace(b"module\n", b"module\n\n",1))
        # Reseal a noncanonical header and its script. A hash check alone would pass.
        bad_header = master.replace(b"module\n", b"module\n-- drift\n",1)
        (base / MASTER).write_bytes(bad_header)
        script.write_text(reseal(original.replace(digest(master), digest(bad_header))))
        reject()
        (base / MASTER).write_bytes(master)
        script.write_text(original)

        tests = (
            ("graphs","edges","it.combinations_with_replacement(pairs, count)","graph domain"),
            ("graphs","mask","range(1 << len(edges))","graph mask sequence"),
            ("slices","oracle","range(16)","oracle sequence"),
            ("slices","bit","(2, 1, 0)","search steps"),
            ("toeplitz","x","range(1, 16)","Toeplitz domain"),
            ("toeplitz","seed","range(1 << (3+k))","Toeplitz seeds"),
            ("toeplitz","j","range(4)","Toeplitz terms"),
            ("generating","S, h","grid","generating domain"),
            ("generating","m","range(h, S)","generating steps"),
            ("frontier","code","range(16)","essential pins"),
            ("frontier","j","range(n+1)","thinning options"),
            ("frontier","b","range(u+1)","collision pairs"),
            ("frontier","j","(0, 1, 2)","collision pairs"),
            ("fallback","j","range(1,8)","rising domain"),
            ("parity_names","pointer","range(16)","parity names"),
            ("parity_names","shift","range(1,8)","parity circuit"),
        )
        runs, mutated_digests = [], []
        def mutant(function, old, replacement, expected):
            before, marker, after = original.partition("def disk_controls():")
            assert before.count(old) == 1 and marker, old
            script.write_text(reseal(before.replace(old, replacement)+marker+after))
            r = replay(function)
            assert r.returncode and r.stdout.startswith(b"Inventory |") and b"AssertionError" in r.stderr, r
            assert expected.encode() in r.stderr, (function, old, r)
            mutated_digests.append(digest(script.read_bytes()))
        for function, var, values, expected in tests:
            old = f"for {var} in {values}:"
            mutant(function, old, f"for {var} in range(0):", expected)
            runs.append((function, var, values))
        assert len(runs) == len(set(runs)) == 16 and set(runs) == {
            ("graphs","edges","it.combinations_with_replacement(pairs, count)"),
            ("graphs","mask","range(1 << len(edges))"), ("slices","oracle","range(16)"),
            ("slices","bit","(2, 1, 0)"), ("toeplitz","x","range(1, 16)"),
            ("toeplitz","seed","range(1 << (3+k))"), ("toeplitz","j","range(4)"),
            ("generating","S, h","grid"), ("generating","m","range(h, S)"),
            ("frontier","code","range(16)"), ("frontier","j","range(n+1)"),
            ("frontier","b","range(u+1)"), ("frontier","j","(0, 1, 2)"),
            ("fallback","j","range(1,8)"), ("parity_names","pointer","range(16)"),
            ("parity_names","shift","range(1,8)"),
        }
        mutant("graphs", "contracted(edges, mask))", "contracted(edges, mask % ((1 << len(edges))-1)))",
               "graph mask sequence")
        mutant("graphs", "def contracted(edges, mask):",
               "def contracted(edges, mask):\n    edges = ((0,0),)*len(edges)", "graph mask sequence")
        mutant("slices", "slice_case(oracle))", "slice_case(oracle % 15))", "oracle sequence")
        mutant("slices", "for x in range(4)}", "for x in range(0)}", "oracle image pairs")
        mutant("slices", "for x in range(4)}", "for x in range(3)}", "oracle image pairs")
        mutant("slices", "(x << 1) | (seed >> x & 1)", "seed >> x & 1", "oracle image pairs")
        mutant("slices", "(seed >> x & 1)", "(1 - (seed >> x & 1))", "oracle image pairs")
        mutant("fallback", "products(x, j)\n", "products(x, 1)\n", "product arguments")
        mutant("fallback", "math.prod(range(x,x+j))", "math.prod(range(0))", "rising product")
        mutant("fallback", "math.prod(range(x+1,x+j+1))", "math.prod(range(0))", "successor product")
        mutant("toeplitz", "        columns = [sum", "        seed %= (1 << (3+k))-1\n        columns = [sum",
               "Toeplitz seeds")
        mutant("generating", "u = floor + int(floor*floor*S < numerator)", "u = floor", "initial ceiling")
        mutant("graphs", "for mask in range(1 << len(edges)):", "for mask in reversed(range(1 << len(edges))):",
               "graph mask sequence")
        mutant("toeplitz", "for seed in range(1 << (3+k)):", "for seed in [*range(1 << (3+k)), 0]:",
               "Toeplitz seeds")
        mutant("slices", "pairs.values()", "pairs", "oracle image values")
        mutant("graphs", "enumerate(edges) if not", "enumerate(edges[::-1]) if not", "fresh edge sequence")
        mutant("fallback", "*next_value", "*rising", "fallback weighted sum")
        assert len(mutated_digests) == len(set(mutated_digests)) == 33, "distinct resealed replay mutations"

        modes_line = next(line for line in original.splitlines() if line.startswith("MODES = "))
        script.write_text(reseal(original.replace(modes_line, "MODES = (LEAN, LEAN, LEAN)")))
        modes = []
        for flags in ([], ["--audit-controls"]):
            p = process(["python3","-W","error","-B",str(script),*flags])
            assert p.returncode and b"audit modes" in p.stderr and p.stdout.startswith(b"Inventory |"), p
            modes.append(tuple(p.args[5:]))
        assert modes == [(),("--audit-controls",)]
        script.write_text(original)
        clean()
        anchor = ("\n".join(RECORDS)+"\n").encode()
        assert valid_probe(anchor)
        assert not valid_probe(anchor[:-1]) and not valid_probe(anchor.replace(b"1715",b"1714"))
        assert not valid_probe(anchor+b"CPU: 1e999\n")
    print(f"Disk controls | {len(links)} links, {len(checked)} reserved names, {len(siblings)} siblings, orphan rejected")
    print(f"Replay controls | {len(mutated_digests)} distinct resealed mutations, duplicate modes rejected twice")


def main():
    if not __debug__ or not sys.dont_write_bytecode or "error" not in sys.warnoptions:
        raise RuntimeError("Require assertions, fatal warnings and disabled bytecode")
    assert warnings.filters[0][:3] == ("error", None, Warning)
    assert sys.argv[1:] in ([], ["--audit-controls"])
    assert os.sched_getaffinity(0) == {0} and os.environ.get("LEAN_NUM_THREADS") == "1"
    group = Path("/sys/fs/cgroup") / Path("/proc/self/cgroup").read_text().strip().split("::/")[1]
    assert int((group / "memory.max").read_text()) == 8 << 30
    assert int((group / "memory.swap.max").read_text()) == 0
    inventory()
    check_modes([tuple(cmd) for cmd in MODES])
    independent()
    if sys.argv[1:]:
        disk_controls()
        audit_controls()
        print("PASS Track 118 controls")
        return
    frozen()
    affine_reuse()
    strict()
    print("PASS Track 118 verification")


if __name__ == "__main__":
    main()
