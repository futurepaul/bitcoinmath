#!/usr/bin/env python3
"""Run inside the prescribed cgroup. Lean subprocesses inherit all four limits."""
import os
import re
import runpy
import subprocess
import sys
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory

from scan_track106 import check, controls, inventory, python_inventory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FRONT = ROOT / "RhoFloor/Frontier"
STAGE = ROOT / "sketches/blueprints/seam_22c_nonquadratic_compressors_and_noncancellative_volume"
STAGE_HASHES = {
    "SEAM_REPORT.md": "8c9ce5befde6377d64df0e4ac2675164665d76b5ef4d88c4556f860e14eb75a7",
    "probe_seam22c.py": "7f30b6299fc465c56e36bab528bf050894e1df990c4a0b0f8b4caacbfe4b53e1",
}
DIGESTS = {
    "Track106.lean": "a8cef71f8231a2f430a46daad47566e120a6c0054843469ad313b0d35638cbd1",
    "Track106Advice.lean": "71ec25074c860a9587fa312b7342e801ba79ef75388c085cac441986e34ae001",
    "Track106Cuts.lean": "e0ca97a4f6edbdbc504c994e74e2ee5e1a213176c61ac55e0bdab26234329ebb",
    "Track106Degree.lean": "8ad618316e7d201b13015e8a1273c4102cbe0a2f41813a94c1ba1ef40c822640",
    "Track106Dual.lean": "db048d53a528eb4c05d438a1d0e0711544a403c607005252915fccc35af88c8c",
    "Track106Embedding.lean": "5dc35f54db571d31f51a0b6f49ae926c842009fea944bb59b2f61f69884130c6",
    "Track106Fractional.lean": "fb78a14456efcf98ec2f517ac6bb2f24170081facb0dafe9a9d625ec86de55eb",
    "Track106Gram.lean": "5adda261f7ccb1ea4e0e0e3e52a72be2de6b18f1bffb3343f3a4300a71e7dce0",
    "Track106Isolation.lean": "2b09e36fa8be0f51e8752e499899c3bc18f9077cbb313a6f11e715233480fdb6",
    "Track106Matrix.lean": "ed84108cfb01bcd3854af6004249b84673c92f9fe5dbac6b84da6245f66d55a5",
    "Track106Orientation.lean": "a4c17bb65d387b5d984a49994ccd230a049977e9a726aadbc7a8156c2c9f0e1b",
    "Track106Projection.lean": "b6e39ca4630d0fa31f4f45202cbcbdfbcee7e99ca37cb871eb328a82f742c125",
    "Track106Range.lean": "0daec89a66ee8071690fd87aaaea68fb8841f9ff55f1a14dc8cda8bf426fee15",
    "Track106Split.lean": "cf9f95f01afa3d2b000fe827a99a4a4761ad0bac1877d3212656d1f17b8e6695",
    "Track106Stream.lean": "4a0e61ad9a874d681301f75c23b6fac117c228defb5984b1695736361006a186",
    "Track106Tickets.lean": "1424950f1d8031a259b4fbdd87df2d3099ab6e608c623a2b189ba20793dac6e7",
    "Track106Uniform.lean": "875cc9fc3d26a0af437a65848c61c4bdf403ccfd514a5b6b38dd61fc8af8fa4e",
    "Audit.lean": "daa13838ba64206955f19105030b784380def2dc2825c690b8bdb2d587321dfa",
    "BRIEF.md": "32595c12bb0af706946d4d5f7474f7e76f923de1e553f5479081c92e9dc3377b",
    "PROOF_DRAFT.md": "72caee5a5b2156d917a533cf54a27467df15b694be0ab23b7b4f82eda3ea0333",
    "TRACK106_LEAN_STATUS.md": "e78d7e5d811c10f092047f5295ed2ae8d304c93d02277fc1274b323fbd4206e4",
    "scan_track106.py": "b4e4b1c0fbcd02122f2af449471b52749b6ba74c987148c25db16ed8e821567c",
}
SELF_HASH = "8cf8773a7d304fffa8f6316efd744f240152f9637680b6ed059675e6281de48f"
STRICT = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DwarningAsError=true"]


def resource_limits():
    check(os.sched_getaffinity(0) == {0} and os.environ.get("LEAN_NUM_THREADS") == "1", "CPU or threads")
    check(__debug__ and sys.dont_write_bytecode and "error" in sys.warnoptions, "require -W error -B")
    scope = Path("/sys/fs/cgroup") / Path("/proc/self/cgroup").read_text().strip().split("::")[1].lstrip("/")
    check((scope / "memory.max").read_text().strip() == str(8 << 30), "memory limit")
    check((scope / "memory.swap.max").read_text().strip() == "0", "swap limit")


def digest(name, data):
    if name == Path(__file__).name:
        data, count = re.subn(rb'(?m)^SELF_HASH = "[0-9a-f]{64}"$', b'SELF_HASH = "' + b'0'*64 + b'"', data)
        check(count == 1, "ambiguous self pin")
    return sha256(data).hexdigest()


def sources():
    paths = [*FRONT.glob("Track106*"), *HERE.iterdir()]
    pins = DIGESTS | {Path(__file__).name: SELF_HASH}
    check(len(paths) == len(pins) and {p.name for p in paths} == pins.keys(), "file inventory")
    lean = {}
    for path in paths + [STAGE/name for name in STAGE_HASHES]:
        raw = path.read_bytes()
        name = path.name
        pin = (pins | STAGE_HASHES)[name]
        check(digest(name, raw) == pin, "SHA-256 " + name)
        check(digest(name, raw + b" ") != pin, "hash mutation " + name)
        text = raw.decode()
        check(len(text.splitlines()) < 1500 and "file:" + "//" not in text.lower(), "hygiene " + name)
        if path.suffix == ".lean":
            lean[name] = text
    print(f"PASS CPU 0, one Lean thread, 8 GiB, no swap, {len(STAGE_HASHES)} frozen inputs, {len(paths)} sealed files")
    return lean, len(paths) + len(STAGE_HASHES)


def scanner(files, hashes):
    scanner_text = (HERE/"scan_track106.py").read_text()
    verifier_text = re.sub(r"(?m)^from scan_track106 import .*", "", Path(__file__).read_text())
    count = python_inventory(scanner_text + "\n" + verifier_text)
    n, d = inventory(files)
    check((len(files), n, d) == (18,162,34), f"inventory {len(files), n, d}")
    print(f"PASS {n} direct components, {d} non-entry definitions, {count} reachable Python functions")
    print(f"PASS {controls(files)} scanner controls and live counterparts, {hashes} hash controls")


def command(args, env, failure=None):
    process = subprocess.run(args, cwd=ROOT, env=env, capture_output=True, text=True, timeout=180)
    if failure:
        check(process.returncode != 0 and failure in process.stdout + process.stderr,
              f"expected rejection {failure}: {process.stdout[-900:]} {process.stderr[-900:]}")
    else:
        check(process.returncode == 0 and not process.stderr, process.stdout[-1000:] + process.stderr[-1000:])
    return process.stdout


def kernel(files):
    env = os.environ.copy()
    env["LEAN_PATH"] = command(["lake", "env", "printenv", "LEAN_PATH"], env).strip()
    lean = ["lean", *STRICT]
    modes = [[], ["--run"]]
    audit = HERE / "Audit.lean"
    closure = "Closure 55951 constants, assumptions #[propext, Classical.choice, Quot.sound]"
    for mode in modes:
        output = command(lean + mode + [audit], env)
        check(output.count(closure) == 1+len(mode) and "PASS 17 modules 310 entries" in output,
              "incomplete kernel audit")
    print("PASS Audit elaboration and --run,", closure)
    with TemporaryDirectory(prefix="track106-") as tmp:
        work = Path(tmp)
        altered = work / "Audit.lean"
        text = files["Audit.lean"]
        for old, new, why in [
            ("def main :", "private opaque spare : Nat := 1\ndef main :", "Opaque audit declaration"),
            ("run_cmd do", "#check Nat\nrun_cmd do", "Unexpected command after main"),
            (None, "\n#check Nat\n", "Expected a single final body"),
        ]:
            altered.write_text(text.replace(old, new) if old else text+new)
            for mode in modes:
                command(lean + mode + [altered], env, why)
        # Compile the mutated declaration and umbrella against the original dependencies.
        # No original source or build product is replaced, even transiently.
        local = work / "RhoFloor/Frontier"
        local.mkdir(parents=True)
        for dep in (ROOT/".lake/build/lib/lean/RhoFloor/Frontier").glob("Track10[3-6]*"):
            if dep.is_file() and dep.name.split(".")[0] not in ("Track106Cuts", "Track106"):
                (local/dep.name).symlink_to(dep)
        env["LEAN_PATH"] = str(work) + os.pathsep + env["LEAN_PATH"]
        for name in ["Track106Cuts.lean", "Track106.lean"]:
            source = local / name
            contents = files[name]
            if name == "Track106Cuts.lean":
                check(contents.count("(2:ℕ)^9") == 1, "missing type mutation")
                contents = contents.replace("(2:ℕ)^9", "(2:ℝ)^9").replace("⟨?_,?_,by decide⟩", "⟨?_,?_,by norm_num⟩")
            source.write_text(contents)
            command(lean + ["-R", work, "-o", source.with_suffix(".olean"), source], env)
        for mode in modes:
            command(lean + mode + [audit], env, "Explicit kernel type mismatch at RhoFloor.Track106.cubic_witness")
    print("PASS 8 kernel controls in both modes covering opaque, interposed, trailing and Nat/Real mutations")


def witnesses():
    # Independent rational replays in addition to the frozen pure finite routines.
    for n in range(21):
        paths = 2**n
        check(paths * Fraction(1, paths) == 1 and paths > n, "wrong advice")
        mu = 128*(n+1)
        check(2**n * (Fraction(50, 49*mu)**(n+1) + (n+1)*Fraction(1,10)**(2*n+2)) < 1, "tickets")
    x = Fraction(-255, 2)
    minimum = 2*x*x
    check(-256 <= x+x == -255 and minimum == Fraction(65025, 2) < 2*128**2 == 32768, "active row")
    for n in range(1, 10):
        for t in (-10**(10*n), 0, 10**(10*n)):
            check(t+(-256-t) == -256 and t*t + (-256-t)**2 > minimum, "Gram projection")
    # At h = 1, raise both sides of the ticket comparison to the 256th power.
    grid = (x+x) // 1
    tickets = 16822703
    check(tickets**256 <= 2**(256*25 + grid) < (tickets+1)**256, "projected tickets")
    total = Fraction(2*tickets, 2**25)
    check(total == Fraction(16822703, 16777216) and Fraction(98, 100) <= total <= Fraction(102, 100),
          "projected dyadic total")
    print(f"PASS Gram minimum {minimum} at ({x}, {x}), {tickets} tickets per path, dyadic total {total}")
    check(Fraction(2*(52-26),26*51) == Fraction(2,51), "sharpness")
    edges = list(product(range(3), repeat=2))
    for k in range(1, 4):
        for s in combinations(range(6), k):
            check(4*sum(i in s and j+3 in s for i,j in edges) <= 5*k, "local cubic density")
    diagonal = {(i,j) for i,j in edges if i==j}
    left = [sum(1-2*((i,j) in diagonal) for j in range(3)) for i in range(3)]
    check(left == [1]*3 and 2**9 == 8*2**6, "rank cut")
    for mask in range(512):
        for x in range(8):
            y = sum((((mask >> (3*i)) & x).bit_count() % 2) << i for i in range(3))
            if x == 0:
                parity = 0
            parity ^= sum((y ^ (x & z)) == 0 for z in range(8)) % 2
        check(parity == 1, "full quadratic degree")
    for k in range(2, 10):
        check(comb(2*k-2,k-2)*6 >= comb(2*k,k), "petal retention")
    print("PASS independent 2/51, K3,3, Gram, ticket, zero-hash, petal and 512 degree witnesses")
    suite = runpy.run_path(str(STAGE/"probe_seam22c.py"), run_name="seam22c_library")
    for name in ("fractional", "holder_and_tails", "orientations", "tensor_checks", "isolation",
                 "positive_paths", "sparse_bills", "histories", "tree_parity"):
        suite[name]()
    print("PASS nine frozen finite routines on CPU 0, seed 220326")


def main():
    resource_limits()
    files, hashes = sources()
    scanner(files, hashes)
    witnesses()
    kernel(files)


if __name__ == "__main__":
    main()
