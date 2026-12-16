#!/usr/bin/env python3
"""Track 110 source, proof and finite checks. Run only inside the recorded resource scope."""
import os
import re
import sys
import subprocess
import operator as op
from collections import Counter
from functools import reduce
from hashlib import sha256
from itertools import product
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
from scan_track110 import LIB, SKETCH, MASTER, AUDIT, URI, PRE, CAP, inventory, controls, python_inventory, check

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
VERIFIER = SKETCH + "verify_track110.py"
STAGE = ROOT / "sketches/blueprints/seam_23a_paired_mc_past_1n_toward_3n"
HASHES = {
    "SEAM_REPORT.md": "55da1f858929f8ecc367fe1db6ed0ef1aef559c1029db0b953b1bd52d38bd154",
    "probe_seam23a.py": "8ff774ad4050690e2537c3913f3e779d2c17920a7f03a02787d007dd44671b90",
}
DIGESTS = {
    "RhoFloor/Frontier/Track110.lean": "0c5bfa9f33ba145db7604d5dfa9d93d1abb40c7c7a7ff0cec1628972b2fd547b",
    "RhoFloor/Frontier/Track110Assembly.lean": "df8a0732643c39839961ed0f46e6cf9e96933a5ddf0c4b46588ed26e32298732",
    "RhoFloor/Frontier/Track110Base.lean": "f8883a9869d8cf94a3ecf16d5d5ff10a193f004f3230f3efe00c22946a1abcd1",
    "RhoFloor/Frontier/Track110Benchmark.lean": "5ad7448f799080a4f760c1fd8e66ddbd45575c3c9b1a0e0bad80ca4bc2d2d272",
    "RhoFloor/Frontier/Track110Clock.lean": "123447c641713c06e60ff5e4e0820299c5de1c7b25b719b77aa3518bdbad448a",
    "RhoFloor/Frontier/Track110Coding.lean": "144d53226d3f7eed0ec732e067e217a6ccf093f275cf8a7ed6b8e92ddbee3d53",
    "RhoFloor/Frontier/Track110Compiler.lean": "7ca56c15e1c57f18926aa61b77eeb970582dcee97a67e1dcdfb35324345b3b3c",
    "RhoFloor/Frontier/Track110Connections.lean": "0d369f35e42cc0643c9b07e5d13b7c02f928233c0d4b3983e0e453a1eb130309",
    "RhoFloor/Frontier/Track110Cover.lean": "5a8f99804557ad189a304460a638de0f0093fe5d2bb397a0815d04077aa334ea",
    "RhoFloor/Frontier/Track110Cyclic.lean": "9bd41d195c933f2556fcb8610ec501089e953fe747d11e998ebb579f9361ef6a",
    "RhoFloor/Frontier/Track110Descriptions.lean": "774cff6ecb0f5ad52838a87ab84b0347559106c4d6fc8ed0f2366a2958abc67c",
    "RhoFloor/Frontier/Track110Dispatch.lean": "251ab14245e6858a8a496a47051a36aae824aae5a8211404496b13065b601967",
    "RhoFloor/Frontier/Track110Filtration.lean": "a0b9d5dd78615256bf733bf17275b6fad7a4d1e332708773155ca2c627d163ef",
    "RhoFloor/Frontier/Track110Guess.lean": "9c724663704df62a6664f762127354813604a79b801be22cf110e24562a7aa5f",
    "RhoFloor/Frontier/Track110Holder.lean": "99024dd4e4536ed7fb096273f1d987ba03c384af847fea1f0404ae4d5c68d42f",
    "RhoFloor/Frontier/Track110Images.lean": "6db189ccc60c64cab04b1b8e0a68e9a77f40002124cb257440a05a295696b5bc",
    "RhoFloor/Frontier/Track110Isolation.lean": "5934259fe3079dd419059eb86e03e6250628904980c1e98a5607b78b831e5b5a",
    "RhoFloor/Frontier/Track110Mass.lean": "38b2cd0b2cbcbd89caecd8d113251b35406b7210df33e5baa017bfc285eb1bba",
    "RhoFloor/Frontier/Track110Moment.lean": "dfdd136dac23ddec8d1be62787f4c76396732e79fe2c09c7d9827b950cd9276e",
    "RhoFloor/Frontier/Track110Pair.lean": "943cd28b731469c66e86571dff9fd3c86fc67cb97df434c8eebe3a0acda1bccb",
    "RhoFloor/Frontier/Track110Parity.lean": "131f6e1df967782cc7ca729ea2a1de045974079f0b1a7c40ae63c63f146fa6c9",
    "RhoFloor/Frontier/Track110Return.lean": "53ceb8a9b39af1d1439e3dd99052f06dd5f34ef7479cf32808ed432d13362b38",
    "RhoFloor/Frontier/Track110Reverse.lean": "cd0466138ceb21c1449348a9f0552b160c53bb7066afde451c57c4598cd25323",
    "RhoFloor/Frontier/Track110Routing.lean": "a5bbaa44f86fa651641f6137c9222b0f5dcf12b0316be3e579ebc2656a130234",
    "RhoFloor/Frontier/Track110Scan.lean": "6a954a411774b290c40e792e2847b70a87b9dd7ad48dc17d65660172f5a2efd0",
    "RhoFloor/Frontier/Track110Splice.lean": "7a753fbf65c4f00a34135f33d02896bba01f44513b9c55f144986c9208f5a9d3",
    "RhoFloor/Frontier/Track110Splits.lean": "4bb35a844e12d5763cbb95c4a6ef4313017afc223ead200a786864bb13f1ff3c",
    "RhoFloor/Frontier/Track110Trace.lean": "ed93bf1230e660f97b76e16d37d25b32aa844942445bef85ae6ca65ed7cdc4b2",
    "RhoFloor/Frontier/Track110Transfer.lean": "916779a52fc7e84fb2f97cef0f8967f2e2c684fbb9a04483f31a4525596dbd06",
    "RhoFloor/Frontier/Track110Transform.lean": "011de970e221ee42775751284aee429be38ea05a65256514a0476f26b9b75d06",
    "RhoFloor/Frontier/Track110Unary.lean": "498032d64611449d1d8a3d649d3544794ab22190ee1568164f6af41f0b09f158",
    "RhoFloor/Frontier/Track110Walsh.lean": "4f2a6a4a5fcb30ed47feb7debdfed07056757d9c925857a8ea96e2cb71f0f20d",
    "RhoFloor/Frontier/Track110Weights.lean": "e6a87cc87c3b5de3bfb6a0c16995716431ed1e240957e3a1a9f0161da310e4f5",
    "RhoFloor/Frontier/Track110Width.lean": "8cc13b244af86bcdeb1cc0948154496b3d74f86fef23728730f84dd59ea75c1b",
    "sketches/frontier_tracks/track110_seam23a_paired_mc_past_1n_toward_3n/Audit.lean": "58483c019ec5b259d33bafe8d04ba699e012ba0fb84dad4841d31cb164afdd86",
    "sketches/frontier_tracks/track110_seam23a_paired_mc_past_1n_toward_3n/BRIEF.md": "ff2b7c1d573f539a10b77895f2691be84f3e108a11fd42b71900b3b88d72c048",
    "sketches/frontier_tracks/track110_seam23a_paired_mc_past_1n_toward_3n/PROOF_DRAFT.md": "abd064210aa57952b0754441f59901b693c5b69da74a216fa6a4824dd1c92722",
    "sketches/frontier_tracks/track110_seam23a_paired_mc_past_1n_toward_3n/TRACK110_LEAN_STATUS.md": "2b90fa6fd9b440217e6d6838cc53ee6c78981a9cd70b0f832b791d30d46655c4",
    "sketches/frontier_tracks/track110_seam23a_paired_mc_past_1n_toward_3n/scan_track110.py": "2d198a2147222feb88cf6d7580563552ba3dfdcd2b6d65e7108e7e4e2310218a",
    "sketches/frontier_tracks/track110_seam23a_paired_mc_past_1n_toward_3n/verify_track110.py": "59e17543674018bf1573a13628758b603643afc4dbfbd2b50f37120f9423cb04",
}

def read_sources(root):
    # Frontier is shared with other tracks. Include misplaced sketch files there too.
    basenames = {Path(key).name for key in DIGESTS}
    library = (p for p in (root/LIB).rglob("*") if p.name.startswith("Track110") or p.name in basenames)
    paths = [*library, *(root/SKETCH).iterdir()]
    keys = {p.relative_to(root).as_posix() for p in paths}
    check(keys == DIGESTS.keys() and len(paths) == len({p.name for p in paths})
          and all(p.is_file() and not p.is_symlink() for p in paths),
          f"source inventory mismatch {sorted(keys ^ DIGESTS.keys())}")
    return {key: (root/key).read_bytes() for key in sorted(keys)}

def verify_digests(raw):
    check(raw.keys() == DIGESTS.keys(), "source inventory")
    for name, expected in DIGESTS.items():
        src = raw[name]
        if name == VERIFIER:
            src = src.replace(expected.encode(), b"0"*64, 1)
        check(sha256(src).hexdigest() == expected, "SHA-256 " + name)
def provenance(data):
    check({name: sha256(src).hexdigest() for name, src in data.items()} == HASHES, "Stage 1 hash")

def inventory_controls(raw, data):
    with TemporaryDirectory(prefix="track110-paths-") as tmp:
        root = Path(tmp)
        for key, src in raw.items():
            (root/key).parent.mkdir(parents=True, exist_ok=True)
            (root/key).write_bytes(src)
        check(read_sources(root) == raw, "inventory baseline")
        original = root/LIB/"Track110Clock.lean"
        duplicate = root/SKETCH/original.name
        duplicate.write_bytes(original.read_bytes())
        for move in (False, True):
            if move:
                original.unlink()
            try:
                read_sources(root)
            except ValueError as err:
                check("source inventory mismatch" in str(err), "inventory failure")
            else:
                raise AssertionError("duplicate or misplaced module accepted")
    for verify, inputs in ((provenance, data), (verify_digests, raw)):
        for name, src in inputs.items():
            try:
                verify({**inputs, name: src+b" "})
            except ValueError as err:
                check(str(err).startswith(("SHA-256 ", "Stage 1 hash")), "digest failure")
            else:
                raise AssertionError("unsealed file " + name)
    return len(raw)+len(data)+2


def translated_pairs(line):
    match = re.fullmatch(r"circuits Counter\(\{(.+)\}\)", line)
    check(match, "circuits counter format")
    counts = {}
    for field in match[1].split(", "):
        entry = re.fullmatch(r"'([^']+)': (0|[1-9][0-9]*)", field)
        check(entry and entry[1] not in counts, "circuits counter entry")
        counts[entry[1]] = int(entry[2])
    c_one, c_two, c_rand = (counts.get(k) for k in ("all one", "all two", "random"))
    check((c_one, c_two, c_rand) == (4096, 16384, 2500), "translated pair counts")
    return c_one + c_two + c_rand


def frozen():
    # The probe checks its own flags, niceness and address-space limit.
    probe = STAGE/"probe_seam23a.py"
    proc = subprocess.run(["bash", "-c", 'ulimit -v 1048576 && exec nice -n 10 python3 -W error -B "$1"',
                           "seam23a", probe], cwd=ROOT, text=True, capture_output=True, timeout=300)
    stages = ["certificates passed", "cyclic and Gaussian checks", "one raw operand checks", "circuits",
              "formal and lazy exposure moments passed", "obstruction checks passed, splices",
              "packing and isolation checks passed", "interfaces, boundary cases and carry tests passed",
              "PASS resource.struct_rusage"]
    lines = proc.stdout.splitlines()
    check(not proc.returncode and not proc.stderr and len(lines) == len(stages) and
          all(line.startswith(tag) for line, tag in zip(lines, stages)), proc.stderr+proc.stdout)
    total = translated_pairs(lines[3])
    tampered = re.sub(r"('(?:all one|all two|random)': )[0-9]+", r"\g<1>0", lines[3])
    try:
        translated_pairs(tampered)
    except ValueError as err:
        check(str(err) == "translated pair counts", "counter mutation failure")
    else:
        raise AssertionError("zero translated pair counts accepted")
    print(f"PASS unmodified frozen probe on CPU 2, all eight groups including {total} translated pairs")
    print("PASS zeroed translated pair counts rejected")


def affine_splices():
    # Addresses are four-bit vectors (two tag bits and two index bits).
    # Each query is the affine image of six seed bits. Check full-space closure,
    # equal multiplicities and genuinely coupled index and tag coordinates.
    rng = Random(230428)
    total = mixed = 0
    seen = set()
    for trial in range(320):
        queries = []
        for turn in range(3):
            branches = []
            for branch in range(5):
                u, v = rng.randrange(1,4), rng.randrange(1,4)
                cols = [4 | u, 8 | v, rng.randrange(4) if turn else 0]
                cols += [cols[0] ^ cols[1], cols[0], 0]
                offset = rng.randrange(16)
                counts = Counter(offset ^ reduce(op.xor,
                    (col for j,col in enumerate(cols) if seed >> j & 1),0) for seed in range(64))
                flat = frozenset(counts)
                check(len(flat) in (4,8) and len(set(counts.values())) == 1, "affine image multiplicity")
                check(all(x ^ y ^ offset in flat for x in flat for y in flat), "affine closure")
                check({x >> 2 for x in flat} == set(range(4)), "joint tags")
                if len(flat) == 4:
                    check(len({x & 3 for x in flat}) > 1, "non-product image")
                branches.append(flat)
            queries.append(branches)

        def transcript(x, y, aux):
            word = x | (y << 4) | (aux << 8)
            answers = []
            for menu in queries:
                key = sum((j+1)*a for j,(a,_,_) in enumerate(answers)) % len(menu)
                flat = menu[key]
                seen.add((len(answers),key))
                whole = sum(word >> i & 1 for i in flat)
                part = sum(word >> i & 1 for i in flat if i >> 2 == 1)
                answers.append((whole,part,len(flat)))
            return tuple(answers)

        classes = {}
        for x in range(16):
            aux = rng.randrange(256)
            record = transcript(x,x,aux)
            for y,other in classes.get(record, []):
                check(transcript(x,y,aux) == transcript(y,x,other) == record, "adaptive splice")
                total += 2
                mixed += int(aux != other)
            classes.setdefault(record, []).append((x,aux))
    check(mixed > 0 and len(seen) == 11, "missing collisions or adaptive branches")
    print(f"PASS 4800 genuine joint affine images, {total} off-diagonal splices, {len(seen)} query branches")


def independent():
    from fractions import Fraction as F
    gamma = F(2106480000,2106926607)
    check((1-gamma)*524288 > 111 and 1/gamma == F(2106926607,2106480000), "strict reciprocal")
    check(F(2321,2837) < F(2287,2766) < F(643,762), "single clock")
    for s in range(401):
        cut = -(-97300000*s//2106926607)
        check(s-F(459,100000)*cut <= gamma*s and F(20000,20973)*s+cut < gamma*s+1, "dispatch")
    tests = 0
    for n in range(1,4):
        for aux in range(3):
            words = list(product((0,1), repeat=n))
            for w in product(range(-2,3), repeat=n+aux):
                floor = -sum(min(0,z) for z in w)
                for gap in (0,1):
                    zeros = {x for x in words if min(floor+gap+sum(a*b for a,b in zip(w,x+y))
                             for y in product((0,1), repeat=aux)) == 0}
                    pins = {x for x in words if all(not a or b == (a < 0) for a,b in zip(w,x))}
                    check(zeros == (set() if gap else pins), "empty or subcube")
                    if n == 1 and aux == 0 and w == (0,) and gap == 1:
                        check(not zeros and floor == 0, "constant one")
                    if n == 2:
                        check(zeros != {(0,0),(1,1)}, "equality")
                    if n == 3:
                        check(zeros != set(words)-{(0,0,0)}, "OR")
                    tests += 1
    print(f"PASS {tests} unary projections, both obstructions, 401 cutoff checks and exact savings")



def recorded(label):
    text = (HERE/"TRACK110_LEAN_STATUS.md").read_text()
    return text.split("### "+label+"\n\n```text\n",1)[1].split("```",1)[0]


def kernel(files):
    flags = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DwarningAsError=true"]
    def run(args, env, why="", cwd=ROOT):
        p = subprocess.run(args, cwd=cwd, env=env, capture_output=True, text=True, timeout=300)
        output = p.stdout+p.stderr
        if why:
            check(p.returncode != 0 and why in output, f"expected {why} from {args}: {output[-900:]}")
        else:
            check(not p.returncode and not p.stderr and "warning:" not in output, f"{args}: {output[-900:]}")
        return p.stdout
    env = dict(os.environ)
    run(["lake","build","RhoFloor.Frontier.Track110"], env)
    env["LEAN_PATH"] = run(["lake","env","printenv","LEAN_PATH"], env).strip()
    lean = ["lean", *flags]
    for file in sorted(set(files) - {AUDIT}):
        check(not run([*lean,ROOT/file],env), "unexpected elaborator output")
    mutations = 0
    def audits(path, env, why=""):
        nonlocal mutations
        for mode in ([], ["--run"]):
            out = run([*lean,*mode,path],env,why)
            if not why:
                check(out.count("Closure ") == 1+len(mode) and
                      out.count("assumptions #[propext, Classical.choice, Quot.sound]") == 1+len(mode),
                      "foundation audit")
                check(out == recorded("Standalone audit" if mode else "Module audit"), "audit transcript")
        if why: mutations += 1
    audits(ROOT/AUDIT,env)
    print("PASS strict modules, elaboration and --run, kernel types, reachability and standard foundations")
    with TemporaryDirectory(prefix="track110-") as temp:
        scratch = Path(temp)
        path = scratch/Path(AUDIT).name
        audit = files[AUDIT]
        marker = "run_cmd do"
        early = "axiom RhoFloor.Track110.spareAssumption : False\nset_option warningAsError false\n#exit\n"
        for altered, why in [
            (audit.replace("def main :", early+"def main :"), "Audit text changed"),
            (audit.replace(marker, early+marker), "Audit text changed"),
            (audit.replace("def main :", "private opaque spare : Nat := 0\ndef main :"), "Opaque local declaration"),
            (audit.replace("private def typePins", "#check Nat\nprivate def typePins"), "Audit text changed"),
            (audit.replace(marker,"#eval 1\n"+marker), "Unexpected command after main"),
            (audit.replace(marker,"private theorem spare : True := trivial\n"+marker), "Unexpected command after main"),
            (audit+"\n#eval 1\n", "Expected a single final body"),
            (audit+"\nprivate opaque extra : Nat := 1\n", "Expected a single final body")]:
            path.write_text(altered)
            audits(path,env,why)
        path.write_text("import RhoFloor.Frontier.Track110\n#print axioms "+PRE+"."+CAP+"\n")
        check(run([*lean,path], env).strip().endswith("[propext, Classical.choice, Quot.sound]"), "foundations")
        path.write_text("""import RhoFloor.Frontier.Track110
open RhoFloor.Track110
example : (10 : ℝ) ≤ (1-3/8)*16 ∧ (16:ℝ)-16+3 ≤ 3/8*16/2 ∧
    ¬ 2*(Nat.clog 2 16 : ℝ) ≤ 3/8*16 ∧ (16:ℝ)-Nat.clog 2 16 < 10+3 := by
  rw [show Nat.clog 2 16 = 4 by decide]
  norm_num
example : (8 : ℝ)+4 ≤ (16:ℝ)-Nat.clog 2 16 :=
  unary_gap 16 16 4 8 (1/2) (by decide) (by norm_num) (by norm_num)
    (by rw [show Nat.clog 2 16 = 4 by decide]; norm_num)
example : (8 : ℝ)+3 ≤ (15:ℝ)-Nat.clog 2 15 :=
  unary_gap 15 16 3 8 (1/2) (by decide) (by norm_num) (by norm_num)
    (by rw [show Nat.clog 2 15 = 4 by decide]; norm_num)
""")
        check(not run([*lean,path],env), "binary ceiling examples")
        sandbox = scratch/LIB
        sandbox.mkdir(parents=True)
        # Shadow just the two rebuilt modules. Other imports stay read-only.
        for orig in (ROOT/".lake/build/lib/lean/RhoFloor/Frontier").iterdir():
            if orig.name.split(".")[0] not in {"Track110","Track110Assembly"}:
                (sandbox/orig.name).symlink_to(orig)
        shadow = dict(env, LEAN_PATH=temp+os.pathsep+env["LEAN_PATH"])
        def build(name, text):
            src = scratch/name
            src.write_text(text)
            run([*lean,"-R",temp,"-o",src.with_suffix(".olean"),src],shadow)
        name = LIB + "Track110Assembly.lean"
        altered = files[name].replace("(2:ℕ)^3","(2:ℝ)^3").replace("(2:ℕ)^5 := by decide","(2:ℝ)^5 := by norm_num")
        build(name,altered)
        build(MASTER,files[MASTER])
        audits(ROOT/AUDIT,shadow,"Explicit kernel type mismatch")
        build(name,files[name])
        build(MASTER,files[MASTER]+"\nprivate opaque extra : Nat := 1\n")
        audits(ROOT/AUDIT,shadow,"Opaque declaration")
        build(LIB+"Outsider.lean", "module\npublic axiom RhoFloor.Track110.spareAssumption : False\n")
        build(MASTER,files[MASTER].replace("module\n","module\npublic import RhoFloor.Frontier.Outsider\n",1))
        audits(ROOT/AUDIT,shadow,"Outside module inventory RhoFloor.Track110.spareAssumption")
    print(f"PASS {mutations} isolated Lean mutations rejected in both modes and binary ceiling examples checked")


def main():
    check(__debug__ and os.sched_getaffinity(0) == {2} and sys.dont_write_bytecode
          and "error" in sys.warnoptions and os.environ.get("LEAN_NUM_THREADS") == "1", "wrapper and flags")
    group = Path("/sys/fs/cgroup") / Path("/proc/self/cgroup").read_text().strip().split("::")[-1].lstrip("/")
    check((group/"memory.max").read_text().strip() == "8589934592" and
          (group/"memory.swap.max").read_text().strip() == "0", "cgroup")
    check(Path(__file__).resolve() == ROOT/VERIFIER, "verifier location")
    raw = read_sources(ROOT)
    data = {n: (STAGE/n).read_bytes() for n in HASHES}
    provenance(data)
    verify_digests(raw)
    for name, src in raw.items():
        check(len(src.splitlines()) < 1500 and URI not in src.decode().lower(), "hygiene "+name)
    files = {n: src.decode() for n,src in raw.items() if n.endswith(".lean")}
    scanner = raw[SKETCH+"scan_track110.py"].decode()
    count = python_inventory(scanner+"\n"+re.sub(r"(?m)^from scan_track110 import .*", "", raw[VERIFIER].decode()))
    n,d = inventory(files)
    print(f"PASS CPU 2, one thread, 8 GiB, no swap, {len(data)} frozen inputs, {len(raw)} sealed files")
    print(f"PASS {n} direct components, {d} non-entry definitions and {count} reachable Python functions")
    print(f"PASS {controls(files)} scanner controls and live counterparts, {inventory_controls(raw,data)} path and hash controls")
    independent()
    affine_splices()
    frozen()
    kernel(files)


if __name__ == "__main__":
    from contextlib import redirect_stdout
    from io import StringIO
    with redirect_stdout(StringIO()) as capture:
        main()
    report = capture.getvalue()
    check(report == recorded("Verifier run 1") == recorded("Verifier run 2"), "verifier transcript " + report)
    sys.stdout.write(report)
