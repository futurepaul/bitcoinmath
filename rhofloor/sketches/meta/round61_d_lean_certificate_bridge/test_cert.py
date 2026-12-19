"""Standalone replay regressions. Set CERT_LEAN_TMP for live kernel checks."""
import json
import os
import re
import subprocess
import sys
import tempfile
import unittest
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path

import cert
from lean_emit import emit_lean


HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[2]
TOOL = PROJECT.parent / "tools" / "cert"
TMP = os.environ.get("CERT_LEAN_TMP")


def copy_doc(d):
    return json.loads(json.dumps(d))


class Checks(unittest.TestCase):
    def rejects(self, doc, name, rebind=True):
        if rebind:
            doc["binding"] = cert.digest(doc)
        with self.assertRaises(cert.Failure) as exc:
            cert.verify(doc)
        self.assertEqual(exc.exception.name, name, str(exc.exception))

    def test_all_roundtrips_and_rebound_mutants(self):
        for name, build in cert.EXAMPLES.items():
            with self.subTest(name=name):
                doc = copy_doc(build())
                before = cert.digest(doc)
                answer = cert.verify(doc)
                self.assertEqual(before, cert.digest(doc))
                bad, expected = cert.corrupt(doc)
                self.assertNotEqual(before, bad["binding"])
                self.assertEqual(expected, answer["negative_control"])
                self.rejects(bad, expected, False)

    def test_binding_and_schedule(self):
        for part in ("domain", "problem", "witness"):
            doc = copy_doc(cert.main_leaf())
            doc[part]["change"] = 1
            self.rejects(doc, "binding", False)
            self.rejects(doc, "shape")
        doc = copy_doc(cert.main_leaf())
        doc["obligations"].reverse()
        self.rejects(doc, "obligations")
        doc["version"] = True
        self.rejects(doc, "integer")
        doc = copy_doc(cert.puncture())
        doc["family"] = "paired_puncture"
        self.rejects(doc, "family")

    def test_leaf(self):
        doc = copy_doc(cert.main_leaf())
        result = cert.verify(doc)["result"]
        self.assertEqual(result["surplus"], [(0, 1)]*5)
        self.assertEqual(result["slack"], (1, 2))
        doc["witness"]["y"][-1][1] = [1, 3]
        self.rejects(doc, "dominance")

    def test_60f_all_limits(self):
        size, row = cert.branch_prices()
        self.assertEqual(size, 467)
        self.assertEqual([x*2*10**12 for x in row], [-6561731000,-76201400,-752161731000,-744])
        doc = copy_doc(cert.branch_lp())
        doc["witness"]["y"][0][1] = [1, 10**9]
        self.rejects(doc, "dominance")

    def test_lp_sparse_strict_and_empty(self):
        doc = cert.lp([[1], [2]], [4, 6], [1], [0, Fraction(1, 2)], 3, False)
        self.assertEqual(cert.replay(doc)["slack"], (0, 1))
        doc["problem"]["strict"] = True
        self.rejects(doc, "slack")
        self.assertEqual(cert.verify(cert.lp([[1]], [0], [-1], [0], 1))["result"]["cost"], (0,1))

    def test_lp_types_and_order(self):
        for value, name in (([False, 1], "integer"), ([1, 0], "integer"), ([2, 4], "reduced"),
                            ([1, -1], "integer"), ([0, 1], "nonnegative"), (1, "shape")):
            doc = copy_doc(cert.main_leaf())
            doc["witness"]["y"][0][1] = value
            self.rejects(doc, name)
        doc = copy_doc(cert.main_leaf())
        doc["witness"]["y"][1][0] = 0
        self.rejects(doc, "integer")
        doc = copy_doc(cert.main_leaf())
        doc["problem"]["A"][0].pop()
        self.rejects(doc, "shape")

    def test_finite_claims(self):
        for b in range(2, 7):
            self.assertEqual(cert.verify(cert.puncture(b))["result"]["cells"], 4**b)
        doc = copy_doc(cert.partners())
        self.assertEqual(cert.verify(doc)["result"], {"rank": 1, "support": [0,1]})
        doc["witness"]["right"] = [0]*3
        self.rejects(doc, "outer_product")
        doc["problem"]["matrix"] = [[0]*3 for _ in range(9)]
        self.rejects(doc, "nonzero")
        doc["domain"]["prime"] = 4
        self.rejects(doc, "integer")

    def test_60s_pivot_normalization(self):
        # Referee regression. Normalizing the first row at its 2 requires
        # multiplication by 2 mod 3. Forgetting that step changes the product.
        doc = cert.make("finite_identity", dict(prime=3, rows=2, cols=2),
                        dict(identity="rank_one", matrix=[[2,1], [1,2]]),
                        dict(left=[2,1], right=[1,2]))
        self.assertEqual(cert.verify(doc)["result"]["rank"], 1)
        doc["witness"]["right"] = [2,1]
        self.rejects(doc, "outer_product")

    def test_52n_direct_unprojected(self):
        # Full private-bit oracle, with no use of the compressed resource logic.
        doc = cert.cycle()
        result = cert.verify(doc)["result"]
        self.assertEqual((result["lines"], result["signs"], result["words"]), (33,27,5))
        full = (1 << 16384)-1
        bits = [(full // ((1 << (1 << i))+1)) << (1 << i) for i in range(14)]
        def literal(t):
            return bits[t-1] if t > 0 else full ^ bits[-1-t]
        def clause(ts):
            v = 0
            for t in ts:
                v |= literal(t)
            return v
        paid, inputs = [], []
        for z, (a, b) in enumerate(doc["problem"]["flags"], 7):
            left, right = clause((*a, z)), clause((*b, -z))
            inputs.extend([left, right])
            paid.extend([left, right, clause(a+b)])
        found, count = set(), 0
        for k in range(4):
            for ids in combinations(range(1, 4), k):
                for v in product(*[(x,-x) for x in ids]):
                    base = full ^ clause(tuple(-t for t in v))
                    for m in range(5-k):
                        for group in combinations(paid, m):
                            count += 1
                            mask = base
                            for flag in group:
                                mask &= flag
                            if not mask or any(not (mask & row) for row in inputs):
                                found.add(frozenset(v))
        self.assertEqual(count, 30713)
        self.assertEqual(found, set(map(frozenset, doc["problem"]["bans"])))

    def test_60n_all_seeds(self):
        r = cert.verify(cert.ten_signs())["result"]
        self.assertEqual((r["lines"], r["signs"], r["words"]), (170,154,40))
        self.assertEqual(r["passes"], [{1: 1}, {1: 20}, {1: 118, 2: 61, 3: 1}])
        self.assertEqual(r["imports"], 73)

    def test_stall_rule_changes(self):
        for field, value, why in (("oracle", 3, "backbone"), ("seed_cap", 1, "backbone"),
                                  ("input_width", 3, "shape"), ("width", 3, "saturation")):
            doc = copy_doc(cert.cycle())
            doc["domain"][field] = value
            self.rejects(doc, why)
        doc = copy_doc(cert.ten_signs())
        doc["problem"]["joints"][0].reverse()
        cert.replay({**doc, "binding": cert.digest(doc)})
        doc["problem"]["joints"][0][0] = 0
        self.rejects(doc, "joint")

    def test_line_attacks(self):
        changes = [(0, [[1], []], "prefix"), (24, [[0], [2,5]], "literals"),
                   (24, [[1,-1],[2,5]], "literals"), (24, [[1,2,3], [2]], "shape"),
                   (24, [[-1,2],[24]], "integer"), (24, [[-1,2],[0,5]], "scope"),
                   (24, [[-1,2],[2,5,8]], "shape"), (32, [[1],[30]], "empty_clause")]
        for i, row, why in changes:
            doc = copy_doc(cert.cycle())
            doc["witness"]["lines"][i] = row
            self.rejects(doc, why)
        doc = copy_doc(cert.cycle())
        doc["problem"]["bans"].pop()
        self.rejects(doc, "extraction")

    def test_json_boundary(self):
        with tempfile.TemporaryDirectory(dir=TMP) as folder:
            f = Path(folder) / "bad.json"
            for data in (b'{"x":1,"x":2}', b"NaN", b"1.0", b"1e3", b"\xff", b"0"*1048577):
                f.write_bytes(data)
                with self.assertRaises(ValueError):
                    cert.read(f)

    def test_cli_and_no_overwrite(self):
        with tempfile.TemporaryDirectory(dir=TMP) as folder:
            src, out = Path(folder)/"cert.json", Path(folder)/"Proof.lean"
            def run(*args):
                return subprocess.run([TOOL, *args], cwd=folder, capture_output=True, text=True)
            src.write_text(run("example", "52n").stdout)
            self.assertEqual(json.loads(run("verify", src).stdout)["result"]["signs"], 27)
            r = run("emit-lean", src, "--out", out)
            self.assertEqual(r.returncode, 0, r.stderr)
            self.assertEqual(out.read_text(), emit_lean(cert.cycle()))
            out.write_text("keep")
            self.assertNotEqual(run("emit-lean", src, "--out", out).returncode, 0)
            self.assertEqual(out.read_text(), "keep")
            src.write_text("{}")
            self.assertNotEqual(run("verify", src).returncode, 0)

    def test_lean_rejects_damaged_leaf(self):
        doc = copy_doc(cert.main_leaf())
        source = emit_lean(doc)
        doc["witness"]["y"][0][1] = [2,3]
        self.rejects(doc, "dominance")
        with self.assertRaises(cert.Failure):
            emit_lean(doc)
        # Change the first multiplier after emission. Prove that the
        # checker returns false, so an arbitrary compiler error cannot pass.
        damaged = source.split("theorem checked :")[0].replace("![(1 / 2)", "![(2 / 3)")
        self.assertIn("![(2 / 3)", damaged)
        damaged += "theorem damaged : check_cert problem witness = false := by decide +kernel\n"
        damaged += "#print axioms damaged\n"
        if TMP:
            with tempfile.TemporaryDirectory(dir=TMP) as folder:
                module = Path(folder) / "Damaged.lean"
                module.write_text(damaged)
                r = subprocess.run(["taskset", "-c", "6", "lake", "--dir", PROJECT,
                                    "env", "lean", module], text=True, capture_output=True)
                self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
                self.assertIn("'damaged' depends on axioms: [propext, Classical.choice, Quot.sound]",
                              r.stdout)

    def test_modules(self):
        for name, build in cert.EXAMPLES.items():
            with self.subTest(name=name):
                doc = build()
                source = emit_lean(doc)
                self.assertEqual(emit_lean(copy_doc(doc)), source)
                self.assertIn(doc["binding"], source)
                self.assertIn("theorem sound", source)
                self.assertIn("theorem certified : MathematicalClaim problem", source)
                self.assertIn("#print axioms certified", source)
                self.assertNotRegex(source, r"(?i)\b(sorry|admit|axiom|native_decide|ofReduceBool)\b")
                if TMP and name in ("60n-leaf", "55x", "52n", "60s"):
                    with tempfile.TemporaryDirectory(dir=TMP) as folder:
                        module = Path(folder) / "Check.lean"
                        module.write_text(source)
                        r = subprocess.run(["taskset", "-c", "6", "lake", "--dir", PROJECT,
                                            "env", "lean", module], text=True, capture_output=True)
                        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
                        reports = re.findall(r"depends on axioms: \[(.*?)\]", r.stdout)
                        self.assertEqual(len(reports), 3)
                        for line in reports:
                            self.assertLessEqual(set(line.split(", ")),
                                                 {"propext", "Classical.choice", "Quot.sound"})


if __name__ == "__main__":
    unittest.main()
