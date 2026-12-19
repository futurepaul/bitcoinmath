"""Cross-check ordered gates, structural costs, sampled behavior and role orbits."""
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
import unittest

from circuit_lab import (CircuitLab, Gate, SearchLimit, basis, cegis, costs, demo,
                         enumerate_roots, inverse, peel_span, replay)


class TruthColumns(unittest.TestCase):
    def test_all_ordered_gates(self):
        lab = CircuitLab(("address", "payload"), (0, 2, 1, 3))
        a, b = lab.literal(0), lab.literal(1)
        for t in range(16):
            root = lab.b2(t, a, b)
            swapped = lab.b2(t, b, a)
            self.assertEqual(root == swapped, ((t >> 1) & 1) == ((t >> 2) & 1))
            self.assertEqual(lab.column(root), t)
            for x, y in product(range(2), repeat=2):
                expected = (t >> (2*x+y)) & 1
                self.assertEqual(lab.scalar(root, x+2*y), expected)
                self.assertEqual(lab.scalar(swapped, y+2*x), expected)
                self.assertEqual((lab.column(swapped) >> (2*y+x)) & 1, expected)
        self.assertEqual(lab.column(lab.b2(12, b, a)), lab.column(b))
        self.assertEqual(lab.column(lab.b2(10, b, a)), lab.column(a))
        self.assertRaises(ValueError, lab.b2, 16, a, b)
        self.assertRaises(TypeError, lab.b2, True, a, b)
        self.assertRaises(ValueError, lab.b2, 8, -1, b)

    def test_lazy_split_and_partial_caches(self):
        lab = CircuitLab(("reader", "query"), [0])
        a, b = lab.literal(0), lab.literal(1)
        xor = lab.b2(6, a, b)
        other = lab.b2(14, a, b)
        roots = [a, b, xor, other]
        self.assertEqual(lab.buckets(roots), {((0,), 0): roots})
        lab.extend_domain([3])
        self.assertEqual(lab.column(xor), 0)
        self.assertEqual(lab.column(lab.b2(0, b, a)), 0)
        lab.extend_domain([2, 1])
        self.assertEqual(len(lab.buckets(roots)), 4)
        for i in roots:
            slow = sum(lab.scalar(i, x) << j for j, x in enumerate(lab.domain))
            self.assertEqual(lab.behavior_key(i), ((0, 3, 2, 1), slow))
        self.assertRaises(ValueError, lab.extend_domain, [3])
        self.assertRaises(ValueError, lab.extend_domain, [4])
        self.assertEqual(lab.domain, (0, 3, 2, 1))

    def test_s_w_bases(self):
        lab = CircuitLab(("2/L1", "3/L1", "3/L2"), (0, 2, 4))
        a, b, c = map(lab.literal, range(3))
        thr = lab.make(Gate("threshold", (1, 2, -1, 1)), a, b, c)
        mod = lab.make(Gate("mod", (3, 2, 1, 2, -1)), a, b, c)
        combined = lab.b2(6, mod, thr)
        lab.column(combined)
        lab.extend_domain([7, 3, 5, 6, 1])
        for j, row in enumerate(lab.domain):
            x, y, z = [(row >> i) & 1 for i in range(3)]
            weak, rem = int(2*x-y+z >= 1), int((x+2*y-z) % 3 == 2)
            for root, expected in ((thr, weak), (mod, rem), (combined, weak ^ rem)):
                self.assertEqual((lab.column(root) >> j) & 1, expected)
                self.assertEqual(lab.scalar(root, row), expected)
        self.assertEqual(lab.scalar(thr, 3), 1)  # exact tie
        self.assertNotEqual(thr, lab.make(lab[thr].gate, b, a, c))
        self.assertRaises(ValueError, lab.relabel, combined, (0, 2, 1))
        self.assertRaises(ValueError, basis, "mod", modulus=1)
        self.assertRaises(TypeError, basis, "threshold", cutoff=1.0)
        self.assertRaises(ValueError, lab.make, Gate("mod", (2, 2, 1)), a)


class StructuralSearch(unittest.TestCase):
    def test_dag_budget_and_sharing(self):
        lab = CircuitLab(("p", "q"))
        a, b = lab.literal(0), lab.literal(1)
        shared = lab.b2(2, a, b)
        root = lab.b2(8, shared, shared)
        self.assertEqual(costs(lab, root), dict(formula=3, dag=2, leaves=4))
        self.assertEqual(root, lab.b2(8, lab.b2(2, a, b), shared))
        restored, r = replay(lab.witness(root), lab.roles, basis())
        self.assertEqual(costs(restored, r), costs(lab, root))
        f = list(enumerate_roots(lab, basis(), 2))
        d = list(enumerate_roots(lab, basis(), 2, metric="dag"))
        self.assertNotIn(root, f)
        self.assertIn(root, d)
        # 56 one-gate roots, each pairs with two leaves in 24 ways
        # per leaf. The DAG metric also allows all 16 self-pairings.
        self.assertEqual(len(set(f)), 58 + 56*2*24)
        self.assertEqual(len(set(d)), len(f) + 56*16)
        self.assertEqual(len(d), len(set(d)))
        self.assertRaises(SearchLimit, list, enumerate_roots(lab, basis(), 2, limit=10))

    def test_role_and_inverse(self):
        lab = CircuitLab(("address", "payload", "payload", "payload"), range(16))
        a, x, y, z = map(lab.literal, range(4))
        root = lab.b2(2, z, lab.b2(4, x, a))
        perm = (0, 2, 3, 1)
        rename = lab.relabel(root, perm)
        self.assertNotEqual(root, rename)
        self.assertEqual(lab.relabel(rename, inverse(perm)), root)
        self.assertEqual(lab.symmetry_key(rename).key, lab.symmetry_key(root).key)
        self.assertNotEqual(lab.structure_key(rename), lab.structure_key(root))
        self.assertRaises(ValueError, lab.relabel, root, (1, 0, 2, 3))
        self.assertRaises(ValueError, lab.relabel, root, (0, 0, 1, 2))
        w = lab.witness(root)
        self.assertNotEqual(w["inverse"], tuple(range(4)))
        restored, r = replay(w, lab.roles, basis())
        self.assertEqual(restored.structure_key(r), lab.structure_key(root))
        self.assertEqual([restored.scalar(r, i) for i in range(16)],
                         [lab.scalar(root, i) for i in range(16)])
        self.assertRaises(ValueError, replay, dict(w, inverse=(1, 0, 2, 3)), lab.roles, basis())
        self.assertRaises(ValueError, replay, w, lab.roles, basis("demorgan"))
        self.assertRaises(ValueError, replay, dict(w, nodes=w["nodes"]*2), lab.roles, basis())
        extra = w["nodes"] + [["input", [0, 1], []]]
        self.assertRaises(ValueError, replay, dict(w, nodes=extra), lab.roles, basis())
        self.assertRaises(ValueError, replay, dict(w, nodes=[["b2", [2], [0, 1]]]),
                          lab.roles, basis())

    def test_orbits_preserve_unpruned_search(self):
        lab = CircuitLab(("reader", "reader", "query"), range(8))
        roots = set(enumerate_roots(lab, basis(), 1))
        orbits = {}
        for i in roots:
            orbit = lab.symmetry_key(i)
            orbits.setdefault(orbit.key, set()).add(i)
        for members in orbits.values():
            root = min(members)
            self.assertEqual(members, {root, lab.relabel(root, (1, 0, 2))})
        self.assertLess(len(orbits), len(roots))

    def test_cegis_preserves_all_tiny_targets(self):
        for name in ("b2", "demorgan", "threshold", "mod"):
            family = basis(name)
            for target in range(16):
                lab = CircuitLab(("r", "q"), [0])
                roots = list(enumerate_roots(lab, family, 1))
                exact = next((r for r in roots if lab.counterexample(r, target) is None), None)
                run = cegis(lab, iter(roots), target)
                self.assertEqual(run.root, exact)
                self.assertEqual(lab.domain, (0, *run.failures))
                self.assertEqual(len(lab.domain), len(set(lab.domain)))

    def test_60f_and_demos(self):
        self.assertEqual(peel_span((0, 3, 13, 14), 2), ((3, 12), (0,)))
        self.assertEqual(peel_span((0, 1, 6, 7), 1), ((1,), (0, 6)))
        self.assertRaises(ValueError, peel_span, (0, 3, 13), 2)
        result = demo()
        self.assertEqual(result["b2"]["costs"]["leaves"], 2)
        self.assertEqual(result["demorgan"]["costs"]["leaves"], 4)
        self.assertEqual(result["selector"]["target"], 0xe4)


class SynthCLI(unittest.TestCase):
    def run_cli(self, *args, record=None, exit_code=0):
        script = Path(__file__).resolve().parents[4] / "tools" / "synth"
        cmd = [sys.executable, "-B", *(["-O"] if sys.flags.optimize else []), str(script), *args]
        run = subprocess.run(cmd, input=json.dumps(record), text=True, capture_output=True, timeout=10)
        self.assertEqual(run.returncode, exit_code, run.stderr)
        return json.loads(run.stdout) if run.stdout else run.stderr

    def test_cli(self):
        data = self.run_cli("enum", "--sample", "0", "--show", "1")
        self.assertEqual((data["structures"], data["behaviors"]), (58, 2))
        self.assertEqual(len(data["examples"]), 1)
        data = self.run_cli("cegis", "--target", "6", "--basis", "demorgan", "--gates", "2")
        self.assertEqual(data["status"], "bounded exhaustion")
        data = self.run_cli("cegis", "--target", "6", "--limit", "3", exit_code=2)
        self.assertEqual(data["status"], "unknown")
        for name, target in (("b2", "6"), ("mod", "6"), ("threshold", "0xe")):
            data = self.run_cli("cegis", "--basis", name, "--target", target)
            self.assertEqual(self.run_cli("check", record=data)["rows"], 4)
            broken = self.run_cli("check", "--target", "0", record=data, exit_code=1)
            self.assertEqual(broken["row"], 1)
            data["costs"]["dag"] += 1
            self.assertIn("costs disagree", self.run_cli("check", record=data, exit_code=2))
