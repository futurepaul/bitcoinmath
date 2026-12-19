"""Replay controls for actual stored occurrences and off-store obstruction points."""
from copy import deepcopy
from fractions import Fraction as Q
from itertools import product
import json
import unittest

import lp_cancel as lp
import peel


class Cancellation(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.results = lp.run(4, trace=True)

    def test_three_policies_and_address_coverage(self):
        for n in (2, 3, 4, 5, 6):
            runs = self.results if n == 4 else lp.run(n)
            for policy, count in zip(lp.POLICIES, (1 << n, 2, 4), strict=True):
                run = runs[policy]
                self.assertEqual(run["status"], "certified_cover")
                self.assertEqual(run["leaves"], count)
                self.assertEqual(run["vertices"], 12*n-1)
                self.assertEqual(run["width"], 3 if n == 2 else 4)
                self.assertEqual(len(run["branches"]), count-1)
                for a, b, *t in product((0, 1), repeat=n+2):
                    labels = {f"t{i+1}": x for i, x in enumerate(t)}
                    labels.update(s=int(a+b >= 1), r=int(a+b <= 1))
                    hits = sum(all(labels[k] == x for k, x in d.items()) for d in run["domains"])
                    self.assertEqual(hits, 1)
            self.assertEqual({tuple(sorted(d)) for d in runs["inherited"]["domains"]},
                             {tuple(f"t{i+1}" for i in range(n))})
            self.assertEqual(runs["proactive"]["domains"], [{"s": 1}, {"s": 0}])
            self.assertEqual(runs["proactive"]["branches"][0]["status"], "proactive")

    def test_json_replay(self):
        for policy, run in self.results.items():
            result = json.loads(peel.card(dict(mode="lp", n=4, calculus=policy,
                                                certificate=run["certificate"])))
            self.assertEqual(result["status"], "certified_cover")
            self.assertEqual(result["domains"], run["domains"])
            self.assertEqual(result["branches"], run["branches"])

    def test_actual_leaf_slacks(self):
        # Every leaf must be available, even if the chosen policy prunes it.
        tree = lp.Tree(4)
        self.assertEqual(len(tree.raw), 24)
        for leaf in tree.raw:
            for policy in lp.POLICIES:
                for domain in ({}, {"t1": 0}, {"t1": 1, "r": 1}):
                    store, inputs = tree.policy_leaf(leaf, policy, domain)
                    self.assertEqual(set(store), set(tree.store[leaf]))
                    self.assertTrue(all(x > 0 for x in [*store.values(), *inputs.values()]))
                    self.assertEqual(lp.add(lp.combine(store, tree.slacks),
                                            lp.combine(inputs, tree.inputs)), {"1": -1})
                    for key in inputs:
                        self.assertLessEqual(len(tree.inputs[key].keys()-{"1"}), 3)
        self.assertEqual(tree.store["t2+"], ("y1+", "y2-", "s2+", "t2+"))
        self.assertEqual(tree.store["t2-"], ("y1+", "y2-", "r2+", "t2-"))

    def test_inherited_both_endpoint_projections(self):
        for event in self.results["inherited"]["branches"]:
            self.assertEqual(event["status"], "obstruction")
            self.assertTrue(event["violated_store"])
            self.assertEqual(event["values"], ["-1/2", "-1/2", "0"])
            pivot = event["node"]
            self.assertNotIn(pivot, event["domain"])
            self.assertTrue(all(event["point"][k] == v for k, v in event["domain"].items()))
            rows = self.results["inherited"]["certificate"][event["cell"]]["nodes"][pivot]
            i = int(pivot[1:])
            for bit in (0, 1):
                point = dict(event["domain"], a=bit, b=bit)
                point[pivot] = 1-bit
                point.update({f"y{j}": int(j < i) for j in range(1, 4)})
                values = [lp.evaluate({k: Q(x) for k, x in form.items()}, point)
                          for form in rows["normalized"]]
                self.assertEqual(values, [Q(-1, 2)]*2)

    def test_reexpression_real_identity_and_obstruction(self):
        run = self.results["reexpress"]
        self.assertEqual([e["node"] for e in run["branches"]], ["t1", "r1", "r1"])
        for e in run["branches"][1:]:
            point = e["point"]
            self.assertEqual((point["a"], point["b"], point["y1"]), (1, 1, 1))
            self.assertEqual(e["violated_store"], ["y1-"])
            self.assertEqual(e["values"], ["-1/2", "-1/2", "0"])
            nodes = run["certificate"][e["cell"]]["nodes"]
            self.assertEqual(nodes["t1"]["rule"], "reexpress")
            old = nodes["t1"]["inherited"]
            self.assertEqual(old, {"y1-": "2", ("s1+" if point["t1"] else "r1+"): "1"})
            s, r = ("3", "2") if point["t1"] else ("5", "6")
            self.assertEqual(nodes["t1"]["weights"], {"y1-": "2", "s1+": s, "r1+": r})
            self.assertEqual(nodes["r1"]["divisors"], [r, "4"])
            done = run["certificate"][e["cell"]+"+"]["nodes"]
            self.assertEqual(done["t2"]["divisors"], ["2", "4"])
            self.assertEqual(done["s2"]["weights"], {"y1+": "4", "y2-": "4"})
        proactive = self.results["proactive"]["certificate"]["*+"]["nodes"]
        self.assertEqual(proactive["r2"]["weights"], {"y1+": "5", "y2-": "5"})

    def test_boundaries(self):
        self.assertTrue(lp.gap(Q(-1, 2), Q(-1, 2)))
        self.assertFalse(lp.gap(0, Q(-1, 2)))
        self.assertFalse(lp.gap(Q(-1, 2), 0))
        self.assertFalse(lp.gap(Q(-1, 2), Q(-501, 1000)))

    def mutate(self, policy, cell, node, change):
        cert = deepcopy(self.results[policy]["certificate"])
        change(cert[cell]["nodes"][node])
        result = lp.run(4, policy, cert)
        self.assertEqual((result["status"], result["node"], result["cell"]),
                         ("invalid", node, cell))
        return result

    def test_invalid_weights_and_provenance(self):
        for key, value, why in (("t1+", "-2", "negative"), ("s2+", "1", "unavailable"),
                                ("t1+", "1/0", "rational"), ("r1+", "1", "unavailable")):
            result = self.mutate("inherited", "*", "t1+",
                                 lambda r: r["dual"].update({key: value}))
            self.assertEqual(result["obligation"], "dual."+why)
        result = self.mutate("inherited", "*", "t1+", lambda r: r["inputs"].clear())
        self.assertEqual(result["obligation"], "leaf.dual")
        self.assertTrue(result["violated_store"])
        result = self.mutate("inherited", "*+", "t1",
                             lambda r: r["weights"].update({"s1+": "3", "r1+": "2"}))
        self.assertEqual(result["obligation"], "inherited.coordinates")
        result = self.mutate("reexpress", "*-", "t1",
                             lambda r: r["weights"].update({"s1+": "4"}))
        self.assertEqual(result["obligation"], "reexpression.affine")
        self.assertTrue(result["violated_store"])

    def test_invalid_normalization_and_maps(self):
        result = self.mutate("inherited", "*", "t1", lambda r: r["normalized"][0].update(a="1"))
        self.assertEqual(result["obligation"], "merge.normalized[0]")
        self.assertTrue(result["violated_store"])
        self.assertNotEqual(*result["values"])
        for key in ("divisors", "children", "store"):
            result = self.mutate("inherited", "*", "t1", lambda r: r[key].clear())
            self.assertEqual(result["obligation"], "merge."+key)

    def test_false_cover_returns_exact_off_store_point(self):
        cert = deepcopy(self.results["reexpress"]["certificate"])
        cert["*+"]["verdict"] = {"status": "certified_cover"}
        result = lp.run(4, "reexpress", cert)
        self.assertEqual(result["status"], "obstruction")
        self.assertEqual(result["node"], "r1")
        self.assertEqual(result["values"], ["-1/2", "-1/2", "0"])
        self.assertEqual(result["point"]["y1"], 1)
        self.assertEqual(result["violated_store"], ["y1-"])

    def test_missing_and_extra_cells(self):
        for key in ("*+", "*+++"):
            cert = deepcopy(self.results["proactive"]["certificate"])
            if key in cert:
                del cert[key]
            else:
                cert[key] = cert["*+"]
            self.assertEqual(lp.run(4, "proactive", cert)["status"], "invalid")
        for n in (1, True, 9):
            with self.assertRaises(ValueError):
                lp.run(n)


if __name__ == "__main__":
    unittest.main()
