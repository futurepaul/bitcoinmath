"""Independent trace comparisons and regression controls for tools/peel."""
import json
from itertools import combinations, product
from pathlib import Path
from random import Random
import subprocess
import sys
import unittest

from benchmark_peel import paths, probe
import peel
import windows


HERE = Path(__file__).resolve().parent
CLI = HERE.parents[3] / "tools" / "peel"


class Compatibility(unittest.TestCase):
    def test_existing_probe(self):
        # Includes the earlier margins, spectre and peel checks and actual CLI examples.
        cmd = [sys.executable] + ["-O"] * sys.flags.optimize + ["-B", "-W", "error", "probe.py"]
        proc = subprocess.run(cmd, cwd=HERE, text=True, capture_output=True, timeout=120)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertEqual(proc.stderr, "")
        self.assertTrue(proc.stdout.endswith("PASS\n"))

    def test_commands_and_cards(self):
        for mode, opts in (("oracle", dict(words=[[1, 2, 3]], oracle="ternary_full")),
                           ("trials", dict(words=[[1]], oracle="binary")),
                           ("scan", dict(candidates=[[[1]], [[1], [-1]]])),
                           ("lp", dict(n=2, calculus="proactive"))):
            raw = json.dumps(opts)
            result = subprocess.run([CLI, mode], input=raw, text=True, capture_output=True, timeout=10)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(result.stdout.strip(), peel.card(dict(opts, mode=mode)))

    def test_reject_ambiguous_requests(self):
        for changes in (dict(oracle="ternary"), dict(b=True), dict(b=1), dict(oracle=None),
                        dict(engine="transpose"), dict(seed=[0]), dict(words=[[1, -1]]),
                        dict(words=[list(range(1, 7))]), dict(words=[[True]]),
                        dict(words=[[i] for i in range(1, 14)]), dict(seed=[1, -1])):
            request = dict(mode="oracle", words=[[1]], oracle="ternary_full")
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                peel.card(dict(request, **changes))
        with self.assertRaises(ValueError):
            peel.trials([], oracle="ternary_table", width=2)
        with self.assertRaises(ValueError):
            peel.scan([[]], oracle="ternary_quat", b=2, engine="transpose")
        with self.assertRaises(ValueError):
            peel.scan([[]], seed_order=[(1, -1)])
        with self.assertRaises(ValueError):
            peel.oracle([[1, 2, 3, 4]]*24, oracle="ternary_quat", b=12)


class Table(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.ref = probe("58n")

    def test_width_does_not_choose_oracle(self):
        words = self.ref["model"](6)[-1]
        old = peel.trials(words, 3)
        self.assertEqual(old["status"], "stall")
        self.assertEqual(peel.trials(words, 3, oracle="binary"),
                         dict(old, oracle="binary", version=3, b=0))
        self.assertEqual(peel.trials(words, oracle="ternary_table")["status"], "conflict")
        for n in (6, 7):
            words = self.ref["model"](n)[-1]
            trial = peel.trials(words, oracle="ternary_table", learn=False)
            self.assertEqual(trial["rounds"][0]["failed"], 60 if n == 6 else 0)
            self.assertEqual(trial["status"], "stall" if n == 7 else "failed")
        self.assertEqual(peel.trials(words, oracle="ternary_full")["status"], "conflict")

    def test_every_support_export(self):
        for n in (6, 7):
            words = self.ref["model"](n)[-1]
            for mode, kind in (("support", "ternary_table"), ("all", "ternary_full")):
                solver = windows.Packed(tuple(range(1, n+1)), words, kind)
                for seed in self.ref["signed"](solver.names, 2):
                    trace = solver.trace(seed)
                    result = (tuple(tuple(sorted(g)) for _, g, _ in trace)
                              if trace[-1][2] == "stable" else None)
                    self.assertEqual(result, self.ref["slow_trial"](n, words, seed, mode),
                                     (n, mode, seed))


class Windows(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.ref = probe("60n")
        cls.steps, cls.words = cls.ref["instance"]()

    def test_proof_and_learning(self):
        self.assertEqual(self.ref["check_proof"](self.steps, self.words),
                         (184, 517248, (0, 0, 0, 1, 39, 0)))
        w0 = peel.trials(self.words, oracle="ternary_full")
        self.assertEqual((w0["models"], w0["status"]), (0, "stall"))
        self.assertEqual(w0["rounds"][0]["tested"], 201)
        w1 = peel.trials(self.words, oracle="ternary_quat", b=1, learn=False)
        self.assertEqual(w1["rounds"][0]["failed"], 89)
        self.assertEqual(w1["status"], "failed")
        self.assertEqual(peel.trials(self.words, oracle="ternary_quat")["status"], "conflict")
        self.assertEqual(peel.trials(self.words, oracle="ternary_full", depth=3)["status"], "conflict")
        t = peel.oracle(self.words, [3, 9], "ternary_quat", engine="transpose")
        self.assertEqual([(p["imports"], p["reason"]) for p in t["passes"]],
                         [([-10, -8, -4, -2, 5], "again"), ([], "unsat")])

    def test_thirteen_models(self):
        seed = (1, 8)
        solver = windows.Packed(self.ref["LIVE"], self.words)
        first, second = (solver.restrict(s)[0] for s in (seed, seed+(-9,)))
        self.assertEqual(first.bit_count(), 13)
        self.assertEqual(first, second)
        self.assertEqual(solver.trace(seed),
                         [({(): {-9}}, {-9}, "again"), ({(): set()}, set(), "stable")])
        self.assertEqual(solver.cache[first], {1, 8, -9})
        self.assertEqual(solver.trace(seed+(-9,)), [({(): set()}, set(), "stable")])

    def test_every_query_of_both_windows(self):
        traces = passes = queries = singleton = 0
        variants = [self.words] + [self.words+[self.ref["neg"](g)] for g in self.ref["BLOCKS"]]
        for words in variants:
            direct = self.ref["enumerator"](words)
            for b in (0, 1):
                solvers = [windows.Packed(self.ref["LIVE"], words, "ternary_quat", b, engine)
                           for engine in (windows.ENGINES if b else ("plain", "cover"))]
                for seed in self.ref["signed"](2):
                    expected = self.ref["trace"](words, seed, b)
                    self.assertEqual(direct(seed, b), expected, (seed, b))
                    for solver in solvers:
                        self.assertEqual(solver.trace(seed), expected, (solver.engine, seed, b))
                    traces += 1
                    passes += len(expected)
                    queries += sum(len(row[0]) for row in expected)
                if b:
                    singleton += solvers[-1].stats["transposed"]
                if b and words is self.words:
                    self.assertEqual(solvers[1].stats, {"covered": 2078, "queries": 3339})
        self.assertEqual((traces, passes, queries, singleton), (2010, 2952, 17918, 16173))

    def test_support_and_transpose(self):
        solver = windows.Packed(self.ref["LIVE"], self.words, "ternary_quat", 1)
        for seed in self.ref["signed"](2):
            base = solver.restrict(seed)[0]
            cover = solver.support(base)
            self.assertLessEqual(cover.bit_count(), 2*len(solver.names))
            self.assertFalse(cover & ~base)
            for mask in solver.lit.values():
                self.assertEqual(bool(mask & cover), bool(mask & base))
        for x, bits in enumerate(solver.transpose()):
            self.assertEqual(bits, sum(1 << j for j, m in enumerate(solver.forbid) if m >> x & 1))

    def test_small_general_windows(self):
        # Include disappearing rows, empty queries, equal rows and 5 -> 4 -> 3.
        rng = Random(613)
        names = (1, 5, 9, 10, 20)
        cube = [set(p) for p in product(*[(t, -t) for t in names])]
        for i in range(40):
            words = [tuple(rng.choice((t, -t)) for t in rng.sample(names, rng.randrange(2, 6)))
                     for _ in range(12)]
            words.append(words[0])
            pins = frozenset(names[:i % 3])
            live = [j for j, w in enumerate(words) if all(-t not in pins for t in w)]
            base = [j for j in live if len(set(words[j])-pins) <= 3]
            extras = [j for j in live if len(set(words[j])-pins) == 4]
            for b in (0, 1, 2, 100):
                expected = {}
                for key in combinations(extras, min(len(extras), b)):
                    rows = base + list(key)
                    models = [p for p in cube if pins <= p and not any(set(words[j]) <= p for j in rows)]
                    expected[key] = set.intersection(*models)-pins if models else "empty"
                for engine in (("cover", "transpose") if b == 1 else ("cover",)):
                    solver = windows.Packed(names, words, "ternary_quat", b, engine)
                    self.assertEqual(solver.queries(pins), expected, (i, b, engine))

    def test_empty_beats_clash(self):
        words = [(-i,) for i in range(1, 5)] + [(1, 2, 3, 4), (1, 2, 3, 5), (1, 2, 3, -5)]
        for engine in windows.ENGINES:
            history = windows.Packed((1, 2, 3, 4, 5), words, "ternary_quat", 1, engine).trace()
            answers, gains, reason = history[0]
            self.assertEqual(reason, "unsat")
            self.assertEqual(answers[4,], "empty")
            self.assertTrue({-5, 5} <= gains)

    def test_seed_order_rechecks_every_candidate(self):
        plus = self.words+[self.ref["neg"](self.ref["BLOCKS"][0])]
        batch = [plus, plus, self.words, self.words[:-1], *paths(2)]
        fast = peel.scan(batch, traces=True)
        rows = fast["results"]
        self.assertEqual([r["status"] for r in rows[:4]], ["failed", "failed", "stall", "model"])
        self.assertEqual(rows[1]["tested"], 1)
        self.assertEqual(rows[2]["tested"], 201)
        self.assertEqual(rows[2]["traces"][0]["seed"], rows[0]["seed"])
        self.assertEqual(len({t["seed"] for t in rows[2]["traces"]}), 201)
        fixed = peel.scan(batch, reorder=False, engine="plain")
        self.assertEqual([r["status"] for r in rows], [r["status"] for r in fixed["results"]])
        for row, words in zip(rows, batch, strict=True):
            if row["status"] == "failed":
                self.assertEqual(row["reason"], peel.oracle(words, row["seed"], "ternary_full")["reason"])


if __name__ == "__main__":
    unittest.main()
