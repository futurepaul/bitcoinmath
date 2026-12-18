"""Regression checks. Run in this directory with the pinned command in the brief."""
import io
import unittest
from contextlib import redirect_stdout
from dataclasses import replace
from itertools import product
from unittest.mock import patch

import join
import probe


class Contracts(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.types, cls.cards = join.catalog()

    def pair(self, a, b):
        return join.compare(self.types, self.cards[a], self.cards[b])

    def render(self, *args):
        out = io.StringIO()
        with patch("sys.argv", ["join.py", *args]), redirect_stdout(out):
            join.main()
        return out.getvalue()

    def test_pinned_corpus(self):
        self.assertEqual(len(join.ledger()), 99)
        self.assertEqual({k for k, (_, bad) in join.ledger().items() if bad}, {"29C", "30C"})
        self.assertIn("219 records", self.render("find", "forward", "ball"))
        self.assertEqual({c.seam for c in self.cards.values()},
                         {"47I"} | {"48" + s for s in "INPQS"} |
                         {r + s for r in ("49", "50") for s in "FINSW"})
        for c in self.cards.values():
            c.check_source()

    def test_uncurated_citations(self):
        refs = list(join.citations([48, 49, 50]))
        self.assertIn(("40M", "49W", 185), refs)
        self.assertIn(("39H", "50F", 134), refs)
        self.assertIn(("49S", "50N", 3), refs)
        self.assertEqual(len(refs), 6)

    def test_use_vs_method(self):
        self.assertEqual(self.pair("47I.tree", "48S.products"), ("FIT", []))
        self.assertEqual(self.pair("48N.cuts", "49S.cuts"), ("ADAPT", []))
        self.assertEqual(self.pair("49S.filter", "50N.filter"), ("ADAPT", []))
        self.assertEqual(self.pair("49N.sweep", "50N.paths"), ("FIT", []))
        self.assertEqual(self.pair("49N.sweep", "50N.semantic")[0], "OPEN")

    def test_independent_and_unknown(self):
        self.assertIn("No indexed", self.render("match", "50W", "50F"))
        self.assertIn("No indexed", self.render("match", "48Q", "48P"))
        self.assertIn("variation?=bounded", self.render("match", "50F"))
        self.assertRaises(ValueError, self.render, "match", "50Z")
        self.assertRaises(ValueError, self.render, "ask", "volume", "two")
        self.assertRaises(ValueError, self.pair, "50N.paths", "49N.sweep")
        self.assertRaises(ValueError, self.pair, "49S.ball", "50I.sim")

    def test_retrieval_does_not_read_receipts(self):
        with patch.object(join, "receipts", side_effect=RuntimeError):
            text = self.render("match", "50N")
        self.assertEqual(len(text.splitlines()), 3)
        self.assertLess(len(text), 500)
        self.assertIn("ADAPT 49S.filter", text)
        self.assertIn("IF 50S.ball", text)
        self.assertIn("DIFF 50S.ball", text)
        self.assertIn("price=sublinear needs linear", text)
        self.assertIn("balls=large needs small", text)

    def test_log_power_order(self):
        out = self.render("ask", "volume", "two", "proof", "linear", "small", "4/21")
        self.assertIn("FIT 50S.ball", out)
        self.assertIn("DIFF 49S.ball", out)
        self.assertIn("logpower=1/12 needs >= 4/21", out)
        self.assertRaises(ValueError, self.render, "ask", "volume", "two", "proof", "linear", "small", "1/0")

    def test_hypotheses_do_not_leak(self):
        for donor in ("49S.ball", "50S.ball"):
            self.assertEqual(self.pair(donor, "50N.conditional")[0], "IF")
            self.assertEqual(self.pair(donor, "50N.benes")[0], "DIFF")
            self.assertEqual(self.pair(donor, "50N.hard")[0], "OPEN")
        self.assertIn("orientation=search needs proof",
                      self.render("ask", "volume", "two", "search", "linear", "small", "1/12"))
        self.assertIn("law=conditioned needs fair",
                      self.render("ask", "decision", "mod6", "conditioned", "eta", "logdepth"))
        self.assertEqual(self.pair("48I.tree", "50S.short")[0], "DIFF")
        self.assertEqual(self.pair("50W.one", "50I.packed")[0], "IF")
        self.assertEqual(self.pair("50W.one", "50I.raw")[0], "DIFF")
        self.assertEqual(self.pair("50W.one", "50I.full")[0], "OPEN")

    def test_stale_or_rejected_sources(self):
        for e in ("0-1:Seam", "29-34:made-up phrase", "28-5000:forward balls"):
            self.assertRaises(ValueError, replace(self.cards["49S.ball"], evidence=e).check_source)
        self.assertRaisesRegex(ValueError, "rejected",
                               replace(self.cards["49S.ball"], name="29C.ball").check_source)

    def test_no_promotion(self):
        for row in ("USED 48N.cuts 49S.cuts", "USED 49S.ball 50N.benes",
                    "USED 50S.ball 50N.conditional", "USED 50W.one 50I.packed",
                    "USED 48I.tree 48S.products", "STOP 50S.ball 50N.hard"):
            with self.subTest(row=row), self.assertRaises(ValueError):
                list(join.receipts(self.types, self.cards, [(row, "claim", "gain")]))
        digest = self.render("demo")
        self.assertEqual(len(digest.splitlines()), 10)
        self.assertIn("NONE 50F", digest)
        self.assertLess(len(digest), 1000)


class Adapters(unittest.TestCase):
    def test_all_tables(self):
        self.assertEqual(probe.verify_adapter(), 5 * 6 * 6 * 64)
        # Wrong sign destroys the mod-six result even with perfect mod-five recovery.
        original = probe.pack
        with patch.object(probe, "pack", side_effect=lambda m, c: (6,)*m + (-original(m, c)[-1],)):
            self.assertRaisesRegex(ValueError, "mismatch", probe.verify_adapter)

    def test_shared_and_signed(self):
        coefficients = [(-22, 15), (0, -1), (7, 5), (2, 12)]
        weights = probe.pack(3, coefficients)
        self.assertLessEqual(sum(map(abs, weights)), 6*3 + 15*len(coefficients))
        for bits in product(range(2), repeat=7):
            score = sum(a*b for a, b in zip(weights, bits))
            self.assertEqual(score % 5, sum(bits[:3]) % 5)
            for i, p in enumerate((2, 3)):
                direct = sum(x*c[i] for x, c in zip(bits[3:], coefficients))
                self.assertEqual(score % p, direct % p)

    def test_conditioning_mismatch(self):
        num, den = probe.one_hot(4)
        self.assertEqual((num, den), (625, 1048576))
        self.assertLess(1000*num, den)

    def test_network_by_explicit_layers(self):
        for h in range(1, 9):
            vertices = {0}
            total = 1
            flips = list(range(h)) + list(range(h-2, -1, -1))
            for step, bit in enumerate(reversed(flips), 1):
                vertices |= {v ^ (1 << bit) for v in vertices}
                total += len(vertices)
                self.assertEqual(probe.network(h, step)[2], total)
            self.assertEqual(total, (h+1)*(1 << h) - 1)


if __name__ == "__main__":
    unittest.main()
