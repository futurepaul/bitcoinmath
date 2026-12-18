"""Run locally against the original reports, including in optimized mode."""
from dataclasses import replace
from fractions import Fraction
import unittest

from docket import CHAIN, MIXED, TABLES
from frontier import Frontier, HERE, parse_bound, read, sources
from routes import path, preflight, witnesses
from view import render


class Replay(unittest.TestCase):
    def setUp(self):
        self.facts = read()
        self.board = Frontier.replay(self.facts)

    def tags(self, seam):
        return {f.key: d.tag for f, d in self.board.changes if f.seam == seam}

    def card(self, target, *attempts, via=None):
        return "\n".join(preflight(self.board, target, attempts, via))

    def test_archived_sources_and_render(self):
        refs = sources(self.facts)
        self.assertEqual(len(refs), 62)
        self.assertEqual(len(self.facts), 138)
        page = render(self.board, refs)
        self.assertEqual(page, (HERE / "index.html").read_text(encoding="utf-8"))
        self.assertEqual(page.count('<i class="hole"'), 18)
        self.assertEqual(page.count(">×</i>"), 2)
        self.assertEqual(page.count(">✓</i>"), 44)
        self.assertEqual(page.count('<article><div class="row">'), 138)
        self.assertTrue(all(rev in page for rev in refs.values()))
        for covered in ("frege", "frege_dag", "frege_replay", "univ", "univ_gt_half", "univ_3fifths", "ips", "iso_deg_d"):
            self.assertTrue(self.board.complete(covered))
        for stop_key in ("window", "up_bin", "cut_pin", "rank3",
                         "quad_aff", "scc_trial", "davenport", "short_blk", "all_move",
                         "part_cnt", "trial6", "local_adv", "coset_rep", "real_rank",
                         "w3_pair", "local_asm", "chain_rel", "sr_split", "aff_proj",
                         "branch_cnt", "trial_d3", "retract_1p", "l2_rank_d3"):
            self.assertIn("STOP", self.card(stop_key))

    def test_wrong_citation(self):
        with self.assertRaisesRegex(ValueError, "anchor"):
            sources([replace(self.facts[0], lines="1"), *self.facts[1:]])

    def test_corrupt_entries(self):
        entry = "45S|12|lines|2,-3|DAG|test"
        for data in (entry + "\n" + entry, entry + "\n44I|9|rank|exact|x|test",
                     "44R|203|f2-all|iff|x|test", "45S|12|newgoal|MODEL|x|test",
                     entry + "|SELF-AWARDED"):
            with self.assertRaises(ValueError):
                read(data)

    def test_coverage_against_independent_inclusion(self):
        nested = set()
        for t in TABLES:
            a, b = ({j for j in range(3) if t[j][i] == "1"} for i in range(2))
            if a <= b or b <= a:
                nested.add(t)
        self.assertEqual(nested, CHAIN)
        self.assertEqual((len(CHAIN), len(MIXED)), (46, 18))
        self.assertIn("18 tables", witnesses()["marginals"])
        self.assertIn("3 pairs", witnesses()["pairs"])

    def test_dependency_does_not_change_coverage(self):
        before = Frontier.replay(self.facts, 49)
        self.assertEqual(before.cover["ip"] & TABLES, CHAIN)
        self.assertEqual(self.board.cover["ip"] & TABLES, CHAIN)
        self.assertIn("CQW", before.state("ip"))
        self.assertIn("geometry", self.board.state("ip"))
        self.assertEqual([d.tag for f, d in self.board.changes if f.seam == "50I"],
                         ["INPUT", "SCOPE"])
        self.assertEqual(self.tags("48I"), {"ip": "REPEAT", "rank": "MODEL"})
        self.assertEqual(self.tags("49I"), {"ip": "SCOPE", "eq": "MODEL"})
        self.assertEqual(self.board.step("ip", "chain.geometry").tag, "REPEAT")
        self.assertEqual(self.board.step("ip", "chain.cqw").tag, "REPEAT")

    def test_superset_dedup(self):
        self.assertEqual(self.board.step("ip", "all").tag, "MODEL")
        self.assertEqual(self.board.step("ip", "mixed").tag, "REPEAT")
        self.assertTrue(self.board.complete("ip"))
        self.assertEqual(self.board.step("space", "Bv").tag, "REPEAT")
        self.assertEqual(self.board.state("space"), "Bu/v")

    def test_different_resources(self):
        self.assertEqual(self.tags("46S"), {"lines": "PRICE", "nodes": "MODEL"})
        self.assertEqual(self.tags("50S"), {"lines": "PRICE", "nodes": "PRICE", "keys": "RETIRE"})
        self.assertTrue(self.board.complete("nodes"))
        self.assertFalse(self.board.complete("lines"))
        self.assertIn("GAP", self.card("lines", via="nodes"))

    def test_strict_crossing(self):
        self.assertEqual(self.board.best["lines"], (2, -Fraction(38, 21)))
        self.assertEqual(self.board.step("lines", "2,-76/42").tag, "REPEAT")
        self.assertEqual(self.board.step("lines", "2,0").tag, "PRICE")
        self.assertFalse(self.board.complete("lines"))
        self.assertEqual(self.board.step("lines", "2,1/99").tag, "MODEL")
        self.assertTrue(self.board.complete("lines"))
        self.assertEqual(self.board.step("lines", "3,-50").tag, "PRICE")
        self.assertEqual(self.board.step("lines", "2,90").tag, "REPEAT")

    def test_bad_bounds_and_unknown(self):
        for value in ("2,0/0", "NaN", "3.0,1", "2,1/0", "2^3", "MODEL"):
            with self.assertRaises(ValueError):
                parse_bound(value)
        for target, result in (("ip", "64!"), ("invented", "all")):
            with self.assertRaises(ValueError):
                self.card(target, result)
        self.assertIn("UNKNOWN", self.card("ip", via="invented"))

    def test_separation_direction(self):
        edges = self.board.edges
        self.assertTrue(path(edges, "f2-all", "clay"))
        self.assertFalse(path(edges, "nonuniform", "f2-all"))
        self.assertTrue(path(edges, "nonuniform", "f1"))
        self.assertFalse(path(edges, "clay", "f1"))
        self.assertIn("one way", self.card("f2-all"))
        self.assertIn("↔", self.card("f1"))
        self.assertIn("HOLD", self.card("neg", "all"))
        self.assertIn("UNKNOWN", self.card("f2-dense"))
        self.assertIn("CONDITIONAL", self.card("natural"))
        self.assertNotIn("HARD", self.card("natural"))

    def test_withheld_evidence_disables_stop(self):
        self.board = Frontier.replay(self.facts, 43)
        self.assertIn("UNKNOWN", self.card("f2-all"))
        self.assertIn("UNKNOWN", self.card("rcp", via="pairs"))
        self.assertNotIn("HARD", self.card("neg"))

    def test_stored_vs_semantic(self):
        self.assertEqual(self.tags("50N"), {"sp": "MODEL", "rcp": "SCOPE", "pairs": "RETIRE"})
        self.assertIn("BANKED", self.card("sp"))
        self.assertIn("OPEN", self.card("rcp"))
        self.assertIn("STOP", self.card("rcp", via="pairs"))
        self.assertIn("GAP", self.card("rcp", via="sp"))
        self.assertIn("GAP", self.card("ip", via="eq"))
        self.assertIn("STOP", self.card("ip", via="marginals"))

    def test_attempts_cannot_accept_themselves(self):
        before = self.board.state("ip")
        self.assertIn("RETEST ONCE", self.card("ip", "rank"))
        self.assertIn("PIVOT", self.card("ip", "tradeoff", "rank", "all"))
        self.assertIn("PIVOT", self.card("lines", "2,-1", "2,0"))
        self.assertIn("REVIEW", self.card("ip", "mixed"))
        self.assertEqual(self.board.state("ip"), before)
        self.assertIn("REVIEW", self.card("lines", "5/2,-2"))
        self.assertFalse(self.board.complete("lines"))

    def test_known_walls_and_short_cards(self):
        for key in ("oracle", "php", "growth", "sink", "keys", "measure", "mod3", "a5"):
            self.assertIn("STOP", self.card(key))
        for card in (self.card("ip", "rank", "equality"), self.card("rcp", via="pairs"),
                     self.card("neg"), self.card("f2-all"), self.card("lines", "2,-1", "2,0")):
            self.assertLess(len(card), 420)


if __name__ == "__main__":
    unittest.main()
