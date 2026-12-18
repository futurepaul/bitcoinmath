"""Run locally against the original reports, including in optimized mode."""
from contextlib import redirect_stderr, redirect_stdout
from dataclasses import replace
from fractions import Fraction
from html import escape
from io import StringIO
import re
import unittest
from unittest.mock import patch

import gauge
from briefing import STEPS, briefing
from docket import ACTIVE, CHAIN, GAPS, GOALS, LANES, MIXED, TABLES
from frontier import (CAMPAIGN, FIRST_ROUND, HERE, TOOLING, Frontier, history_refs,
                      parse_bound, read, round_ranges, sources, summary)
from routes import path, preflight, witnesses
from view import render


class Replay(unittest.TestCase):
    def setUp(self):
        self.facts = read()
        self.board = Frontier.replay(self.facts)

    def cli(self, *args):
        out = StringIO()
        with redirect_stdout(out):
            gauge.main(args)
        return out.getvalue()

    def test_archived_sources_and_render(self):
        refs = sources(self.facts)
        audited = {s for s in history_refs() if int(s[:-1]) >= CAMPAIGN}
        self.assertEqual(set(refs), {f.seam for f in self.facts})
        self.assertEqual(audited, {f.seam for f in self.facts if f.round >= CAMPAIGN})
        self.assertEqual(self.cli("verify").splitlines()[0], summary(self.facts, refs))
        page = render(self.board, refs)
        self.assertEqual(page, (HERE / "index.html").read_text(encoding="utf-8"))
        self.assertEqual(page.count('<i class="hole"'), 18)
        self.assertEqual(page.count(">×</i>"), 2)
        self.assertEqual(page.count(">✓</i>"), 44)
        self.assertEqual(page.count('<article><div class="row">'), len(self.facts))
        self.assertTrue(all(rev in page for rev in refs.values()))
        for key, goal in GOALS.items():
            if goal.mode == "method":
                self.assertIn("STOP", self.cli("hunt", key))
        for f, delta in self.board.changes:
            if delta.tag == "MODEL" and GOALS[f.key].mode == "model" and f.key != "space":
                self.assertTrue(self.board.complete(f.key))

    def test_history_roster(self):
        synthetic = """
### Round 99 and Round 100
| **51A** | `abababa` | tooling |
| **57D** | `abababa` | `explore/meta-57d-tool` |
| **99S** | `abc1234` | `explore/seam-99s` |
| **100F** | `1234abcdef` | `explore/seam-100f` |
"""
        self.assertEqual(history_refs(synthetic), {"99S": "abc1234", "100F": "1234abcdef"})
        self.assertEqual(round_ranges(["44N", "45F", "48S", "99S", "100F", "100N"]),
                         "44–45 & 48 & 99–100")
        with self.assertRaisesRegex(ValueError, "100F"):
            history_refs(synthetic.replace("1234abcdef", "not-a-hash"))
        with self.assertRaisesRegex(ValueError, "duplicate"):
            history_refs(synthetic + synthetic)
        refs = history_refs()
        new = f"{self.facts[-1].round + 2}F"
        with self.assertRaisesRegex(ValueError, new):
            sources(self.facts, {**refs, new: "abcdef0"})
        last = self.facts[-1].seam
        with self.assertRaisesRegex(ValueError, last):
            sources([f for f in self.facts if f.seam != last])
        del refs[last]
        with self.assertRaisesRegex(ValueError, last):
            sources(self.facts, refs)

    def test_dynamic_frontier(self):
        # Cross a digit boundary without changing the live ledger or Git.
        extra = read("99F|7|formula|read_h|first|earlier\n"
                     "100F|8|formula|avg_inf|new|<new & reviewed>")
        self.assertEqual(Frontier.replay(extra).changes[-1][0], extra[-1])
        with patch.object(gauge, "read", return_value=extra):
            self.assertIn("100F L8", self.cli("show", "100F"))
            self.assertIn("100F L8", self.cli("--through", "100", "briefing", "F"))
            self.assertNotIn("100F", self.cli("--through", "99", "briefing", "F"))
        future = replace(extra[-1], seam=f"{self.facts[-1].round + 2}F")
        board = Frontier.replay([*self.facts, future])
        page = render(board, {f.seam: "abcdef0:path" for f, _ in board.changes})
        self.assertIn(f'<option selected>{future.seam}</option>', page)
        self.assertIn(f'<details id="round-{future.round}" open>', page)
        self.assertIn(f'Round {future.round} frontier', page)
        self.assertIn(escape(future.note), page)
        self.assertNotIn(future.note, page)

    def test_cutoffs(self):
        end = self.facts[-1].round
        for n in range(FIRST_ROUND, end + 1):
            data = self.cli("--through", str(n), "briefing", "all")
            self.assertTrue(all(int(s) <= n for s in re.findall(r"(\d+)[A-Z] L", data)))
        self.assertEqual(self.cli("briefing", "all"), self.cli("--through", str(end), "briefing", "all"))
        for n in (FIRST_ROUND - 1, end + 1):
            with self.assertRaises(SystemExit), redirect_stderr(StringIO()):
                self.cli("--through", str(n), "list")
        for command in ("verify", "render"):
            with self.assertRaisesRegex(ValueError, "full replay"):
                self.cli("--through", str(end - 1), command)

    def test_lane_coverage(self):
        keys = set()
        for lane in LANES.values():
            keys.update(lane.targets)
            keys.update(lane.walls)
            self.assertTrue(all(GOALS[k].mode == "method" for k in lane.walls))
            self.assertTrue(all(GOALS[k].mode != "method" for k in lane.targets))
        self.assertEqual(keys, GOALS.keys())
        for f in self.facts:
            if f.key in GOALS:
                lane = LANES[f.seam[-1]]
                self.assertIn(f.key, lane.targets | lane.walls)
        self.assertLessEqual(STEPS.keys(), {(f.key, f.result) for f in self.facts})

    def test_briefings(self):
        all_lanes = self.cli("briefing", "all")
        for lane, spec in LANES.items():
            result = self.cli("briefing", lane.lower())
            self.assertIn(result, all_lanes)
            self.assertLessEqual(len(result.encode("utf-8")), 1500)
            for key in spec.targets:
                status = "MODEL" if self.board.complete(key) else "OPEN"
                self.assertIn(f"{status} {key} ·", result)
                self.assertIn(GOALS[key].next, result)
            expected = {k for k in spec.walls if self.board.complete(k)}
            self.assertEqual(set(re.findall(r"^STOP (\w+)", result, re.M)), expected)
            for key in expected:
                self.assertIn(self.board.origin[key], result)
            for (target, via), warning in GAPS.items():
                if target in spec.targets and self.board.complete(via):
                    self.assertIn(f"GAP {target} via {via} · {warning}", result)
            refs = [f.seam for f in self.facts if f.seam.endswith(lane)]
            self.assertEqual(re.findall(r"^(\d+[A-Z]) L", result, re.M),
                             list(reversed(dict.fromkeys(refs)))[:3])

    def test_historical_briefing(self):
        early = briefing(Frontier.replay(self.facts, 49), "N")
        self.assertNotIn("STOP", early)
        self.assertNotIn("GAP", early)
        self.assertNotIn("branch-count", early)
        self.assertIn("OPEN sp", early)
        baseline = briefing(Frontier.replay(self.facts, TOOLING), "N")
        self.assertIn("STOP pairs", baseline)
        self.assertIn("GAP rcp via sp", baseline)
        self.assertNotIn("up_bin", baseline)
        self.assertNotIn("STOP retract_1p", self.cli("--through", "55", "briefing", "S"))

    def test_board_panels(self):
        page = (HERE / "index.html").read_text(encoding="utf-8")
        rounds = sorted({f.round for f in self.facts if f.round > TOOLING}, reverse=True)
        self.assertEqual(re.findall(r'<details id="round-(\d+)"', page), list(map(str, rounds)))
        self.assertEqual(re.findall(r'<details id="round-(\d+)" open>', page), [str(rounds[0])])
        self.assertIn(f'<option selected>{self.facts[-1].seam}</option>', page)
        self.assertEqual(re.findall(r'id="lane-(.)"', page), list(ACTIVE))
        for lane in ACTIVE:
            latest = next(f for f in reversed(self.facts) if f.seam.endswith(lane))
            self.assertIn(f'href="#s{latest.seam}"', page)
            self.assertIn(f'data-lane="{lane}"', page)
        for _, value in STEPS.values():
            self.assertIn(f">{escape(value)}</a>", page)
        recent = [(f, d) for f, d in self.board.changes if f.round > TOOLING]
        for tag, label in (("RETIRE", "retired walls"), ("MODEL", "covered models")):
            keys = {f.key for f, d in recent if d.tag == tag and self.board.complete(f.key)}
            self.assertIn(f"<strong>{len(keys)}</strong> {label}", page)
        retired = [f.key for f, d in self.board.changes if d.tag == "RETIRE"]
        self.assertCountEqual(re.findall(r"<code>STOP (\w+)</code>", page), retired)
        self.assertIn("Inspect a claim", page)
        self.assertIn('class="price"', page)
        self.assertIn('href="#s50N"', page)
        self.assertIn('href="#s44R"', page)
        self.assertTrue(set(re.findall(r'href="#([^"]+)"', page)) <= set(re.findall(r'id="([^"]+)"', page)))
        self.assertNotRegex(page, r'https?://|<script\s+src|@import')

    def test_wrong_citation(self):
        with self.assertRaisesRegex(ValueError, "anchor"):
            sources([replace(self.facts[0], lines="1"), *self.facts[1:]])


class Comparisons(unittest.TestCase):
    """The original threshold and implication examples use the pre-tooling evidence."""

    def setUp(self):
        self.facts = read()
        self.board = Frontier.replay(self.facts, TOOLING - 1)

    def tags(self, seam):
        return {f.key: d.tag for f, d in self.board.changes if f.seam == seam}

    def card(self, target, *attempts, via=None):
        return "\n".join(preflight(self.board, target, attempts, via))

    def test_corrupt_entries(self):
        entry = "45S|12|lines|2,-3|DAG|test"
        for data in (entry + "\n" + entry, entry + "\n44I|9|rank|exact|x|test",
                     "44R|203|f2-all|iff|x|test", "45S|12|newgoal|MODEL|x|test",
                     "45S|12|pairs|excluded|x|misrouted wall", entry + "|SELF-AWARDED"):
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
