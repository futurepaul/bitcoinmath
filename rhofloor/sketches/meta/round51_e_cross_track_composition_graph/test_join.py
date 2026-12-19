"""Live pin, retrieval, coverage and composition regression tests."""
import io
import unittest
from collections import Counter
from contextlib import redirect_stderr, redirect_stdout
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
        with redirect_stdout(out):
            join.main(args)
        return out.getvalue()

    def test_pinned_corpus(self):
        self.assertGreaterEqual(len(join.ledger()), 124)
        self.assertTrue({"29C", "30C"} <= {k for k, (_, bad) in join.ledger().items() if bad})
        expected = ({"47I"} | {"48" + s for s in "INPQS"} |
                    {r + s for r in ("49", "50") for s in "FINSW"} |
                    {str(r) + s for r in range(52, 57) for s in "FNSWX"})
        self.assertTrue(expected <= {c.seam for c in self.cards.values() if c.sign != "?"})
        # Independently replay every anchor against Git, including the R51 briefs.
        history = (join.ROOT / "HISTORY.md").read_text(encoding="utf-8")
        for seam in {c.seam for c in self.cards.values()}:
            tip, path, _, bad = join.report(seam)
            self.assertFalse(bad)
            if seam in ("51B", "51E"):
                self.assertIn(f"onto local `main` (`{tip}`)", history)
            else:
                self.assertRegex(history, rf"(?m)^\| \*\*{seam}\*\* \|[^|]*`{tip}`")
                self.assertIn(f"/seam_{seam.lower()}_", path)
            lines = join.git("show", f"{tip}:{path}").splitlines()
            for c in self.cards.values():
                if c.seam != seam:
                    continue
                self.assertTrue(c.check_source())
                for anchor in c.evidence.split(","):
                    span, cue = anchor.split(":", 1)
                    lo, hi = map(int, span.split("-"))
                    self.assertTrue(1 <= lo <= hi <= len(lines) and cue)
                    self.assertIn(cue, "\n".join(lines[lo-1:hi]), c.name)

    def test_audit(self):
        self.assertEqual(probe.audit_mentions(), (25, 14, 10))
        self.assertIn("in 5 records", self.render("refs", "56"))

    def test_current_and_archived_search(self):
        seen = {name for name, _ in join.corpus()}
        self.assertTrue(join.local_reports().keys() <= seen)
        self.assertTrue(join.ledger().keys() <= seen)
        self.assertTrue({"T3", "T120", "51B", "51E"} <= seen)
        self.assertIn(f"{len(seen)} records", self.render("find", "forward", "ball"))
        self.assertIn("17A@WORKTREE", self.render("find", "seam 17A"))
        self.assertIn("56X@4e635b2:L1", self.render("find", "complementary selectors"))
        self.assertIn("56N@5a24fab", self.render("find", "shatter", "pool"))
        self.assertIn("17D → 18A@WORKTREE", self.render("refs", "18"))
        self.assertIn("51B → 52N@034a7e3:L3", self.render("refs"))
        self.assertIn("52S → 53X", self.render("refs", "53"))
        self.assertNotIn("32A → 56N", self.render("refs", "56"))
        self.assertRaisesRegex(ValueError, "unknown seam", join.report, "17A")

    def test_changed_worktree_text_is_only_a_lead(self):
        name = "56X"
        current = join.local_reports()[name]
        original = join.report(name)
        join.lead_report.cache_clear()
        self.addCleanup(join.lead_report.cache_clear)
        with patch.object(type(current), "read_text", return_value="55N synthetic lead"):
            self.assertEqual(join.lead_report(name)[0], "WORKTREE")
            self.assertEqual(join.report(name), original)
            self.assertIn(("55N", name, 1), join.citations([56]))
            fake = replace(self.cards["56X.tail"], evidence="1-1:synthetic lead")
            self.assertRaisesRegex(ValueError, "bad evidence", fake.check_source)

    def test_ledger_variants_and_future_gap(self):
        extra = [
            "| **97Z** | `abcdef1234` | `explore/seam-97z` | SOUND | Reject shortcut |",
            "| **98F** | `explore/seam-98f` · `fe12345` | **Reject** |",
            "| **100X** | `explore/seam-100x` | `1234abc` | SOUND |",
        ]
        pins, briefs = join.parse_history(join.history() + extra)
        self.assertEqual(pins["97Z"], ("abcdef1234", False))
        self.assertEqual(pins["98F"], ("fe12345", True))
        self.assertEqual(pins["100X"], ("1234abc", False))
        self.assertRaisesRegex(ValueError, "ambiguous", join.parse_history, extra + extra)
        self.assertRaisesRegex(ValueError, "missing ledger pin", join.parse_history,
                               ["| **57F** | no commit | `abcdef1` |"])
        with patch.object(join, "ledger", return_value=pins), \
                patch.object(join, "sources", return_value=pins | briefs):
            report = self.render("coverage")
            self.assertRegex(report, r"R100\s+0/1\s+0/0\s+X=0/0!")
            self.assertIn("STALE", report)
            err = io.StringIO()
            with redirect_stderr(err):
                self.render("match", "56F")
            self.assertIn("100X", err.getvalue())
            self.assertIn("97Z", err.getvalue())
            self.assertNotIn("98F", err.getvalue())
            warnings = io.StringIO()
            with redirect_stderr(warnings):
                panel = self.render("bridges", "N")
            self.assertLessEqual(len((warnings.getvalue() + panel).encode()), 1200)
            warnings = io.StringIO()
            with redirect_stderr(warnings):
                panel = self.render("intel", "X")
            self.assertIn("100X", warnings.getvalue())
            self.assertLessEqual(len((warnings.getvalue() + panel).encode()), 1200)

    def test_coverage_accounting(self):
        coverage = self.render("coverage")
        notes = list(join.receipts(self.types, self.cards, join.rows("receipts.txt")))
        counts = Counter(c.seam for c in self.cards.values())
        incoming = Counter(n.request.seam for n in notes)
        for r in {join.number(s) for s in join.ledger()}:
            line = next(x for x in coverage.splitlines() if x.startswith(f"R{r} "))
            names = [s for s in join.ledger() if join.number(s) == r]
            self.assertEqual(line.split()[2], f"{sum(counts[s] for s in names)}/"
                                              f"{sum(incoming[s] for s in names)}")
            for s in names:
                self.assertIn(f"{s[-1]}={counts[s]}/{incoming[s]}", line)
            if r in range(52, 57):
                self.assertIn("5/5", line)
                self.assertNotIn("!", line)
        for lane in "FNSWX":
            n = sum(c.seam[-1] == lane for c in self.cards.values())
            m = sum(row.request.seam[-1] == lane for row in notes)
            self.assertIn(f"{lane}  {n} cards  {m} receipts", coverage)
        incomplete = {k: c for k, c in self.cards.items() if c.seam != "52F" or c.sign == "?"}
        self.assertIn("52F", join.warning(incomplete))

    def test_lane_panels_and_round_56(self):
        for lane, trial in zip("FNSWX", ("56N.complete", "56F.codes", "56F.mean",
                                         "56S.local", "56F.blocks")):
            out = self.render("bridges", lane.lower())
            self.assertLessEqual(len(out.encode()), 1200)
            self.assertRegex(out, r"(?m)^TRY  \d+[A-Z]\.")
            self.assertRegex(out, r"(?m)^STOP \d+[A-Z]\.")
            self.assertRegex(out, r"(?m)^(USED|PORT) \d+[A-Z]\.")
            match = self.render("match", "56" + lane)
            self.assertLessEqual(len(match.splitlines()), 3)
            self.assertIn("56" + lane + ".", match)
            self.assertIn(trial, match)
        self.assertIn("FIT 56F.sauer → 56N.total", self.render("bridges", "N"))
        self.assertRaisesRegex(ValueError, "unknown lane", self.render, "bridges", "XX")
        self.assertIn("No indexed", self.render("bridges", "Q"))

    def test_complete_ledger_through_round_60(self):
        expected = {f"{r}{lane}" for r in (58, 59, 60) for lane in "FNSWX"}
        self.assertTrue(expected <= {c.seam for c in self.cards.values() if c.sign == "+"})
        self.assertFalse(join.missing(self.cards))
        self.assertFalse(join.warning(self.cards))
        output = self.render("coverage")
        self.assertIn("0 missing seams", output)
        self.assertNotIn("STALE", output)
        for r in (58, 59, 60):
            self.assertRegex(output, rf"(?m)^R{r}\s+5/5\s")
        without = {k: c for k, c in self.cards.items() if c.seam != "60X" or c.sign == "?"}
        self.assertEqual(join.missing(without), {"60X"})
        self.assertIn("60X", join.warning(without))

    def test_pinned_transfers_and_scope(self):
        notes = list(join.receipts(self.types, self.cards, join.rows("receipts.txt")))
        with patch.object(join, "lead_report", side_effect=RuntimeError):
            self.assertEqual(probe.audit_transfers(notes), 9)
        with self.assertRaisesRegex(ValueError, "56X"):
            probe.audit_transfers([n for n in notes if n.request.name != "58F.tail"])
        recent = [n for n in notes if join.number(n.request.seam) in (58, 59, 60)]
        routes = {(n.donor.name, n.request.name): n.tag for n in recent}
        self.assertEqual(routes["56F.edge", "58W.edge"], "USED")
        self.assertEqual(routes["56N.complete", "58F.partial"], "USED")
        self.assertEqual(routes["56W.split", "58X.private"], "PORT")
        self.assertEqual(routes["56F.codes", "58N.names"], "STOP")
        self.assertEqual(routes["56F.blocks", "58X.pairs"], "STOP")
        self.assertEqual(routes["56F.mean", "58S.petals"], "STOP")
        for n in recent:
            if n.tag != "TRY":
                self.assertEqual(join.number(n.request.seam), 58)
            if n.tag != "USED":
                head = f"USED {n.donor.name} {n.request.name}"
                with self.subTest(head=head), self.assertRaises(ValueError):
                    list(join.receipts(self.types, self.cards, [(head, n.bridge, n.effect)]))

    def test_intel_direction_and_premises(self):
        notes = list(join.receipts(self.types, self.cards, join.rows("receipts.txt")))
        for lane in "FNSWX":
            with self.subTest(lane=lane):
                out = self.render("intel", lane.lower())
                self.assertLessEqual(len(out.encode()), 1200)
                self.assertRegex(out, r"(?m)^(USED|PORT) ")
                self.assertRegex(out, r"(?m)^STOP ")
                self.assertNotRegex(out, r"(?m)^(FIT|ADAPT) ")
                lane_tries = [n for n in notes if n.tag == "TRY" and n.request.seam[-1] == lane]
                newest = max(join.number(n.request.seam) for n in lane_tries)
                self.assertNotRegex(out, rf"(?m)^TRY  (?!{newest})")
                for line in out.splitlines()[1:]:
                    tag, donor, arrow, receiver = line.split()[:4]
                    self.assertEqual(arrow, "→")
                    a, b = self.cards[donor].seam[-1], self.cards[receiver].seam[-1]
                    self.assertNotEqual(a, b)
                    self.assertIn(lane, (a, b))
                    if tag != "STOP":
                        self.assertEqual(b, lane)
                for n in lane_tries:
                    if join.number(n.request.seam) == newest:
                        self.assertIn(n.line(True), out)
                        self.assertIn("[needs ", out)
        self.assertIn("[needs ", self.render("intel", "X"))
        self.assertIn("[needs ", self.render("intel", "S"))
        self.assertIn("No indexed", self.render("intel", "Q"))
        self.assertRaisesRegex(ValueError, "unknown lane", self.render, "intel", "NS")

    def test_scaffold_round_trip(self):
        records = list(join.rows("cards.txt"))
        for r, lane in product((58, 59, 60), "FNSWX"):
            seam = f"{r}{lane}"
            tip, path, _, _ = join.report(seam)
            with self.subTest(seam=seam), patch.object(join, "lead_report", side_effect=RuntimeError):
                block = self.render("scaffold", seam.lower())
                self.assertIn(f"{seam}@{tip}:{path}", block)
                self.assertIn("HISTORY.md L", block)
                self.assertNotIn("WORKTREE", block)
                extra = [[part.strip() for part in line.split("|")] for line in block.splitlines() if not line.startswith("#")]
                self.assertTrue(extra)
                with patch.object(join, "rows", return_value=records + extra):
                    _, cards = join.catalog()
                for key in cards.keys() - self.cards.keys():
                    c = cards[key]
                    self.assertEqual((c.seam, c.sign, c.kind), (seam, "?", "draft"))
                    self.assertTrue(c.check_source())
                self.assertIn(seam, join.missing({k: c for k, c in cards.items() if c.kind == "draft"}))

    def test_scaffold_future_report_delimiters_and_rejection(self):
        future = "| **101X** | `c0ffee0` | `explore/seam-101x` | SOUND | A new result |"
        lines = ["# New result", "", "* With |A|, |B| fixed,", "  the bound holds.", "* Another claim."]
        history = join.history() + [future]
        pins, _ = join.parse_history(history)
        with patch.object(join, "ledger", return_value=pins), patch.object(join, "history", return_value=history), \
                patch.object(join, "report", return_value=("c0ffee0", "SEAM_REPORT.md", lines, False)):
            out = io.StringIO()
            with redirect_stdout(out):
                join.scaffold("101X", self.cards)
            block = out.getvalue()
            self.assertIn("A new result", block)
            self.assertIn("3-4:", block)
            rows = [line.split("|") for line in block.splitlines() if not line.startswith("#")]
            self.assertEqual([len(r) for r in rows], [3, 3])
            bogus = ["101X.fake +draft assumed proved", "3-4:fixed", "unreviewed"]
            with patch.object(join, "rows", return_value=list(join.rows("cards.txt")) + [bogus]):
                self.assertRaisesRegex(ValueError, "unreviewed draft", join.catalog)
        for seam in ("29C", "30C", "51B", "17A", "unknown"):
            with self.subTest(seam=seam), self.assertRaises(ValueError):
                self.render("scaffold", seam)

    def test_bridge_premises(self):
        self.assertEqual(self.pair("51B.peel", "52N.peel"), ("FIT", []))
        self.assertEqual(self.pair("51B.peel", "52N.stall")[0], "DIFF")
        self.assertEqual(self.pair("55N.wedge", "56N.triple"), ("DIFF", ["signs=three needs two"]))
        self.assertEqual(self.pair("56F.codes", "56N.codes"), ("IF", []))
        self.assertEqual(self.pair("56N.complete", "56F.partial"), ("OPEN", ["stars?=optional"]))
        self.assertIn("basis?=demorgan", self.render("match", "56X.tail"))
        self.assertIn("band=full needs small", self.render("match", "56W", "55W"))
        self.assertIn("side=closed needs open", self.render("match", "56S", "55S"))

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
                    "USED 48I.tree 48S.products", "STOP 50S.ball 50N.hard",
                    "USED 56F.sauer 56N.total", "USED 56F.codes 56N.codes",
                    "TRY 56F.sauer 56N.total", "STOP 56N.complete 56F.partial",
                    "USED 55S.queue 56S.closed", "USED 55X.array 56X.square"):
            with self.subTest(row=row), self.assertRaises(ValueError):
                list(join.receipts(self.types, self.cards, [(row, "claim", "gain")]))
        digest = self.render("demo")
        self.assertIn(f"{len(self.cards)} cards verified", digest)
        self.assertIn("USED 51B → 52N", digest)
        self.assertIn("TRY  56N → 56F", digest)
        self.assertNotIn("USED 56F → 56N", digest)
        duplicate = [next(join.rows("receipts.txt"))] * 2
        with self.assertRaisesRegex(ValueError, "invalid receipt"):
            list(join.receipts(self.types, self.cards, duplicate))

    def test_reject_edited_anchor_under_optimization(self):
        c = self.cards["56X.tail"]
        for evidence in ("234-227:degree", "227-234:", "227-234:fourier", "227-234:Fourier,240-240:xxyy"):
            self.assertRaisesRegex(ValueError, "bad evidence", replace(c, evidence=evidence).check_source)

    def test_graph_probe(self):
        count, anchors, width = probe.verify_graph()
        self.assertEqual(count, len(self.cards))
        self.assertGreater(anchors, count)
        self.assertLessEqual(width, 1200)


class Adapters(unittest.TestCase):
    def test_partial_vs_total(self):
        self.assertEqual(probe.verify_halving(), 1024)
        self.assertEqual(probe.potential(["**"]), 1)
        self.assertEqual(probe.potential(["**", "*1", "0*"]), 1)
        self.assertEqual(probe.verify_cycle(), 6)

    def test_filter_domain(self):
        self.assertEqual(probe.verify_kernel(), 1548)
        self.assertRaises(ValueError, probe.edge_kernel, 0, 1)
        with patch.object(probe, "edge_kernel", return_value=1):
            self.assertRaisesRegex(ValueError, "inequality", probe.verify_kernel)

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
