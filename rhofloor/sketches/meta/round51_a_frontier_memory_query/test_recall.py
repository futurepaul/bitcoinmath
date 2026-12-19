"""Offline contract tests plus a separate opt-in check of public adapters."""
import os
import sqlite3
import subprocess
import sys
import time
import unittest
from argparse import Namespace
from unittest.mock import patch

import recall as r
import sources as s

LIVE = "--live" in sys.argv
if LIVE:
    sys.argv.remove("--live")


def memory(test):
    db = sqlite3.connect(":memory:")
    test.addCleanup(db.close)
    r.outside(db)
    return db


def sample(v, work="2612.00001"):
    return (work, "2026-12-18", f"https://arxiv.org/abs/{work}v{v}",
            f"Title {v}", "text")


class FeedTests(unittest.TestCase):
    def test_catalog_and_loss_guard(self):
        text = ("2 manuscripts covering 1 result families\n**301. A.**\n"
                "&emsp;[One](preprints/A-December-1-2026/paper.pdf)\nbody</td>\n"
                "&emsp;[Two](preprints/A-December-1-2026/paper2.pdf) — note\ntwo</td>")
        rows = list(s.catalog(text, "abc"))
        self.assertEqual([x[3] for x in rows], ["F301 One", "F301 Two"])
        with self.assertRaises(ValueError):
            list(s.catalog(text.split("&emsp;[Two]")[0], "abc"))
        db = memory(self)
        r.publish(db, "openai", "abc", rows, 1)
        with self.assertRaises(ValueError):
            r.publish(db, "openai", "def", rows[:1], 2)
        self.assertEqual(len(r.retrieve(db, ["F301".lower()])), 2)

    def test_rolling_replacement_and_rollback(self):
        db = memory(self)
        self.assertEqual(r.publish(db, "ax.CC", "rolling", [sample(1)], 1), (1, 0))
        self.assertEqual(r.publish(db, "ax.CC", "rolling", [sample(1)], 2), (0, 0))
        self.assertEqual(r.publish(db, "ax.CC", "rolling", [sample(2)], 3), (1, 0))
        with self.assertRaises(ValueError):
            r.publish(db, "ax.CC", "rolling", [sample(1)], 4)
        r.publish(db, "ax.CC", "rolling", [sample(1, "2612.00002")], 5)
        self.assertEqual(len(r.retrieve(db, ["title"])), 2)
        self.assertTrue(r.retrieve(db, ["title", "2"])[0][3].endswith("v2"))
        self.assertIn("stale", r.health(db))

    def test_partial_failure_keeps_last_good(self):
        db = memory(self)
        r.publish(db, "ax.CC", "rolling", [sample(1)], int(time.time()))
        with patch.object(s, "FEEDS", ("ax.CC",)), patch.object(s, "fetch", side_effect=OSError("offline")):
            self.assertEqual(r.sync(db)[1], 1)
            self.assertIn("FAILED", r.health(db))
        self.assertEqual(len(r.retrieve(db, ["title"])), 1)
        with patch.object(r, "add", side_effect=sqlite3.OperationalError()):
            with self.assertRaises(sqlite3.OperationalError):
                r.publish(db, "ax.CC", "rolling", [sample(2)], 2)
        self.assertTrue(r.retrieve(db, ["title"])[0][3].endswith("v1"))

    def test_rss_version_and_namespace(self):
        def feed(link, desc):
            return ("<rss><channel><item><title>Test</title>"
                    "<pubDate>Fri, 18 Dec 2026 14:18:51 GMT</pubDate>"
                    f"<link>{link}</link><description>{desc}</description></item></channel></rss>")
        ax = list(s.rss(feed("https://arxiv.org/abs/2612.01234",
                             "arXiv:2612.01234v2 Announce Type: replace"), True))
        hx = list(s.rss(feed("https://hexagonmath.org/2612.01234v1", "math"), False))
        db = memory(self)
        r.publish(db, "ax.CC", "rolling", ax, 1)
        r.publish(db, "hex.CC", "rolling", hx, 1)
        self.assertEqual(len(r.retrieve(db, ["test"])), 2)
        self.assertTrue(ax[0][2].endswith("v2"))
        with self.assertRaises(ValueError):
            list(s.rss(feed("https://arxiv.org/abs/2612.01234", "missing version"), True))

    def test_deepmind_removal_wins(self):
        def event(mode):
            return {"sha": "abc", "commit": {"committer": {"date": "2026-12-11"},
                    "message": mode + " (1):\n- arXiv:2601.00111 [cs.CC] — A — B"}}
        self.assertEqual(list(s.changes([event("Removed"), event("Added")])), [])
        self.assertIn("/arxiv/2601.00111/", list(s.changes([event("Added")]))[0][2])

    def test_calendar_page_does_not_starve_small_feed(self):
        db = memory(self)
        day = int(time.time())
        r.publish(db, "ax.CO", "rolling", [sample(1, str(n)) for n in range(100)], day)
        r.publish(db, "ax.CC", "rolling", [sample(2)], day)
        self.assertEqual(len(r.choose(r.retrieve(db, [], recent=True), 4, True)), 2)

    def test_bundled_citations_are_offline_and_namespaced(self):
        db = memory(self)
        with patch.object(s, "get", side_effect=AssertionError):
            r.seed_citations(db)
            initial = db.total_changes
            r.seed_citations(db)
            self.assertEqual(initial, db.total_changes)
            for ident in ("TR26-039", "TR26-127", "TR26-167", "TR26-208", "TR26-348",
                          "2612.29353", "2612.02958", "2612.03796", "2609.28839v2",
                          "2612.01917", "2612.03715", "2611.36230", "2612.16305v1", "2612.22767v1"):
                hits = r.find(None, db, ident, "outside", None)[0]
                self.assertTrue(any(ident in row[4] for row in hits), ident)
            for number in ("2612.02958", "2612.03796"):
                rows = r.retrieve(db, r.terms(number))
                self.assertEqual([x[3] for x in rows], ["https://hexagonmath.org/" + number + "v1"])
            dated = r.retrieve(db, [], recent=True, since="2026-12-18")
            self.assertFalse(any("TR26-348" in x[4] for x in dated))
            self.assertTrue(any("2612.29353" in x[4] for x in dated))
            self.assertEqual(r.terms("2612.29353v1"), r.terms("2612.29353"))
            row = ("2612.29353", "2026-12-18", "https://arxiv.org/abs/2612.29353v1",
                   "Same work", "arXiv:2612.29353v1")
            r.publish(db, "ax.CC", "rolling", [row], 1)
            self.assertEqual(len(r.leads(db, r.terms("2612.29353"))), 1)
            for term, work in (("Anqi Li multiplicative codes", "2612.16305v1"),
                               ("Mossel PSPACE Lean", "2612.22767v1")):
                hits = r.find(None, db, term, "outside", None)[0]
                self.assertEqual([row[3] for row in hits], ["https://arxiv.org/abs/" + work])

    def test_cross_filters_source_before_ranking(self):
        db = memory(self)
        for i in range(100):
            r.add(db, "PAPER", "60N H10", f"old:report:{i}", "60F", "needle")
        r.add(db, "PAPER", "60F H1", "abcdef0:report:3", "60N", "needle countermodel")
        r.add(db, "UNREVIEWED", "60W", "bad:report:4", "60S", "needle")
        r.add(db, "PAPER", "60X H2", "abcdef0:report:5", "Other", "needle mechanism")
        with patch.object(subprocess, "check_output", return_value="STOP needle · test · 60N L1"):
            out = r.cross(db, "N", "needle", 1200)
            self.assertIn("PAPER 60F", out)
            self.assertIn("PAPER 60X", out)
            self.assertNotIn("PAPER 60N", out)
            self.assertNotIn("60N L1", out)
            self.assertNotIn("UNREVIEWED", out)
        with patch.object(subprocess, "check_output", side_effect=OSError):
            self.assertIn("PAPER 60F", r.cross(db, "N", "needle", 480))


class LocalTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        r.CACHE.mkdir(exist_ok=True)
        cls.db = sqlite3.connect(r.CACHE / "index.db")
        cls.addClassCleanup(cls.db.close)
        r.setup(cls.db)
        cls.stats = r.local(cls.db)

    def ask(self, q):
        return r.find(self.db, None, q, "local", None)[0]

    def cli(self, *args):
        # Use the suite's optimization level, including for CLI subprocesses.
        mode = ["-O"] if sys.flags.optimize else []
        return subprocess.check_output([sys.executable, *mode, "-B", "-W", "error",
                                        str(r.HERE / "recall.py"), *args])

    def test_report_scope_and_actual_ranges(self):
        for q in ("56F three-fifths", "56F three-fifths universal composition"):
            with self.subTest(q=q):
                out = self.cli("ask", q)
                self.assertLessEqual(len(out), 1200)
                self.assertIn(b"LEDGER", out)
                self.assertIn(b"SOUND WITH MINOR FIXES", out)
                self.assertIn(b"PAPER 56F", out)
                self.assertIn(b"e2e35e1a:L14-25", out)
                self.assertIn(b"\\tfrac35", out)
                self.assertEqual(out, self.cli("query", q))
                papers = [x for x in self.ask(q) if x[1] == "PAPER"]
                self.assertTrue(all(x[2].startswith("56F ") for x in papers))
                for row in papers:
                    sha, path, span = row[3].split(":")
                    first, last = map(int, span.split("-"))
                    original = r.git("show", sha + ":" + path).splitlines()[first-1:last]
                    self.assertEqual(r.clean(" ".join(original)), row[5])
        rows = self.ask("56S pair-drop sampler")
        self.assertTrue(any(x[1] == "LEDGER" and "| **56S**" in x[5] for x in rows))
        self.assertTrue(any(x[1] == "PAPER" and x[2].startswith("56S ")
                            and "Sampling and stars" in x[4] and "generator" in x[5]
                            for x in rows))

    def test_inherited_metadata_and_scoping_before_limit(self):
        db = memory(self)
        for i in range(110):
            r.add(db, "PAPER", "99W", f"other:path:{i}", "56S", "needle")
        r.paragraphs(db, r.REPORT + "56s_something/SEAM_REPORT.md", "abcdef0",
                     "# Title\n## Parent\n### Child\n\n* A needle\n  on two lines.\n"
                     "## Sibling\n\nUnrelated paragraph.", "PAPER", "56S H10")
        r.paragraphs(db, r.REPORT + "56f_something/SEAM_REPORT.md", "000abcd",
                     "# Title\n## Parent\n### Child\n\nS needle", "PAPER", "56F H11")
        hit = r.retrieve(db, r.terms("round 56 lane S parent child needle"))
        self.assertEqual(len(hit), 1)
        self.assertTrue(hit[0][3].endswith(":5-6"))
        self.assertFalse(r.retrieve(db, ["child", "unrelated"]))
        self.assertEqual(r.find(db, None, "56S needle", "local", None)[0][0][0], hit[0][0])
        self.assertFalse(r.find(db, None, "88S needle", "local", None)[0])

    def test_missing_handles_use_exact_bundled_edition(self):
        ext = memory(self)
        with patch.object(s, "get", side_effect=AssertionError):
            for handle, work in s.CITED_HANDLES.items():
                out, code = r.command(Namespace(cmd="show", id=handle), self.db, ext)
                self.assertEqual(code, 0)
                self.assertIn("bundled version citation", out)
                self.assertIn(work, out)
            self.assertEqual(r.command(Namespace(cmd="show", id="absent"), self.db, ext)[1], 1)

    def test_predecessor_queries(self):
        # Literal ask arguments recovered from the ten round 55–56 starts.
        for q in ("54X cubic phase inequality 3-CNF", "54S replay Frege Res(MOD_6)",
                  "54N separator reuse Horton-Strahler matching charge",
                  "54F Walsh tilt arcsine dense masks", "54W real rank depth-3 TC0",
                  "55F Reichardt empirical pool forbidden set B2",
                  "55X paired punctures witness secrecy De Morgan",
                  "55S proportional quotas simultaneous deaths Res(MOD_6)",
                  "55N entrance union conditional matching tree", "55W certified margins real rank mod-6"):
            with self.subTest(q=q):
                rows = self.ask(q)
                self.assertTrue(any(x[1] == "PAPER" and x[2].startswith(q[:3] + " ") for x in rows))
                self.assertTrue(any(x[1] == "LEDGER" and x[5].startswith("| **" + q[:3] + "**")
                                    for x in rows))
                self.assertTrue(any(x[1] == "AUDIT" and x[2].startswith(q[:3]) for x in rows))
        ext = memory(self)
        r.seed_citations(ext)
        via = r.find(self.db, ext, "56F three-fifths", None, "TR26-348")[0]
        self.assertIn("LEAD", [x[1] for x in via])
        self.assertIn("PAPER", [x[1] for x in via])

    def test_referee_coverage_and_commit_guard(self):
        history = r.git("show", "main:HISTORY.md")
        ledger = {sid: (sha, line) for sid, sha, _, line in r.ledger(history).values()}
        expected = {sid for sid in ledger if int(sid[:-1]) >= 52}
        records = [a for _, a in r.read_audits()]
        self.assertGreaterEqual(len(records), 25)
        self.assertEqual({a["seam"] for a in records}, expected)
        self.assertEqual([sum(len(a[k]) for a in records if int(a["seam"][:-1]) <= 56)
                          for k in ("P2", "P3")], [39, 75])
        for a in records:
            sid = a["seam"]
            sha, line = ledger[sid]
            self.assertEqual(r.git("rev-parse", sha).strip(), a["commit"])
            _, _, p2, p3 = map(int, a["tally"].split("/"))
            self.assertEqual((len(a["P2"]), len(a["P3"])), (p2, p3), sid)
            for key in ("verdict", "tally"):
                self.assertIn(a[key], history.splitlines()[line-1])
            for k in ("P2", "P3"):
                hits = [x for x in self.ask(f"{sid} {k}") if x[1] == "AUDIT"]
                self.assertEqual(len(hits), int(bool(a[k])), sid)
                if hits:
                    self.assertEqual(hits[0][2], f"{sid} {k}")
                    self.assertEqual(hits[0][5].split(" | "), a[k])
            self.assertTrue(a["probe_notes"])
        db = memory(self)
        self.assertEqual(r.index_audits(db, {"test": ("56F", "deadbee", False, 1)}), 0)
        self.assertFalse(r.retrieve(db, ["56f"]))

    def test_referee_findings_in_output(self):
        out = self.cli("ask", "56S P2").decode()
        self.assertIn("AUDIT 56S P2", out.splitlines()[1])
        self.assertIn("distinct nonempty", out)
        self.assertIn("shift-normalized", out)
        self.assertNotIn("AUDIT 56S P3", out)
        out = self.cli("ask", "56F audit").decode()
        self.assertIn("AUDIT 56F P2", out.splitlines()[1])
        for key in ("340.5", "Transfer price", "alternating index", "AUDIT 56F P3"):
            self.assertIn(key, out)
        uid = out.splitlines()[1].split()[0]
        expanded = self.cli("show", uid).decode()
        self.assertIn("referee_ledger.tsv:", expanded)
        self.assertIn("0/0/3/5", expanded)
        self.assertIn("asymmetric kernels", expanded)
        self.assertIn("AUDIT 55F", self.cli("ask", "ref_seam55f", "--only", "warnings").decode())
        self.assertIn("AUDIT 56S PROBE", self.cli("ask", "56S probe mutations").decode())

    def test_lane_cli_and_freshness(self):
        base = r.git("rev-parse", "main").strip()
        reviews = r.ledger(r.git("show", base + ":HISTORY.md"))
        dashboard = self.cli("lane", "all")
        self.assertLessEqual(len(dashboard), 1500)
        self.assertIn(base[:9], dashboard.decode())
        for lane in r.LANES:
            start = time.monotonic()
            raw = self.cli("lane", lane.lower())
            self.assertLess(time.monotonic() - start, 1.0)
            self.assertLessEqual(len(raw), 1500)
            text = raw.decode()
            self.assertIn(base[:9], text)
            latest = sorted((v for v in reviews.values() if v[0].endswith(lane)),
                            key=lambda x: int(x[0][:-1]), reverse=True)[:3]
            self.assertIn(latest[0][0], dashboard.decode())
            for sid, sha, _, line in latest:
                self.assertIn(f"{sid} {sha[:12]} H{line}", text)
            for token in ("Walls", "P2", "Search", "SEAM_REPORT.md", "probe_seam"):
                self.assertIn(token, text)
            self.assertEqual(raw, self.cli("--bytes", "2400", "lane", lane))
        self.assertLessEqual(len(self.cli("--bytes", "480", "lane", "W")), 480)
        hist = "| **57F** | `abcd123` | `explore/seam-57f-new` | New result |"
        with patch.object(r, "git", side_effect=["newmain", hist, ""]), \
             patch.object(r, "local", side_effect=AssertionError):
            out = r.lane("F")
        self.assertIn("57F abcd123", out)
        self.assertIn("New result", out)
        self.assertIn("pending", out)
        self.assertNotIn("56F", out)

    def test_no_personal_paths(self):
        files = [p for p in r.HERE.iterdir() if p.is_file()]
        files.append(r.HERE.parents[3] / "tools" / "recall")
        for text in [p.read_bytes() for p in files] + [self.cli("lane", lane) for lane in r.LANES]:
            for token in (b"/" + b"home/", b"file:" + b"//"):
                self.assertNotIn(token, text)

    def test_cross_cli(self):
        for lane in r.LANES:
            raw = self.cli("--bytes", "480", "cross", lane.lower())
            self.assertLessEqual(len(raw), 480)
            rows = raw.decode().splitlines()[1:]
            self.assertEqual({s.split()[0][-1] for s in rows}, set(r.LANES) - {lane})
        walls = self.cli("cross", "F", "stop").decode().splitlines()[1:]
        self.assertEqual({s[0] for s in walls}, set("NSWX"))
        self.assertIn(b"STOP planar_log", self.cli("cross", "F", "STOP", "planar_log"))
        self.assertNotIn(b"planar_log", self.cli("cross", "X", "STOP planar_log"))
        cm = self.cli("cross", "F", "countermodel")
        self.assertRegex(cm, rb"(PAPER|AUDIT) \d+X")
        self.assertNotRegex(cm, rb"(PAPER|AUDIT) \d+F")
        self.assertIn(b"No indexed match", self.cli("cross", "N", '" OR * zxqnoresults'))

    def test_round_export_is_pinned(self):
        data = r.round_ledger(60)
        self.assertEqual(set(data["records"]), {"60" + lane for lane in r.LANES})
        for sid, record in data["records"].items():
            branch, sha = data["entries"][sid]
            self.assertTrue(branch.startswith("explore/seam-" + sid.lower() + "-"))
            self.assertEqual(record["commit"], r.git("rev-parse", sha).strip())
        with patch.object(r, "ledger", return_value={"branch": ("60F", "deadbee", False, 1)}):
            self.assertFalse(r.round_ledger(60)["records"])

    def test_affinity(self):
        self.assertEqual(os.sched_getaffinity(0), {3})

    def test_ledger_coverage(self):
        self.assertGreaterEqual(self.stats["matched"], 99)
        self.assertGreaterEqual(self.stats["tracks"], 120)
        self.assertGreaterEqual(self.stats["rejects"], 2)
        for name, (sid, sha, rejected, line) in r.ledger(r.git("show", "main:HISTORY.md")).items():
            if not 27 <= int(sid[:-1]) <= 50:
                continue
            kind = "REJECT-PAPER" if rejected else "PAPER"
            result = self.db.execute("SELECT source FROM cards WHERE tag=? AND kind=? LIMIT 1",
                                     (f"{sid} H{line}", kind)).fetchone()
            self.assertTrue(result and result[0].startswith(sha), name)
            self.assertTrue(any(x[1] == kind for x in self.ask(sid)), sid)

    def test_all_track_statuses(self):
        for t in range(1, 121):
            self.assertTrue(any(row[1:3] == ("TRACK-RECORD", f"Track{t}")
                                for row in self.ask(f"Track {t}")), t)
        self.assertIn("Partial", self.ask("Track120")[0][5])

    def test_corrections_win(self):
        for query, label, text in [
                ("29C cubic", "REJECT", "cubic"), ("30C sink", "REJECT", "16 instead of 14"),
                ("50i CQW", "RETIRED", "superseded"), ("39A", "RETIRED", "rank-matching"),
                ("50F packing", "RETIRED", "packing-free"), ("50S", "WALL", "dropped marks"),
                ("50N", "WALL", "ternary"), ("50I", "WALL", "18 holdout"),
                ("50W", "WALL", "tomography"), ("Q_5 19-sheet", "UPDATE", "6 through 9"),
                ("Goldreich4Spec", "UPDATE", "Closed in Lean")]:
            with self.subTest(query=query):
                hit = self.ask(query)[0]
                self.assertEqual(hit[1], label)
                self.assertIn(text, hit[5])

    def test_exact_provenance(self):
        row = next(x for x in self.ask("50I CQW") if x[1] == "PAPER")
        sha, path, line = row[3].split(":")
        self.assertTrue(sha.startswith("f52ddc6"))
        self.assertIn("CQW", r.git("show", sha + ":" + path).splitlines()[int(line)-1])
        self.assertIn(row[3], r.render(row, True))

    def test_changed_tip_does_not_inherit_review(self):
        db = memory(self)
        hist = "| **27A** | `explore/seam-27a-test` · `1234567` | Minor |"
        path = r.REPORT + "27a_test/SEAM_REPORT.md"
        def tree(rev, *_):
            return [] if rev == "base" else [(path, rev)]
        def git(op, *_):
            return hist if op == "show" else "1234567abc"
        with patch.object(r, "tree", tree), patch.object(r, "git", git), \
             patch.object(r, "blobs", lambda docs: [(v, k) for k, v in docs.items()]):
            r.rebuild(db, {"main": "base", "explore/seam-27a-test": "999aaaa"}, "test")
            r.rebuild(db, {"main": "base", "explore/seam-27a-test": "888bbbb"}, "moved")
        self.assertEqual(dict(db.execute("SELECT body,kind FROM cards")),
                         {"1234567abc": "PAPER", "888bbbb": "UNREVIEWED"})
        self.assertFalse(r.retrieve(db, ["999aaaa"]))
        self.assertTrue(r.retrieve(db, ["888bbbb"]))

    def test_bounded_cli_and_offline(self):
        def run(*args):
            return subprocess.check_output([str(r.HERE / "recall"), *args])
        for cap in (480, 1200, 2400):
            raw = run("--bytes", str(cap), "ask", "50I")
            raw.decode("utf-8")
            self.assertLessEqual(len(raw), cap)
        uid = self.ask("50W tomography")[0][0]
        self.assertLessEqual(len(run("show", uid)), 1200)
        self.assertIn(b"No indexed match", run("ask", '" OR * zxqnoresults'))
        self.assertEqual(r.terms("THR of THR"), r.terms("THR∘THR"))
        self.assertEqual(r.terms("AC^0[6]"), r.terms("AC⁰[6]"))
        with patch.object(s, "get", side_effect=AssertionError):
            ext = memory(self)
            self.assertTrue(r.find(self.db, ext, "50I", None, None)[0])


@unittest.skipUnless(LIVE, "use --live to refresh external metadata")
class LiveTests(unittest.TestCase):
    def test_public_sources(self):
        r.CACHE.mkdir(exist_ok=True)
        db = sqlite3.connect(r.CACHE / "outside.db")
        self.addCleanup(db.close)
        r.outside(db)
        report, status = r.sync(db)
        print(report)
        self.assertEqual(status, 0)
        for name in s.FEEDS:
            self.assertGreater(db.execute("SELECT count(*) FROM items WHERE feed=?", (name,)).fetchone()[0], 0)
        for q, expected in [("ERH", "Dedekind"), ("abc", "abc conjecture"),
                            ("VP ≠ VNP", "vp-vnp"), ("TR26-377", "Guo")]:
            self.assertIn(expected, str(r.retrieve(db, r.terms(q))))


if __name__ == "__main__":
    unittest.main()
