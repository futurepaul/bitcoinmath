"""Offline contract tests plus a separate opt-in check of public adapters."""
import os
import sqlite3
import subprocess
import sys
import time
import unittest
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
