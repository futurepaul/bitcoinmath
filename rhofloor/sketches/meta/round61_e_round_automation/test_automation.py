"""Offline CLI contracts and independent replay against the Round 60 objects."""
import csv
import io
from pathlib import Path
import re
import subprocess
import sys
import unittest
from contextlib import redirect_stdout, redirect_stderr
from unittest.mock import Mock, patch

import cockpit as c
import sync_round as s


def cli(tool, *args):
    mode = ["-O"] if sys.flags.optimize else []
    return subprocess.check_output([sys.executable, *mode, "-B", "-Werror", s.ROOT / "tools" / tool,
                                    *args], cwd=s.ROOT)


class BriefTests(unittest.TestCase):
    def test_live_lane_and_dashboard(self):
        raw = cli("cockpit", "n")
        self.assertLessEqual(len(raw), 2400)
        text = raw.decode("utf-8")
        for token in ("OPEN", "MODEL", "STOP", "P2", "TRY", "tools/peel", "peak", "tools/synth",
                      "tools/cert", "tools/mutate"):
            self.assertIn(token, text)
        self.assertRegex(text, r"(?m)^(USED|PORT) ")
        self.assertEqual(len(re.findall(r"(?m)^\d+N [a-f0-9]+ H\d+", text)), 3)
        raw = cli("cockpit", "all", "--bytes", "2400")
        self.assertLessEqual(len(raw), 2400)
        panels = raw.decode().strip().split("\n\n")
        self.assertEqual([line[0] for line in panels], list("FNSWX"))
        for panel in panels:
            for label in ("OPEN", "MODEL", "STOP"):
                self.assertIn(label, panel)
            self.assertRegex(panel, r"(?m)^\d+[FNSWX] [a-f0-9]+ H\d+")

    def test_utf8_and_newline(self):
        raw = cli("cockpit", "--bytes", "480", "F")
        self.assertLessEqual(len(raw), 480)
        self.assertTrue(raw.decode().endswith("\n"))
        with patch.object(c, "run", return_value="漢字 · ⚠\n" * 200):
            for size in (1, 2, 3, 120, 480, 1200, 2400):
                for lane in ("all", "X"):
                    data = c.clip(c.brief(lane, size - 1), size - 1).encode() + b"\n"
                    self.assertLessEqual(len(data), size)
                    data.decode()

    def test_fallback_on_missing_intel_only(self):
        missing = Mock(returncode=2, stderr="invalid choice: 'intel'")
        ok = Mock(returncode=0, stdout="TRY 60F.a → 60N.b\n", stderr="STALE missing")
        with patch.object(subprocess, "run", side_effect=[missing, ok]) as invoke:
            text = c.run("join", "intel", "N")
            self.assertIn("TRY", text)
            self.assertIn("STALE", text)
            self.assertEqual(invoke.call_args.args[0][-2:], ["bridges", "N"])
        with patch.object(subprocess, "run", return_value=Mock(returncode=1, stderr="bad pin")) as invoke:
            self.assertIn("failed", c.run("join", "intel", "N"))
            self.assertEqual(invoke.call_count, 1)

    def test_only_incoming_from_other_lanes(self):
        text = ("TRY  60N.same → 60N.local\nPORT 59N.out → 60F.other\n"
                "USED 58W.in → 60N.first\nTRY 60F.best → 60N.case\n"
                "TRY 60X.two → 60N.second\nTRY 60W.three → 60N.third\n"
                "STOP 60F.false → 60N.trap\nPORT 60S.real -> 60N.here")
        got = c.incoming(text, "N")
        self.assertEqual([line.split()[1] for line in got],
                         ["58W.in", "60S.real", "60F.best", "60X.two"])


class DraftTests(unittest.TestCase):
    def setUp(self):
        self.seam = s.Seam("62F", "explore/seam-62f-foo", "a" * 40, Path("seam_62f_foo"),
                           ["# Seam 62F", "", "* **First result** for $x$",
                            "  over a fixed domain.", "* A second conditional result.", "", "Scope."])
        self.bullets = list(s.headlines(self.seam.lines))
        self.report = ("# Verdict: **SOUND WITH MINOR FIXES**\nCommit: `aaaaaaa`\n"
                       "P0/P1/P2/P3: `0/0/1/2`\n- **P2** M3 include the domain\n"
                       "## P3 findings (2)\n1. P9 add probe case\n2. M5 edit wording\n")

    def test_round_60_cli_every_anchor_and_row(self):
        raw = cli("sync_round", "draft", "60").decode()
        self.assertNotRegex(raw, s.PERSONAL)
        reports, audits, history = {}, {}, set()
        for row in raw.splitlines():
            if row.startswith("# 60"):
                _, sid, sha, _, branch, folder = row.split()
                self.assertRegex(sha, "[0-9a-f]{40}$")
                self.assertTrue(branch.startswith("explore/seam-" + sid.lower() + "-"))
                path = s.BLUEPRINTS / folder / "SEAM_REPORT.md"
                reports[sid] = subprocess.check_output(["git", "show", f"{sha}:{path}"],
                                                       cwd=s.ROOT, text=True).splitlines()
                self.assertTrue((s.ROOT / path).exists())
            elif row.startswith("| **60"):
                self.assertEqual(row.count("|"), 6)
                history.add(row.split("**")[1])
            elif "\t" in row:
                values = next(csv.reader([row], delimiter="\t"))
                self.assertEqual(len(values), 9)
                self.assertIn(f"# {values[0]} {values[1]} branch", raw)
                self.assertEqual([int(n) for n in values[3].split("/")[2:]],
                                 [len(x.split(" | ")) if x else 0 for x in values[6:8]])
                audits[values[0]] = values
        expected = {"60" + lane for lane in s.LANES}
        self.assertEqual(set(reports), expected)
        self.assertEqual(set(audits), expected)
        self.assertEqual(history, expected)
        evidence = graph = 0
        for row in raw.splitlines():
            if not row.startswith("60") or "\t" in row:
                continue
            fields = row.split(" | ")
            if ".draft" in fields[0]:
                self.assertEqual(len(fields), 3)
                span, anchor = fields[1].split(":", 1)
                graph += 1
            else:
                self.assertEqual(len(fields), 6)
                span, anchor = fields[1], fields[4]
                evidence += 1
            ends = [int(n) for n in span.split("-")]
            selected = reports[row[:3]][ends[0]-1:ends[-1]]
            self.assertTrue(anchor and any(anchor in line for line in selected), row)
        self.assertEqual((evidence, graph), (16, 15))

    def test_new_round_generation_without_archive(self):
        self.assertEqual(self.bullets, [(3, 4), (5, 5)])
        claims = s.evidence(self.seam, self.bullets, [])
        self.assertEqual(claims[0][4], "First result")
        self.assertIn("fixed domain", claims[0][5])
        self.assertEqual(len(s.cards(self.seam, self.bullets, False)), 2)
        history, record = s.review(self.seam, self.bullets, None, None)
        self.assertIn("PENDING", history)
        self.assertTrue(record.startswith("# PENDING "))
        self.assertNotIn("SOUND", record)

    def test_draft_without_preexisting_records(self):
        # Hold out all ledgers. Exercise branch recovery and every real summary
        # shape, including 60F's multiline displays and the 60W preamble.
        run = s.command
        def without_archive(*args, **kwargs):
            if args[:2] == ("tools/recall", "ledger"):
                return b'{"entries": {}, "records": {}}'
            if args[:2] == ("git", "grep"):
                return b""
            return run(*args, **kwargs)
        directory = Mock()
        directory.glob.return_value = [Path("ref_seam60f.md")]
        report = self.report.replace("aaaaaaa", "09032f8")
        with patch.object(s, "command", side_effect=without_archive), \
             patch.object(Path, "read_text", return_value=report):
            result = s.draft(60, directory)
            self.assertIn("15 evidence + 15 card anchors verified", result)
            self.assertIn("60F | 12-22", result)
            self.assertIn("60W | 23", result)
            self.assertEqual(result.count("# PENDING "), 4)
            self.assertIn("\t0/0/1/2\t", result)
            with patch.object(Path, "read_text", return_value=report.replace("0/0/1/2", "0/0/1/3")):
                with self.assertRaisesRegex(ValueError, "count mismatch"):
                    s.draft(60, directory)

    def test_referee_tally_and_severity(self):
        history, row = s.review(self.seam, self.bullets, None, self.report)
        self.assertIn("`0/0/1/2`", history)
        fields = row.split("\t")
        self.assertEqual(fields[6:8], ["M3 include the domain", "P9 add probe case | M5 edit wording"])
        self.assertIn("P9 add probe case", fields[8])
        for text in (self.report.replace("1/2", "1/4"), self.report.replace("0/0/1/2", "0/0/2/2"),
                     self.report.replace("aaaaaaa", "fffffff"), self.report + "\n0/0/0/0",
                     self.report.replace("0/0/1/2", ""), self.report.replace("SOUND", "NOT SOUND")):
            with self.subTest(report=text), self.assertRaises(ValueError):
                s.parse_referee(text, self.seam)
        alt = "SOUND\nP0=0 P1=0 P2=1 P3=1\n[P2] M3 Error\n| P3 | P8 check |"
        self.assertEqual(s.parse_referee(alt, self.seam)["tally"], "0/0/1/1")
        grouped = ("Verdict — SOUND WITH MINOR FIXES\n0 P0 / 0 P1 / 1 P2 / 0 P3\n"
                   "## P2 (1)\n* M3 missing hypothesis\n## P3\n"
                   "Headline: Scope of 62F\nActive wall: Extra promise\nProbe notes: Add failure case")
        _, row = s.review(self.seam, self.bullets, None, grouped)
        self.assertEqual(row.split("\t")[4:], ["Scope of 62F", "Extra promise",
                                              "M3 missing hypothesis", "", "Add failure case"])

    def test_ref_dir_matching_and_rejection(self):
        directory = Mock()
        f = Path("ref_seam62f.md")
        directory.glob.return_value = [f, Path("ref_seam61f.md")]
        with patch.object(Path, "read_text", return_value=self.report):
            self.assertEqual(s.referee_files(directory, 62, {"62F"}), {"62F": self.report})
            directory.glob.return_value = [f, f]
            with self.assertRaises(ValueError):
                s.referee_files(directory, 62, {"62F"})

    def test_reject_stale_or_out_of_scope_evidence(self):
        for span, text in (("4", "First result"), ("0-3", "First result"),
                           ("1-20", "First result"), ("3", "First Result"),
                           ("3-4", "x$ over"), ("3-4", ""), ("3", "a|b")):
            with self.subTest(span=span), self.assertRaises(ValueError):
                s.verify_anchor(self.seam, span, text)
        with self.assertRaisesRegex(ValueError, "archived referee commit"):
            s.review(self.seam, self.bullets, {"commit": "f"*40}, None)
        with patch.object(s, "command", return_value=b"# 62F@badbeef:seam_62f_foo/SEAM_REPORT.md"):
            with self.assertRaisesRegex(ValueError, "provenance"):
                s.cards(self.seam, self.bullets, True)

    def test_layout_and_working_tree_drift(self):
        folder = next((s.ROOT / s.BLUEPRINTS).glob("seam_60f_*"))
        files = list(folder.iterdir())
        entry = ("explore/seam-60f-test", "09032f8")
        with patch.object(Path, "iterdir", return_value=iter(files + [folder / "extra"])):
            with self.assertRaisesRegex(ValueError, "two regular files"):
                s.load_seam(folder, "60F", entry)
        for sample, error in ((b"changed", "differs"), (b"/" + b"home/name", "personal path"),
                              (b"file:" + b"//anything", "personal path")):
            with patch.object(Path, "read_bytes", return_value=sample):
                with self.assertRaisesRegex(ValueError, error):
                    s.load_seam(folder, "60F", entry)

    def test_suites_and_nonzero_exit(self):
        names = [p.name for p, _ in s.suites()]
        self.assertIn(Path(__file__).parent.name, names)
        self.assertTrue(any(n.startswith("round51_a_") for n in names))
        for codes in ([0, 1, 0, 0], [1, 1, 0, 0], [0, 0, 0, 0], [0, 2, 0, 0], [0, 1, 0, 1]):
            with patch.object(s, "suites", return_value=[(s.ROOT / s.META, ["suite.py"])]), \
                 patch.object(subprocess, "run", side_effect=[Mock(returncode=i) for i in codes]), \
                 redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()):
                self.assertEqual(s.check(), int(codes != [0, 1, 0, 0]))

    def test_owned_files_and_entrypoints(self):
        meta = Path(__file__).resolve().parent
        recall = next((s.ROOT / s.META).glob("round51_a_*"))
        card = s.ROOT / "tools" / "AGENT_CARD.md"
        self.assertLessEqual(card.stat().st_size, 3500)
        paths = [card, *meta.glob("*.py"), *meta.glob("*.md"),
                 *(recall / name for name in ("eccc.tsv", "recall.py", "test_recall.py"))]
        for name in ("sync_round", "cockpit"):
            launcher = s.ROOT / "tools" / name
            self.assertEqual(launcher.resolve(), meta / (name + ".py"))
            self.assertTrue(launcher.stat().st_mode & 0o111)
            paths.append(launcher)
        for path in paths:
            self.assertNotRegex(path.read_text(encoding="utf-8"), s.PERSONAL, path.name)


if __name__ == "__main__":
    unittest.main()
