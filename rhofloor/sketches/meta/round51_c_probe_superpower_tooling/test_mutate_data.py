"""Data mutations must fail for their registered reason in both modes."""
from fractions import Fraction as Q
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

from mutate import mutate_witness


PROBE = '''from fractions import Fraction as Q

def data_checks():
    def mass(w):
        print("formatted", w)
        return sum(w) == 1
    def nonnegative(w):
        return min(w) >= 0
    return ((Q(1, 2), Q(1, 2)), {"mass": mass, "sign": nonnegative},
            {"lost atom": ("mass", (Q(1, 2), 0)), "negative": ("sign", (2, -1))})

if __name__ == "__main__":
    print("good baseline")
'''


class DataChecks(unittest.TestCase):
    def test_statuses(self):
        def tested(w):
            if w == 3:
                raise ArithmeticError("tie")
            if w == 4:
                return None
            return w != 2

        results = mutate_witness(0, {"mass": lambda x: x != 1, "tie": tested},
                                 {str(i): ("tie", i) for i in range(5)})
        self.assertEqual([m["status"] for m in results],
                         ["SURVIVED", "WRONG_OBLIGATION", "TARGETED", "ERROR", "ERROR"])
        self.assertEqual(results[1]["observed"], "mass")
        self.assertEqual(results[3]["error"], "ArithmeticError")
        self.assertEqual(results[4]["error"], "TypeError")

    def test_invalid_or_vacuous_suite(self):
        checks = {"positive": lambda x: x > 0}
        bad = {"zero": ("positive", 0)}
        self.assertRaises(ValueError, mutate_witness, 0, checks, bad)
        self.assertRaises(ValueError, mutate_witness, 1, {}, bad)
        self.assertRaises(ValueError, mutate_witness, 1, checks, {})
        self.assertRaises(ValueError, mutate_witness, 1, checks, {"neg": ("typo", -1)})
        self.assertRaises(TypeError, mutate_witness, 1, {"positive": lambda x: 1}, bad)

    def test_mutable_inputs(self):
        def consumes(w):
            return w.pop() <= 1

        good, bad = [Q(1)], [Q(0)]
        result = mutate_witness(good, {"cap": consumes, "floor": lambda w: w[0] > 0},
                                {"empty": ("floor", bad)})
        self.assertEqual(result[0]["status"], "TARGETED")
        self.assertEqual((good, bad), ([1], [0]))

    def run_probe(self, source, code=0):
        tool = Path(__file__).with_name("mutate.py")
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "sample.py"
            path.write_text(source)
            run = subprocess.run([sys.executable, "-B", *(["-O"] if sys.flags.optimize else []),
                                  str(tool), str(path), "--data-checks", "--json"],
                                 capture_output=True, text=True, timeout=15)
            self.assertEqual(run.returncode, code, (run.stdout, run.stderr))
            self.assertEqual(path.read_text(), source)
            self.assertEqual(list(path.parent.iterdir()), [path])
            return json.loads(run.stdout)

    def test_cli(self):
        result = self.run_probe(PROBE)
        self.assertEqual(result["counts"], {"TARGETED": 2})
        self.assertEqual(result["mutants"], [])
        self.assertEqual(result["data_checks"]["normal"], result["data_checks"]["optimized"])
        self.assertEqual([m["observed"] for m in result["data_checks"]["normal"]],
                         ["mass", "sign"])
        for edit, expected in (("(-1, 3)", "WRONG_OBLIGATION"),
                               ("(1, 0)", "SURVIVED")):
            bad = self.run_probe(PROBE.replace("(2, -1)", edit), 2)
            self.assertEqual(bad["counts"][expected], 1)
        crash = self.run_probe(PROBE.replace("return min(w)", "return 1/(min(w)+1)"), 2)
        self.assertEqual(crash["counts"]["ERROR"], 1)
        parity = self.run_probe(PROBE.replace(">= 0", ">= 0 or not __debug__"), 2)
        self.assertIn("differ under -O", parity["error"])
        self.assertIn("data_checks()", self.run_probe("pass", 2)["error"])
