"""Exact separation, 60F finite certificate and interval regression tests."""
from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path
import unittest

from peak import (BudgetExceeded, Interval, Witness, cegis_rational_lp, log2_interval,
                  scan_breakpoints, sqrt_interval, verify)


class Enclosures(unittest.TestCase):
    def test_signed_arithmetic(self):
        a, b = Interval(-3, 5), Interval(-4, -2)
        self.assertEqual(a*b, Interval(-20, 12))
        self.assertEqual(a/b, Interval(Q(-5, 2), Q(3, 2)))
        self.assertEqual(1/b, Interval(Q(-1, 2), Q(-1, 4)))
        self.assertEqual(3 - 2*a + 4, Interval(-3, 13))
        self.assertEqual(a - b, Interval(-1, 9))
        self.assertRaises(ZeroDivisionError, lambda: b/a)
        self.assertRaises(ValueError, Interval, 3, 2)
        self.assertRaises(ValueError, sqrt_interval, a)
        self.assertRaises(ValueError, log2_interval, Interval(0, 1))
        for bad in (True, 1.0, "1"):
            self.assertRaises(TypeError, Interval, bad)
            self.assertRaises(TypeError, log2_interval, bad)
            self.assertRaises(ValueError, sqrt_interval, 2, bits=bad)
        self.assertRaises(ValueError, log2_interval, 1, bits=-1)

    def test_sqrt(self):
        self.assertEqual(sqrt_interval(Interval(0, Q(49, 9))), Interval(0, Q(7, 3)))
        for x in (Q(1, 10**99), Q(5, 7), 2, 2**520 + 1):
            for bits in (0, 8, 200):
                r = sqrt_interval(x, bits)
                self.assertLessEqual(r.hi-r.lo, Q(1, 2**bits))
                self.assertLessEqual(r.lo**2, x)
                self.assertGreaterEqual(r.hi**2, x)

    def test_log(self):
        self.assertEqual(log2_interval(Interval(Q(1, 8), 2**300)), Interval(-3, 300))
        for i in range(1, 32):
            x = Q(i, 7)
            lo = log2_interval(x, 7)
            # Exact order comparisons after clearing both dyadic denominators.
            self.assertLessEqual(Q(2)**lo.lo.numerator, x**lo.lo.denominator)
            self.assertGreaterEqual(Q(2)**lo.hi.numerator, x**lo.hi.denominator)
            fine = log2_interval(x, 80)
            self.assertLessEqual(fine.hi-fine.lo, Q(1, 2**80))
            self.assertIn(0, fine + log2_interval(1/x, 80))
            self.assertIn(fine.lo, lo)
            self.assertIn(fine.hi, lo)


class SeparationLoop(unittest.TestCase):
    def test_distinct_ties_and_limits(self):
        calls = []

        def checker(point, d, sign):
            calls.append((d, sign))
            return {"a": sign if d == 1 else 1, "b": -2 if (d, sign) == (2, 0) else 0}

        scan = scan_breakpoints(iter([2, 0, 1, 1]), (), checker)
        self.assertEqual(calls, [(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, -1), (2, 0)])
        self.assertEqual(scan.worst, Witness("b", 2, 0, -2))
        self.assertEqual(scan.minima["a"], Witness("a", 1, -1, -1))
        self.assertEqual(scan_breakpoints([0], (), checker).sites, 1)
        self.assertRaises(ValueError, scan_breakpoints, [], (), checker)
        self.assertRaises(TypeError, scan_breakpoints, [1.0], (), checker)
        self.assertRaises(TypeError, scan_breakpoints, [0], (), lambda *args: {"x": 0.0})
        self.assertRaises(ValueError, scan_breakpoints, [0, 1], (),
                          lambda p, d, s: {str(s): 1})

    def test_rejected_cuts_and_unknown(self):
        def checker(p, d, sign):
            return {"cap": -p[0]}

        self.assertRaises(ArithmeticError, cegis_rational_lp, [(1, 2)], [0], checker,
                          lambda w: (1, 1))
        # 2*x <= 2 also gives slack -2 at x=2, but is a different cut.
        self.assertRaises(ArithmeticError, cegis_rational_lp, [(1, 2)], [0], checker,
                          lambda w: (2, 2))
        self.assertRaises(BudgetExceeded, cegis_rational_lp, [(1, 1)]*64, [0], checker,
                          lambda w: (1, 0))


# Rebuild (14) using integer mass units. Only the last y atom follows gamma
# in the 2/3 control. This tests one family of laws, not all possible laws.
MASS, UNIT = 10**7, 100000
V = Q(3111, 5000)
CASES = ("singleton", "regular", "mixed", "split")


def marginals():
    x, y = {}, {}
    fx = fy = mx = my = 0
    v, g, e = 62220, 24440, 2
    for t in range(0, 24401, 100):
        cx = 2*UNIT - v + 2*e
        cy = cx - 2*g + 2*t
        free = (4*UNIT-4*v-2*g+2*t)*MASS - cx*fx - mx - cy*fy - my
        if fx < MASS:
            add = min(MASS-fx, free // (cx+t))
            x[Q(t, UNIT)] = add
            fx += add
            mx += t*add
        elif fy < 530000:
            add = min(530000-fy, free // (cy+t))
            y[Q(t, UNIT)] = add
            fy += add
            my += t*add
    return x, y


class Law60F:
    """Optimize the common margin over mixtures of the published x law and x=0."""

    def __init__(self, v=V):
        self.v, self.g = v, 2*v-1
        self.x, self.y = marginals()
        self.y[self.g] = MASS - sum(self.y.values())
        self.points = sorted(self.x.keys() | self.y.keys())
        self.scaled_x = [(self.ticks(t), mass) for t, mass in self.x.items()]
        self.scaled_y = [(self.ticks(t), mass) for t, mass in self.y.items()]

    @staticmethod
    def ticks(t):
        value = t*(3*UNIT)
        if value.denominator != 1:
            raise ValueError("off the certificate grid")
        return value.numerator

    def checker(self, point, d, sign, *, old=False):
        # Combine the support and energy squares separately (table above
        # (13)). Work in integer units divisible by both 100000 and 3.
        margin, weight = point
        one = 3*UNIT
        v, g, e, cut = self.ticks(self.v), self.ticks(self.g), 6, self.ticks(d)

        def factors(law, capacity):
            degree = low_high = 0
            for u, mass in law:
                term = v + u + 2*e
                degree += mass * term
                low = u > cut or (u == cut and sign <= 0)
                low_high += mass * (2*(capacity+v-cut) if low else 2*one+term)
            return degree, low_high

        dy, support = factors(self.scaled_y, g)
        dx, energy = factors(self.scaled_x, g if old else cut)
        dx0, energy0 = factors([(0, MASS)], g if old else cut)
        dx = weight*dx + (1-weight)*dx0
        energy = weight*energy + (1-weight)*energy0
        singleton = 2*v*MASS + 2*one*(MASS-self.y[self.g])
        bills = (singleton + dx - 2*one*MASS, (4*v-4*one)*MASS + dx + dy,
                 support + (2*v-4*one)*MASS + dx, support + energy - 4*one*MASS)
        return {case: -Q(bill, one*MASS)-margin for case, bill in zip(CASES, bills, strict=True)}

    def separate(self, witness):
        # Independent affine cut from the jump expressions in (13).
        d, v, g, e = witness.breakpoint, self.v, self.g, Q(1, 50000)

        def jump(law, c):
            return sum(w*(c+t) for t, w in law.items()
                       if t < d or (t == d and witness.sign > 0)) / Q(MASS)

        def mean(law):
            return sum(w*t for t, w in law.items()) / MASS

        cy = jump(self.y, 2-v-2*g+2*d+2*e)

        def bill(x):
            return {"singleton": 3*v+mean(x)+2*e-2+2*(1-Q(self.y[g], MASS)),
                    "regular": 6*v+mean(x)+mean(self.y)+4*e-4,
                    "mixed": 5*v+2*g-2*d+mean(x)+2*e-4+cy,
                    "split": 4*v+2*g-2*d-4+cy+jump(x, 2-v+2*e)}[witness.case]

        base = bill({0: MASS})
        return (1, bill(self.x)-base, -base)

    def optimize(self):
        # 0 <= margin, weight <= 1. No prices in the initial relaxation.
        box = [(1, 0, 1), (-1, 0, 0), (0, 1, 1), (0, -1, 0)]
        return cegis_rational_lp(box, self.points, self.checker, self.separate)


class Certificate60F(unittest.TestCase):
    def test_margins_and_optimizer(self):
        law = Law60F()
        self.assertEqual((sum(law.x.values()), sum(law.y.values())), (MASS, MASS))
        self.assertTrue(all(w > 0 for w in (*law.x.values(), *law.y.values())))
        self.assertLess(max(law.x), min(law.y))
        self.assertEqual(len(law.points), 234)
        probe = Path(__file__).resolve().parents[2] / "blueprints"
        archived = run_path(str(next(probe.glob("seam_60f_*/probe_seam60f.py"))))
        count, charges, old = archived["certificate"]()
        self.assertEqual(count, 467)
        replay = scan_breakpoints(law.points, (0, 1), law.checker)
        self.assertEqual(replay.sites, 700)
        self.assertEqual(tuple(-replay.minima[k].slack*2*UNIT*MASS for k in CASES), charges)
        self.assertEqual(replay.worst, Witness("split", Q(53, 500), 1, Q(372, UNIT*MASS)))
        self.assertGreater(replay.worst.slack, 0)
        control = law.checker((0, 1), Q(1, UNIT), 0, old=True)
        self.assertEqual(-control["split"]*UNIT*MASS, old)
        self.assertLess(control["split"], 0)
        answer = law.optimize()
        self.assertTrue(verify(answer.active, answer.proof))
        self.assertEqual(answer.proof.point, (replay.worst.slack, 1))
        self.assertEqual(answer.scan.worst.slack, 0)
        self.assertGreaterEqual(len(answer.violations), 2)
        self.assertTrue(all(w.slack < 0 for w in answer.violations))

    def test_infeasible_mixture(self):
        law = Law60F(Q(2, 3))
        scan = scan_breakpoints(law.points, (0, 1), law.checker)
        self.assertEqual(scan.worst, Witness("regular", 0, 0, Q(-10529452979, 30000000000)))
        answer = law.optimize()
        self.assertIsNone(answer.proof.point)
        self.assertIsNone(answer.scan)
        self.assertTrue(verify(answer.active, answer.proof))
        self.assertEqual(answer.violations, (Witness("split", 0, 1, Q(-125003, 75000)),))
