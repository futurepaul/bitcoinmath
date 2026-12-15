module

public import RhoFloor.Frontier.Track81Census

@[expose] public section
namespace RhoFloor.Track81
open Track73 Track73.Atlas

abbrev Raw := List (ℕ × ℤ)

/-- Repeated sample points encode integral multiplicities. A zero tier means uniform
singletons and no finite linear optimum. The two parity rows only need a dual. -/
structure Record where
  t : ℕ
  tier : ℕ
  den : ℕ
  q : Raw
  a : Raw
  sample : List ℕ

def runRaw (t : ℕ) (p : Raw) (x : ℕ) :=
  (p.map fun z => signed (t ^^^ z.1) x z.2).sum

def mass (p : Raw) := (p.map fun z => z.2.natAbs).sum

def moment (w : List ℕ) (c : ℕ) := (w.map fun x => signed c x 1).sum

def dualOK (r : Record) :=
  0 < r.sample.length && r.sample.all (fun x => x < 16) &&
  quadratic.all (fun c => moment r.sample (r.t ^^^ c) == 0) &&
  linear.tail.all fun c =>
    let m := (moment r.sample c).natAbs
    if r.tier == 0 then m == 0 else r.tier * m ≤ r.sample.length

def primalOK (r : Record) :=
  0 < r.den && r.q.all (fun z => quadratic.contains z.1) &&
  r.a.all (fun z => quadratic.tail.contains z.1) &&
  mass r.q ≤ 14 * r.den &&
  points.all fun x => (r.den : ℤ) ≤ runRaw r.t r.q x + runRaw 0 r.a x

def linearOK (r : Record) :=
  r.a.all (fun z => linear.tail.contains z.1) && mass r.a == r.tier * r.den

def verified (r : Record) :=
  dualOK r && (r.tier == 0 || linearOK r) &&
  ([0x3cc3,0x6996].contains r.t || primalOK r)

def records : List Record := [
  ⟨0x0069, 1, 1, [(0x0000,1), (0xff00,-1)], [(0xff00,1)], [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨0x0169, 1, 1, [(0x0000,2), (0xaaaa,-1), (0xcccc,-1), (0xf0f0,-1), (0xff00,-2), (0x55aa,1), (0x33cc,1), (0x0ff0,1)], [(0xff00,1)], [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨0x0196, 1, 1, [(0x0000,2), (0xaaaa,-1), (0xcccc,-1), (0xf0f0,-1), (0xff00,-2), (0x55aa,1), (0x33cc,1), (0x0ff0,1)], [(0xff00,1)], [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨0x0369, 1, 1, [(0x0000,1), (0xcccc,-1), (0xf0f0,-1), (0xff00,-1), (0x33cc,1), (0x0ff0,1)], [(0xff00,1)], [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨0x0669, 2, 1, [(0x0000,1), (0xf0f0,-1), (0xff00,-1), (0x6666,1), (0x0ff0,1)], [(0xf0f0,1), (0xff00,1)], [0, 0, 1, 1, 2, 2, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨0x0679, 1, 1, [(0x0000,1), (0xaaaa,-1), (0xcccc,-1), (0xf0f0,-1), (0xff00,-2), (0x5a5a,1), (0x3c3c,1), (0x0ff0,2)], [(0xf0f0,1)], [0, 1, 2, 3, 8, 9, 10, 11]⟩,
  ⟨0x0690, 0, 1, [(0x0000,1), (0x0ff0,1)], [(0x0ff0,-1)], [4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨0x0691, 0, 1, [(0x0000,2), (0xf0f0,-1), (0xff00,-1), (0x5a5a,-1), (0x55aa,-1), (0x3c3c,-1), (0x33cc,-1), (0x0ff0,2)], [(0x0ff0,-1)], [4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨0x0693, 0, 1, [(0x0000,1), (0xf0f0,-1), (0xff00,-1), (0x3c3c,-1), (0x33cc,-1), (0x0ff0,1)], [(0x0ff0,-1)], [4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨0x0696, 0, 1, [(0x0000,1), (0xf0f0,-1), (0xff00,-1), (0x6666,1), (0x0ff0,1)], [(0xff00,1), (0x0ff0,-1)], [4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨0x0697, 0, 1, [(0x0000,1), (0xf0f0,-2), (0xff00,-2), (0x5a5a,-1), (0x55aa,-1), (0x3c3c,-1), (0x33cc,-1), (0x0ff0,1)], [(0x0ff0,-1)], [4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨0x069f, 0, 1, [(0xf0f0,-1), (0xff00,-1)], [(0x0ff0,-1)], [4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨0x06b9, 1, 1, [(0x0000,1), (0xaaaa,1), (0xcccc,-1), (0xf0f0,-1), (0xff00,-2), (0x5a5a,-1), (0x3c3c,1), (0x0ff0,2)], [(0xf0f0,1)], [0, 1, 2, 3, 8, 9, 10, 11]⟩,
  ⟨0x06f9, 1, 1, [(0xff00,-1), (0x0ff0,1)], [(0xf0f0,1)], [0, 1, 2, 3, 8, 9, 10, 11]⟩,
  ⟨0x1669, 4, 1, [(0x0000,1), (0xaaaa,-1), (0xcccc,-1), (0xf0f0,-1), (0xff00,-1), (0x6666,1), (0x5a5a,1), (0x55aa,1), (0x3c3c,1), (0x33cc,1), (0x0ff0,1)], [(0xaaaa,1), (0xcccc,1), (0xf0f0,1), (0xff00,1)], [0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 4, 4, 4, 5, 5, 6, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 12, 12, 13, 14]⟩,
  ⟨0x166b, 1, 1, [(0xcccc,-1), (0xf0f0,-1), (0xff00,-1), (0x6666,1), (0x5a5a,1), (0x55aa,1)], [(0xaaaa,1)], [0, 2, 4, 6, 8, 10, 12, 14]⟩,
  ⟨0x1681, 0, 1, [(0x0000,1), (0xff00,2), (0x6666,-1), (0x5a5a,-1), (0x3c3c,-1)], [(0xff00,-2), (0x6666,1), (0x5a5a,1), (0x3c3c,1)], [0, 3, 5, 6, 7, 7, 8, 8, 9, 10, 12, 15]⟩,
  ⟨0x1683, 0, 1, [(0xaaaa,1), (0xcccc,-2), (0xf0f0,-2), (0xff00,-1), (0x6666,1), (0x5a5a,1), (0x55aa,2), (0x3c3c,-2), (0x33cc,-1), (0x0ff0,-1)], [(0x55aa,-3)], [1, 3, 5, 7, 8, 10, 12, 14]⟩,
  ⟨0x1686, 0, 1, [(0x0000,1), (0xf0f0,-1), (0x6666,1), (0x55aa,1), (0x33cc,1)], [(0x55aa,-1), (0x33cc,-1)], [2, 3, 6, 7, 8, 9, 12, 13]⟩,
  ⟨0x1687, 0, 1, [(0xcccc,-1), (0xf0f0,-2), (0xff00,-1), (0x6666,1), (0x55aa,1), (0x3c3c,-1), (0x0ff0,-1)], [(0x55aa,-2), (0x33cc,-1)], [2, 3, 6, 7, 8, 9, 12, 13]⟩,
  ⟨0x1689, 3, 1, [(0xaaaa,1), (0xcccc,1), (0xf0f0,-2), (0xff00,-1), (0x6666,-2), (0x5a5a,1), (0x55aa,2), (0x3c3c,1), (0x33cc,2), (0x0ff0,-1)], [(0xf0f0,3)], [0, 2, 5, 7, 8, 8, 9, 10, 10, 11, 12, 14]⟩,
  ⟨0x168b, 3, 1, [(0xaaaa,1), (0xcccc,1), (0xf0f0,-2), (0xff00,-1), (0x6666,-1), (0x5a5a,1), (0x55aa,2), (0x33cc,2), (0x0ff0,-1)], [(0xaaaa,1), (0xf0f0,2)], [0, 2, 5, 7, 8, 8, 9, 10, 10, 11, 12, 14]⟩,
  ⟨0x1696, 0, 1, [(0x0000,1), (0xaaaa,-1), (0xcccc,-1), (0xf0f0,-1), (0xff00,-1), (0x6666,1), (0x5a5a,1), (0x55aa,1), (0x3c3c,1), (0x33cc,1), (0x0ff0,1)], [(0xff00,1), (0x55aa,-1), (0x33cc,-1), (0x0ff0,-1)], [4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨0x1697, 0, 1, [(0xaaaa,-1), (0xcccc,-1), (0xf0f0,-1), (0xff00,-1)], [(0x55aa,-1), (0x33cc,-1), (0x0ff0,-1)], [4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨0x1698, 0, 1, [(0x0000,1), (0x5a5a,1), (0x55aa,1), (0x3c3c,1), (0x33cc,1), (0x0ff0,1)], [(0x0ff0,-1)], [4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨0x1699, 0, 1, [(0xf0f0,-1), (0xff00,-1), (0x6666,-2), (0x5a5a,1), (0x55aa,1), (0x3c3c,1), (0x33cc,1)], [(0xf0f0,2), (0x0ff0,-1)], [4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨0x169a, 0, 1, [(0x0000,1), (0xf0f0,-1), (0xff00,-1), (0x5a5a,2), (0x55aa,2), (0x3c3c,1), (0x33cc,1), (0x0ff0,1)], [(0x0ff0,-1)], [4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨0x169b, 0, 2, [(0xcccc,-2), (0xf0f0,-1), (0xff00,-1), (0x6666,-2), (0x5a5a,1), (0x55aa,1)], [(0xf0f0,1), (0xff00,-1), (0x5a5a,1), (0x55aa,-1), (0x0ff0,-2)], [4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨0x169e, 0, 1, [(0xf0f0,-1), (0xff00,-1), (0x5a5a,1), (0x55aa,1), (0x3c3c,1), (0x33cc,1)], [(0x0ff0,-1)], [4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨0x16a9, 3, 1, [(0xaaaa,1), (0xf0f0,-1), (0xff00,-1), (0x6666,-1), (0x55aa,2), (0x3c3c,1), (0x33cc,1)], [(0xcccc,1), (0xf0f0,2)], [0, 0, 1, 2, 4, 7, 8, 8, 8, 9, 9, 10, 10, 11, 12, 12, 13, 14]⟩,
  ⟨0x16ad, 3, 1, [(0xaaaa,1), (0xf0f0,-1), (0xff00,-1), (0x6666,-1), (0x55aa,2), (0x3c3c,1), (0x33cc,1)], [(0xcccc,1), (0xf0f0,2)], [0, 1, 6, 7, 8, 8, 9, 9, 10, 11, 12, 13]⟩,
  ⟨0x16e9, 3, 1, [(0xff00,-1), (0x55aa,1), (0x33cc,1), (0x0ff0,1)], [(0xaaaa,1), (0xcccc,1), (0xf0f0,1)], [0, 0, 1, 2, 4, 7, 8, 8, 8, 9, 9, 10, 10, 11, 12, 12, 13, 14]⟩,
  ⟨0x1796, 1, 1, [(0xaaaa,-1), (0xcccc,-1), (0xf0f0,-1), (0x55aa,1), (0x33cc,1), (0x0ff0,1)], [(0xff00,1)], [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨0x18e7, 0, 1, [(0xff00,-2)], [(0x6666,1), (0x5a5a,-1), (0x3c3c,-1)], [2, 3, 4, 5, 10, 11, 12, 13]⟩,
  ⟨0x19e1, 0, 4, [(0xaaaa,-2), (0xcccc,-2), (0xf0f0,2), (0xff00,-2), (0x6666,-3), (0x55aa,3), (0x3c3c,-3), (0x0ff0,3)], [(0x6666,1), (0x5a5a,-4), (0x55aa,1), (0x3c3c,-1), (0x33cc,4), (0x0ff0,-1)], [0, 3, 4, 4, 5, 6, 9, 10, 11, 11, 12, 15]⟩,
  ⟨0x19e3, 0, 2, [(0xcccc,-2), (0xff00,-2), (0x6666,-1), (0x55aa,1), (0x3c3c,-1), (0x0ff0,1)], [(0x6666,1), (0x5a5a,-2), (0x55aa,1), (0x3c3c,-1), (0x0ff0,-1)], [1, 3, 4, 6, 9, 11, 12, 14]⟩,
  ⟨0x19e6, 0, 1, [(0xff00,-1), (0x55aa,1), (0x33cc,1), (0x0ff0,1)], [(0xf0f0,1), (0x5a5a,-1), (0x3c3c,-1)], [2, 3, 4, 5, 10, 11, 12, 13]⟩,
  ⟨0x1be4, 0, 1, [(0x33cc,1), (0x0ff0,1)], [(0x3c3c,-1)], [2, 3, 4, 5, 10, 11, 12, 13]⟩,
  ⟨0x1ee1, 0, 1, [(0x0ff0,2)], [(0xaaaa,1), (0xcccc,1), (0x6666,1)], [0, 3, 4, 7, 8, 11, 12, 15]⟩,
  ⟨0x3cc3, 0, 1, [], [], [1, 3, 5, 7, 8, 10, 12, 14]⟩,
  ⟨0x6996, 0, 1, [], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]⟩]

def core := records.filter fun c => !([0x3cc3,0x6996].contains c.t) &&
  survivors.any fun r => r.rep == c.t

def singlePin (c : Record) := c.tier != 0 && c.a.length == 1

def countWhere (p : Record → Bool) :=
  tally survivors fun r => core.any fun c => c.t == r.rep && p c

theorem certificates :
    records.map Record.t = (rows.filter fun r => !r.quad).map Row.rep ∧
    records.all verified = true ∧ core.map Record.t = survivors.map Row.rep ∧
    core.all primalOK = true := by decide +kernel

theorem dichotomy :
    countWhere (fun r => r.tier == 0) = (18,4064) ∧
    countWhere (fun r => r.tier != 0) = (11,2528) ∧
    countWhere singlePin = (7,1504) ∧
    countWhere (fun r => r.tier != 0 && r.a.length > 1) = (4,1024) ∧
    countWhere (fun r => r.tier == 1) = (6,1376) ∧
    countWhere (fun r => r.tier == 3) = (5,1152) := by decide +kernel

theorem offset_counts :
    countWhere (fun r => mass r.a == r.den) = (13,3440) ∧
    countWhere (fun r => mass r.a == 3*r.den) = (15,3120) ∧
    countWhere (fun r => mass r.a == 5*r.den) = (1,32) ∧
    ((core.filter singlePin).map Record.t) =
      [0x0369,0x0679,0x06b9,0x06f9,0x166b,0x1689,0x1796] ∧
    core.all (fun r => !singlePin r || r.a.all fun z =>
      z.2 == (r.tier : ℤ) * r.den && points.all fun x =>
        z.1.testBit x || (r.t.testBit x == (r.t.testBit 0 ^^ (character 15).testBit x))) = true :=
  by decide +kernel

def expanded (p : Record → Bool) :=
  tally rows fun r => r.covered || core.any fun c => c.t == r.rep && p c

theorem expansion_counts :
    expanded singlePin = (200,60448) ∧
    expanded (fun r => r.tier == 1) = (199,60320) ∧
    expanded (fun r => r.tier != 0) = (204,61472) := by decide +kernel
