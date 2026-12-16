# Track 95 · Stage 2 verification

The base is `3282131890a5ff5df34dec259e9cb1a7280bd651` on
`explore/seam-17b-williams-6n-grouped-walsh-and-codesign`.
The changes add 27 library modules and five companion files.
The entry point is [track95_master_capstone](../../../RhoFloor/Frontier/Track95.lean).
The [brief](BRIEF.md) fixes the public signatures. The [proof draft](PROOF_DRAFT.md)
describes the finite results and the hypotheses for each complexity conclusion.

## Signed decoder repair

The signed compiler now fixes the polarities and final proof addresses before
the candidate word is chosen. The capstone includes **zero_word_rejection**
and **finite_nonvacuity**. The first theorem exhibits a rejected zero word
with score one. The second verifies the finite compiler, honest filling,
affine projections and estimator on all sixteen two-bit truth tables in
both decoder modes. The asymptotic hierarchy and machine inputs remain
hypotheses.

The negative Lean test first checks the concrete witness against the new
signature. The attempted general contradiction then stops with all three
signs equal to one and a goal of `False`. The scanner checks exercise
short-circuit evaluation, constant comparisons, starred aliases through
sequence operations, inherited methods and callable decorators. Lean
fixtures check nested conditionals and multiline binders both inside
their scope and after the outer name becomes visible again.

## How to read the record

Each shell block is a release check run from `rhofloor` in Bash. The following
text block contains the full stdout, including its final newline when present.
Each check exited successfully. The strict loop stops at the first failure.
The rejection tests capture the expected Lean errors internally and print
one line per confirmed rejection. They modify only temporary copies.

Each verification command ran in a user scope with an 8 GiB memory limit,
no swap, one Lean thread and affinity to CPU 1. The scope manager printed
its transient unit identifier to stderr. No warning or error appeared in
the positive checks. Build cache state and the peak memory line of the
frozen probe may differ on another run.

The two Lean audits inspect 499 kernel declarations. The Python inventory
counts source declarations separately, including private theorem statements.
The standalone audit also visits the definitions of its own program from
`main`. It reads the public signature contract from disk on every run.
The Python verifier pins the two frozen inputs and all 30 files in its
implementation manifest. Its own digest is recorded separately below.

## Frozen Stage 1 inputs

~~~bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 1 env LEAN_NUM_THREADS=1 sha256sum sketches/blueprints/seam_17b_williams_6n_codesign/SEAM_REPORT.md sketches/blueprints/seam_17b_williams_6n_codesign/probe_seam17b.py
~~~

Standard output (264 bytes)

~~~text
6b794b2c1cf45560f96bbb6ba95c3821bce2d998203138d96748e82cd5b1d109  sketches/blueprints/seam_17b_williams_6n_codesign/SEAM_REPORT.md
84aea176715f330db4af1862a920cca30a96d427bf54c4ffd5b6af11bc7e5388  sketches/blueprints/seam_17b_williams_6n_codesign/probe_seam17b.py
~~~

## Lean toolchain

~~~bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 1 env LEAN_NUM_THREADS=1 lake env lean --version
~~~

Standard output (106 bytes)

~~~text
Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)
~~~

## Targeted build

~~~bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 1 env LEAN_NUM_THREADS=1 lake build RhoFloor.Frontier.Track95
~~~

Standard output (42 bytes)

~~~text
Build completed successfully (5133 jobs).
~~~

## Strict check of every source file

~~~bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 1 env LEAN_NUM_THREADS=1 bash -s <<'CHECK95'
set -e
for f in RhoFloor/Frontier/Track95*.lean sketches/frontier_tracks/track95_seam17b_unit_shift_influence_and_slicerank/Audit.lean; do
  lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true "$f"
  printf 'PASS %s\n' "$f"
done
CHECK95
~~~

Standard output (1299 bytes)

~~~text
PASS RhoFloor/Frontier/Track95.lean
PASS RhoFloor/Frontier/Track95Addition.lean
PASS RhoFloor/Frontier/Track95Boundary.lean
PASS RhoFloor/Frontier/Track95Bucket.lean
PASS RhoFloor/Frontier/Track95Capacity.lean
PASS RhoFloor/Frontier/Track95Choice.lean
PASS RhoFloor/Frontier/Track95Circuit.lean
PASS RhoFloor/Frontier/Track95Coefficient.lean
PASS RhoFloor/Frontier/Track95Compiler.lean
PASS RhoFloor/Frontier/Track95Counts.lean
PASS RhoFloor/Frontier/Track95Cover.lean
PASS RhoFloor/Frontier/Track95Distance.lean
PASS RhoFloor/Frontier/Track95Embedding.lean
PASS RhoFloor/Frontier/Track95Exponents.lean
PASS RhoFloor/Frontier/Track95Heap.lean
PASS RhoFloor/Frontier/Track95Influence.lean
PASS RhoFloor/Frontier/Track95Moments.lean
PASS RhoFloor/Frontier/Track95Penalty.lean
PASS RhoFloor/Frontier/Track95Phase.lean
PASS RhoFloor/Frontier/Track95Pivots.lean
PASS RhoFloor/Frontier/Track95Route.lean
PASS RhoFloor/Frontier/Track95Slices.lean
PASS RhoFloor/Frontier/Track95Solver.lean
PASS RhoFloor/Frontier/Track95Threshold.lean
PASS RhoFloor/Frontier/Track95Translate.lean
PASS RhoFloor/Frontier/Track95Vector.lean
PASS RhoFloor/Frontier/Track95Walk.lean
PASS main reaches 17/17 audit definitions (4 source)
PASS sketches/frontier_tracks/track95_seam17b_unit_shift_influence_and_slicerank/Audit.lean
~~~

## Kernel dependency, signature and capstone audit

~~~bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 1 env LEAN_NUM_THREADS=1 lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true --run sketches/frontier_tracks/track95_seam17b_unit_shift_influence_and_slicerank/Audit.lean
~~~

Standard output (2234 bytes)

~~~text
PASS main reaches 17/17 audit definitions (4 source)
RhoFloor.Frontier.Track95Capacity 13 public 29 private 42 total
RhoFloor.Frontier.Track95Addition 4 public 1 private 5 total
RhoFloor.Frontier.Track95Heap 25 public 16 private 41 total
RhoFloor.Frontier.Track95Pivots 9 public 10 private 19 total
RhoFloor.Frontier.Track95Translate 15 public 14 private 29 total
RhoFloor.Frontier.Track95Boundary 4 public 36 private 40 total
RhoFloor.Frontier.Track95Bucket 17 public 2 private 19 total
RhoFloor.Frontier.Track95Cover 12 public 2 private 14 total
RhoFloor.Frontier.Track95Exponents 6 public 6 private 12 total
RhoFloor.Frontier.Track95Choice 5 public 2 private 7 total
RhoFloor.Frontier.Track95Slices 12 public 5 private 17 total
RhoFloor.Frontier.Track95Influence 17 public 2 private 19 total
RhoFloor.Frontier.Track95Circuit 4 public 3 private 7 total
RhoFloor.Frontier.Track95Coefficient 8 public 5 private 13 total
RhoFloor.Frontier.Track95Walk 9 public 4 private 13 total
RhoFloor.Frontier.Track95Penalty 12 public 3 private 15 total
RhoFloor.Frontier.Track95Route 16 public 3 private 19 total
RhoFloor.Frontier.Track95Compiler 31 public 4 private 35 total
RhoFloor.Frontier.Track95Counts 9 public 2 private 11 total
RhoFloor.Frontier.Track95Phase 6 public 3 private 9 total
RhoFloor.Frontier.Track95Distance 9 public 0 private 9 total
RhoFloor.Frontier.Track95Moments 10 public 3 private 13 total
RhoFloor.Frontier.Track95Embedding 3 public 0 private 3 total
RhoFloor.Frontier.Track95Solver 28 public 4 private 32 total
RhoFloor.Frontier.Track95Threshold 16 public 13 private 29 total
RhoFloor.Frontier.Track95Vector 16 public 10 private 26 total
RhoFloor.Frontier.Track95 1 public 0 private 1 total
PASS 27 modules 499 module entries 317 public 182 private
PASS completeness 141 component source theorems + 1 capstone = 142, 87 generated helpers
PASS 499 distinct kernel names
Closure 29397 constants, assumptions #[propext, Classical.choice, Quot.sound]
Closure 29349 constants, assumptions #[propext, Classical.choice, Quot.sound]
PASS 91 kernel definitions
PASS capstone reaches 87/87 source definitions and abbreviations
PASS exact BRIEF signatures 141 theorems and 87 definitions
PASS isDefEq and proof constants 141/141
~~~

## Independent repository audit

~~~bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 1 env LEAN_NUM_THREADS=1 lake env lean --run scripts/Axioms.lean RhoFloor/Frontier/Track95*.lean
~~~

Standard output (1696 bytes)

~~~text
RhoFloor.Frontier.Track95: 1 decls checked, bad=0
RhoFloor.Frontier.Track95Addition: 5 decls checked, bad=0
RhoFloor.Frontier.Track95Boundary: 40 decls checked, bad=0
RhoFloor.Frontier.Track95Bucket: 19 decls checked, bad=0
RhoFloor.Frontier.Track95Capacity: 42 decls checked, bad=0
RhoFloor.Frontier.Track95Choice: 7 decls checked, bad=0
RhoFloor.Frontier.Track95Circuit: 7 decls checked, bad=0
RhoFloor.Frontier.Track95Coefficient: 13 decls checked, bad=0
RhoFloor.Frontier.Track95Compiler: 35 decls checked, bad=0
RhoFloor.Frontier.Track95Counts: 11 decls checked, bad=0
RhoFloor.Frontier.Track95Cover: 14 decls checked, bad=0
RhoFloor.Frontier.Track95Distance: 9 decls checked, bad=0
RhoFloor.Frontier.Track95Embedding: 3 decls checked, bad=0
RhoFloor.Frontier.Track95Exponents: 12 decls checked, bad=0
RhoFloor.Frontier.Track95Heap: 41 decls checked, bad=0
RhoFloor.Frontier.Track95Influence: 19 decls checked, bad=0
RhoFloor.Frontier.Track95Moments: 13 decls checked, bad=0
RhoFloor.Frontier.Track95Penalty: 15 decls checked, bad=0
RhoFloor.Frontier.Track95Phase: 9 decls checked, bad=0
RhoFloor.Frontier.Track95Pivots: 19 decls checked, bad=0
RhoFloor.Frontier.Track95Route: 19 decls checked, bad=0
RhoFloor.Frontier.Track95Slices: 17 decls checked, bad=0
RhoFloor.Frontier.Track95Solver: 32 decls checked, bad=0
RhoFloor.Frontier.Track95Threshold: 29 decls checked, bad=0
RhoFloor.Frontier.Track95Translate: 29 decls checked, bad=0
RhoFloor.Frontier.Track95Vector: 26 decls checked, bad=0
RhoFloor.Frontier.Track95Walk: 13 decls checked, bad=0
TOTAL: 27 modules, 499 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
~~~

## Stage 1 replay

~~~bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 1 env LEAN_NUM_THREADS=1 python3 -W error -B sketches/blueprints/seam_17b_williams_6n_codesign/probe_seam17b.py
~~~

Standard output (703 bytes)

~~~text
LowMC: n, boxes, rounds, vector, equality, rounds in 3n/6n
128 10 20 600 727 12 25
192 10 30 900 1091 19 38
256 10 38 1140 1395 25 51
129 43 4 516 644 3 6
192 64 4 768 959 3 6
255 85 4 1020 1274 3 6
short parity tests, sampled assignments, max bill at n=100 48 1152 274
tree boundary tests, max boundary, forward evaluations 95 10 301824
n=6 sweep: gates, min raw both-mixed (3+3, 4+2), max affine helper flat, max all-coset quadratic dimension
6 0 0 3 2
9 0 0 3 3
12 0 0 2 3
18 2 1 2 3
36 8 6 1 3
F,G tests, flat tests, ungrouped-key bucket calls, matched tiles 8 25 628 524
projection maps, route edges, influence calls, proof positions, honest/corrupt tables 512 20 1178 3412 256 3612
peak KiB 15448
~~~

## Verifier digest

~~~bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 1 env LEAN_NUM_THREADS=1 sha256sum sketches/frontier_tracks/track95_seam17b_unit_shift_influence_and_slicerank/verify_track95.py
~~~

Standard output (160 bytes)

~~~text
0bb57e32028571a5ad844ba387cfb0ce7be0dcf588943884c0000239454b4d96  sketches/frontier_tracks/track95_seam17b_unit_shift_influence_and_slicerank/verify_track95.py
~~~

## Pinned source checks, controls and finite calculations

~~~bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 1 env LEAN_NUM_THREADS=1 python3 -W error -B sketches/frontier_tracks/track95_seam17b_unit_shift_influence_and_slicerank/verify_track95.py
~~~

Standard output (525 bytes)

~~~text
PASS 27 modules, 259 Lean declarations, 87 definitions
PASS 65 reachable Python functions and methods
PASS both signed decoders on all 16 words, including zero
PASS 16 penalty rows and 32768 signed two-rail walks
PASS 160 signed integer buckets and 7 exact binomial bills
PASS 36 biased moments, rate 2.9570171875 and 6 schedules
PASS 2/2 frozen inputs and 30/30 implementation pins
PASS mutation rejections {'audit': 6, 'coverage': 3, 'frozen': 2, 'length': 1, 'pin': 30, 'python': 167, 'token': 10, 'unused': 67, 'uri': 1}
~~~

## Lean rejection tests on temporary copies

~~~bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 1 env LEAN_NUM_THREADS=1 bash -s <<'CHECK95'
set -euo pipefail
P=sketches/frontier_tracks/track95_seam17b_unit_shift_influence_and_slicerank
D=$(mktemp -d /tmp/track95-audit-XXXXXXXX)
trap 'rm -rf "$D"' EXIT
sed '/^def main :/i opaque unusedProbe : Nat := 37' "$P/Audit.lean" >"$D/Unused.lean"
cp "$P/Audit.lean" "$D/Trailing.lean"
printf '\ndef afterGuard := 0\n' >>"$D/Trailing.lean"
sed 's/^RhoFloor.Track95.finite_nonvacuity : /RhoFloor.Track95.finite_nonvacuity : False → /' "$P/BRIEF.md" >"$D/Weak.md"
sed "s|$P/BRIEF.md|$D/Weak.md|" "$P/Audit.lean" >"$D/Weak.lean"
negative95() {
  local name=$1 expected=$2
  if lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true --run "$D/$name.lean" >"$D/log" 2>&1; then
    printf 'unexpected acceptance of %s\n' "$name"
    exit 1
  fi
  grep -Fq "$expected" "$D/log" || { cat "$D/log"; exit 1; }
  printf 'PASS rejected %s with %s\n' "$name" "$expected"
}
negative95 Unused 'Unreachable audit definition'
negative95 Trailing 'Trailing code after final audit command'
negative95 Weak 'BRIEF signature mismatch'
CHECK95
~~~

Standard output (172 bytes)

~~~text
PASS rejected Unused with Unreachable audit definition
PASS rejected Trailing with Trailing code after final audit command
PASS rejected Weak with BRIEF signature mismatch
~~~

## Zero-word proof and failed contradiction

~~~bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 1 env LEAN_NUM_THREADS=1 bash -s <<'CHECK95'
set -euo pipefail
scratch=$(mktemp -d /tmp/track95-zero-XXXXXXXX)
trap 'rm -rf "$scratch"' EXIT
cat >"$scratch/Zero.lean" <<'LEAN'
import RhoFloor.Frontier.Track95
open RhoFloor.Track74 RhoFloor.Track95

example : compiledSeed 2 1 (modelSigns 1) (fun _ _ => ![1,0])
    (fun _ _ => 0) (baseEdge (n := 2) 1) False 1 1 :=
  zero_word_rejection.1
LEAN
strict95() {
  lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true "$1"
}
strict95 "$scratch/Zero.lean"
printf 'PASS signed zero word with rejection and score one\n'
cat >>"$scratch/Zero.lean" <<'LEAN'

example {X : Type} (L K : ℕ) (σ : Fin L → Fin 3 → F) (final : Fin L → Fin 3 → X)
    (e : X → X → Prop) (g : Prop) (s : ℝ) :
    ¬ compiledSeed L K σ final (fun _ _ => 0) e g 1 s := by
  intro h
  obtain ⟨hb,x,z,u,v,p,q,hp,hq,transport,_⟩ := h
  have same := transport (by simp [decode])
  have rejected : ∃ j, violation (fun _ _ => 0) (σ j) (final j) = 1 := by
    rw [rejection] at hb
    split at hb
    · assumption
    exact (one_ne_zero hb).elim
  obtain ⟨j,hj⟩ := rejected
  unfold violation at hj
  simp only [← same] at hj
  simp [literal,decode] at hj
LEAN
if strict95 "$scratch/Zero.lean" >"$scratch/log" 2>&1; then exit 1; fi
grep -Fq 'unsolved goals' "$scratch/log"
grep -Fq '(σ j 0 = 1 ∧ σ j 1 = 1) ∧ σ j 2 = 1' "$scratch/log"
grep -Fq '⊢ False' "$scratch/log"
printf 'PASS rejected zero-word contradiction, signed product survives\n'
CHECK95
~~~

Standard output (114 bytes)

~~~text
PASS signed zero word with rejection and score one
PASS rejected zero-word contradiction, signed product survives
~~~

## Independent scanner fixtures

~~~bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 1 env LEAN_NUM_THREADS=1 bash -s <<'CHECK95'
set -euo pipefail
scratch=$(mktemp -d /tmp/track95-scanner-XXXXXXXX)
trap 'rm -rf "$scratch"' EXIT
cat >"$scratch/replay.py" <<'PYTHON'
import importlib.util, sys
spec = importlib.util.spec_from_file_location("verifier", sys.argv[1])
v = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = v
spec.loader.exec_module(v)
fails = []
def check(group, tests, positive=False):
    fail = []
    for src in tests:
        try:
            if group == 'Lean':
                v.check_defs(v.declarations('A', src), {'A':set()})
            else:
                v.python_inventory(src)
            passed = True
        except v.Failure as e:
            assert e.category == ('unused' if group=='Lean' else 'python'), str(e)
            passed = False
        if passed != positive:
            fail.append(src)
    print(group, len(tests)-len(fail), '/', len(tests))
    for src in fail:
        print('FAILED',repr(src))
    fails.extend(fail)
dead = 'def dead(): pass\n'
check('CFG', [dead+x for x in (
    'if True and False: dead()', 'while not True: dead()', '(True and False) and dead()',
    '1 if (not False) else dead()', 'if False or (1 and 0): dead()', '1 > 2 > dead()',
    'if [1, +2] != [1, -~1]: dead()', 'if not {1: (2,)}: dead()', 'if 2 in {1,3}: dead()',
    '1 if True else dead()', 'dead() if False else 1','False and dead()', 'True or dead()',
    'if False: dead()', 'while False: dead()', 'def f():\n return\n dead()\nf()', 'raise Error\ndead()',
    'for i in [1]:\n break\n dead()', 'for j in (1,):\n continue\n dead()',
    'def f():\n try: return\n finally: pass\n dead()\nf()',
    'def f():\n try: pass\n finally: raise E\n dead()\nf()',
    '[x for x in [1] if x if (dead:=0)]\ndead', '[x for x in [1] if True if (dead:=0)]\ndead',
    'try:\n dead = 1 + 1\n raise ValueError()\nexcept ValueError: pass\ndead',
    'try:\n dead = 2*3+4\n raise ValueError()\nexcept ValueError: dead()',
    'while True:\n continue\ndead()')])
check('live branches',[dead+x for x in ('if not (True and False): dead()', 'False or dead()',
      'if 2 in [1, 2]: dead()', 'dead() if 2 + 2 == 4 else 1')], True)
aliases=[]
rows=['(C,) + ()', '() + (C,)', '(C,) * 1', '(C,) * 2', '(C,) or ()', '() or (C,)', '[C] + []',
      '2 * (() + (C,))', '((C,) * 0 or (C,)) + ()']
pats=[lhs+' = '+rhs for lhs in ('D, *_','*_, D') for rhs in rows]
for pat in pats+['D, *_ = (C,)', '*_, D = (C,)', '(D,*_),*other = ((C,),)', '*other, [*_, D] = ((C,),)', '(*_,D), = ((C,),)']:
    aliases.append('class C:\n def dead(self): pass\n'+pat+'\nD.dead = 0\nC.dead')
    reset=pat.replace('C','clear')
    aliases.append(dead+'def clear():\n global dead\n dead=0\n'+reset+'\nD()\ndead')
    aliases.append('def outer():\n def dead(): pass\n def clear():\n  nonlocal dead\n  dead=0\n '+reset+'\n D()\n return dead\nouter()')
check('starred',aliases)
live = 'class C:\n def live(self): pass\n'
check('live aliases',[live+pat+'\nD().live()' for pat in pats], True)
check('receivers',[live+x for x in (
    '(True and C()).live()', '(False or C()).live()', '(C() if cond else C()).live()',
    'class Sub(C):\n def live(self): super().live()\nSub().live()',
    'class Sub(C):\n def f(self): super(Sub, self).live()\nSub().f()',
    'def f(x=C()): x.live()\nf()', 'def f(x): x.live()\nf(C())','def f(x): x.live()\nf(x=C())',
    'def f(x): x.live()\nf(*(C(),))','def f(x): x.live()\nf(**{"x":C()})',
    'def f(*args): args[0].live()\nf(C())','def f(**kwargs): kwargs["x"].live()\nf(x=C())',
    'def f(*args): args[-1].live()\na=(1,C())\nf(*a)', 'def f(**kwargs): kwargs["x"].live()\nb={"x":C()}\nf(**b)',
    'class D(C): pass\nD().live()', 'def g(): return C()\ng().live()',
    'async def g(): return C()\nasync def f(): (await g()).live()\nf()',
    'def dec(f): f()\n@dec\ndef f(): C().live()')], True)
check('unused methods',[live+x for x in (
    '(False and C()).live()', '(True or C()).live()', '(C() if False else None).live()',
    'class Sub(C):\n def f(self): super().other()\nSub().f()')])
dec = 'class Dec:\n def __call__(self, fn): return '
check('decorator',[dec+'fn()\n@Dec()\ndef live(): pass'], True)
check('ignored function',[dec+'0\n@Dec()\ndef dead(): pass'])
shadows=[]
for kind in ['opaque','def']:
    for term in ['if let .some dead := some 1\n then dead\n else 0',
        'if let .some dead := some 1\n    then (if False then 0 else dead)\n    else 0',
        '    (fun dead\n  ↦\n dead) 1',
        'match some 1 with\n | .some dead =>\n   dead\n | none => 0',
        'let ⟨dead, y⟩ := (1,2)\n dead','(fun dead ↦\n dead) 1', '(fun\n dead\n ↦ dead) 1',
        'let .some dead := some 1 | 0\n dead']:
        shadows.append(kind+' dead : Nat := 0\ntheorem x : (\n '+term+') = 1 := rfl')
    shadows.append(kind+' dead : Nat := 0\ntheorem x : ∃!\n dead : Nat,\n dead = 1 := by simp')
    shadows.append(kind+' dead : Nat := 0\ntheorem t :\n    ∃! dead : Nat,\n  dead = 1 := by simp')
for term in ['if let .some s := some 1\n    then (if False then 0 else s.dead)\n    else 0',
             '    (fun s ↦\n  (fun t ↦ s.dead) 1) 1',
             'if let .some s := some 1\n then s.dead\n else 0',
             'match some 1 with\n | .some s =>\n   s.dead\n | none => 0',
             '(fun s ↦\n s.dead) 1']:
    shadows.append('structure S where\n value : Nat\ndef S.dead (s : S) := s.value\ntheorem t (s : S) : (\n '+term+') = 1 := rfl')
check('Lean',shadows)
base='def dead : Nat := 0\ntheorem t : '
check('Lean',[base+x for x in (
    '(if let .some dead := some 1 then (if True then dead else 0) else dead) = 1 := rfl',
    '(∃! dead : Nat, dead = 1) ∧ dead = 0 := by simp',
    '((fun dead ↦ dead) 0) = dead := rfl')], True)
sys.exit(bool(fails))
PYTHON
python3 -W error -B "$scratch/replay.py" sketches/frontier_tracks/track95_seam17b_unit_shift_influence_and_slicerank/verify_track95.py
CHECK95
~~~

Standard output (171 bytes)

~~~text
CFG 26 / 26
live branches 4 / 4
starred 69 / 69
live aliases 18 / 18
receivers 18 / 18
unused methods 4 / 4
decorator 1 / 1
ignored function 1 / 1
Lean 25 / 25
Lean 3 / 3
~~~

## Whitespace checks

~~~bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 1 env LEAN_NUM_THREADS=1 bash -ec 'git diff --cached --check && git diff --check'
~~~

Standard output (0 bytes)

~~~text
~~~
