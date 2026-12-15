module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace RhoFloor.Track76.Reversal
open Filter Topology

/-- Direct, exit reversal through j, entry reversal through j, and
the extra three-bypass path indexed by a distinct ordered pair j,l. -/
inductive Node (I : Type)
  | s (i : I) | t (i : I) | c (i : I) | a | b
  deriving DecidableEq

namespace Node
variable {I : Type}

def wire : Node I → Node I → Prop
  | s _, a | a, b | b, t _ => True
  | s i, c j => i ≠ j
  | c i, t j => i = j
  | _, _ => False

def valid (xs : List (Node I)) := xs.IsChain (fun u v => wire u v ∨ wire v u)

theorem reversals (i j : I) (h : i ≠ j) :
    valid [s i,a,b,t i] ∧ valid [s i,c j,t j,b,t i] ∧
    valid [s i,a,s j,c i,t i] := by
  simp [valid,wire,h,h.symm]

theorem extra (i j l : I) (h : i ≠ j) (h' : l ≠ j) (h'' : l ≠ i) :
    valid [s i,c j,s l,c i,t i] := by
  simp [valid,wire,h,h',h'']

def outside : Node I → Bool
  | s _ | a | c _ => false
  | b | t _ => true

theorem mixer_cut (u v : Node I) (h : wire u v) :
    outside u ≠ outside v ↔ (u = a ∧ v = b) ∨ ∃ i, u = c i ∧ v = t i := by
  cases u <;> cases v <;> simp_all [wire,outside]

end Node

def direct (k : ℝ) := 1/k
def detour (k : ℝ) := 1/(2*k)
def bonus (k : ℝ) := 1/(k*(k-1)*(k-2))

/-- Entry and exit have identical multiplicity. Bypass inputs have
two uses, mixer outputs receive both uses for every other source. -/
theorem isolated {k : ℝ} (hk : 2 ≤ k) :
    direct k + 2*(k-1)*detour k = 1 ∧ k*direct k = 1 ∧
    direct k + (k-1)*detour k + (k-1)*detour k = 1 ∧
    2*detour k = 1/k ∧ (k-1)*(2*detour k) = (k-1)/k ∧ (k-1)/k < 1 := by
  have h : 0 < k := by linarith
  unfold direct detour
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> field_simp <;> linarith

/-- Ordered triples with one prescribed source or mixer have
(k-1)(k-2) choices. Fixing a bypass in any one of its three positions
leaves k-2 choices for the third index. -/
theorem mixer_improvement {k : ℝ} (hk : 3 ≤ k) :
    1 + (k-1)*(k-2)*bonus k = 1 + 1/k ∧
    (k-1)/k + (k-1)*(k-2)*bonus k = 1 ∧
    1/k + 3*(k-2)*bonus k ≤ 1 ∧ 1 < 1 + 1/k ∧ k*(1+1/k) = k+1 := by
  have h : 0 < k := by linarith
  have h1 : 0 < k-1 := by linarith
  have h2 : 0 < k-2 := by linarith
  unfold bonus
  refine ⟨?_,?_,?_,?_,?_⟩ <;> field_simp <;> nlinarith

theorem mixer_upper {k R : ℝ} (hk : 0 < k) (cut : k * R ≤ k+1) : R ≤ 1+1/k := by
  field_simp
  linarith

/-- State is spine mass, reversed spine mass, shared mixer load.
The negative term removes the immediately retraced mixer segment. -/
def localStep (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (3*p.1/4+1/4, 3*p.2.1/4+1/4, p.2.2+(p.1-p.2.1)/4-p.2.1/4+1/4)

def localState : ℕ → ℝ × ℝ × ℝ
  | 0 => (1,0,0)
  | n+1 => localStep (localState n)

theorem cascade (L : ℕ) :
    localState L = (1,1-(3/4:ℝ)^L,2*(1-(3/4:ℝ)^L)) := by
  induction L with
  | zero => norm_num [localState]
  | succ L ih =>
    rw [localState,ih,pow_succ]
    simp only [localStep,Prod.mk.injEq]
    exact ⟨by norm_num,by ring,by ring⟩

theorem third : (localState 3).2.2 = 37/32 := by rw [cascade]; norm_num

theorem overload (L : ℕ) (h : 3 ≤ L) : 1 < (localState L).2.2 := by
  have hh := pow_le_pow_of_le_one (show (0:ℝ) ≤ 3/4 by norm_num) (by norm_num) h
  rw [cascade]
  dsimp
  linarith

theorem cascade_limit : Tendsto (fun L => (localState L).2.2) atTop (𝓝 2) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 3/4 by norm_num)
    (by norm_num)
  simpa [cascade] using ((tendsto_const_nhds (x := (1:ℝ))).sub h).const_mul 2

/-- On each stage of the ladder, old and new commodities each use
one half of each of the four sides. The new source and the continuing
sink each use two halves of their stubs. -/
inductive Segment
  | entry | bridge | exit | side | newSource | continuing | shared | bypass
  deriving DecidableEq

def spineHalf : Segment → ℕ
  | .entry | .bridge | .exit | .side => 1
  | .continuing => 2
  | _ => 0

def lateralHalf : Segment → ℕ
  | .entry | .bridge | .exit | .side => 1
  | .newSource => 2
  | _ => 0

theorem zigzag : (∀ e : Segment, spineHalf e + lateralHalf e ≤ 2) ∧
    spineHalf .shared + lateralHalf .shared = 0 := by
  exact ⟨fun e => by cases e <;> decide, rfl⟩

/-- Each stage is a square (p,a,q,t), with fresh source s attached
to a. The old commodity goes from p to q along the two opposite
sides, the fresh one from s to t via a. -/
theorem square (p a q t s : ℝ) :
    ((a-p)+(q-a))/2 + ((t-p)+(q-t))/2 = q-p ∧
    ((a-s)+(p-a)+(t-p))/2 + ((a-s)+(q-a)+(t-q))/2 = t-s := by
  constructor <;> ring

theorem join_squares (b : ℕ → ℝ) (L : ℕ) (sink : ℝ) :
    (∑ i ∈ Finset.range L, (b (i+1)-b i)) + (sink-b L) = sink-b 0 := by
  rw [Finset.sum_range_sub]
  ring

/-- For L ≥ 2, the first square plus the second lateral sink
separates three pairs on three unit edges. For L=1 take the two
opposite terminals and their mixer on one side. -/
theorem ladder_upper (L : ℕ) (R : ℝ)
    (cut : if L = 1 then 2*R ≤ 2 else 3*R ≤ 3) : R ≤ 1 := by
  split at cut <;> linarith

end RhoFloor.Track76.Reversal
