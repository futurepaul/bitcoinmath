module

public import RhoFloor.Frontier.Track83Atlas
public import RhoFloor.Frontier.Track83NC03
public import RhoFloor.Frontier.Track83Goldreich
public import RhoFloor.Frontier.Track83Entry

@[expose] public section
namespace RhoFloor.Track83
open Track73 Track73.Atlas Finset
noncomputable section

/-- The dummy first input in each ternary table can reuse a live pin. -/
def quadPin (a b c : F) := table 0x03fc ![toBool c, !toBool a, !toBool b, !toBool c]
def cubicPin (a b c d : F) := table 0x01fe ![!toBool a, !toBool b, !toBool c, !toBool d]
def xorThree (a b c : F) := table 0x3cc3 ![toBool c, toBool a, toBool b, !toBool c]
def xorFour (a b c d : F) := table 0x6996 ![toBool a, toBool b, toBool c, toBool d]

theorem gate_library (a b c d : F) :
    toBool (a*b+c) = quadPin a b c ∧ toBool (a*b-c) = quadPin a b c ∧
    toBool (a*b*c+d) = cubicPin a b c d ∧
    toBool (a-b-c) = xorThree a b c ∧ toBool (a-b+c) = xorThree a b c ∧
    toBool (a+b-c) = xorThree a b c ∧ toBool (a+b+c-d) = xorFour a b c d := by
  unfold quadPin cubicPin xorThree xorFour
  rw [(masks _).1,(masks _).2.1,(masks _).2.2.1,(masks _).2.2.2]
  revert a b c d
  decide +kernel

variable {n : ℕ}

theorem uv_local (U V : Bits (n+2)) (m : PathMask n) :
    let y := uvCode U V m
    let j := Fin.last (n+1)
    toBool y.1.1 = quadPin (U 0) (V 0) (m.1 0) ∧
    toBool y.2 = quadPin (U j) (V j) (m.1 (Fin.last n)) ∧
    ∀ i : Fin n,
      toBool (y.1.2.1 i) = quadPin (U i.castSucc.succ) (V i.castSucc.succ) (m.2 i) ∧
      toBool (y.1.2.2 i) = xorThree (m.1 i.succ) (m.1 i.castSucc) (m.2 i) := by
  intro y j
  exact ⟨(gate_library _ _ _ 0).1, (gate_library _ _ _ 0).2.1, fun i =>
    ⟨(gate_library _ _ _ 0).1,(gate_library _ _ _ 0).2.2.2.1⟩⟩

theorem p5_local (a b c d e r s : Bits n) :
    let y := encOne a b c d e r
    let z := encTwo a b c d e (r,s)
    decOne y = pFive a b c d e ∧ decTwo z = pFive a b c d e ∧
    ∀ i, toBool (y.1 i) = quadPin (d i) (e i) (r i) ∧
         toBool (y.2 i) = xorFour (a i) (b i) (c i) (r i) ∧
         toBool (z.1 i) = quadPin (d i) (e i) (r i) ∧
         toBool (z.2.1 i) = xorThree (a i) (r i) (s i) ∧
         toBool (z.2.2 i) = xorThree (b i) (c i) (s i) := by
  intro y z
  refine ⟨by dsimp [decOne,y,encOne,pFive]; abel,by dsimp [decTwo,z,encTwo,pFive]; abel,fun i => ?_⟩
  exact ⟨(gate_library _ _ _ 0).1,(gate_library _ _ _ _).2.2.2.2.2.2,
    (gate_library _ _ _ 0).1,(gate_library _ _ _ 0).2.2.2.2.1,(gate_library _ _ _ 0).2.2.2.2.2.1⟩

/-- Every split entry contributes one output in addition to its fresh coins. -/
theorem aik_outputs (n : ℕ) (hn : 0 < n) :
    (∑ j ∈ range n, ∑ t ∈ range (j+1), (splits t 2 + 1)) +
      (∑ t ∈ range (n+1), (splits (3*t+t.choose 2) (if t = n then 1 else 2) + 1)) =
      aikBits (n+1) + 1 := by
  have h := aik_count n hn
  unfold regularMasks lastMasks at h
  simp only [sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one]
  rw [column_sum]
  rw [Nat.choose_succ_succ,Nat.choose_one_right] at h
  rw [← h]
  ac_rfl

theorem aik_sizes : aikBits 2 = 6 ∧ aikBits 3 = 23 ∧ aikBits 4 = 54 ∧ aikBits 10 = 758 := by
  decide +kernel
