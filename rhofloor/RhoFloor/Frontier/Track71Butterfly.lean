module

public import RhoFloor.Frontier.Track71Flow
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace RhoFloor.Track71
open Finset

variable {k : ℕ}

def xorOver (x : Fin k → Bool) (s : Finset (Fin k)) :=
  decide ((∑ i ∈ s, if x i then (1 : ZMod 2) else 0) = 1)

def xorAll (x : Fin k → Bool) := xorOver x univ
def xorExcept (j : Fin k) (x : Fin k → Bool) := xorOver x (univ.erase j)

theorem butterfly_recover (x : Fin k → Bool) (j : Fin k) :
    (xorAll x ^^ xorExcept j x) = x j := by
  unfold xorAll xorExcept xorOver
  rw [← sum_erase_add _ _ (mem_univ j)]
  generalize (∑ i ∈ univ.erase j, if x i then (1 : ZMod 2) else 0) = a
  revert a
  cases x j <;> decide

/-- A bypass terminates at a wrong sink. From the bridge entrance there
is only one outgoing arc. -/
inductive Port (k : ℕ)
  | src (i : Fin k)
  | left
  | right
  | dst (i : Fin k)
  deriving DecidableEq

open Port

inductive Arc : Port k → Port k → Prop
  | enter (i) : Arc (.src i) .left
  | bridge : Arc .left .right
  | exit (i) : Arc .right (.dst i)
  | bypass (i j) : i ≠ j → Arc (.src i) (.dst j)

inductive DirectedPath : Port k → Port k → List (Port k × Port k) → Prop
  | nil (i) : DirectedPath i i []
  | step {u v w es} : Arc u v → DirectedPath v w es → DirectedPath u w ((u,v) :: es)

theorem butterfly_directed_unique {i : Fin k} {es}
    (p : DirectedPath (.src i) (.dst i) es) :
    es = [(.src i,.left),(.left,.right),(.right,.dst i)] := by
  cases p with
  | step h p =>
    cases h with
    | bypass =>
      cases p with
      | nil => contradiction
      | step h _ => cases h
    | enter =>
      cases p with
      | step h p =>
        cases h
        cases p with
        | step h p =>
          cases h
          cases p with
          | nil => rfl
          | step h _ => cases h

/-- All fractional loads for a commodity can be added on its unique path. -/
def directedFeasible (k : ℕ) (r : ℚ) :=
  0 ≤ r ∧ ∃ paths : Fin k → List (Port k × Port k),
    (∀ i, DirectedPath (.src i) (.dst i) (paths i)) ∧
    ∀ e, ∑ i, (if e ∈ paths i then r else 0) ≤ 1

theorem butterfly_directed_optimum (hk : 0 < k) (r : ℚ) :
    directedFeasible k r ↔ 0 ≤ r ∧ r ≤ 1 / k := by
  have hp : 0 < (k : ℚ) := by positivity
  rw [le_div_iff₀ hp,mul_comm r]
  constructor
  · rintro ⟨hr,p,hp',hc⟩
    refine ⟨hr,?_⟩
    have he (i : Fin k) : (Port.left,Port.right) ∈ p i := by
      rw [butterfly_directed_unique (hp' i)]
      simp
    simpa [he] using hc (.left,.right)
  rintro ⟨hr,hb⟩
  refine ⟨hr,fun i => [(.src i,.left),(.left,.right),(.right,.dst i)],?_,?_⟩
  · exact fun i => .step (.enter i) (.step .bridge (.step (.exit i) (.nil _)))
  · intro e
    apply le_trans (b := ∑ _ : Fin k, r)
    · exact sum_le_sum fun i _ => by split <;> first | exact le_rfl | exact hr
    · simpa using hb


/-- Source vertices 0,1, bridge 2--3, destinations 4,5. -/
def butterfly : UGraph (Fin 6) where
  adj u v := s(u,v) ∈ ({s(0,2),s(1,2),s(2,3),s(3,4),s(3,5),s(0,5),s(1,4)} :
    Finset (Sym2 (Fin 6)))
  symm := by intro u v h; rwa [show s(v,u) = s(u,v) from Sym2.eq_swap]
  loopless := by decide
  dec := by unfold DecidableRel; infer_instance

def butterflyPairs : Fin 2 → Fin 6 × Fin 6
  | 0 => (0,4)
  | 1 => (1,5)

def threeHop {V : Type} {G : UGraph V} {a b c d : V} (p : G.adj a b) (q : G.adj b c)
    (r : G.adj c d) : UWalk G a d := .cons p (.cons q (.cons r .nil))

def butterflyPaths : ∀ i, Routes butterfly (butterflyPairs i).1 (butterflyPairs i).2
  | 0 => [(1/2,threeHop (b := 2) (c := 1) (by decide) (by decide) (by decide)),
          (1/2,threeHop (b := 5) (c := 3) (by decide) (by decide) (by decide))]
  | 1 => [(1/2,threeHop (b := 2) (c := 0) (by decide) (by decide) (by decide)),
          (1/2,threeHop (b := 4) (c := 3) (by decide) (by decide) (by decide))]

set_option maxHeartbeats 2000000 in
def butterflyFlow : MCFlow butterfly butterflyPairs 1 where
  paths := butterflyPaths
  nonneg := by decide +kernel
  amount := by decide +kernel
  capacity := by
    have h : ∀ u v : Fin 6, ∑ i, load s(u,v) (butterflyPaths i) ≤ 1 := by decide +kernel
    intro e _
    exact Sym2.inductionOn e h

/-- The cut {0,5} separates both demands and contains only two edges. -/
def bank (v : Fin 6) : Bool := v == 0 || v == 5

theorem butterfly_crosses {u v : Fin 6} (p : UWalk butterfly u v) (h : bank u ≠ bank v) :
    s(0,2) ∈ p.edges ∨ s(3,5) ∈ p.edges := by
  have cut : ∀ x y, butterfly.adj x y → bank x ≠ bank y →
      s(0,2) = s(x,y) ∨ s(3,5) = s(x,y) := by decide +kernel
  induction p with
  | nil => contradiction
  | @cons x y z ha p ih =>
    rw [SimpleGraph.Walk.edges_cons,List.mem_cons,List.mem_cons]
    by_cases he : bank x = bank y
    · exact (ih (he ▸ h)).imp Or.inr Or.inr
    · exact (cut x y ha he).imp Or.inl Or.inl

theorem butterfly_cut_load {u v : Fin 6} (ps : Routes butterfly u v)
    (hn : ∀ p ∈ ps, 0 ≤ p.1) (h : bank u ≠ bank v) :
    mass ps ≤ load s(0,2) ps + load s(3,5) ps := by
  induction ps with
  | nil => simp [mass,load]
  | cons p ps ih =>
    obtain ⟨q,w⟩ := p
    have hw : 1 ≤ w.edges.count s(0,2) + w.edges.count s(3,5) := by
      rcases butterfly_crosses w h with e|e <;> have := List.count_pos_iff.mpr e <;> omega
    have hw' : (1 : ℚ) ≤ w.edges.count s(0,2) + (w.edges.count s(3,5) : ℚ) := by
      exact_mod_cast hw
    have hq : 0 ≤ q := hn (q,w) (by simp)
    have hps := ih fun p hp => hn p (by simp [hp])
    simp only [mass,load]
    linarith [mul_le_mul_of_nonneg_left hw' hq]

theorem butterfly_optimum : Nonempty (MCFlow butterfly butterflyPairs 1) ∧
    ∀ r, MCFlow butterfly butterflyPairs r → r ≤ 1 := by
  refine ⟨⟨butterflyFlow⟩,fun r F => ?_⟩
  have hc : ∀ i, bank (butterflyPairs i).1 ≠ bank (butterflyPairs i).2 := by decide
  have h := sum_le_sum (s := univ) fun i _ =>
    butterfly_cut_load (F.paths i) (F.nonneg i) (hc i)
  simp only [F.amount,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat] at h
  linarith [F.capacity s(0,2) ((mem_edges _).mpr (by decide)),
    F.capacity s(3,5) ((mem_edges _).mpr (by decide))]

end RhoFloor.Track71
