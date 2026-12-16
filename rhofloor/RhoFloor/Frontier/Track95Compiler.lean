module

public import RhoFloor.Frontier.Track95Penalty
public import RhoFloor.Frontier.Track95Route
public import RhoFloor.Frontier.Track95Influence

@[expose] public section
noncomputable section
namespace RhoFloor.Track95
open RhoFloor.Track74 RhoFloor.Track88
open Finset hiding val
open scoped BigOperators

variable {I : Type} [DecidableEq I]

theorem suffix_filling {p q : Wiring I} (h : Step p q) (T : (Option I → F) → F) :
    ∃ U : (Option I → F) → F, ∀ x : I → F, U (readWire x ∘ p) = T (readWire x ∘ q) := by
  obtain ⟨i,a,rfl,ha⟩ := h
  have e : ∃ f : (Option I → F) → F, ∀ x : I → F, f (readWire x ∘ p) = readWire x a := by
    rcases ha with ha|⟨j,hj⟩
    · exact ⟨fun _ => a.2,fun x => by simp [readWire,ha]⟩
    exact ⟨fun z => z j+(p j).2+a.2,fun x => by simp [readWire,hj,cancel]⟩
  obtain ⟨f,hf⟩ := e
  refine ⟨fun z => T (Function.update z i (f z)),fun x => congrArg T ?_⟩
  funext j
  by_cases eq : j = i
  · subst j
    simp [hf]
  simp [eq]

theorem route_sound {k : ℕ} (a : ℕ → F)
    (ok : ∀ i < k, a i+a (i+1) = 0) : a 0 = a k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := ok k (by omega)
    exact (ih (fun i hi => ok i (by omega))).trans
      ((show ∀ x y : F, x+y = 0 → x = y by decide) _ _ h)

theorem branch_average {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (key : X → Y) (f : X → ℝ) :
    (𝔼 x, f x) = ∑ y, ((univ.filter fun x => key x = y).card : ℝ)/Fintype.card X *
      (𝔼 x ∈ univ.filter (fun x => key x = y), f x) := by
  rw [expect_eq_sum_div_card,← sum_fiberwise univ key f,div_eq_mul_inv,sum_mul,card_univ]
  apply sum_congr rfl
  intro y _
  rw [div_eq_mul_inv,mul_right_comm,card_mul_expect]

variable {X : Type}

/-- A physical path carries one signed interaction and two lists of paid copies. -/
def realizes (C : X → F → F) (e : X → X → Prop) (x y : X) (a z : ℝ) :=
  ∃ s t l r, Walk e x s l ∧ e s t ∧ Walk e t y r ∧
    z = toll C a l + edge C a 0 s t + toll C a r

theorem paid_pair {C : X → F → F} {e : X → X → Prop} {x y : X} {a z : ℝ}
    (h : realizes C e x y a z) : a*val (decode C x+decode C y) ≤ z := by
  obtain ⟨s,t,l,r,hl,_,hr,rfl⟩ := h
  simpa only [zero_add] using walk_domination hl hr C a 0

def pairWeights : Fin 4 → ℝ := ![-1/2,1,1,-1/2]

def singles (u v w z : F) := (-val u-val v+val w+3*val z)/2

theorem clause_compiled (C : X → F → F) (e : X → X → Prop)
    (u v w z : X) (cost : Fin 4 → ℝ)
    (paths : ∀ i, realizes C e (![u,u,v,z] i) (![v,z,z,w] i) (pairWeights i) (cost i)) :
    penalty (decode C u) (decode C v) (decode C w) (decode C z) ≤
      singles (decode C u) (decode C v) (decode C w) (decode C z) + ∑ i, cost i := by
  have a := paid_pair (paths 0)
  have b := paid_pair (paths 1)
  have c := paid_pair (paths 2)
  have d := paid_pair (paths 3)
  simp [pairWeights] at a b c d
  rw [(dominance ..).2.2,linearCost,singles,Fin.sum_univ_four]
  linarith

theorem clause_mass :
    (|-1/2| + |-1/2| + |1/2| + |3/2| : ℝ) = 3 ∧ (∑ i, |pairWeights i|) = 3 := by
  norm_num [pairWeights,Fin.sum_univ_four]

theorem score_gap {L K : ℕ} (u v w z : Fin L → F) (d : Fin K → F)
    (paid : Fin L → ℝ) (copies : Fin K → ℝ)
    (hp : ∀ j, penalty (u j) (v j) (w j) (z j) ≤ paid j)
    (hd : ∀ i, val (d i) ≤ copies i)
    (reject : (∀ i, d i = 0) → ∃ j, u j*v j*w j = 1) :
    1 ≤ (∑ j, paid j)+∑ i, copies i := by
  apply le_trans _ (add_le_add (sum_le_sum fun j _ => hp j) (sum_le_sum fun i _ => hd i))
  apply decoder_gap
  by_cases h : ∀ i, d i = 0
  · exact .inl (reject h)
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact .inr ⟨i,(bit _).resolve_left hi⟩

/-- One original seed, with four physical pairs per clause and one per route step.
The rejection implication refers to the final proof answers when all routes agree. -/
def compiledSeed (L K : ℕ) (C : X → F → F) (e : X → X → Prop) (good : Prop) (bad : F) (score : ℝ) :=
  ∃ (u v w z : Fin L → X) (s t : Fin K → X)
    (paths : Fin L → Fin 4 → ℝ) (copies : Fin K → ℝ),
    (∀ j i, realizes C e (![u j,u j,v j,z j] i) (![v j,z j,z j,w j] i)
      (pairWeights i) (paths j i)) ∧
    (∀ i, realizes C e (s i) (t i) 1 (copies i)) ∧
    (bad = 1 → (∀ i, decode C (s i) + decode C (t i) = 0) →
      ∃ j, decode C (u j)*decode C (v j)*decode C (w j) = 1) ∧
    (good →
      (∀ j, decode C (u j)*decode C (v j)*decode C (w j) = 0 ∧
        decode C (z j) = decode C (u j)*decode C (v j)) ∧
      (∀ j i, paths j i = pairWeights i * val (decode C (![u j,u j,v j,z j] i) +
        decode C (![v j,z j,z j,w j] i))) ∧ (∀ i, copies i = 0)) ∧
    score = (∑ j, (singles (decode C (u j)) (decode C (v j))
      (decode C (w j)) (decode C (z j)) + ∑ i, paths j i)) + ∑ i, copies i

theorem seed_lower {L K : ℕ} {C : X → F → F} {e : X → X → Prop} {good : Prop} {bad : F} {score : ℝ}
    (h : compiledSeed L K C e good bad score) : val bad ≤ score := by
  obtain ⟨u,v,w,z,s,t,p,q,hp,hq,reject,_,rfl⟩ := h
  let paid := fun j => singles (decode C (u j)) (decode C (v j)) (decode C (w j))
    (decode C (z j)) + ∑ i, p j i
  have hc (j) := clause_compiled C e (u j) (v j) (w j) (z j) (p j) (hp j)
  have hd (i) : val (decode C (s i)+decode C (t i)) ≤ q i := by
    simpa only [one_mul] using paid_pair (hq i)
  rcases bit bad with h0|h1
  · have hv (b : F) : 0 ≤ val b := by unfold val; split <;> norm_num
    rw [h0,show val 0 = 0 by simp [val]]
    exact add_nonneg (sum_nonneg fun j _ => (hv _).trans ((dominance ..).1.trans (hc j)))
      (sum_nonneg fun i _ => (hv _).trans (hd i))
  rw [h1,show val 1 = 1 by simp [val]]
  exact score_gap (decode C ∘ u) (decode C ∘ v) (decode C ∘ w) (decode C ∘ z)
    (fun i => decode C (s i)+decode C (t i)) paid q hc hd (reject h1)

theorem seed_zero {L K : ℕ} {C : X → F → F} {e : X → X → Prop} {good : Prop}
    {bad : F} {score : ℝ} (h : compiledSeed L K C e good bad score) (yes : good) :
    score = 0 := by
  obtain ⟨u,v,w,z,_,_,p,q,_,_,_,honest,rfl⟩ := h
  obtain ⟨ok,pair,copy⟩ := honest yes
  rw [sum_eq_zero (f := q) (fun i _ => copy i),add_zero]
  apply sum_eq_zero
  intro j _
  obtain ⟨sat,gate⟩ := ok j
  have h := (dominance (decode C (u j)) (decode C (v j)) (decode C (w j))
    (decode C (z j))).2.2
  rw [gate,(dominance _ _ _ 0).2.1,sat] at h
  simp only [Fin.sum_univ_four,pair]
  norm_num [gate,pairWeights,singles]
  rw [show val 0 = 0 by simp [val]] at h
  unfold linearCost at h
  linarith

theorem compiled_average {L K : ℕ} {good : Prop} {Ω : Type} [Fintype Ω] (C : X → F → F)
    (e : X → X → Prop) (bad : Ω → F) (score : Ω → ℝ)
    (no : 1/2 ≤ 𝔼 x, val (bad x)) (paths : ∀ x, compiledSeed L K C e good (bad x) (score x)) :
    1/2 ≤ 𝔼 x, score x :=
  no.trans (expect_le_expect fun x _ => seed_lower (paths x))

private theorem copied {e : X → X → Prop} {x y : X} {l : List (X × X)}
    (hl : Walk e x y l) (f : X → F) (same : ∀ p ∈ l, f p.1 = f p.2) : f x = f y := by
  induction l generalizing x with
  | nil => exact congrArg f (show x = y from hl)
  | cons p l ih =>
    obtain ⟨rfl,_,h⟩ := hl
    exact (same p List.mem_cons_self).trans (ih h fun z hz => same z (List.mem_cons_of_mem _ hz))

theorem honest_pair {e : X → X → Prop} {x y s t : X} {l r : List (X × X)}
    (hl : Walk e x s l) (hr : Walk e t y r) (C : X → F → F) (a : ℝ) (τ : F)
    (zero : ∀ u, C u 1 = 0) (left : ∀ p ∈ l, C p.1 0 = C p.2 0)
    (right : ∀ p ∈ r, C p.1 0 = C p.2 0) :
    toll C a l + edge C a τ s t + toll C a r = a * val (τ + decode C x + decode C y) := by
  obtain ⟨tl,eq⟩ := honest_walk C a τ s t l zero left
  have tr := (honest_walk C a τ s t r zero right).1
  simp only [tl,tr,eq,zero_add,add_zero,decode,zero,
    copied hl (fun p => C p 0) left,copied hr (fun p => C p 0) right]

end RhoFloor.Track95
