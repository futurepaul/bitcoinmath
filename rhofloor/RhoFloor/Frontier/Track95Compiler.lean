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

/-- XOR with the fixed polarity after decoding the two unsigned rails. -/
def literal (C : X → F → F) (σ : F) (x : X) := σ + decode C x

def violation (C : X → F → F) (σ : Fin 3 → F) (x : Fin 3 → X) :=
  literal C (σ 0) (x 0) * literal C (σ 1) (x 1) * literal C (σ 2) (x 2)

def rejection {L : ℕ} (C : X → F → F) (σ : Fin L → Fin 3 → F) (final : Fin L → Fin 3 → X) : F :=
  if ∃ j, violation C (σ j) (final j) = 1 then 1 else 0

/-- Only the interaction carries parity. Both copy lists are unsigned. -/
def realizes (C : X → F → F) (e : X → X → Prop) (x y : X) (τ : F) (a z : ℝ) :=
  ∃ s t l r, Walk e x s l ∧ e s t ∧ Walk e t y r ∧
    z = toll C a l + edge C a τ s t + toll C a r

theorem paid_pair {C : X → F → F} {e : X → X → Prop} {x y : X} {τ : F} {a z : ℝ}
    (h : realizes C e x y τ a z) : a*val (τ+decode C x+decode C y) ≤ z := by
  obtain ⟨s,t,l,r,hl,_,hr,rfl⟩ := h
  exact walk_domination hl hr C a τ

def pairWeights : Fin 4 → ℝ := ![-1/2,1,1,-1/2]

def pairSigns (σ : Fin 3 → F) : Fin 4 → F := ![σ 0+σ 1,σ 0,σ 1,σ 2]

def singles (u v w z : F) := (-val u-val v+val w+3*val z)/2

def clauseCost (C : X → F → F) (σ : Fin 3 → F) (x : Fin 3 → X) (z : X) (cost : Fin 4 → ℝ) :=
  singles (literal C (σ 0) (x 0)) (literal C (σ 1) (x 1)) (literal C (σ 2) (x 2))
    (decode C z) + ∑ i, cost i

private theorem clause_identity (C : X → F → F) (σ : Fin 3 → F) (x : Fin 3 → X) (z : X) :
    penalty (literal C (σ 0) (x 0)) (literal C (σ 1) (x 1)) (literal C (σ 2) (x 2))
      (decode C z) = clauseCost C σ x z (fun i => pairWeights i *
        val (pairSigns σ i + decode C (![x 0,x 0,x 1,z] i) + decode C (![x 1,z,z,x 2] i))) := by
  rw [(dominance ..).2.2,linearCost,clauseCost,singles,Fin.sum_univ_four]
  have uv (a b c d : F) : a+b+c+d = a+c+(b+d) := by ac_rfl
  have zw (a b c : F) : a+b+c = b+(a+c) := by ac_rfl
  simp [pairWeights,pairSigns,literal]
  rw [uv (σ 0) (σ 1),zw (σ 2) (decode C z)]
  ring

theorem clause_compiled (C : X → F → F) (e : X → X → Prop)
    (σ : Fin 3 → F) (x : Fin 3 → X) (z : X) (cost : Fin 4 → ℝ)
    (paths : ∀ i, realizes C e (![x 0,x 0,x 1,z] i) (![x 1,z,z,x 2] i)
      (pairSigns σ i) (pairWeights i) (cost i)) :
    penalty (literal C (σ 0) (x 0)) (literal C (σ 1) (x 1)) (literal C (σ 2) (x 2))
      (decode C z) ≤ clauseCost C σ x z cost := by
  rw [clause_identity]
  exact add_le_add le_rfl (sum_le_sum fun i _ => paid_pair (paths i))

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

/-- The decoder and its final proof addresses are fixed before the word is chosen.
When no transport fails, each signed initial answer agrees with its final answer.
The gate and the route copies use unsigned storage. -/
def compiledSeed (L K : ℕ) (σ : Fin L → Fin 3 → F) (final : Fin L → Fin 3 → X)
    (C : X → F → F) (e : X → X → Prop) (good : Prop) (bad : F) (score : ℝ) :=
  bad = rejection C σ final ∧
  ∃ (x : Fin L → Fin 3 → X) (z : Fin L → X) (s t : Fin K → X)
    (paths : Fin L → Fin 4 → ℝ) (copies : Fin K → ℝ),
    (∀ j i, realizes C e (![x j 0,x j 0,x j 1,z j] i) (![x j 1,z j,z j,x j 2] i)
      (pairSigns (σ j) i) (pairWeights i) (paths j i)) ∧
    (∀ i, realizes C e (s i) (t i) 0 1 (copies i)) ∧
    ((∀ i, decode C (s i) + decode C (t i) = 0) →
      ∀ j k, literal C (σ j k) (x j k) = literal C (σ j k) (final j k)) ∧
    (good →
      (∀ j, violation C (σ j) (x j) = 0 ∧
        decode C (z j) = literal C (σ j 0) (x j 0)*literal C (σ j 1) (x j 1)) ∧
      (∀ j i, paths j i = pairWeights i * val (pairSigns (σ j) i +
        decode C (![x j 0,x j 0,x j 1,z j] i) + decode C (![x j 1,z j,z j,x j 2] i))) ∧
      (∀ i, copies i = 0)) ∧
    score = (∑ j, clauseCost C (σ j) (x j) (z j) (paths j)) + ∑ i, copies i

variable {L K : ℕ} {σ : Fin L → Fin 3 → F} {final : Fin L → Fin 3 → X}
  {C : X → F → F} {e : X → X → Prop} {good : Prop} {bad : F} {score : ℝ}

theorem seed_lower (h : compiledSeed L K σ final C e good bad score) : val bad ≤ score := by
  obtain ⟨hb,x,z,s,t,p,q,hp,hq,transport,_,rfl⟩ := h
  have hc (j) := clause_compiled C e (σ j) (x j) (z j) (p j) (hp j)
  have hd (i) : val (decode C (s i)+decode C (t i)) ≤ q i := by
    simpa only [one_mul,zero_add] using paid_pair (hq i)
  rcases bit bad with h0|h1
  · have hv (b : F) : 0 ≤ val b := by unfold val; split <;> norm_num
    rw [h0,show val 0 = 0 by simp [val]]
    exact add_nonneg (sum_nonneg fun j _ => (hv _).trans ((dominance ..).1.trans (hc j)))
      (sum_nonneg fun i _ => (hv _).trans (hd i))
  rw [h1,show val 1 = 1 by simp [val]]
  apply score_gap (fun j => literal C (σ j 0) (x j 0)) (fun j => literal C (σ j 1) (x j 1))
    (fun j => literal C (σ j 2) (x j 2)) (decode C ∘ z)
    (fun i => decode C (s i)+decode C (t i)) _ q hc hd
  intro agree
  rw [hb,rejection] at h1
  split at h1
  · rename_i fails
    obtain ⟨j,hj⟩ := fails
    exact ⟨j,by simpa only [violation,transport agree] using hj⟩
  exact (zero_ne_one h1).elim

theorem seed_zero (h : compiledSeed L K σ final C e good bad score) (yes : good) :
    score = 0 := by
  obtain ⟨_,x,z,_,_,p,q,_,_,_,honest,rfl⟩ := h
  obtain ⟨ok,pair,copy⟩ := honest yes
  rw [sum_eq_zero (f := q) (fun i _ => copy i),add_zero]
  apply sum_eq_zero
  intro j _
  obtain ⟨sat,gate⟩ := ok j
  rw [funext (pair j),← clause_identity,gate,(dominance _ _ _ 0).2.1]
  unfold violation at sat
  simp [sat,val]

theorem compiled_average {Ω : Type} [Fintype Ω] (C : X → F → F)
    (e : X → X → Prop) (finals : Ω → Fin L → Fin 3 → X) (bad : Ω → F) (score : Ω → ℝ)
    (no : 1/2 ≤ 𝔼 x, val (bad x))
    (paths : ∀ x, compiledSeed L K σ (finals x) C e good (bad x) (score x)) :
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
