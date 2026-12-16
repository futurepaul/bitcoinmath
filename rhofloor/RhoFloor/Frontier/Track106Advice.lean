module
public import RhoFloor.Frontier.Track106Tickets

@[expose] public section
noncomputable section
namespace RhoFloor.Track106
open Finset Real

open scoped Classical

abbrev Language := (n : ℕ) → Fin (2^n) → Prop
abbrev Evaluation (R : Type) := (n : ℕ) → ℕ → Fin (2^n) → R

-- The domains of machines specify resource and encoding conventions. Advice codes
-- belong to a prescribed set at each length. No obligation outside the chosen code.
def UPpoly (machines : Set (Evaluation ℕ)) (codes : ℕ → Set ℕ) : Set Language :=
  {L | ∃ V ∈ machines, ∀ n, ∃ a ∈ codes n, ∀ x, (0 < V n a x ↔ L n x) ∧ V n a x ≤ 1}

def FewPoly (machines : Set (Evaluation ℕ)) (codes : ℕ → Set ℕ) : Set Language :=
  {L | ∃ V ∈ machines, ∃ c : ℕ, ∀ n, ∃ a ∈ codes n, ∀ x,
      (0 < V n a x ↔ L n x) ∧ V n a x ≤ (n+2)^c}

def PositiveVolume (nets : Set (Evaluation ℝ)) (codes : ℕ → Set ℕ) : Set Language :=
  {L | ∃ W ∈ nets, ∀ n, ∃ a ∈ codes n, ∀ x, W n a x = if L n x then 1 else 0}

theorem unambiguous_positive {M : Set (Evaluation ℕ)} {N : Set (Evaluation ℝ)}
    (codes : ℕ → Set ℕ) (trace : ∀ V ∈ M, (fun n a x => (V n a x : ℝ)) ∈ N) :
    UPpoly M codes ⊆ PositiveVolume N codes := by
  rintro L ⟨V,hV,ok⟩
  refine ⟨_,trace V hV,fun n => ?_⟩
  obtain ⟨a,ha,h⟩ := ok n
  refine ⟨a,ha,fun x => ?_⟩
  obtain ⟨e,b⟩ := h x
  split
  · exact_mod_cast (show V n a x = 1 by have := e.mpr ‹_›; omega)
  exact_mod_cast (show V n a x = 0 by have := mt e.mp ‹_›; omega)

-- Given a uniform verifier implementing the thinned trials, fix its advice at each length.
theorem positive_few {M : Set (Evaluation ℕ)} {N : Set (Evaluation ℝ)} (codes : ℕ → Set ℕ)
    (compile : ∀ W ∈ N, ∃ V ∈ M, ∃ c : ℕ, ∀ n a, a ∈ codes n →
      ∀ L : Fin (2^n) → Prop, (∀ x, W n a x = if L x then 1 else 0) →
      ∃ (s : ℕ) (enc : Fin s → ℕ) (w : Fin s → ℝ) (μ : ℝ),
        (∀ i, enc i ∈ codes n) ∧ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ 100*((n:ℝ)+1) ≤ μ ∧
        ∀ x, ∑ i, (if ¬((0 < V n (enc i) x ↔ L x) ∧ V n (enc i) x ≤ (n+2)^c)
          then w i else 0) ≤ (1/(0.98*μ))^(n+1)+(n+1)*(1/10:ℝ)^(2*(n+1))) :
    PositiveVolume N codes ⊆ FewPoly M codes := by
  rintro L ⟨W,hW,h⟩
  obtain ⟨V,hV,c,hc⟩ := compile W hW
  refine ⟨V,hV,c,fun n => ?_⟩
  obtain ⟨a,ha,e⟩ := h n
  obtain ⟨s,enc,w,μ,he,hw,t,m,tail⟩ := hc n a ha (L n) e
  obtain ⟨i,hi⟩ := choose_advice n w hw t (L n) (fun x j => V n (enc j) x) ((n+2)^c) m tail
  exact ⟨enc i,he i,hi⟩

theorem sat_transfer {NP N Few : Set Language} {sat : Language} (mem : sat ∈ N)
    (thin : N ⊆ Few) (reduce : Language → Language → Prop)
    (complete : ∀ L ∈ NP, reduce L sat) (prepend : ∀ L K, reduce L K → K ∈ Few → L ∈ Few) :
    NP ⊆ Few := fun L h => prepend L sat (complete L h) (thin mem)

theorem surviving_pair (a b x y : ℝ) (ha : 0.8 ≤ a) (hb : 0.8 ≤ b)
    (hx : x ≤ 0.1) (hy : y ≤ 0.1) : 1.1 < (a-x)+(b-y) := by linarith

theorem small_row {empty single pair lost : ℝ}
    (nn : 0 ≤ empty) (ns : 0 ≤ single) (np : 0 ≤ pair)
    (bit : empty = 0 ∨ empty = 1) (query : lost ≤ 1/10)
    (disjoint : empty = 0 → 1-2*single-lost ≤ pair) :
    1/20 ≤ (empty+single+pair)/3 := by
  rcases bit with h|h
  · linarith [disjoint h]
  linarith

theorem petal_hit {D t s : ℝ} (hs : 1 ≤ s) (hd : 1 < D)
    (sizes : D ≤ 8*s*t) (upper : 4*s*t ≤ D) (ht : 2 ≤ t) :
    1/(16*s) ≤ t/D * (1-(s-1)*(t-1)/(D-1)) ∧ 1/6 ≤ t*(t-1)/(2*t*(2*t-1)) := by
  have h : (s-1)*(t-1)/(D-1) ≤ 1/2 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have a : 1/(8*s) ≤ t/D := by rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  constructor
  · have := mul_le_mul a (show 1/2 ≤ 1-(s-1)*(t-1)/(D-1) by linarith) (by norm_num) (by positivity)
    exact le_trans (le_of_eq (by ring)) this
  rw [le_div_iff₀ (mul_pos (by linarith) (by linarith))]
  nlinarith

theorem conditional_petals {I : Type} [Fintype I] (w p : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1) :
    (∑ i, w i*p i)^2 ≤ ∑ i, w i*p i^2 := by
  let a := ∑ i, w i*p i
  have h : 0 ≤ ∑ i, (w i*p i^2 - 2*a*(w i*p i) + a^2*w i) := by
    refine sum_nonneg fun i _ => ?_
    nlinarith [mul_nonneg (hw i) (sq_nonneg (p i-a))]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,total] at h
  unfold a at h
  linarith

theorem large_row {s good collision cross fail : ℝ} (hs : 0 < s)
    (core : 1/(32*s) ≤ good) (rare : collision+cross ≤ 1/(2048*s^2))
    (recombine : (good^2-collision-cross)/12 ≤ fail) :
    1/(32768*s^2) ≤ fail := by
  have e := pow_le_pow_left₀ (by positivity) core 2
  apply le_trans _ recombine
  have eq : (1/(32*s))^2 - 1/(2048*s^2) = 12/(24576*s^2) := by field_simp; ring
  have d : 1/(32768*s^2) ≤ 1/(24576*s^2) := by gcongr; norm_num
  linarith [show 12/(24576*s^2) = 12*(1/(24576*s^2)) by ring]

theorem restricted_rows {ε l p : ℝ} (h : 0 ≤ ε*l)
    (mgf : p * exp (-log 2*(ε*l/2)) ≤ exp (-ε*l/2)) :
    p ≤ exp (-ε*l/8) := by
  have logBound : log 2 ≤ 3/4 := by
    rw [log_le_iff_le_exp (by norm_num)]
    rw [show (3:ℝ)/4 = (8:ℕ)*(3/32:ℝ) by norm_num,exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/32+1) (add_one_le_exp _) 8)
  apply le_of_mul_le_mul_right _ (exp_pos (-log 2*(ε*l/2)))
  apply mgf.trans
  rw [← exp_add,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right logBound h]

theorem advice_elimination {ε l success restricted loss rejected : ℝ}
    (size : 0 < ε*l) (lost : loss ≤ 0.045*(ε*l)*success)
    (mark : rejected*(0.18*(ε*l/2)) ≤ loss)
    (split : success ≤ restricted + rejected)
    (indep : restricted ≤ exp (-ε*l/8)) :
    success ≤ 2 * exp (-ε*l/8) := by
  have a : rejected ≤ success/2 := by
    apply le_of_mul_le_mul_right _ size
    linarith
  linarith

-- A finite prefix stage can freeze every answer through its query bound.
def Agrees (m : ℕ) (x y : ℕ → Bool) := ∀ i < m, x i = y i

theorem diagonal (bad : ℕ → (ℕ → Bool) → Prop)
    (extend : ∀ n m x, ∃ k ≥ m+1, ∃ y, Agrees m x y ∧ ∀ z, Agrees k y z → ¬bad n z) :
    ∃ oracle, ∀ n, ¬ bad n oracle := by
  choose k hk y hy using extend
  let f : ℕ → ℕ × (ℕ → Bool) := Nat.rec (0,fun _ => false)
    (fun n p => (k n p.1 p.2,y n p.1 p.2))
  have step (n : ℕ) : (f n).1+1 ≤ (f (n+1)).1 := hk n _ _
  have mono : Monotone (fun n => (f n).1) := monotone_nat_of_le_succ fun n => by
    exact (Nat.le_succ _).trans (step n)
  have stable (n j : ℕ) (le : n ≤ j) : Agrees (f n).1 (f n).2 (f j).2 := by
    induction j,le using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ j _ ih =>
      intro i hi
      exact (ih i hi).trans ((hy j _ _).1 i (hi.trans_le (mono ‹_›)))
  let oracle := fun i => (f (i+1)).2 i
  refine ⟨oracle,fun n => (hy n (f n).1 (f n).2).2 _ ?_⟩
  change Agrees (f (n+1)).1 (f (n+1)).2 oracle
  intro i hi
  have grow (j : ℕ) : j ≤ (f j).1 := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => exact (Nat.succ_le_succ ih).trans (step j)
  rcases le_total (n+1) (i+1) with a|a
  · exact stable _ _ a _ hi
  exact (stable _ _ a i (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (grow _))).symm

theorem strict_sandwich {UP N Few : Set Language} (u : UP ⊆ N) (f : N ⊆ Few)
    (large small : Language) (largeIn : large ∈ N) (smallIn : small ∈ Few)
    (noUP : large ∉ UP) (noN : small ∉ N) :
    UP ⊂ N ∧ N ⊂ Few :=
  ⟨⟨u,fun h => noUP (h largeIn)⟩,⟨f,fun h => noN (h smallIn)⟩⟩

theorem finite_models :
    (fun _ _ => True) ∈ UPpoly {fun _ _ _ => 1} (fun _ => {0}) ∧
    (fun _ _ => True) ∈ PositiveVolume {fun _ _ _ => 1} (fun _ => {0}) ∧
    (fun _ _ => True) ∈ FewPoly {fun _ _ _ => 2} (fun _ => {0}) := by
  refine ⟨⟨_,Set.mem_singleton _,fun _ => ⟨0,rfl,fun _ => by simp⟩⟩,
    ⟨_,Set.mem_singleton _,fun _ => ⟨0,rfl,fun _ => by simp⟩⟩,
    ⟨_,Set.mem_singleton _,1,fun n => ⟨0,rfl,fun _ => by simp⟩⟩⟩

theorem transcript_loss {P J : Type} [Fintype P] [Fintype J]
    (w : P → ℝ) (queries : P → Finset J) (s : ℕ)
    (nn : ∀ p, 0 ≤ w p) (cap : ∀ p, (queries p).card ≤ s) (good : ∑ p, w p ≤ 1.1) :
    ∑ j, ∑ p, (if j ∈ queries p then w p else 0) ≤ 1.1*s := by
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_right good (Nat.cast_nonneg s))
  rw [sum_mul]
  refine sum_le_sum fun p _ => ?_
  have e : univ.filter (fun j => j ∈ queries p) = queries p := by ext; simp
  rw [← sum_filter,e,sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast cap p) (nn p)

theorem cross_row_loss {s l N ε : ℝ} (hs : 0 < s) (hl : 1 ≤ l) (hn : 2 ≤ N)
    (he : 0 ≤ ε) (small : 1000*s*l ≤ N*ε) :
    1.02*l*s*(l-1)/(N-1) ≤ 0.045*(ε*l) := by
  rw [div_le_iff₀ (by linarith)]
  have h := mul_le_mul_of_nonneg_left small (by linarith : 0 ≤ l)
  have a := mul_nonneg (mul_nonneg he (show 0 ≤ l by linarith)) (show 0 ≤ N-2 by linarith)
  have b := mul_nonneg hs.le (show 0 ≤ l by linarith)
  linarith [mul_nonneg he (show 0 ≤ l by linarith)]

theorem block_defeat {Ω D : Type} [Fintype Ω] [Fintype D] (w : Ω → ℝ)
    (hw : ∀ o, 0 ≤ w o) (total : ∑ o, w o = 1)
    (wins : D → Ω → Prop) (ε l : ℝ)
    (rare : ∀ d, ∑ o, (if wins d o then w o else 0) ≤ 2*exp (-ε*l/8))
    (few : (Fintype.card D : ℝ)*(2*exp (-ε*l/8)) < 1) :
    ∃ o, ∀ d, ¬wins d o :=
  simultaneous_choice w hw total wins _ rare (by simpa using few)

theorem single_oracle (U N F : (ℕ → Bool) → Set Language)
    (large small : (ℕ → Bool) → Language)
    (up : ∀ o, U o ⊆ N o) (few : ∀ o, N o ⊆ F o)
    (test : ∀ o, large o ∈ N o ∧ small o ∈ F o)
    (wins : ℕ → (ℕ → Bool) → Prop)
    (enumerate : ∀ o, large o ∈ U o ∨ small o ∈ N o → ∃ n, wins n o)
    (fresh : ∀ n m x, ∃ k ≥ m+1, ∃ y, Agrees m x y ∧ ∀ z, Agrees k y z → ¬wins n z) :
    ∃ o, U o ⊂ N o ∧ N o ⊂ F o := by
  obtain ⟨o,h⟩ := diagonal wins fresh
  have both := mt (enumerate o) (not_exists.mpr h)
  exact ⟨o,strict_sandwich (up o) (few o) _ _ (test o).1 (test o).2
    (fun a => both (.inl a)) (fun a => both (.inr a))⟩

-- The factorization is the independence hypothesis after conditioning on the outside rows.
theorem independent_rows {Ω I : Type} [Fintype Ω] [Fintype I] (w : Ω → ℝ)
    (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1) (bad : I → Ω → Prop)
    {ε : ℝ} (he : 0 ≤ ε) (fail : ∀ i, ε ≤ ∑ o, if bad i o then w o else 0)
    (indep : ∑ o, w o * ∏ i, (if bad i o then (1:ℝ)/2 else 1) =
      ∏ i, ∑ o, w o*(if bad i o then (1:ℝ)/2 else 1)) :
    let l := (Fintype.card I:ℝ)
    (∑ o, if (#{i | bad i o}:ℝ) ≤ ε*l/2 then w o else 0) ≤ exp (-ε*l/8) := by
  intro l
  let X := fun o => ∏ i, if bad i o then (1:ℝ)/2 else 1
  have mgf : ∑ o, w o*X o ≤ exp (-ε*l/2) := by
    unfold X
    rw [indep,show -ε*l/2 = (Fintype.card I:ℝ)*(-ε/2) by unfold l; ring,exp_nat_mul]
    have nn (i : I) : 0 ≤ ∑ o, w o*(if bad i o then (1:ℝ)/2 else 1) :=
      sum_nonneg fun o _ => mul_nonneg (hw o) (by split <;> norm_num)
    apply (prod_le_prod₀ (fun i _ => nn i) (g := fun _ => exp (-ε/2)) ?_).trans_eq
    · simp
    intro i _
    have a (o : Ω) : w o*(if bad i o then (1:ℝ)/2 else 1) =
        w o - (if bad i o then w o else 0)/2 := by split <;> ring
    simp_rw [a,sum_sub_distrib,← sum_div,total]
    linarith [fail i,add_one_le_exp (-ε/2)]
  have nn (o : Ω) : 0 ≤ X o :=
    prod_nonneg fun _ _ => by split <;> norm_num
  apply restricted_rows (show 0 ≤ ε*l by unfold l; positivity)
  apply le_trans _ mgf
  apply markov w X hw nn
  intro o h
  unfold X
  rw [← prod_filter,prod_const,one_div,← exp_log (show (0:ℝ) < 2 by norm_num),← exp_neg,← exp_nat_mul]
  rw [Real.log_exp,exp_log (by norm_num : (0:ℝ) < 2),exp_le_exp,mul_comm _ (-log 2)]
  exact mul_le_mul_of_nonpos_left h (neg_nonpos.mpr (log_nonneg (by norm_num : (1:ℝ) ≤ 2)))

end RhoFloor.Track106
