module
public import RhoFloor.Frontier.Track65Rectangles

@[expose] public section
namespace RhoFloor.Track65
open Track59 Finset
noncomputable section
variable {V R : Type} [DecidableEq V] [Fintype V]

def comm (F : Data V → Data V) (S : Finset V) : ℝ :=
  Fintype.card V - (Real.logb 2 (maxFiber F S) + Real.logb 2 (maxFiber F Sᶜ))

def cutCommPotential (C : WeightedCutFamily V) (F : Data V → Data V) :=
  ∑ i, C.weight i * comm F (C.side i)

lemma bits_log {n m a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : 2^n ≤ 2^m * a * b) :
    (n:ℝ) ≤ m + Real.logb 2 a + Real.logb 2 b := by
  have t := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (show (0:ℝ) < 2^n by positivity) (show (2:ℝ)^n ≤ 2^m * a * b by exact_mod_cast h)
  rwa [Real.logb_mul (by positivity) (by positivity),Real.logb_mul (by positivity) (by positivity),
    Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one,mul_one] at t

lemma comm_le (F : Data V → Data V) (S : Finset V) :
    comm F S ≤ 2 * (min S.card Sᶜ.card : ℕ) := by
  have h (T : Finset V) : (Fintype.card V:ℝ) ≤ 2*T.card + Real.logb 2 (maxFiber F T) := by
    have t := bits_log (fiber_pos F T) (by decide : 0 < 1) (show 2 ^ Fintype.card V ≤ 2^(2*T.card) * maxFiber F T * 1 by simpa using fiber_count F T)
    simpa using t
  have hp (T : Finset V) : 0 ≤ Real.logb 2 (maxFiber F T) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast fiber_pos F T)
  unfold comm
  rcases le_total S.card Sᶜ.card with l|l
  · rw [min_eq_left l]; linarith [h S,hp Sᶜ]
  · rw [min_eq_right l]; linarith [h Sᶜ,hp S]

theorem nonlinear_cutComm_expander_ceiling (C : WeightedCutFamily V) (G : Graph V)
    (F : Data V → Data V) (phi : ℝ) (hp : 0 ≤ phi)
    (h : ∀ S : Finset V, phi * (min S.card Sᶜ.card : ℕ) ≤ boundary G S) :
    cutCommPotential C F * phi ≤ 2 * G.card * maxEdgeCongestion C G := by
  calc
    _ ≤ ∑ i, 2*C.weight i * boundary G (C.side i) := by
      rw [cutCommPotential,Finset.sum_mul]
      apply sum_le_sum
      intro i _
      have t := mul_le_mul_of_nonneg_right (comm_le F (C.side i)) hp
      have w := C.nonneg i
      linarith [mul_le_mul_of_nonneg_left (h (C.side i)) w,mul_le_mul_of_nonneg_left t w]
    _ = ∑ e ∈ G, 2*load C e.1 e.2 := by
      simp only [boundary,load,Finset.mul_sum,mul_assoc]
      rw [sum_comm]
    _ ≤ ∑ _e ∈ G, 2*maxEdgeCongestion C G :=
      sum_le_sum fun e he => by gcongr; exact load_le C G (Or.inl he)
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

/-- An operation uses zero edges, one edge, or a tree on three sites.
A single edge also suffices when both control bits live at one site. -/
inductive LocalCircuit (G : Graph V) : List (Operation V R) → ℕ → ℕ → Prop
  | nil : LocalCircuit G [] 0 0
  | site {gs c t} (g : Operation V R) (hl : g.left = g.target) (hr : g.right = g.target)
      (rest : LocalCircuit G gs c t) : LocalCircuit G (g::gs) c t
  | one {gs c t} (g : Operation V R) (a b : V) (hab : Adj G a b)
      (hl : g.left = a ∨ g.left = b) (hr : g.right = a ∨ g.right = b)
      (ht : g.target = a ∨ g.target = b)
      (rest : LocalCircuit G gs c t) : LocalCircuit G (g::gs) (c+1) t
  | two {gs c t} (g : Operation V R) (a b d : V) (hab : Adj G a b) (hbd : Adj G b d)
      (hl : g.left ∈ ({a,b,d} : Set V)) (hr : g.right ∈ ({a,b,d} : Set V))
      (ht : g.target ∈ ({a,b,d} : Set V))
      (rest : LocalCircuit G gs c t) : LocalCircuit G (g::gs) c (t+1)

def opLoad (C : WeightedCutFamily V) (g : Operation V R) : ℝ :=
  ∑ i, C.weight i * if g.crosses (C.side i) then 1 else 0

omit [Fintype V] in
lemma sum_charge (C : WeightedCutFamily V) (G : Graph V) {gs : List (Operation V R)} {c t : ℕ}
    (h : LocalCircuit G gs c t) :
    ∑ i, C.weight i * costAt (C.side i) gs ≤ maxEdgeCongestion C G * (c + 2*(t:ℝ)) := by
  have step (g : Operation V R) (l : List (Operation V R)) :
      ∑ i, C.weight i * costAt (C.side i) (g::l) =
        (∑ i, C.weight i * costAt (C.side i) l) + opLoad C g := by
    simp [costAt,mul_add,sum_add_distrib,opLoad]
  induction h with
  | nil => simp [costAt]
  | site g hl hr _ ih =>
    rw [step,show opLoad C g = 0 by simp [opLoad,Operation.crosses,hl,hr],add_zero]
    exact ih
  | one g a b hab hl hr ht _ ih =>
    have h : opLoad C g ≤ load C a b := by
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (C.nonneg i)
      unfold Operation.crosses crossing
      split_ifs <;> first | norm_num1; done | grind
    rw [step,Nat.cast_add,Nat.cast_one]
    linarith [load_le C G hab]
  | two g a b d hab hbd hl hr ht _ ih =>
    have h : opLoad C g ≤ load C a b + load C b d := by
      rw [load,load,← sum_add_distrib]
      apply sum_le_sum
      intro i _
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (C.nonneg i)
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hl hr ht
      unfold Operation.crosses crossing
      split_ifs <;> first | norm_num1; done | grind
    rw [step,Nat.cast_add,Nat.cast_one]
    linarith [load_le C G hab,load_le C G hbd]

theorem graphLocal_cnotToffoli_cutComm_lb (C : WeightedCutFamily V) (G : Graph V)
    (F : Data V → Data V) {gs : List (Operation V R)} {cnotCount toffoliCount : ℕ}
    (h : LocalCircuit G gs cnotCount toffoliCount) (init : V → Bit → R) (out : V → R → Bit)
    (he : ∀ x i, F x i = out i (simulate gs (fun j => init j (x j)) i)) :
    cutCommPotential C F ≤ maxEdgeCongestion C G * (cnotCount + 2*(toffoliCount:ℝ)) := by
  refine le_trans (sum_le_sum ?_) (sum_charge C G h)
  intro i _
  apply mul_le_mul_of_nonneg_left _ (C.nonneg i)
  have t := bits_log (fiber_pos F _) (fiber_pos F _)
    (deterministic_comm_rect_lb (C.side i) F gs init out he)
  unfold comm
  linarith

lemma reversal_comm (S : Finset V) (f : V → V) {I : Type} [Fintype I] (u : I → V)
    (hi : Function.Injective u) (hl : ∀ p, u p ∈ S) (hr : ∀ p, f (u p) ∉ S)
    (hf : Function.Involutive f) :
    2 * (Fintype.card I : ℝ) ≤ comm (fun x v => x (f v)) S := by
  classical
  let F : Data V → Data V := fun x v => x (f v)
  have hb (T : Finset V) (w : I → V) (hw : Function.Injective w)
      (h1 : ∀ p, w p ∈ T) (h2 : ∀ p, f (w p) ∉ T) :
      Real.logb 2 (maxFiber F T) + Fintype.card I ≤ (Tᶜ.card:ℝ) := by
    let B := univ.image (f ∘ w)
    have hB : B ⊆ Tᶜ := by
      intro x hx; obtain ⟨p,_,rfl⟩ := mem_image.mp hx
      exact mem_compl.mpr (h2 p)
    have he : (Tᶜ \ B).card + Fintype.card I = Tᶜ.card := by
      have he' : B.card = Fintype.card I := by
        rw [show B = _ from rfl,card_image_of_injective _ (hf.injective.comp hw),card_univ]
      rw [← he',card_sdiff_add_card_eq_card hB]
    have ht : maxFiber F T ≤ 2^(Tᶜ \ B).card := by
      apply Finset.sup_le
      intro z _
      rw [show 2^(Tᶜ \ B).card = (univ : Finset (↥(Tᶜ \ B) → Bit)).card by rw [card_univ,Fintype.card_fun,ZMod.card,Fintype.card_coe]]
      apply card_le_card_of_injOn (fun x i => x i.val) (fun _ _ => mem_univ _)
      intro x hx y hy hxy
      have e := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      funext i
      by_cases ht : i ∈ T
      · exact congrFun (congrArg Prod.fst e) ⟨i,ht⟩
      by_cases hm : i ∈ B
      · obtain ⟨p,_,rfl⟩ := mem_image.mp hm
        exact congrFun (congrArg Prod.snd e) ⟨w p,h1 p⟩
      exact congrFun hxy ⟨i,mem_sdiff.mpr ⟨mem_compl.mpr ht,hm⟩⟩
    have ht' := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
      (by exact_mod_cast fiber_pos F T : (0:ℝ) < maxFiber F T)
      (show (maxFiber F T:ℝ) ≤ 2^(Tᶜ \ B).card by exact_mod_cast ht)
    rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at ht'
    exact (add_le_add_left ht' _).trans_eq (by exact_mod_cast he)
  have h := hb S u hi hl hr
  have k := hb Sᶜ (f ∘ u) (hf.injective.comp hi) (fun i => mem_compl.mpr (hr i))
    (fun i => by simpa [Function.comp,hf (u i)] using hl i)
  rw [compl_compl] at k
  have e : (S.card:ℝ) + Sᶜ.card = Fintype.card V := by exact_mod_cast card_add_card_compl S
  change _ ≤ (Fintype.card V:ℝ) - (Real.logb 2 (maxFiber F S) + Real.logb 2 (maxFiber F Sᶜ))
  linarith
end
end RhoFloor.Track65
