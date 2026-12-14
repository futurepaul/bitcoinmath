module

public import RhoFloor.Frontier.Track58SkewSquare
public import RhoFloor.Frontier.Track58HybridDegDAndUnrestrictedMC

@[expose] public section

namespace RhoFloor.Track58
noncomputable section
open Module Submodule Finset

variable {n k : ℕ} (f : BoolFn (Cube n)) (p q : Fin k → Cube n)

def delta (x : Cube n) : BoolFn (Cube n) := Pi.single x 1

def state (j : ℕ) : BoolFn (Cube n) := f + ∑ r : Fin k, if j ≤ r.val then delta (p r) else 0

def mask (j : Fin k) : BoolFn (Cube n) := 1 + delta (p j) + delta (q j)

structure ZeroPairs : Prop where
  inj : Function.Injective p
  inj' : Function.Injective q
  sep : ∀ i j, p i ≠ q j
  left : ∀ i, f (p i) = 0
  right : ∀ j, f (q j) = 0

def outside (x : Cube n) := (∀ i, x ≠ p i) ∧ (∀ i, x ≠ q i)

theorem state_p (h : ZeroPairs f p q) (r : ℕ) (j : Fin k) :
    state f p r (p j) = if r ≤ j.val then 1 else 0 := by
  simp only [state, Pi.add_apply, Finset.sum_apply, h.left, zero_add]
  rw [Fintype.sum_eq_single j]
  · split <;> simp [delta]
  · intro i hi
    split <;> simp [delta, h.inj.ne hi.symm]

theorem state_q (h : ZeroPairs f p q) (r : ℕ) (j : Fin k) :
    state f p r (q j) = 0 := by
  simp only [state, Pi.add_apply, Finset.sum_apply, h.right, zero_add]
  apply sum_eq_zero
  intro i _
  split <;> simp [delta,(h.sep i j).symm]

theorem state_off (r : ℕ) {x : Cube n} (hx : ∀ i, x ≠ p i) : state f p r x = f x := by
  simp only [state, Pi.add_apply, Finset.sum_apply, add_eq_left]
  apply sum_eq_zero
  intro i _
  split <;> simp [delta,hx i]

theorem kStep_suffix_teleportation_inflation (h : ZeroPairs f p q) :
    state f p 0 = f + ∑ i, delta (p i) ∧ state f p k = f ∧
    ∀ j : Fin k, let a := state f p j.val; let b := mask p q j; let z := state f p (j.val+1)
    z = a*b ∧ z*a = z ∧ z*b = z := by
  refine ⟨by simp [state], by simp [state, Nat.not_le_of_lt (Fin.isLt _)], ?_⟩
  intro j
  have he : state f p (j.val+1) = state f p j.val * mask p q j := by
    funext x
    rw [Pi.mul_apply]
    by_cases hp : x = p j
    · subst x; simp [state_p f p q h, mask, delta, h.sep j j]
    by_cases hq : x = q j
    · subst x; simp [state_q f p q h]
    rw [show mask p q j x = 1 by simp [mask,delta,hp,hq],mul_one]
    simp only [state,Pi.add_apply,Finset.sum_apply]
    congr 1
    apply sum_congr rfl
    intro i _
    by_cases hi : i = j
    · subst i; simp [delta,hp]
    have : i.val ≠ j.val := Fin.val_ne_of_ne hi
    simp only [show j.val+1 ≤ i.val ↔ j.val ≤ i.val by omega]
  have hi (a : BoolFn (Cube n)) : a*a = a := by
    funext x; rcases bit_cases (a x) with e|e <;> simp [e]
  dsimp only
  rw [he, mul_right_comm _ _ (state f p j.val), hi, mul_assoc, hi]
  simp

theorem absorbing_inputs_independent (h : ZeroPairs f p q) (hf : f ≠ 0)
    (j : Fin k) (a b c : Bit)
    (he : a • state f p j.val + b • mask p q j + c • (1 : BoolFn (Cube n)) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hc := congrFun he (q j)
  simp [state_q f p q h,mask,delta,(h.sep j j).symm] at hc
  subst c
  have ha := congrFun he (p j)
  simp [state_p f p q h,mask,delta,h.sep j j] at ha
  subst a
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hf
  have hp : x ≠ p j := fun e => hx (e ▸ h.left j)
  have hq : x ≠ q j := fun e => hx (e ▸ h.right j)
  simpa [mask,delta,hp,hq] using congrFun he x

def beforeStep (U : Wires (Cube n)) (j : Fin k) :=
  U ⊔ span Bit (Set.range (mask p q) ∪ state f p '' Set.Iic j.val)

/-- Independence of the background and target on the unmodified coordinates. -/
def separates (U : Wires (Cube n)) :=
  ∀ u ∈ U, ∀ c : Bit, (∀ x, outside p q x → u x + c*f x = 0) → u = 0 ∧ c = 0

theorem suffix_nonredundant (h : ZeroPairs f p q) (U : Wires (Cube n))
    (hU : (1 : BoolFn (Cube n)) ∈ U) (hs : separates f p q U) (j : Fin k) :
    state f p (j.val+1) ∉ beforeStep f p q U j := by
  let T : Wires (Cube n) := {
    carrier := {w | ∃ u ∈ U, ∃ c : Bit, (∀ x, outside p q x → w x = u x + c*f x) ∧
      w (p j) - w (q j) = u (p j) - u (q j) + c}
    zero_mem' := ⟨0,U.zero_mem,0,by simp⟩
    add_mem' := by
      rintro w v ⟨u,hu,c,hc,he⟩ ⟨u',hu',c',hc',he'⟩
      refine ⟨u+u',U.add_mem hu hu',c+c',?_,?_⟩
      · intro x hx; simp only [Pi.add_apply,hc x hx,hc' x hx]; ring
      · simp only [Pi.add_apply]; rw [add_sub_add_comm,he,he']; abel
    smul_mem' := by
      rintro b w ⟨u,hu,c,hc,he⟩
      refine ⟨b • u,U.smul_mem _ hu,b*c,?_,?_⟩
      · intro x hx; simp only [Pi.smul_apply,smul_eq_mul,hc x hx]; ring
      · simp only [Pi.smul_apply,smul_eq_mul,← mul_sub,he,mul_add] }
  have ht : beforeStep f p q U j ≤ T := by
    apply sup_le
    · exact fun u hu => ⟨u,hu,0,by simp⟩
    apply span_le.mpr
    rintro _ (⟨i,rfl⟩|⟨r,hr,rfl⟩)
    · refine ⟨1,hU,0,?_,?_⟩
      · intro x hx; simp [mask,delta,hx.1 i,hx.2 i]
      · by_cases hij : j = i
        · subst i; simp [mask,delta,h.sep j j,(h.sep j j).symm]
        · simp [mask,delta,h.sep j i,(h.sep i j).symm,h.inj.ne hij,h.inj'.ne hij]
    · refine ⟨0,U.zero_mem,1,fun x hx => by simp [state_off f p r hx.1],?_⟩
      simp [state_p f p q h,state_q f p q h,show r ≤ j.val from hr]
  intro hw
  obtain ⟨u,hu,c,hc,he⟩ := ht hw
  have hh := hs u hu (c-1) (by
    intro x hx
    have eq := hc x hx
    rw [state_off f p _ hx.1] at eq
    rw [sub_mul,one_mul,← add_sub_assoc,← eq,sub_self])
  rw [hh.1,sub_eq_zero.mp hh.2] at he
  simp [state_p f p q h,state_q f p q h] at he


section Cubics
open scoped Pointwise
variable {K : Type} [Field K]

theorem dual_mem_forms (l : Module.Dual K (Five K)) : (l : Five K → K) ∈ linearForms K := by
  have he : (l : Five K → K) = ∑ i, l (Pi.single i 1) • (fun x : Five K => x i) := by
    funext x
    conv => lhs; rw [← Finset.univ_sum_single x,map_sum]
    rw [Finset.sum_apply]
    apply sum_congr rfl
    intro i _
    rw [show Pi.single i (x i) = x i • (Pi.single i 1 : Five K) by
      ext j; by_cases h : j = i <;> simp [h],map_smul,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]
  rw [he]
  exact Submodule.sum_mem _ fun i _ => smul_mem _ _ (subset_span ⟨i,rfl⟩)

theorem no_three_of_not_in_plane (p : Fin 6 → Five K)
    (h : ∀ i j k, i ≠ j → i ≠ k → p i ∉ span K {p j,p k}) :
    NoThree p := by
  intro i j k hij hik
  obtain ⟨l,hi,hl⟩ := exists_dual_map_eq_bot_of_notMem (h i j k hij hik) inferInstance
  have hz (x : Five K) (hx : x ∈ span K {p j,p k}) : l x = 0 := by
    have hm : l x ∈ (span K {p j,p k}).map l := ⟨x,hx,rfl⟩
    rwa [hl,Submodule.mem_bot] at hm
  refine ⟨(l (p i))⁻¹ • (l : Five K → K),smul_mem _ _ (dual_mem_forms _),?_⟩
  simp [hi,hz (p j) (subset_span (by simp)),hz (p k) (subset_span (by simp))]

theorem homogeneous_cubic_gradient (f : Five K → K) (hf : f ∈ linearForms K ^ 3) :
    CubicGradient f := by
  rw [show linearForms K^3 = linearForms K^2 * linearForms K from pow_succ _ _,sq,
    linearForms,span_mul_span,span_mul_span] at hf
  intro k
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨_,⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩,_,⟨c,rfl⟩,rfl⟩ := h
    let x (i : Fin 5) := fun y : Five K => y i
    let u := (Pi.single k 1 : Five K)
    have hx (i j : Fin 5) : x i*x j ∈ linearForms K ^ 2 := by
      rw [sq]
      exact Submodule.mul_mem_mul (subset_span ⟨i,rfl⟩) (subset_span ⟨j,rfl⟩)
    have he : polar₂ (x a*x b*x c) k =
        (2*u a) • (x b*x c) + (2*u b) • (x a*x c) + (2*u c) • (x a*x b) := by
      funext y; simp only [polar₂,x,u,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
    change polar₂ (x a*x b*x c) k ∈ _
    rw [he]
    exact add_mem (add_mem (smul_mem _ _ (hx b c)) (smul_mem _ _ (hx a c))) (smul_mem _ _ (hx a b))
  | zero =>
    rw [show polar₂ (0 : Five K → K) k = 0 by ext; simp [polar₂]]
    exact zero_mem _
  | add f g _ _ ha hb =>
    rw [show polar₂ (f+g) k = polar₂ f k + polar₂ g k by ext; simp [polar₂]; ring]
    exact add_mem ha hb
  | smul r f _ ih =>
    rw [show polar₂ (r • f) k = r • polar₂ f k by ext; simp [polar₂]; ring]
    exact smul_mem _ _ ih

end Cubics

section FiniteTest
variable {K X : Type} [Field K]

def sampleMap (U : Submodule K (X → K)) (s : Finset X) : U →ₗ[K] (s → K) where
  toFun v i := v.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finite_separation (U : Submodule K (X → K)) [Module.Finite K U] :
    ∃ s : Finset X, Function.Injective (sampleMap U s) := by
  classical
  let m := fun s : Finset X => finrank K (sampleMap U s).ker
  obtain ⟨s,hs⟩ := Nat.sInf_mem (Set.range_nonempty m)
  refine ⟨s,LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr ?_)⟩
  intro v hv
  apply Subtype.ext
  funext x
  let t := insert x s
  have hle : (sampleMap U t).ker ≤ (sampleMap U s).ker := by
    intro y hy
    apply LinearMap.mem_ker.mpr
    funext i
    exact congrFun (LinearMap.mem_ker.mp hy) ⟨i,mem_insert_of_mem i.property⟩
  have he := eq_of_le_of_finrank_le hle (show m s ≤ m t from
    hs.le.trans (Nat.sInf_le (Set.mem_range_self t)))
  rw [← he] at hv
  exact congrFun (LinearMap.mem_ker.mp hv) ⟨x,mem_insert_self _ _⟩

def evaluationMatrix (s : Finset (Five K)) (f : Five K → K) :
    Matrix s (Fin 5 × Fin 5 × Fin 5) K :=
  Matrix.of fun i j => jacGenerator f j i.val

theorem evaluation_rank (s : Finset (Five K)) (f : Five K → K) :
    (evaluationMatrix s f).rank = finrank K (sampleMap (Jac₄ f) s).range := by
  let L : (Five K → K) →ₗ[K] (s → K) := {
    toFun := fun u i => u i
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have he : sampleMap (Jac₄ f) s = L.domRestrict (Jac₄ f) := rfl
  rw [he,LinearMap.range_domRestrict,Jac₄,Submodule.map_span,← Set.range_comp,
    Matrix.rank_eq_finrank_span_cols]
  rfl

theorem jac4_rank_lower_semicontinuous {F : Type} [RCLike F] (r : ℕ) :
    IsClosed {f : Five F → F | finrank F (Jac₄ f) ≤ r} := by
  rw [← closure_subset_iff_isClosed]
  intro f hf
  obtain ⟨s,hs⟩ := finite_separation (Jac₄ f)
  have hc : Continuous (evaluationMatrix s) := by
    apply continuous_matrix
    intro i j
    simp only [evaluationMatrix,Matrix.of_apply,jacGenerator,polar₂]
    fun_prop
  have hm : (evaluationMatrix s f).rank ≤ r := by
    refine closure_minimal ?_ ((matrix_rank_closed r).preimage hc) hf
    intro g hg
    change (evaluationMatrix s g).rank ≤ r
    rw [evaluation_rank]
    exact (LinearMap.finrank_range_le _).trans hg
  rwa [evaluation_rank,LinearMap.finrank_range_of_inj hs] at hm

theorem jac4_six_nodes_closure {F : Type} [RCLike F] {f : Five F → F}
    (h : f ∈ closure {g | g ∈ linearForms F ^ 3 ∧ ∃ p : Fin 6 → Five F,
        (∀ i j k, i ≠ j → i ≠ k → p i ∉ span F {p j,p k}) ∧
        ∀ i, g (p i) = 0 ∧ ∀ k, polar₂ g k (p i) = 0}) :
    finrank F (Jac₄ f) ≤ 64 := by
  refine closure_minimal ?_ (jac4_rank_lower_semicontinuous 64) h
  rintro g ⟨hg,p,hp,hn⟩
  exact det3_six_independent_nodes_jac4_rank_le_64 g (homogeneous_cubic_gradient g hg)
    p hn (no_three_quartic_evaluations p (no_three_of_not_in_plane p hp))

end FiniteTest

/-- Two zeros alone cannot imply a strict last gate. The target can
already be the mask. -/
theorem two_zero_obstruction {n : ℕ} (a b : Cube n) (hab : a ≠ b) (U : Wires (Cube n)) :
    let p := fun _ : Fin 1 => a
    let q := fun _ : Fin 1 => b
    let f := mask p q 0
    ZeroPairs f p q ∧ state f p 1 ∈ beforeStep f p q U 0 := by
  intro p q f
  have h : ZeroPairs f p q := by
    refine ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ _ _ => Subsingleton.elim _ _,
      fun _ _ => hab,?_,?_⟩ <;> intro i <;> simp [f,p,q,mask,delta,hab,hab.symm]
  refine ⟨h,?_⟩
  rw [(kStep_suffix_teleportation_inflation f p q h).2.1]
  exact mem_sup_right (subset_span (Or.inl ⟨0,rfl⟩))

end
end RhoFloor.Track58
