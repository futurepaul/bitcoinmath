module

public import RhoFloor.Frontier.Track67Moore

@[expose] public section
noncomputable section
namespace RhoFloor.Track90
open Track67 Finset Module Submodule

variable {K V I T : Type} [Field K] [AddCommGroup V] [Module K V]
  [Fintype T] {d : ℕ}

def minorSignal (c : T → K) (w : T → Fin d → V) (f : Fin d → V →ₗ[K] K) : K :=
  ∑ t, c t * (Matrix.of fun i j => f i (w t j)).det

private theorem expandRows [Fintype I] (c : T → K) (w : T → Fin d → V)
    (f : I → V →ₗ[K] K) (a : Fin d → I → K)
    (h : ∀ r : Fin d → I, (∀ i, a i (r i) ≠ 0) → minorSignal c w (f ∘ r) = 0) :
    minorSignal c w (fun i => ∑ j, a i j • f j) = 0 := by
  let D : MultilinearMap (RingHom.id K) (fun _ : Fin d => Fin d → K) K :=
    Matrix.detRowAlternating.toMultilinearMap
  have he (t : T) :
      (Matrix.of fun i l => (∑ j, a i j • f j) (w t l)).det =
        ∑ r : Fin d → I, (∏ i, a i (r i)) * (Matrix.of fun i l => f (r i) (w t l)).det := by
    let g (i : Fin d) (j : I) : Fin d → K := a i j • fun l => f j (w t l)
    have eq : (fun i l => (∑ j, a i j • f j) (w t l)) = fun i => ∑ j, g i j := by
      ext; simp [g, LinearMap.sum_apply]
    change D (fun i l => (∑ j, a i j • f j) (w t l)) = _
    rw [eq, D.map_sum g]
    apply sum_congr rfl
    intro r _
    exact D.map_smul_univ (fun i => a i (r i)) (fun i l => f (r i) (w t l))
  unfold minorSignal
  simp_rw [he, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro r _
  simp_rw [mul_left_comm (c _) (∏ i, a i (r i)), ← mul_sum]
  change _ * minorSignal c w (f ∘ r) = 0
  by_cases hn : ∀ i, a i (r i) ≠ 0
  · rw [h r hn, mul_zero]
  push Not at hn
  obtain ⟨i, hi⟩ := hn
  rw [prod_eq_zero (mem_univ i) hi, zero_mul]

private theorem filteredZero (c : T → K) (w : T → Fin d → V)
    (f : Fin d → V →ₗ[K] K) (S : Finset (Fin d)) (U : Submodule K V)
    (hf : ∀ i ∈ S, ∀ v ∈ U, f i v = 0)
    (hw : ∀ t, ∃ P : Finset (Fin d), P.card < S.card ∧ ∀ j ∉ P, w t j ∈ U) :
    minorSignal c w f = 0 := by
  refine sum_eq_zero fun t _ => mul_eq_zero_of_right _ ?_
  obtain ⟨P,hP,hU⟩ := hw t
  rw [Matrix.det_apply']
  refine sum_eq_zero fun σ _ => mul_eq_zero_of_right _ ?_
  by_contra hn
  apply hP.not_ge
  refine card_le_card_of_injOn σ.symm ?_ σ.symm.injective.injOn
  intro i hi
  by_contra hp
  apply hn
  exact prod_eq_zero (mem_univ (σ.symm i)) (by simp [hf i hi _ (hU _ hp)])

variable {E L : Type} [Fintype E] [Fintype L]

def lateSet (r : Fin d → E ⊕ L) := univ.filter fun i => (r i).isRight

private theorem supportedChange (c : T → K) (w : T → Fin d → V)
    (f g : E ⊕ L → V →ₗ[K] K) (a : (E ⊕ L) → (E ⊕ L) → K)
    (eq : ∀ i, g i = ∑ j, a i j • f j)
    (tri : ∀ i j, a i j ≠ 0 → j.isRight → i.isRight)
    (r : Fin d → E ⊕ L)
    (h : ∀ p : Fin d → E ⊕ L, lateSet p ⊆ lateSet r → minorSignal c w (f ∘ p) = 0) :
    minorSignal c w (g ∘ r) = 0 := by
  simp only [Function.comp_def,eq]
  apply expandRows
  intro p hp
  exact h p fun i hi => mem_filter.mpr ⟨mem_univ _,tri _ _ (hp i) (mem_filter.mp hi).2⟩

/-- The first projection only has to be injective on U. The result applies
to a finite sum of weighted blades, including cancellation between blades. -/
theorem weighted_shear (c : T → K) (w : T → Fin d → V)
    (f : E ⊕ L → V →ₗ[K] K) (U : Submodule K V) (budget : ℕ)
    (early : Function.Injective (fun x : U => fun i : E => f (.inl i) x))
    (filtered : ∀ t, ∃ P : Finset (Fin d), d + P.card ≤ budget ∧ ∀ j ∉ P, w t j ∈ U)
    (tested : ∀ r : Fin d → E ⊕ L, Function.Injective r → d + (lateSet r).card ≤ budget →
      minorSignal c w (f ∘ r) = 0) :
    ∀ r : Fin d → E ⊕ L, minorSignal c w (f ∘ r) = 0 := by
  classical
  let A : U →ₗ[K] (E → K) := LinearMap.pi fun i => (f (.inl i)).comp U.subtype
  obtain ⟨R,hR⟩ := A.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr early)
  let b (i : E ⊕ L) (j : E) := if i.isRight then f i (R (Pi.single j 1)) else 0
  let g (i : E ⊕ L) := f i - ∑ j, b i j • f (.inl j)
  have hg (i : E ⊕ L) (hi : i.isRight) (v : V) (hv : v ∈ U) : g i v = 0 := by
    let u : U := ⟨v,hv⟩
    have hu : ∑ j, f (.inl j) v • R (Pi.single j 1) = u := by
      have ea : ∑ j, f (.inl j) v • (Pi.single j 1 : E → K) = A u := by
        ext; simp [Pi.single_apply,A,u]
      simp_rw [← map_smul, ← map_sum, ea]
      exact DFunLike.congr_fun hR u
    have hh := congrArg (fun x : U => f i (U.subtype x)) hu
    simp only [map_sum, map_smul, smul_eq_mul] at hh
    simp [g, b, hi, LinearMap.sum_apply, mul_comm (f i _), hh, u] at *
  let a (s : K) (i j : E ⊕ L) := (if i = j then 1 else 0) +
    Sum.elim (fun l => s * b i l) (fun _ => 0) j
  have tri (s : K) (i j : E ⊕ L) (h : a s i j ≠ 0) (hj : j.isRight) : i.isRight := by
    cases j with
    | inl => contradiction
    | inr l =>
      by_cases hi : i = Sum.inr l
      · rw [hi]; rfl
      simp [a,hi] at h
  have forward (i) : g i = ∑ j, a (-1) i j • f j := by
    simp [a, add_smul, sum_add_distrib, ite_smul, Fintype.sum_sum_type,g,sub_eq_add_neg]
  have back (i) : f i = ∑ j, a 1 i j • g j := by
    have eg (j : E) : g (.inl j) = f (.inl j) := by simp [g,b]
    simp [a, add_smul, sum_add_distrib, ite_smul, Fintype.sum_sum_type,eg]
    simp [g]
  have zero (p : Fin d → E ⊕ L) : minorSignal c w (g ∘ p) = 0 := by
    by_cases hp : d + (lateSet p).card ≤ budget
    · apply supportedChange c w f g _ forward (tri _) p
      intro r hr
      by_cases inj : Function.Injective r
      · exact tested r inj (le_trans (Nat.add_le_add_left (card_le_card hr) _) hp)
      unfold Function.Injective at inj
      push Not at inj
      obtain ⟨i,j,e,ne⟩ := inj
      exact sum_eq_zero fun t _ => mul_eq_zero_of_right _
        (Matrix.det_zero_of_row_eq ne (by ext; simp [e]))
    apply filteredZero c w _ (lateSet p) U (fun i hi => hg _ (mem_filter.mp hi).2)
    intro t
    obtain ⟨P,hP,hw⟩ := filtered t
    exact ⟨P,by omega,hw⟩
  exact fun r => supportedChange c w g f _ back (tri _) r (fun p _ => zero p)


/-- A nonempty square-free binary top in independent columns has a
nonzero full minor. A dual basis singles out one of its monomials. -/
theorem minor_nonzero [Fintype I] [DecidableEq I] {m : ℕ}
    (v : Fin m → I → K) (hv : LinearIndependent K v)
    (p : T → Fin d ↪ Fin m) (a : T)
    (different : ∀ t, t ≠ a → ∃ j, ∀ i, p t j ≠ p a i) :
    ∃ r : Fin d → I, minorSignal (fun _ => 1) (fun t => v ∘ p t)
      (fun i => LinearMap.proj (r i)) ≠ 0 := by
  classical
  obtain ⟨L,hL⟩ := (Fintype.linearCombination K v).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hv.fintypeLinearCombination_injective)
  have dual (i : Fin m) : L (v i) = Pi.single i 1 := by
    have h := DFunLike.congr_fun hL (Pi.single i 1)
    simpa [Fintype.linearCombination_apply,Pi.single_apply,ite_smul] using h
  let f : I → (I → K) →ₗ[K] K := fun i => LinearMap.proj i
  let b (i : Fin d) (j : I) := L (Pi.single j 1) (p a i)
  let g (i : Fin d) := ∑ j, b i j • f j
  have eval (i : Fin d) (j : Fin m) : g i (v j) = if p a i = j then 1 else 0 := by
    have h : (∑ l, v j l • (Pi.single l 1 : I → K)) = v j := by ext; simp [Pi.single_apply]
    have e := congrFun (congrArg L h) (p a i)
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,dual] at e
    simpa [g,b,f,LinearMap.sum_apply,mul_comm,Pi.single_apply] using e
  by_contra! h
  have he := expandRows (fun _ : T => (1 : K)) (fun t => v ∘ p t) f b (fun r _ => h r)
  change minorSignal _ _ g = 0 at he
  unfold minorSignal at he
  rw [sum_eq_single_of_mem a (mem_univ _)] at he
  · have iden : Matrix.of (fun i j => g i ((v ∘ p a) j)) = 1 := by
      ext i j
      simp [eval,Matrix.one_apply]
    rw [iden,Matrix.det_one,mul_one] at he
    exact one_ne_zero he
  intro t _ ht
  obtain ⟨j,hj⟩ := different t ht
  rw [one_mul,Matrix.det_apply']
  apply sum_eq_zero
  intro σ _
  exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ j) (by simp [eval,(hj _).symm]))

end RhoFloor.Track90
