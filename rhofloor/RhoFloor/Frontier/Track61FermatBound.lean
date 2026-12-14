module

public import RhoFloor.Frontier.Track61FermatProducts

@[expose] public section

namespace RhoFloor.Track61
noncomputable section
open Module Submodule Finset Equiv RhoFloor.Track58

variable {n d : ℕ}

theorem fermat_hilbert_growth (V : Space (Ix n)) (hd : 3 ≤ d)
    (h1 : (1 : Ix n → ℂ) ∈ V) (hm : 2 ≤ finrank ℂ V)
    (h : ∀ x ∈ V, weighted (binaryWeight n) (x^d) = 0) (s : ℕ) (hs : 1 ≤ s) (hl : s < d) :
    (s+1)*finrank ℂ V ≤ 2*finrank ℂ (V^s : Space (Ix n)) := by
  obtain ⟨a,e,he⟩ := information_set V id (fun x _ h => funext h)
  let P : Pivots V (finrank ℂ V) := ⟨a,e,he⟩
  have sep (k : ℕ) (hk : k < d) := mixed_separates P _ subset_sum_free hm h1 h hk
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    match s with
    | 0 => omega
    | 1 => rw [pow_one]
    | 2 =>
      have hh := sep 1 (by omega)
      rw [pow_one] at hh
      exact quadratic_base P h1 hh
    | k+3 =>
      have hv := veronese_twoStep_dual_ladder P h1 (sep (k+1) (by omega))
      have hi := ih (k+1) (by omega) (by omega) (by omega)
      rw [show k+3+1 = (k+1+1)+2 by omega,Nat.add_mul]
      rw [show k+1+2 = k+3 by omega] at hv
      omega

theorem fermat_code_bound (V : Space (Ix n)) (hn : 1 ≤ n) (hd : 3 ≤ d)
    (h1 : (1 : Ix n → ℂ) ∈ V) (hm : 2 ≤ finrank ℂ V)
    (h : ∀ x ∈ V, weighted (binaryWeight n) (x^d) = 0) :
    (d+2)*finrank ℂ V ≤ 2*(n+1) := by
  obtain ⟨a,e,he⟩ := information_set V id (fun x _ h => funext h)
  let P : Pivots V (finrank ℂ V) := ⟨a,e,he⟩
  have hv := (fermat_catalecticant_directSum_orth P _ (binaryWeight_ne hn)
    h1 h le_rfl (by omega : 1 < d)).2
  have hl := V.finrank_le
  simp only [Module.finrank_pi,Ix,Fintype.card_option,Fintype.card_fin] at hl
  rw [pow_one,show Fintype.card (Ix n) = n+1 by simp [Ix],Nat.sub_add_cancel hl] at hv
  have hi := fermat_hilbert_growth V hd h1 hm h (d-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at hi
  rw [Nat.add_mul]
  omega

theorem fermat_cap (hn : 1 ≤ n) (hd : 3 ≤ d)
    (p : Ix n → ℂ) (hp : ∀ i, p i^d = binaryWeight n i)
    (W : Space (Ix n)) (hw : p ∈ W) (hz : ∀ x ∈ W, fermat d x = 0) :
    min n ((d*(n+1)+d+1)/(d+2)) + finrank ℂ W ≤ n+1 := by
  by_cases hm : 2 ≤ finrank ℂ W
  · have hp' (i) : p i ≠ 0 := fun h => binaryWeight_ne hn i
      ((hp i).symm.trans (by rw [h,zero_pow (by omega)]))
    let L : W →ₗ[ℂ] (Ix n → ℂ) := {
      toFun := fun x i => x.val i / p i
      map_add' := by intros; ext; simp [add_div]
      map_smul' := by intros; ext; simp [mul_div_assoc] }
    have h1 : (1 : Ix n → ℂ) ∈ L.range :=
      ⟨⟨p,hw⟩,funext fun i => div_self (hp' i)⟩
    have hi : Function.Injective L := fun x y he => Subtype.ext (funext fun i =>
      (div_left_inj₀ (hp' i)).mp (congrFun he i))
    have he := LinearMap.finrank_range_of_inj hi
    have h : ∀ x ∈ L.range, weighted (binaryWeight n) (x^d) = 0 := by
      rintro _ ⟨x,rfl⟩
      rw [← hz _ x.property]
      simp only [weighted,fermat,LinearMap.coe_mk,AddHom.coe_mk]
      apply sum_congr rfl
      intro i _
      change binaryWeight n i * (x.val i / p i)^d = x.val i ^d
      rw [div_pow,hp,mul_div_cancel₀ _ (binaryWeight_ne hn i)]
    have hc := fermat_code_bound _ hn hd h1 (he.symm ▸ hm) h
    rw [he] at hc
    have hle := W.finrank_le
    rw [Module.finrank_pi,show Fintype.card (Ix n) = n+1 by simp [Ix]] at hle
    have ha : (d*(n+1)+d+1)/(d+2) ≤ n+1-finrank ℂ W := by
      rw [Nat.div_le_iff_le_mul (by omega),Nat.sub_mul]
      have hh : d*(n+1) + finrank ℂ W*(d+2) ≤ (n+1)*(d+2) := by nlinarith
      omega
    exact le_trans (Nat.add_le_add_right (le_trans (min_le_right _ _) ha) _) (Nat.sub_add_cancel hle).le
  omega

abbrev fermatForm (d N : ℕ) : (Fin N → ℂ) → ℂ := fermat d

theorem complex_fermat_asymptotic_border_dc_lb (d N : ℕ) (hd : 3 ≤ d) (hN : 3 ≤ N) :
    ((min (N-1) ((d*N+d+1)/(d+2)) : ℕ) : ℕ∞) ≤ borderDC ℂ (fermatForm d N) := by
  cases N with
  | zero => omega
  | succ n =>
    obtain ⟨p,hp,hz,v,b,hb,hdv⟩ := fermat_point (n := n) (d := d) (by omega) (by omega)
    let e : Fin (n+1) ≃ Ix n := finSuccEquivLast
    let E := LinearEquiv.funCongrLeft ℂ ℂ e
    have hf (x : Ix n → ℂ) : fermat d (E x) = fermat d x :=
      e.sum_comp (fun i => x i ^ d)
    have hs : SmoothZero (fermat d) (E p) := by
      refine ⟨(hf p).trans hz,E v,b,hb,?_⟩
      simp_rw [← map_smul,← map_add,hf]
      exact hdv
    let a := min n ((d*(n+1)+d+1)/(d+2))
    have ha : alphaLin ℂ (fermat d) (E p) ≤ n+1-a := by
      apply csSup_le'
      rintro _ ⟨W,hw,hz',rfl⟩
      have hpw : p ∈ W.map E.symm.toLinearMap := ⟨_,hw,E.symm_apply_apply p⟩
      have hc := fermat_cap (by omega) hd p hp _ hpw (by
        rintro _ ⟨x,hx,rfl⟩
        exact (hf (E.symm x)).symm.trans (by rw [E.apply_symm_apply]; exact hz' x hx))
      rw [← (W.equivMapOfInjective _ E.symm.injective).finrank_eq] at hc
      unfold a; omega
    have hom (t : ℂ) (x : Fin (n+1) → ℂ) : fermat d (t • x) = t^d * fermat d x := by
      simp [fermat,mul_pow,Finset.mul_sum]
    refine le_trans ?_ (grassmannian_linearSubspace_border_dc_lb
      (by unfold fermatForm fermat; fun_prop) hom hs)
    rw [Fintype.card_fin,Nat.cast_le]
    change a ≤ n+1-alphaLin ℂ (fermat d) (E p)
    have : a ≤ n := min_le_left _ _
    omega

end
end RhoFloor.Track61
