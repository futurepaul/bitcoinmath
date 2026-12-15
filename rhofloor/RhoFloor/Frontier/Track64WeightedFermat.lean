module

public import RhoFloor.Frontier.Track64Jets

@[expose] public section

namespace RhoFloor.Track64
noncomputable section
open Module Submodule Finset Equiv RhoFloor.Track58 RhoFloor.Track61

variable {n d k m : ℕ}

/-- Track 61's two-step growth proof with the binary weights replaced
by the d-th powers of an arbitrary free point. -/
theorem weighted_fermat_cap (p : Vec n) (hp : FreePoint d p) (V : Space (Fin n))
    (hk : 3 ≤ k) (h1 : (1 : Vec n) ∈ V) (hm : 2 ≤ finrank ℂ V)
    (h : ∀ x ∈ V, weighted (p^d) (x^k) = 0) :
    (k+2)*finrank ℂ V ≤ 2*n := by
  obtain ⟨a,e,he⟩ := information_set V id (fun x _ h => funext h)
  let P : Pivots V (finrank ℂ V) := ⟨a,e,he⟩
  have hs (S : Finset (Fin n)) (hne : S.Nonempty) (ht : S ≠ univ) :
      ∑ i ∈ S, (p^d) i ≠ 0 := hp.2 S hne ht
  have sep (s : ℕ) (hl : s < k) := mixed_separates P _ hs hm h1 h hl
  have growth (s : ℕ) (hl : 1 ≤ s) (hu : s < k) :
      (s+1)*finrank ℂ V ≤ 2*finrank ℂ (V^s : Space (Fin n)) := by
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      match s with
      | 0 => omega
      | 1 => rw [pow_one]
      | 2 =>
        have hh := sep 1 (by omega)
        rw [pow_one] at hh
        exact quadratic_base P h1 hh
      | r+3 =>
        have hv := veronese_twoStep_dual_ladder P h1 (sep (r+1) (by omega))
        have hi := ih (r+1) (by omega) (by omega) (by omega)
        rw [show r+3+1 = (r+1+1)+2 by omega,Nat.add_mul]
        rw [show r+1+2 = r+3 by omega] at hv
        omega
  have hv := (fermat_catalecticant_directSum_orth P _ (fun i => pow_ne_zero d (hp.1.2.1 i))
    h1 h le_rfl (by omega : 1 < k)).2
  have hl := V.finrank_le
  rw [Module.finrank_pi,Fintype.card_fin] at hl
  rw [pow_one,Fintype.card_fin,Nat.sub_add_cancel hl] at hv
  have hi := growth (k-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hi
  rw [Nat.add_mul]
  omega

theorem weighted_jet_border (p : Vec n) (hp : FreePoint d p) (hk : 3 ≤ k)
    (hn : k+2 ≤ 2*n) (f : Vec n → ℂ) (hc : Continuous f)
    (hom : ∀ (t : ℂ) x, f (t • x) = t^d * f x) (hf : SmoothZero f p)
    (L : Vec n →ₗ[ℂ] Vec m) (hL : L 1 = 0)
    (hj : ∀ u, L u = 0 → (∀ t : ℂ, f (p + t • (p*u)) = 0) → weighted (p^d) (u^k) = 0) :
    (((k*n + k + 1)/(k+2) - m : ℕ) : ℕ∞) ≤ borderDC ℂ f := by
  let a := (k*n + k + 1)/(k+2)
  have ha : a ≤ n := by
    unfold a
    rw [Nat.div_le_iff_le_mul (by omega)]
    rw [Nat.mul_add, Nat.mul_comm n k]; omega
  let D : Vec n →ₗ[ℂ] Vec n := {
    toFun x := p*x
    map_add' _ _ := mul_add _ _ _
    map_smul' _ _ := mul_smul_comm _ _ _ }
  have hi : Function.Injective D := by
    intro x y h
    exact funext fun i => mul_left_cancel₀ (hp.1.2.1 i) (congrFun h i)
  let E := LinearEquiv.ofBijective D ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  have he : E 1 = p := mul_one p
  have hb : alphaLin ℂ f p ≤ n - (a-m) := by
    apply csSup_le'
    rintro _ ⟨W,hW,hz,rfl⟩
    let U := W.map E.symm.toLinearMap
    let V := U ⊓ L.ker
    have h1 : (1 : Vec n) ∈ V := ⟨⟨_,hW,E.symm_apply_eq.mpr he.symm⟩,hL⟩
    have hV : ∀ x ∈ V, weighted (p^d) (x^k) = 0 := by
      intro x hx
      apply hj x hx.2
      intro t
      apply hz
      apply W.add_mem hW
      apply W.smul_mem
      obtain ⟨y,hy,hy'⟩ := hx.1
      have he' : p*x = y := (E.symm_apply_eq.mp hy').symm
      rwa [he']
    have hv : finrank ℂ V + a ≤ n := by
      by_cases hm : 2 ≤ finrank ℂ V
      · have h := weighted_fermat_cap p hp V hk h1 hm hV
        have hl := V.finrank_le
        rw [Module.finrank_pi,Fintype.card_fin] at hl
        suffices a ≤ n-finrank ℂ V by omega
        unfold a
        rw [Nat.div_le_iff_le_mul (by omega),Nat.sub_mul]
        have hh : k*n + finrank ℂ V*(k+2) ≤ n*(k+2) := by nlinarith
        omega
      have ha' : a < n := by unfold a; rw [Nat.div_lt_iff_lt_mul (by omega)]; nlinarith
      omega
    have hr := L.finrank_range_add_finrank_ker
    have hrr := L.range.finrank_le
    have hsu := (U ⊔ L.ker : Space (Fin n)).finrank_le
    have hd := finrank_sup_add_finrank_inf_eq U L.ker
    have hU : finrank ℂ W = finrank ℂ U := (W.equivMapOfInjective _ E.symm.injective).finrank_eq
    have hfin (r : ℕ) : finrank ℂ (Vec r) = r := by simp [Vec]
    rw [hfin] at hr hrr hsu
    have hsum := hd.ge.trans (Nat.add_le_add_right hsu _)
    clear hd hsu
    unfold V at hv
    have hbound : finrank ℂ U ≤ n := U.finrank_le.trans (hfin n).le
    rw [hU]; omega
  refine le_trans ?_ (grassmannian_linearSubspace_border_dc_lb hc hom hf)
  rw [Nat.cast_le,Fintype.card_fin]
  change a-m ≤ _
  omega

theorem complex_symmetric_border_dc_ge_threeFifths (hd : 3 ≤ d) (hn : 2*d-1 ≤ n)
    {a : ℂ} {f : Vec n → ℂ} (h : Power n d a f) (ha : a ≠ 0) :
    (((3*n+4)/5-(d-2) : ℕ) : ℕ∞) ≤ borderDC ℂ f := by
  obtain ⟨p,hp⟩ := free_point_exists hd hn
  let L : Vec n →ₗ[ℂ] Vec (d-2) := LinearMap.pi fun i => weighted (p^(i.val+1))
  have h1 : L 1 = 0 := by
    funext i
    change weighted (p^(i.val+1)) 1 = 0
    simpa [weighted,fermat] using hp.1.2.2 (i.val+1) (by omega) (by omega)
  refine weighted_jet_border p hp (by decide : 3 ≤ 3) (by omega) f h.cont h.hom
    (h.smooth hd ha p hp.1 (by omega)) L h1 ?_
  intro u hu
  apply newton_tangentJet_s3_weightedFermat h hd ha p u hp.1
  intro i hi hi'
  have he := congrFun hu (⟨i-1,by omega⟩ : Fin (d-2))
  change weighted (p^(i-1+1)) u = 0 at he
  rwa [Nat.sub_add_cancel hi] at he

private theorem power_two (n : ℕ) (r : ℕ) (hr : 2 ≤ r) :
    Power n (2*r) 0 ((fermat 2 : Vec n → ℂ)^r) := by
  have h : Power n 2 1 (fermat 2) := Power.atom _ (by decide)
  induction r,hr using Nat.le_induction with
  | base => rw [sq]; exact h.mul h
  | succ r _ ih => rw [Nat.mul_succ,pow_succ]; exact ih.mul h

theorem complex_powerSumCoupled_highSlope_border_dc_lb (d n : ℕ) (hd : 4 ≤ d)
    (he : Even d) (c : ℂ) (hn : 2*d-1 ≤ n) :
    ((((d-1)*n+d)/(d+1)-1 : ℕ) : ℕ∞) ≤ borderDC ℂ (coupled n d c) := by
  obtain ⟨p,hp⟩ := free_point_exists (by omega : 3 ≤ d) hn
  have hq := power_two n (d/2) (by omega)
  rw [Nat.mul_div_cancel' he.two_dvd] at hq
  have h : Power n d 1 (coupled n d c) := by
    have hh := (Power.atom d (by omega)).add (hq.scale c)
    rw [mul_zero,add_zero] at hh
    exact hh
  let L : Vec n →ₗ[ℂ] Vec 1 := LinearMap.pi fun _ => weighted (p^2)
  have h1 : L 1 = 0 := by
    funext i
    change weighted (p^2) 1 = 0
    simpa [weighted,fermat] using hp.1.2.2 2 (by decide) (by omega)
  have hh := weighted_jet_border p hp (by omega : 3 ≤ d-1) (by omega)
    _ h.cont h.hom (h.smooth (by omega) one_ne_zero p hp.1 (by omega)) L h1
    (fun u hu => coupled_jet hd he c p u hp.1 (congrFun hu 0))
  rwa [Nat.add_assoc,show d-1+1 = d by omega,show d-1+2 = d+1 by omega] at hh

end
end RhoFloor.Track64
