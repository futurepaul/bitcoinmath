module

public import RhoFloor.Frontier.Track67Flags

/-!
# Leading forms in operand coordinates and the through-degree test

Paper proofs from cave-math/geometry/reverse/ (commit 00150da).
-/

@[expose] public section
noncomputable section
namespace RhoFloor.Track67
open Finset Module Submodule

variable {X : Type} {n k j d r : ℕ} {S T : Space X} {e : X → X}

private theorem subst_degree (h : ∀ x ∈ S, x ∘ e ∈ T) (j : ℕ) :
    ∀ x ∈ S^j, x ∘ e ∈ T^j := by
  induction j with
  | zero =>
    rw [pow_zero,pow_zero]
    intro x hx
    rcases const_cases hx with rfl|rfl
    · exact zero_mem _
    · exact one_le.mp le_rfl
  | succ j ih =>
    rw [pow_succ,pow_succ]
    intro x hx
    exact Submodule.mul_induction_on (C := fun f => f ∘ e ∈ T^j * T) hx
      (fun _ ha _ hb => mul_mem_mul (ih _ ha) (h _ hb))
      (fun _ _ ha hb => add_mem ha hb)

private theorem fixed_degree (h : ∀ x ∈ S, x ∘ e = x) (j : ℕ) :
    ∀ x ∈ S^j, x ∘ e = x := by
  induction j with
  | zero =>
    rw [pow_zero]; intro x hx; rcases const_cases hx with rfl|rfl <;> rfl
  | succ j ih =>
    rw [pow_succ]
    intro x hx
    exact Submodule.mul_induction_on (C := fun f => f ∘ e = f) hx
      (fun _ ha _ hb => congrArg₂ (· * ·) (ih _ ha) (h _ hb))
      (fun _ _ ha hb => congrArg₂ (· + ·) ha hb)

/-- Restrict a polynomial in U to its true degree by projecting the
coordinates onto U. This works because the input to the program ranges
over the whole cube. -/
theorem restrict_degree (F : Equiv.Perm (Cube n)) {U : Space (Cube n)}
    (hu : U ≤ lin (coords F)) {y : Word (Cube n)}
    (hy : y ∈ (1 ⊔ U)^j) (hd : y ∈ aff (coords F)^d) : y ∈ (1 ⊔ U)^d := by
  obtain ⟨p,hp⟩ := LinearMap.exists_leftInverse_of_injective U.subtype
    (LinearMap.ker_eq_bot.mpr U.injective_subtype)
  let e : Cube n → Cube n := fun x => F.symm (fun i => p (coords F i) |>.val x)
  have he (x) (hx : x ∈ lin (coords F)) : x ∘ e = (p x).val := by
    unfold lin at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      funext z
      change F (F.symm _) i = _
      rw [F.apply_symm_apply]
    | zero => rw [map_zero]; rfl
    | add x y _ _ hx hy => rw [map_add]; exact congrArg₂ (· + ·) hx hy
    | smul c x _ hx => rw [map_smul]; exact congrArg (c • ·) hx
  have fix (x) (hx : x ∈ (1 : Space (Cube n)) ⊔ U) : x ∘ e = x := by
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
    have hf : a ∘ e = a := by rcases const_cases ha with rfl|rfl <;> rfl
    have hb' : p b = ⟨b,hb⟩ := DFunLike.congr_fun hp ⟨b,hb⟩
    exact congrArg₂ (· + ·) hf ((he b (hu hb)).trans (congrArg Subtype.val hb'))
  have sub (x) (hx : x ∈ aff (coords F)) : x ∘ e ∈ (1 : Space (Cube n)) ⊔ U := by
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
    have hf : a ∘ e = a := by rcases const_cases ha with rfl|rfl <;> rfl
    exact Submodule.mem_sup.mpr ⟨a,ha,_,(p b).property,(congrArg₂ (· + ·) hf (he b hb)).symm⟩
  exact (fixed_degree fix _ _ hy) ▸ subst_degree sub _ _ hd

/-- In every nonlinear true degree d+1 the leading class is a nonzero
combination of square-free products in a basis of at most 2k forms. -/
theorem leading_form (F : Equiv.Perm (Cube n)) (hpos : 0 < d)
    {f : Word (Cube n)} (hf : Cheap (aff (coords F)) k f)
    (hd : f ∈ aff (coords F)^(d+1)) (hn : f ∉ aff (coords F)^d) :
    ∃ U : Space (Cube n), U ≤ lin (coords F) ∧ dim U ≤ 2*k ∧
      ∃ c : Layer (Fin (dim U)) (d+1) → B, c ≠ 0 ∧
        f + (∑ s, c s • mon (basisRows U) s.val) ∈ aff (coords F)^d := by
  obtain ⟨l,hl,P,hp,hf⟩ := hf
  obtain ⟨U,Q,hu,hsize,hP,hQ⟩ := hp.support
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp (hP hf)
  have hx' : x ∈ aff (coords F)^d :=
    pow_up (aff_one _) hpos (by rw [pow_one]; exact mem_sup_right hx)
  have hy' : y ∈ aff (coords F)^(d+1) := by
    have he := add_mem (pow_up (aff_one _) (Nat.le_succ _) hx') hd
    simpa [← add_assoc] using he
  have hv : y ∈ (1 ⊔ U)^(l+1) := hQ U le_rfl 1 (by rw [pow_one]; exact mem_sup_right hy)
  have hsmall := restrict_degree F hu hv hy'
  rw [← basisRows_lin U] at hsmall
  obtain ⟨z,hz,w,hw,rfl⟩ := Submodule.mem_sup.mp
    (degree_split (v := basisRows U) hsmall)
  obtain ⟨c,rfl⟩ := (mem_span_range_iff_exists_fun B).mp hw
  have hle : aff (basisRows U) ≤ aff (coords F) := by
    rw [aff,basisRows_lin,aff]; exact sup_le_sup_left hu _
  have he := add_mem hx' (pow_mono hle _ hz)
  refine ⟨U,hu,by omega,c,?_,?_⟩
  · intro hc; apply hn; simpa [hc] using he
  · simpa [add_assoc] using he

theorem through_degree_bound {F : Equiv.Perm (Cube n)} (hr : r+k+1 < n)
    (h : ∀ f, Cheap (aff (coords F)) k f → (∀ s : Finset (Fin n), 0 < s.card →
      s.card ≤ r → moment (Mono s) f = 0) → f ∈ (1 : Space (Cube n)))
    (C : CleanToffoliCircuit n) (hc : C.computes F) :
    n+1+(2*n+k-r-2) ≤ dim C.W ∧ 2*n+k-r-2 ≤ C.toffolis := by
  have hs : Separated F (n-r-2) k := by
    intro f hf hg
    apply h f hg
    intro s _ hl
    obtain ⟨l,hl',P,hp,hm⟩ := hf
    exact low_moment (mon_mem _ hl) (hp.degree (aff_one _) hm)
      (by rw [Fintype.card_fin]; omega)
  have := two_end (by omega) hs C hc
  omega

end RhoFloor.Track67
