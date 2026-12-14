module

public import RhoFloor.Frontier.Track70Reduction

@[expose] public section

namespace RhoFloor.Track70
noncomputable section
open Module Finset Track58

variable {V : Type} [AddCommGroup V] [Module Bit V]

variable [Fintype V] {f : BoolFn V} {p q : P V}

/-- Only two points of an area-one triple can carry mass. The partner
lemma ensures even a lone nonzero entry is covered by the pair maximum. -/
def Pair (f : BoolFn V) (p q : P V) : Prop :=
  area p q = 1 ∧ mass f p ≠ 0 ∧ mass f q ≠ 0

open Classical in
def score (f : BoolFn V) (z : P V × P V) :=
  if Pair f z.1 z.2 then mass f z.1 + mass f z.2 else 0

def peak (f : BoolFn V) := univ.sup' univ_nonempty (score f)

/-- A zero peak is the Lagrangian case. The theorem mw_formula recovers
the maximum over all three points of an arbitrary reduced plane. -/
def cGrMW (f : BoolFn V) := if peak f = 0 then 0 else 1 - peak f

theorem score_le (f : BoolFn V) (p q : P V) : score f (p,q) ≤ peak f :=
  le_sup' (score f) (mem_univ _)

theorem pair_le (h : Pair f p q) : mass f p + mass f q ≤ peak f := by
  simpa [score,h] using score_le f p q

theorem peak_upper {t : ℚ} (ht : 0 ≤ t)
    (h : ∀ p q, Pair f p q → mass f p + mass f q ≤ t) : peak f ≤ t := by
  apply sup'_le
  intro z _
  unfold score
  split
  · exact h _ _ ‹_›
  · exact ht

theorem peak_nonneg (f : BoolFn V) : 0 ≤ peak f := by
  apply le_trans _ (score_le f 0 0)
  simp [score,Pair]

theorem peak_attain (h : peak f ≠ 0) : ∃ p q, Pair f p q ∧ peak f = mass f p + mass f q := by
  obtain ⟨⟨p,q⟩,_,he⟩ := exists_mem_eq_sup' univ_nonempty (score f)
  change peak f = score f (p,q) at he
  unfold score at he
  split at he
  · exact ⟨p,q,‹_›,he⟩
  · contradiction

theorem partner (h : mass f p ≠ 1) : ∃ q, mass f q ≠ 0 ∧ area p q = 1 := by
  rw [ne_eq,stab_iff] at h
  push Not at h
  obtain ⟨q,hq,ha⟩ := h
  exact ⟨q,hq,(bit_cases _).resolve_left ha⟩

theorem single_le (hp : p ∉ stab f) : mass f p ≤ peak f := by
  by_cases hz : mass f p = 0
  · rw [hz]; exact peak_nonneg f
  obtain ⟨q,hq,ha⟩ := partner (mt mem_stab.mpr hp)
  exact (le_add_of_nonneg_right (mass_range f q).1).trans (pair_le ⟨ha,hz,hq⟩)

theorem pair_out (h : Pair f p q) : p ∉ stab f := by
  intro hs
  have := stab_iff.mp (mem_stab.mp hs) _ h.2.2
  exact one_ne_zero (h.1.symm.trans this)

theorem peak_zero : peak f = 0 ↔ perp f = stab f := by
  constructor
  · intro he
    refine le_antisymm (fun p hp => ?_) (isotropic f)
    apply mem_stab.mpr
    apply stab_iff.mpr
    intro q hq
    apply hp
    by_contra hn
    exact hq (le_antisymm ((single_le hn).trans he.le) (mass_range _ _).1)
  · intro he
    apply le_antisymm _ (peak_nonneg f)
    apply peak_upper le_rfl
    intro p q h
    exact (pair_out h (he ▸ support_perp h.2.1)).elim

theorem quad_zero (h : f ∈ RM V 2) : cGrMW f = 0 := by
  simp [cGrMW,peak_zero,(lagrangian_iff f).mpr h]

def Plane (f : BoolFn V) (p q : P V) : Prop :=
  p ∈ perp f ∧ q ∈ perp f ∧ area p q = 1

def cylinder (f : BoolFn V) (p q : P V) := mass f p + mass f q + mass f (p+q)

theorem plane_le (hp : Plane f p q) : cylinder f p q ≤ peak f := by
  obtain ⟨h,k,a⟩ := hp
  have aux (x y : P V) (hx : x ∈ perp f) (hy : y ∈ perp f) (ha : area x y = 1) :
      mass f x + mass f y ≤ peak f := by
    have h1 : x ∉ stab f := fun hh => one_ne_zero (ha.symm.trans ((area_sym _ _).trans (hy _ hh)))
    have h2 : y ∉ stab f := fun hh => one_ne_zero (ha.symm.trans (hx _ hh))
    by_cases h0 : mass f x = 0
    · rw [h0,zero_add]; exact single_le h2
    by_cases h3 : mass f y = 0
    · rw [h3,add_zero]; exact single_le h1
    exact pair_le ⟨ha,h0,h3⟩
  unfold cylinder
  by_cases hz : mass f (p+q) = 0
  · rw [hz,add_zero]; exact aux p q h k a
  by_cases hx : mass f p = 0
  · rw [hx,zero_add]
    exact aux q _ k (add_mem h k) (by rw [area_add,area_self,add_zero,area_sym,a])
  have hy : mass f q = 0 := by
    by_contra hn
    exact one_ne_zero (a.symm.trans (triangle hx hn hz))
  rw [hy,add_zero]
  exact aux p _ h (add_mem h k) (by rw [area_add,area_self,zero_add,a])

theorem mw_formula (h : perp f ≠ stab f) :
    ∃ p q, Plane f p q ∧ p ∉ stab f ∧ q ∉ stab f ∧
      cGrMW f = 1 - cylinder f p q ∧ ∀ u v, Plane f u v → cylinder f u v ≤ cylinder f p q := by
  have hn := mt peak_zero.mp h
  obtain ⟨p,q,hpq,he⟩ := peak_attain hn
  have hp : Plane f p q := ⟨support_perp hpq.2.1,support_perp hpq.2.2,hpq.1⟩
  have hh : peak f = cylinder f p q := le_antisymm
    (he.le.trans (le_add_of_nonneg_right (mass_range _ _).1)) (plane_le hp)
  refine ⟨p,q,hp,pair_out hpq,pair_out (q := p) ⟨(area_sym _ _).trans hpq.1,hpq.2.2,hpq.2.1⟩,
    by simp [cGrMW,hn,hh.symm],fun _ _ hu => (plane_le hu).trans hh.le⟩

theorem half_of_peak (h : 1/2 ≤ peak f) : cGrMW f ≤ 1/2 := by
  unfold cGrMW
  split <;> linarith

theorem half_of_pair (ha : area p q = 1) (hp : 1/4 ≤ mass f p) (hq : 1/4 ≤ mass f q) :
    cGrMW f ≤ 1/2 :=
  half_of_peak (le_trans (by linarith : 1/2 ≤ mass f p + mass f q)
    (pair_le ⟨ha,by linarith,by linarith⟩))

theorem peak_transport {W : Type} [AddCommGroup W] [Module Bit W] [Fintype W]
    {g : BoolFn W} (e : P V → P W) (ha : ∀ p q, area (e p) (e q) = area p q)
    (hm : ∀ p, mass g (e p) = mass f p) : peak f ≤ peak g := by
  apply peak_upper (peak_nonneg g)
  intro p q h
  rw [← hm,← hm q]
  exact pair_le (by simp only [Pair,ha,hm]; exact h)

theorem capacity_equiv {W : Type} [AddCommGroup W] [Module Bit W] [Fintype W]
    {g : BoolFn W} (e : P V ≃ P W) (ha : ∀ p q, area (e p) (e q) = area p q)
    (hm : ∀ p, mass g (e p) = mass f p) : cGrMW f = cGrMW g := by
  have he : peak f = peak g := le_antisymm (peak_transport e ha hm)
    (peak_transport e.symm (by intro p q; rw [← ha,Equiv.apply_symm_apply,Equiv.apply_symm_apply])
      (by intro p; rw [← hm,Equiv.apply_symm_apply]))
  simp only [cGrMW,he]

theorem gl_invariance {W : Type} [AddCommGroup W] [Module Bit W] [Fintype W]
    (e : V ≃ₗ[Bit] W) (g : BoolFn W) : cGrMW (g ∘ e) = cGrMW g := by
  apply capacity_equiv (e.toEquiv.prodCongr e.symm.dualMap.toEquiv)
  · intro p q
    change p.2 (e.symm (e q.1)) + q.2 (e.symm (e p.1)) = _
    simp [area]
  · intro p
    unfold mass Xi corr
    congr 1
    symm
    apply mean_eq e.toEquiv
    intro x
    change phase (diff p.1 (g ∘ e) x + p.2 x) =
      phase (diff (e p.1) g (e x) + p.2 (e.symm (e x)))
    simp

omit [Fintype V] in
theorem polar_sym (h : f ∈ RM V 2) (a b : V) : polarMap f h a b = polarMap f h b a := by
  change diff a f b + diff a f 0 = diff b f a + diff b f 0
  simp only [diff_val,zero_add,add_comm b a]
  ac_rfl

def shear (h : f ∈ RM V 2) : P V ≃ₗ[Bit] P V where
  toFun p := (p.1,p.2 + polarMap f h p.1)
  invFun p := (p.1,p.2 + polarMap f h p.1)
  left_inv p := Prod.ext rfl (cancel₂ _ _)
  right_inv p := Prod.ext rfl (cancel₂ _ _)
  map_add' p q := by
    ext x
    · rfl
    · simp only [Prod.fst_add,Prod.snd_add,LinearMap.add_apply]
      rw [polar_sym h (p.1+q.1),map_add,polar_sym h x p.1,polar_sym h x q.1]
      exact add_add_add_comm _ _ _ _
  map_smul' c p := by
    rcases bit_cases c with rfl|rfl
    · simp only [map_zero,zero_smul]
      refine Prod.ext rfl ?_
      ext x
      simp [polarMap,slope]
    · simp

omit [Fintype V] in
theorem shear_area (h : f ∈ RM V 2) (p q : P V) : area (shear h p) (shear h q) = area p q := by
  change p.2 q.1 + polarMap f h p.1 q.1 + (q.2 p.1 + polarMap f h q.1 p.1) = _
  rw [polar_sym h p.1,add_add_add_comm,twice,add_zero]
  rfl

theorem quadratic_invariance (g : BoolFn V) (h : f ∈ RM V 2) : cGrMW (g+f) = cGrMW g := by
  symm
  apply capacity_equiv (shear h).toEquiv (shear_area h)
  intro p
  have ht (x : V) : test (g+f) (shear h p) x = test g p x + diff p.1 f 0 := by
    change diff p.1 (g+f) x + (p.2 x + (diff p.1 f x + diff p.1 f 0)) = _
    rw [map_add,Pi.add_apply,test]
    abel_nf
    simp [two_smul]
  change mass (g+f) (shear h p) = _
  simp only [mass,Xi,corr,ht,phase_add,avg_mul,mul_pow,sign_sq,mul_one]

theorem linear_invariance (g : BoolFn V) (h : f ∈ RM V 1) :
    cGrMW (g+f) = cGrMW g := quadratic_invariance g (affine_low le_rfl h)

end
end RhoFloor.Track70
