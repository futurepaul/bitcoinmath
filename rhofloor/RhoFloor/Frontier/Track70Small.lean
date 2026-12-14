module

public import RhoFloor.Frontier.Track70Ceiling

@[expose] public section

namespace RhoFloor.Track70
noncomputable section
open Module Finset Track58

variable {V : Type} [AddCommGroup V] [Module Bit V]

variable [Fintype V] {f : BoolFn V} {p : P V}

def Bad (f : BoolFn V) := 1/2 < cGrMW f

theorem Bad.peak_lt (h : Bad f) : peak f < 1/2 := by
  exact lt_of_not_ge fun hp => (not_le.mpr h) (half_of_peak hp)

theorem Bad.single (h : Bad f) (hn : p ∉ stab f) : mass f p < 1/2 :=
  (single_le hn).trans_lt h.peak_lt

theorem Bad.commute (h : Bad f) (p q : P V) (hp : 1/4 ≤ mass f p) (hq : 1/4 ≤ mass f q) :
    area p q = 0 :=
  (bit_cases _).resolve_right fun ha => (not_le.mpr h) (half_of_pair ha hp hq)

theorem Bad.spike (h : Bad f) :
    ∃ p, mass f p ≠ 0 ∧ p ∉ stab f ∧ 2 ≤ Fintype.card V * mass f p := by
  apply choose_spike
  intro he
  unfold Bad cGrMW at h
  rw [he] at h
  norm_num at h

theorem Bad.card (h : Bad f) (hu : Fintype.card V ≤ 16) : Fintype.card V = 16 := by
  obtain ⟨p,_,hn,he⟩ := h.spike
  have h4 : 4 ≤ Fintype.card V := by
    have hN : (0 : ℚ) < Fintype.card V := by positivity
    have he' : (4 : ℚ) ≤ Fintype.card V := by
      nlinarith [mul_lt_mul_of_pos_left (h.single hn) hN]
    exact_mod_cast he'
  have h8 : 8 < Fintype.card V := by
    have hc := (div_le_iff₀ (by positivity : (0 : ℚ) < Fintype.card V)).mp (ceiling f h4)
    unfold Bad at h
    have : (8 : ℚ) < Fintype.card V := by
      nlinarith [mul_lt_mul_of_pos_right h (show (0 : ℚ) < Fintype.card V by positivity)]
    exact_mod_cast this
  rw [Module.card_eq_pow_finrank (K := Bit),show Fintype.card Bit = 2 by decide] at *
  have he' : 4 ≤ finrank Bit V := by
    by_contra! hl
    exact (not_le.mpr h8) (Nat.pow_le_pow_right (by decide : 0 < 2) (show finrank Bit V ≤ 3 by omega))
  exact le_antisymm hu (Nat.pow_le_pow_right (by decide : 0 < 2) he')

theorem split_sum (a : V) (l : D V) (hl : l a = 1) (g : V → ℚ)
    (hg : ∀ x, g (x+a) = g x) :
    ∑ x, g x = 2 * ∑ x, if l x = 0 then g x else 0 := by
  let w (x : V) := if l x = 0 then g x else 0
  have he (x : V) : g x = w x + w (x+a) := by
    unfold w
    rw [map_add,hl,hg]
    rcases bit_cases (l x) with hx|hx <;> simp [hx]
  calc
    _ = ∑ x, (w x + w (x+a)) := sum_congr rfl fun x _ => he x
    _ = _ := by
      rw [sum_add_distrib,show ∑ x, w (x+a) = ∑ x, w x from Equiv.sum_comp (Equiv.addRight a) w,two_mul]

theorem half_grid (a : V) (l : D V) (hl : l a = 1) (h : V → Bit)
    (hh : ∀ x, h (x+a) = h x) :
    ∃ k : ℤ, ∑ x, phase (h x) = (Fintype.card V : ℚ) - 4 * k := by
  let z (x : V) : ℤ := if l x = 0 ∧ h x = 1 then 1 else 0
  refine ⟨∑ x, z x,?_⟩
  have he (x : V) : (if l x = 0 then phase (h x) else 0) =
      (if l x = 0 then (1:ℚ) else 0) - 2 * z x := by
    rcases bit_cases (h x) with hh|hh <;> by_cases hx : l x = 0 <;> norm_num [z,hh,hx,phase]
  have hc := split_sum a l hl (fun _ => 1) (fun _ => rfl)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at hc
  rw [split_sum a l hl _ (fun x => congrArg phase (hh x)),Int.cast_sum]
  simp only [he,sum_sub_distrib,← mul_sum]
  linarith

omit [Fintype V] in
theorem test_period (f : BoolFn V) (b : D V) (a : V) (h : b a = 0) (x : V) :
    test f (a,b) (x+a) = test f (a,b) x := by
  simp only [test,diff_val,map_add,cancel₂,h,add_zero,add_comm (f x)]

theorem xi_grid (hN : Fintype.card V = 16) (f : BoolFn V) (a : V) (b : D V)
    (ha : a ≠ 0) (hb : b a = 0) : ∃ k : ℤ, Xi f (a,b) = k / 4 := by
  obtain ⟨l,hl⟩ := Projective.exists_dual_eq_one Bit ha
  obtain ⟨k,hk⟩ := half_grid a l hl _ (test_period f b a hb)
  refine ⟨4-k,?_⟩
  rw [Xi,corr,avg,hk,hN]
  push_cast
  ring

/-- Two supported entries of a nonzero shift row differ by a half-integer.
On a transversal the difference character changes four signs. -/
theorem xi_gap (hN : Fintype.card V = 16) (f : BoolFn V) (a : V) (b c : D V)
    (ha : a ≠ 0) (hb : b a = 0) (hc : c a = 0) :
    ∃ k : ℤ, Xi f (a,b) - Xi f (a,c) = k / 2 := by
  by_cases hbc : b = c
  · exact ⟨0,by simp [hbc]⟩
  let d := b + c
  have hd : d ≠ 0 := by
    intro h
    exact hbc (sub_eq_zero.mp (by rw [sub_eq_add_neg,neg_eq_of_add_eq_zero_right (ZModModule.add_self c)]; exact h))
  obtain ⟨l,hl⟩ := Projective.exists_dual_eq_one Bit ha
  let e (x : V) := if d x = 0 then (0:ℚ) else 1
  have he (x : V) : phase (test f (a,b) x) - phase (test f (a,c) x) =
      2 * (e x * phase (test f (a,b) x)) := by
    have ht : test f (a,c) x = test f (a,b) x + d x := by
      simp only [test,d,LinearMap.add_apply,← add_assoc,cancel₂]
    rw [ht,phase_add]
    rcases bit_cases (d x) with hx|hx <;> norm_num [e,hx,phase_zero,phase_one]
    ring
  have hd0 : d a = 0 := by simp [d,hb,hc]
  have hper (x : V) : e (x+a) = e x := by simp [e,hd0]
  have hc0 := char_avg (u := fun x => d x) (map_add d)
  have hh : ¬ ∀ x, d x = 0 := fun hx => hd (LinearMap.ext hx)
  simp only [hh,↓reduceIte,avg,hN] at hc0
  have hs : ∑ x, e x = 8 := by
    have ht (x : V) : phase (d x) = 1 - 2 * e x := by
      rcases bit_cases (d x) with hx|hx <;> norm_num [e,hx,phase]
    simp only [ht,sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,hN] at hc0
    norm_num at hc0
    linarith
  rw [split_sum a l hl _ hper] at hs
  let z (x : V) : ℤ := if l x = 0 ∧ d x ≠ 0 ∧ test f (a,b) x = 1 then 1 else 0
  have hz (x : V) : (if l x = 0 then e x * phase (test f (a,b) x) else 0) =
      (if l x = 0 then e x else 0) - 2 * z x := by
    rcases bit_cases (test f (a,b) x) with hx|hx <;> by_cases hu : l x = 0 <;>
      by_cases hv : d x = 0 <;> norm_num [e,z,hx,hu,hv,phase]
  refine ⟨2-∑ x, z x,?_⟩
  simp only [Xi,corr,avg,← sub_div,← sum_sub_distrib,he,← mul_sum]
  rw [split_sum a l hl _ (fun x => by rw [hper,test_period f b a hb])]
  simp only [hz,sum_sub_distrib,← mul_sum,hN]
  push_cast
  linarith

/-- A light entry would force odd quarter-integers throughout the supported
row. The strict peak bound would leave too little energy for Parseval. -/
theorem small_heavy (h : Bad f) (hN : Fintype.card V = 16) (hp : mass f p ≠ 0)
    (hn : p ∉ stab f) : 1/4 ≤ mass f p := by
  obtain ⟨a,b⟩ := p
  have ha := supported_shift hp hn
  have hb := supported_arf hp
  obtain ⟨k,hk⟩ := xi_grid hN f a b ha hb
  by_contra! hl
  have hk' : k = 1 ∨ k = -1 := by
    rw [mass,hk] at hp hl
    have hu : (-2:ℤ) < k ∧ k < 2 := by
      have hh : (-2:ℚ) < k ∧ (k : ℚ) < 2 := by constructor <;> nlinarith
      exact_mod_cast hh
    have : k ≠ 0 := by intro hz; simp [hz] at hp
    omega
  have he : ∀ c : D V, mass f (a,c) ≤ 1/16 := by
    intro c
    by_cases hz : mass f (a,c) = 0
    · rw [hz]; norm_num
    obtain ⟨j,hj⟩ := xi_gap hN f a b c ha hb (supported_arf hz)
    have hns : (a,c) ∉ stab f := by
      intro hs
      by_cases hbc : b = c
      · exact hn (hbc.symm ▸ hs)
      classical
      have hu := sum_le_sum_of_subset_of_nonneg (f := fun z => mass f (a,z))
        (subset_univ ({b,c} : Finset (D V))) (fun z _ _ => (mass_range _ _).1)
      rw [row_sum,sum_pair hbc,mem_stab.mp hs] at hu
      exact hp (by linarith [(mass_range f (a,b)).1])
    have hh := h.single hns
    rw [mass] at hh ⊢
    have ht : (-3:ℤ) < k-2*j ∧ k-2*j < 3 := by
      have ht' : (-3:ℚ) < k-2*j ∧ (k:ℚ)-2*j < 3 := by constructor <;> nlinarith
      exact_mod_cast ht'
    have ht' : k-2*j = 1 ∨ k-2*j = -1 := by omega
    have he' : (k:ℚ)-2*j = 1 ∨ (k:ℚ)-2*j = -1 := by exact_mod_cast ht'
    rcases he' with he'|he' <;> nlinarith
  have hx := row_bound f ha he
  norm_num [hN] at hx

theorem small_wall (f : BoolFn V) (hu : Fintype.card V ≤ 16) : cGrMW f ≤ 1/2 := by
  by_contra! h
  obtain ⟨p,hp,hn,_⟩ := Bad.spike h
  obtain ⟨q,hq,ha⟩ := partner (mt mem_stab.mpr hn)
  have hq' : q ∉ stab f := pair_out (q := p) ⟨(area_sym _ _).trans ha,hq,hp⟩
  have hN := Bad.card h hu
  exact (not_le.mpr h) (half_of_pair ha (small_heavy h hN hp hn) (small_heavy h hN hq hq'))

end
end RhoFloor.Track70
