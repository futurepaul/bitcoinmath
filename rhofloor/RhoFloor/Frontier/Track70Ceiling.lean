module

public import RhoFloor.Frontier.Track70Product

@[expose] public section

namespace RhoFloor.Track70
noncomputable section
open Module Finset Track58

variable {V : Type} [AddCommGroup V] [Module Bit V]

variable [Fintype V] {f : BoolFn V} {p : P V}

theorem supported_shift (hp : mass f p ≠ 0) (hn : p ∉ stab f) : p.1 ≠ 0 := by
  intro he
  have heq : p.2 = 0 := by
    by_contra hb
    have hx : ¬ ∀ x, p.2 x = 0 := fun h => hb (LinearMap.ext h)
    have hc := char_avg (u := fun x => p.2 x) (map_add p.2)
    simp only [hx,↓reduceIte] at hc
    apply hp
    simp [mass,Xi,corr,test,he,hc]
  exact hn (by rw [show p = 0 from Prod.ext he heq,mem_stab,mass_zero])

theorem row_bound (f : BoolFn V) {a : V} (ha : a ≠ 0) {t : ℚ}
    (h : ∀ b : D V, mass f (a,b) ≤ t) : 2 ≤ Fintype.card V * t := by
  have he (b : D V) : 2 * mass f (a,b) ≤ (1 + phase (b a)) * t := by
    rcases bit_cases (b a) with h'|h'
    · rw [h',phase_zero]; linarith [h b]
    · rw [h',phase_one,mass,arf_vanish f (a,b) h']
      linarith
  have hu := sum_le_sum (s := univ) fun b _ => he b
  simp only [← mul_sum,row_sum,← sum_mul,sum_add_distrib,orth,ha,↓reduceIte,sum_const,
    card_univ,nsmul_eq_mul,dual_card,mul_one,add_zero] at hu
  exact hu

theorem choose_spike (h : peak f ≠ 0) :
    ∃ p, mass f p ≠ 0 ∧ p ∉ stab f ∧ 2 ≤ Fintype.card V * mass f p := by
  obtain ⟨p,q,hpq,_⟩ := peak_attain h
  obtain ⟨b,_,hb⟩ := exists_max_image univ (fun b : D V => mass f (p.1,b)) univ_nonempty
  have he := row_bound f (supported_shift hpq.2.1 (pair_out hpq))
    (fun c => hb c (mem_univ _))
  refine ⟨(p.1,b),?_,?_,he⟩
  · intro hz; rw [hz,mul_zero] at he; norm_num at he
  · intro hs
    have hv : (p.1,b) = p := by
      have hz : ∀ c, c ≠ b → mass f (p.1,c) = 0 := by
        intro c hc
        have hu := sum_le_sum_of_subset_of_nonneg (f := fun z => mass f (p.1,z))
          (subset_univ ({c,b} : Finset (D V))) (fun z _ _ => (mass_range _ _).1)
        rw [row_sum,sum_pair hc,mem_stab.mp hs] at hu
        linarith [(mass_range f (p.1,c)).1]
      exact Prod.ext rfl (by by_contra hn; exact hpq.2.1 (hz p.2 (Ne.symm hn)))
    exact pair_out hpq (hv ▸ hs)

/-- The two independent parity conditions leave a quarter of the frequencies.
The character expansion below weights each surviving frequency by four. -/
theorem anti_count (p : P V) {y : V} (ha : p.1 ≠ 0) (hy : y ≠ 0) (hne : y ≠ p.1) :
    ∑ b : D V, (1 + phase (b y)) * (1 - phase (area p (y,b))) = (Fintype.card V : ℚ) := by
  have h0 : y + p.1 ≠ 0 := by
    intro he
    exact hne (by simpa only [cancel₂,zero_add] using congrArg (· + p.1) he)
  have he (b : D V) : (1 + phase (b y)) * (1 - phase (area p (y,b))) =
      1 + phase (b y) - phase (p.2 y) * phase (b p.1) - phase (p.2 y) * phase (b (y+p.1)) := by
    simp only [map_add,area,phase_add]
    ring
  simp only [he,sum_sub_distrib,sum_add_distrib,← mul_sum,orth,ha,hy,h0,↓reduceIte,sum_const,
    card_univ,nsmul_eq_mul,dual_card]
  ring

theorem twist_bound (hp : mass f p ≠ 0) (hn : p ∉ stab f)
    {y : V} (hy : y ≠ 0) (hne : y ≠ p.1) :
    2 * (1 - corr (diff y (test f p))) ≤ Fintype.card V * (peak f - mass f p) := by
  have ht (b : D V) :
      2 * (mass f (y,b) - mass f (y,b) * phase (area p (y,b))) ≤
      (1 + phase (b y)) * (1 - phase (area p (y,b))) * (peak f - mass f p) := by
    rcases bit_cases (area p (y,b)) with ha|ha
    · simp [ha,phase_zero]
    rw [ha,phase_one]
    by_cases hz : mass f (y,b) = 0
    · rw [hz]
      rcases bit_cases (b y) with he|he <;> rw [he] <;>
        norm_num [phase]
      linarith [single_le hn]
    have hz' : b y = 0 := supported_arf hz
    rw [hz',phase_zero]
    linarith [pair_le (f := f) (p := p) (q := (y,b)) ⟨ha,hp,hz⟩]
  have hu := sum_le_sum (s := univ) fun b _ => ht b
  rwa [← mul_sum,sum_sub_distrib,row_sum,row_twist,← sum_mul,anti_count p (supported_shift hp hn) hy hne] at hu

/-- Remove shifts zero and p.1 before averaging the row estimates. -/
theorem spike_ceiling (hp : mass f p ≠ 0) (hn : p ∉ stab f) :
    2 * (1 - mass f p) ≤ (Fintype.card V - 2 : ℚ) * (peak f - mass f p) := by
  classical
  let t := peak f - mass f p
  have ha := supported_shift hp hn
  have he (y : V) :
      2 * (1 - corr (diff y (test f p))) ≤
      (Fintype.card V : ℚ) * (t - (if y = 0 then t else 0) - (if y = p.1 then t else 0)) := by
    by_cases hy : y = 0
    · subst y; simp [Ne.symm ha,corr,phase_zero,avg_const]
    by_cases hne : y = p.1
    · subst y
      have hh : corr (diff p.1 (test f p)) = 1 := by
        apply corr_one.mpr
        intro x
        have hv : p.2 p.1 = 0 := supported_arf hp
        simp only [test,diff_val,cancel₂,map_add,hv,add_zero]
        rw [add_comm (f x) (f (x+p.1)),twice]
      simp [hh,ha]
    simpa [hy,hne] using twist_bound hp hn hy hne
  have hu := sum_le_sum (s := univ) fun y _ => he y
  have hg := gowersSum_step_sq_le (test f p)
  change mass f p = (∑ a, corr (diff a (test f p))) / Fintype.card V at hg
  have hN : (0 : ℚ) < Fintype.card V := by positivity
  simp only [← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul, sum_ite_eq',
    mem_univ,↓reduceIte, ← (eq_div_iff hN.ne').mp hg,t] at hu
  apply le_of_mul_le_mul_left _ hN
  linarith

theorem ceiling (f : BoolFn V) (hN : 4 ≤ Fintype.card V) :
    4 / Fintype.card V ≤ 1 - cGrMW f := by
  have hn : (4 : ℚ) ≤ Fintype.card V := by exact_mod_cast hN
  rw [div_le_iff₀ (by positivity : (0 : ℚ) < Fintype.card V)]
  unfold cGrMW
  split
  · linarith
  rename_i h
  obtain ⟨p,hp,hs,he⟩ := choose_spike h
  have h1 := spike_ceiling hp hs
  have h2 := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hn)
  apply le_of_mul_le_mul_left _ (show (0 : ℚ) < Fintype.card V - 2 by linarith)
  linarith [mul_le_mul_of_nonneg_left h1 (show (0 : ℚ) ≤ Fintype.card V by positivity)]

/-- Natural subtraction gives the correct endpoint for zero and one input. -/
theorem bit_ceiling (n : ℕ) (f : BoolFn (Fin n → Bit)) :
    1 / (2 : ℚ) ^ (n-2) ≤ 1 - cGrMW f := by
  have hc : Fintype.card (Fin n → Bit) = 2^n := by
    rw [Fintype.card_fun,Fintype.card_fin,show Fintype.card Bit = 2 by decide]
  by_cases hn : 2 ≤ n
  · have hh : 4 ≤ Fintype.card (Fin n → Bit) := by
      rw [hc]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) hn
    have he := ceiling f hh
    rw [hc,show 2^n = 2^(n-2) * 2^2 by rw [← pow_add,Nat.sub_add_cancel hn]] at he
    push_cast at he
    convert he using 1
    · field_simp

  · have h0 : peak f = 0 := by
      by_contra hh
      obtain ⟨p,hp,hs,he⟩ := choose_spike hh
      have hu := (mass_range f p).2.lt_of_ne (mt mem_stab.mpr hs)
      have ht := mul_lt_mul_of_pos_left hu (show (0 : ℚ) < Fintype.card (Fin n → Bit) by positivity)
      have h2 : (Fintype.card (Fin n → Bit) : ℚ) ≤ 2 := by
        rw [hc]; exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (show n ≤ 1 by omega)
      linarith
    simp [cGrMW,h0,show n-2 = 0 by omega]

end
end RhoFloor.Track70
