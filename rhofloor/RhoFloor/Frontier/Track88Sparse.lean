module

public import RhoFloor.Frontier.Track88Residue

@[expose] public section
noncomputable section
namespace RhoFloor.Track88
open RhoFloor.Track74 Finset

open scoped BigOperators
variable {n : ℕ}

def modFour (x : Cube n) : ℝ := if wt (k := 4) x = 0 then 1 else 0

def alternating (i : ZMod 4) : ℝ := if i = 0 ∨ i = 2 then 1 else -1

theorem fourth_filter (x : Cube n) :
    4*modFour x = 1 + chi 1 x + 2*wave (wt x) := by
  have e : chi 1 x = alternating (wt x) := by
    induction n with
    | zero => simp [chi,dot,alternating,wt]
    | succ n ih =>
      have h : push (x 0) (drop x) = x := Fin.cons_self_tail _
      conv => lhs; rw [← h,chi_step]
      conv => rhs; rw [← h,wt_step]
      rw [show drop (1 : Cube (n+1)) = 1 from rfl,ih,Pi.one_apply,one_mul]
      have ha (i : ZMod 4) : alternating (1+i) = -alternating i := by
        have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
        rcases hi with rfl|rfl|rfl|rfl <;> simp +decide [alternating]
      rcases bit (x 0) with b|b <;> simp [b,ha]
  rw [e,modFour]
  generalize wt (k := 4) x = i
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
  rcases h with rfl|rfl|rfl|rfl <;> simp +decide [alternating,wave] <;> norm_num

theorem mod_four_energy (hn : n%2 = 1) (a : Cube n) (hz : a ≠ 0) (ho : a ≠ 1) :
    8*2^n*(hat modFour a)^2 = 1 := by
  have hz' : ∑ x, chi a x = 0 := by
    rw [← Fintype.card_mul_expect,chi_orthogonal hz,mul_zero]
  have h (x y : Cube n) : ∑ b, chi x b * chi y b =
      if x = y then (Fintype.card (Cube n) : ℝ) else 0 := by
    simp_rw [chi,dot_comm x,dot_comm y]
    exact chi_kernel x y
  have ho' := h 1 a
  rw [ite_eq_right (Ne.symm ho)] at ho'
  have eq : 4*(∑ x, modFour x * chi a x) = 2*spectrum a 0 := by
    simp_rw [mul_sum,← mul_assoc,fourth_filter,add_mul,one_mul,sum_add_distrib,hz',ho',
      zero_add,spectrum,add_zero,mul_assoc]
    rw [mul_sum]
  obtain ⟨u,v⟩ := quarter_energy a 0
  rw [ite_eq_left hn] at v
  rw [hat,expect_eq_sum_div_card,card_univ,cube_size,Nat.cast_pow,Nat.cast_ofNat]
  rw [show ∑ x, modFour x * chi a x = spectrum a 0/2 by linarith]
  field_simp
  linarith

theorem mod_four_obstruction (hn : n%2 = 1) (g : Cube n → ℝ) (s : Finset (Cube n))
    {ε : ℝ} (he : ∀ x, |modFour x-g x| ≤ ε) (hs : ∀ a ∉ s, hat g a = 0) :
    (1-8*ε^2)*2^n-2 ≤ (s.card : ℝ) := by
  let T := insert (0 : Cube n) (insert 1 s)
  let D := fun x => modFour x-g x
  have h : ∑ a, hat D a ^ 2 ≤ ε^2 := by
    rw [parseval]
    exact expect_le univ_nonempty fun x _ => by simpa using pow_le_pow_left₀ (abs_nonneg _) (he x) 2
  have ht : T.card ≤ s.card+2 := by
    exact (card_insert_le _ _).trans (Nat.succ_le_succ (card_insert_le _ _))
  have e : ((univ \ T).card : ℝ) ≤ 8*2^n*ε^2 := by
    calc
      _ = ∑ a ∈ univ \ T, 8*2^n * hat D a ^ 2 := by
        conv_lhs => rw [← nsmul_one,← sum_const]
        apply sum_congr rfl
        intro a ha
        have k := (mem_sdiff.mp ha).2
        simp [T] at k
        have ha' : hat D a = hat modFour a := by
          have eq : hat D a = hat modFour a - hat g a := by
            simp [D,hat,sub_mul,expect_sub_distrib]
          rw [eq,hs a k.2.2,sub_zero]
        rw [ha']
        exact (mod_four_energy hn a k.1 k.2.1).symm
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun _ _ _ => sq_nonneg _)).trans h) (by positivity)
  have c := card_sdiff_add_card_eq_card (subset_univ T)
  rw [card_univ,cube_size] at c
  have c' : ((univ \ T).card : ℝ) + T.card = 2^n := by exact_mod_cast c
  have ht' : (T.card : ℝ) ≤ s.card+2 := by exact_mod_cast ht
  linarith

/-- Real and imaginary coordinates of the fourth-root phase. -/
theorem phase_four_obstruction (g k : Cube n → ℝ) (s : Finset (Cube n)) {ε : ℝ}
    (he : ∀ x, (wave (wt x)-g x)^2 + (wave (wt x+1)-k x)^2 ≤ ε^2)
    (hs : ∀ a ∉ s, hat g a = 0 ∧ hat k a = 0) :
    (1-ε^2)*2^n ≤ (s.card : ℝ) := by
  let D := fun (r : ZMod 4) (f : Cube n → ℝ) (x : Cube n) => wave (wt x+r)-f x
  have error : ∑ a, (hat (D 0 g) a ^ 2 + hat (D 1 k) a ^ 2) ≤ ε^2 := by
    rw [sum_add_distrib,parseval,parseval,← expect_add_distrib]
    exact expect_le univ_nonempty fun x _ => by simpa [D] using he x
  have energy (a : Cube n) (ha : a ∉ s) :
      2^n * (hat (D 0 g) a^2 + hat (D 1 k) a^2) = 1 := by
    have e (r : ZMod 4) (f : Cube n → ℝ) (h : hat f a = 0) :
        hat (D r f) a = spectrum a r / 2^n := by
      have m : hat (D r f) a = hat (fun x => wave (wt x+r)) a - hat f a := by
        simp [D,hat,sub_mul,expect_sub_distrib]
      rw [m,h,sub_zero,hat,expect_eq_sum_div_card]
      simp [spectrum]
    rw [e _ _ (hs a ha).1,e _ _ (hs a ha).2,div_pow,div_pow,← add_div,show spectrum a 0 ^ 2 + spectrum a 1 ^ 2 = _ by simpa using (quarter_energy a 0).1]
    field_simp
  have bound : ((univ \ s).card : ℝ) ≤ 2^n*ε^2 := by
    calc
      _ = ∑ a ∈ univ \ s, 2^n * (hat (D 0 g) a^2 + hat (D 1 k) a^2) := by
        conv_lhs => rw [← nsmul_one,← sum_const]
        exact sum_congr rfl fun a ha => (energy a (mem_sdiff.mp ha).2).symm
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun _ _ _ => by positivity)).trans error) (by positivity)
  have c := card_sdiff_add_card_eq_card (subset_univ s)
  rw [card_univ,cube_size] at c
  have c' : ((univ \ s).card : ℝ) + s.card = 2^n := by exact_mod_cast c
  linarith

end RhoFloor.Track88
