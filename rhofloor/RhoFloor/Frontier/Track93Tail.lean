module

public import RhoFloor.Frontier.Track93Draws

@[expose] public section
noncomputable section
namespace RhoFloor.Track93
open Track67 Finset Submodule

variable {I Ω : Type} [Fintype I] [Fintype Ω] {m : ℕ}
open scoped Classical

def pattern (t : Fin m → I) (i : Fin m) :=
  (univ.filter fun j => t j = t i).min' ⟨i,by simp⟩

omit [Fintype I] in
theorem pattern_read (t : Fin m → I) (i : Fin m) : t (pattern t i) = t i :=
  (mem_filter.mp (min'_mem (univ.filter fun j => t j = t i) ⟨i,by simp⟩)).2

omit [Fintype I] in
private theorem pattern_card (t : Fin m → I) :
    (univ.image (pattern t)).card = (univ.image t).card := by
  have inj : Set.InjOn t ↑(univ.image (pattern t)) := by
    rintro _ ha _ hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    rw [pattern_read t i,pattern_read t j]
    intro e
    unfold pattern
    simp only [e]
  rw [← card_image_iff.mpr inj,image_image]
  exact congrArg Finset.card (image_congr fun i _ => pattern_read t i)

omit [Fintype Ω] in
theorem pattern_count (p : Fin m → Fin m) :
    (univ.filter fun t : Fin m → I => pattern t = p).card ≤
      (Fintype.card I) ^ (univ.image p).card := by
  rw [← Fintype.card_coe (univ.image p),← Fintype.card_fun,← card_univ]
  apply card_le_card_of_injOn (fun t (j : ↥(univ.image p)) => t j)
  · exact fun _ _ => mem_univ _
  intro a ha b hb e
  have ea := (mem_filter.mp ha).2
  have eb := (mem_filter.mp hb).2
  funext i
  have h := congrFun e (⟨p i,mem_image_of_mem p (mem_univ i)⟩ : ↥(univ.image p))
  change a (p i) = b (p i) at h
  exact (pattern_read a i).symm.trans ((by rw [ea,eb]; exact h : a (pattern a i) = b (pattern b i)).trans (pattern_read b i))

def centered (u : I → Ω → ℝ) (p : ℝ) (t : Fin m → I) (w : Ω) :=
  ∏ j, (u (t j) w - p)

def IndependentMoments (q : Ω → ℝ) (u : I → Ω → ℝ) (p : ℝ) (m : ℕ) :=
  ∀ t : Fin m → I, avg q (centered u p t) =
    ∏ i ∈ univ.image t, avg q fun w => (u i w - p) ^ (univ.filter fun j => t j = i).card

private theorem bernoulli {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {q : Ω → ℝ} (hq : prob q) {u : Ω → ℝ} (bit' : ∀ w, u w = 0 ∨ u w = 1)
    (mean : avg q u = p) (a : ℕ) (ha : 2 ≤ a) :
    (avg q fun w => (u w-p)^a) ≤ p ∧ -(avg q fun w => (u w-p)^a) ≤ p := by
  have h (w) : |u w-p|^a ≤ u w - 2*p*u w + p^2 := by
    have hh : |u w-p| ≤ 1 := by rcases bit' w with e|e <;> rw [abs_le,e] <;> constructor <;> linarith
    apply (pow_le_pow_of_le_one (abs_nonneg _) hh ha).trans
    rw [sq_abs]
    rcases bit' w with e|e <;> rw [e] <;> nlinarith
  have hh : |avg q fun w => (u w-p)^a| ≤ avg q (fun w => u w - 2*p*u w + p^2) := by
    apply (abs_sum_le_sum_abs _ _).trans
    exact sum_le_sum fun w _ => by
      rw [abs_mul,abs_of_nonneg (hq.1 w),abs_pow]
      exact mul_le_mul_of_nonneg_left (h w) (hq.1 w)
  have eq : avg q (fun w => u w - 2*p*u w + p^2) = p - 2*p*p + p^2 := by
    have h₁ : avg q (fun w => 2*p*u w) = 2*p*p := by
      calc
        _ = 2*p*avg q u := by
          rw [avg,avg,mul_sum]; exact sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [mean]
    rw [avg_add,avg_const hq]
    have e : avg q (fun w => u w - 2*p*u w) = avg q u - avg q (fun w => 2*p*u w) := by
      simp [avg,mul_sub,sum_sub_distrib]
    rw [e,h₁,mean]
  rw [eq,abs_le] at hh
  constructor <;> nlinarith

variable {p : ℝ} {q : Ω → ℝ} {u : I → Ω → ℝ}

private theorem tuple_bound (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : prob q)
    (bit' : ∀ i w, u i w = 0 ∨ u i w = 1) (mean : ∀ i, avg q (u i) = p)
    (ind : IndependentMoments q u p m) (t : Fin m → I) :
    avg q (centered u p t) ≤
      if (univ.image (pattern t)).card ≤ m/2 then p^(univ.image (pattern t)).card else 0 := by
  rw [pattern_card,ind]
  let a (i : I) := (univ.filter fun j => t j = i).card
  by_cases he : ∃ i ∈ univ.image t, a i = 1
  · obtain ⟨i,hi,h⟩ := he
    rw [prod_eq_zero hi (by
      simp only [show (univ.filter fun j => t j = i).card = 1 from h,pow_one]
      simpa [avg,mul_sub,sum_sub_distrib,← sum_mul,hq.2] using
        (show avg q (u i)-p = 0 by rw [mean,sub_self]))]
    split <;> positivity
  push Not at he
  have two (i) (hi : i ∈ univ.image t) : 2 ≤ a i := by
    have pos : 0 < a i := by
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact card_pos.mpr ⟨j,by simp⟩
    have := he i hi
    omega
  have size : (univ.image t).card ≤ m/2 := by
    have le := sum_le_sum two
    unfold a at le
    rw [sum_card_fiberwise_eq_card_filter univ _ t] at le
    simp at le
    omega
  rw [ite_eq_left size]
  apply (le_abs_self _).trans
  rw [abs_prod,← prod_const]
  apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
  intro i hi
  obtain ⟨h,g⟩ := bernoulli hp hp' hq (bit' i) (mean i) _ (two i hi)
  exact abs_le.mpr ⟨neg_le.mp g,h⟩

theorem moment_tail (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : prob q)
    (bit' : ∀ i w, u i w = 0 ∨ u i w = 1) (mean : ∀ i, avg q (u i) = p)
    (ind : IndependentMoments q u p m) (even : Even m)
    (large : 1 ≤ Fintype.card I * p) :
    (avg q fun w => if (∑ i, u i w) = 0 then 1 else 0) ≤
      (m:ℝ)^m / (Fintype.card I*p)^(m/2) := by
  let μ := Fintype.card I * p
  have pos : 0 < μ := lt_of_lt_of_le zero_lt_one large
  let E := fun t : Fin m → I => avg q (centered u p t)
  have fiber (s : Fin m → Fin m) :
      ∑ t with pattern t = s, E t ≤ μ^(m/2) := by
    let v := (univ.image s).card
    calc
      _ ≤ ∑ _t ∈ univ.filter (fun t : Fin m → I => pattern t = s),
          if v ≤ m/2 then p^v else 0 := by
        apply sum_le_sum; intro t ht
        have h := tuple_bound hp hp' hq bit' mean ind t
        rw [(mem_filter.mp ht).2] at h
        exact h
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        split
        next h =>
          apply le_trans _ (pow_le_pow_right₀ large h)
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast pattern_count (I := I) s) (by positivity)
        rw [mul_zero]; positivity
  have total := sum_le_sum (s := univ) (fun s _ => fiber s)
  rw [sum_fiberwise univ pattern E,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,
    Fintype.card_fin,Nat.cast_pow] at total
  have expansion : (∑ t, E t) = avg q (fun w => ((∑ i, u i w)-μ)^m) := by
    unfold E avg
    rw [sum_comm]
    apply sum_congr rfl; intro w _
    rw [← mul_sum]
    congr 1
    unfold centered
    rw [← Fintype.prod_sum (fun (_ : Fin m) i => u i w - p)]
    simp [sum_sub_distrib,μ]
  have hd : (avg q fun w => if (∑ i, u i w) = 0 then 1 else 0) * μ^m ≤ ∑ t, E t := by
    rw [expansion,avg,avg,sum_mul]
    apply sum_le_sum; intro w _
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hq.1 w)
    split
    next h => simp [h,even.neg_pow]
    rw [zero_mul]
    exact even.pow_nonneg _
  have eq : μ^m = μ^(m/2)*μ^(m/2) := by
    rw [← pow_add]; congr 1; obtain ⟨a,e⟩ := even; omega
  rw [eq,← mul_assoc] at hd
  exact (le_div_iff₀ (pow_pos pos _)).mpr
    (le_of_mul_le_mul_right (hd.trans total) (pow_pos pos _))

end RhoFloor.Track93
