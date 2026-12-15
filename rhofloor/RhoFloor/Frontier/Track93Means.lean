module

public import RhoFloor.Frontier.Track93Savings

@[expose] public section
noncomputable section
namespace RhoFloor.Track93
open Track67 Finset Submodule

variable {n m l k a t : ℕ}

theorem small_mean {V : Finset (Cube n)} {f : Cube n → Cube n → ℕ} {e : ℝ}
    (bound : ∀ T ⊆ V, T.card = k+1 →
      (∑ i ∈ T, ∑ j ∈ T, (f i j:ℝ)) ≤ e * (T.card:ℝ)^2)
    (slack : e * ((k:ℝ)+1) < (k:ℝ)*a) :
    SmallAverage V k a f := by
  intro T sub size
  have e' := bound T sub size
  have le : ∑ i ∈ T, ∑ j ∈ T.erase i, (f i j:ℝ) ≤ ∑ i ∈ T, ∑ j ∈ T, (f i j:ℝ) :=
    sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (by intros; positivity)
  have pos : (0:ℝ) < T.card := by rw [size]; positivity
  have h := mul_lt_mul_of_pos_left slack pos
  have lt : e*(T.card:ℝ)^2 < T.card*(k:ℝ)*a := by
    rw [size] at h ⊢
    push_cast at h ⊢
    linarith only [h]
  exact_mod_cast (le.trans e').trans_lt lt

theorem weight_mean (V : Finset (Cube n)) (x : Cube n) (U : Finset (Fin n))
    (b : ℝ) (flips : ∀ i ∈ V, ((∑ j ∈ U, if i j = 1 then (1:ℝ) else 0) = U.card*b))
    (wt : ∀ i ∈ V, ∀ j ∈ V, (support (x+i+j)).card =
      (support x).card + (U.filter (fun a => i a ≠ j a)).card)
    (slack : ((support x).card + (U.card:ℝ)*(2*b*(1-b))) * ((k:ℝ)+1) < (k:ℝ)*(a+1:ℕ)) :
    SmallAverage V k (a+1) (fun i j => (support (x+i+j)).card) := by
  apply small_mean _ slack
  intro T sub size
  let N := (T.card:ℝ)
  have pos : 0 < N := by unfold N; rw [size]; positivity
  let bit' (j : Fin n) (i : Cube n) : ℝ := if i j = 1 then 1 else 0
  let θ (j) := (∑ i ∈ T, bit' j i)/N
  have mass : ∑ j ∈ U, θ j = U.card*b := by
    simp only [θ,div_eq_mul_inv,← sum_mul]
    rw [sum_comm,sum_congr rfl (fun i hi => flips i (sub hi)),sum_const,nsmul_eq_mul]
    change N * _ * N⁻¹ = _
    field_simp
  have col (j) :
      (∑ i ∈ T, ∑ y ∈ T, if i j ≠ y j then (1:ℝ) else 0) = 2*θ j*(1-θ j)*N^2 := by
    have eq (i y : Cube n) : (if i j ≠ y j then (1:ℝ) else 0) =
        bit' j i + bit' j y - 2*bit' j i*bit' j y := by
      rcases bit (i j) with h|h <;> rcases bit (y j) with g|g <;> norm_num [bit',h,g]
    simp_rw [eq,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← sum_mul]
    unfold θ
    change N * _ + N * _ - _ = _
    simp only [← mul_sum]
    field_simp
    ring
  have eq (i) (hi : i ∈ T) (y) (hy : y ∈ T) :
      ((support (x+i+y)).card:ℝ) = (support x).card +
      ∑ j ∈ U, if i j ≠ y j then (1:ℝ) else 0 := by
    rw [wt i (sub hi) y (sub hy),Nat.cast_add,sum_boole]
  rw [sum_congr rfl (fun i hi => sum_congr rfl (eq i hi))]
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul]
  rw [show (∑ i ∈ T, ∑ y ∈ T, ∑ j ∈ U, if i j ≠ y j then (1:ℝ) else 0) =
      (∑ j ∈ U, 2*θ j*(1-θ j))*N^2 by
    simp_rw [sum_comm (s := T) (t := U)]
    rw [sum_mul]; exact sum_congr rfl fun j _ => col j]
  have h := mul_le_mul_of_nonneg_right (mean_distance U θ b mass) (sq_nonneg N)
  unfold N at *
  linarith only [h]

def saving (c : Cube l → ℕ) (w v : Cube l) : ℝ :=
  if v = 0 then 0 else ((l-c (w+v):ℕ):ℝ)

theorem cost_mean (V : Finset (Cube n)) (x : Cube n) (read : Fin m → Cube n →ₗ[B] Cube l)
    (c : Cube l → ℕ) (tail : ℕ) (length : m*l+tail = n)
    (U : Fin m → Finset (Cube l)) (sub : ∀ i ∈ V, ∀ j, read j i ∈ U j)
    (loss : ℝ) (good : ∀ j, l - c (read j x) ≤ t)
    (col : ∀ j, Collision (U j) (saving c (read j x)) (k+1) loss)
    (slack : ((tail:ℝ)+m*((t:ℝ)+loss))*((k:ℝ)+1) < (k:ℝ)*a) :
    SmallAverage V k a (fun i y => n-∑ j, c (read j (x+i+y))) := by
  apply small_mean _ slack
  intro T st size
  have le (i y : Cube n) : ((n-∑ j, c (read j (x+i+y)):ℕ):ℝ) ≤ (tail:ℝ) +
      ∑ j, ((t:ℝ) + saving c (read j x) (read j i + read j y)) := by
    have b : n - ∑ j, c (read j (x+i+y)) ≤ tail + ∑ j, (l-c (read j (x+i+y))) := by
      apply Nat.sub_le_iff_le_add.mpr
      rw [Nat.add_assoc,← sum_add_distrib]
      have h : (∑ _j : Fin m, l) ≤ ∑ j, (l-c (read j (x+i+y))+c (read j (x+i+y))) :=
        sum_le_sum fun j _ => by omega
      simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
      omega
    apply (Nat.cast_le.mpr b).trans
    rw [Nat.cast_add,Nat.cast_sum]
    gcongr with j
    rw [map_add,map_add,add_assoc,saving]
    split
    next h =>
      rw [h,add_zero,add_zero]
      exact_mod_cast good j
    exact le_add_of_nonneg_left (by positivity)
  apply (sum_le_sum (s := T) fun i _ => sum_le_sum (s := T) fun y _ => le i y).trans
  have ne : T.Nonempty := card_pos.mp (by omega)
  have h (j) := local_mean T ne (read j) (U j) (fun i hi => sub _ (st hi) j)
    (by rw [size]; exact col j : Collision (U j) (saving c (read j x)) T.card loss)
  have hh := sum_le_sum (s := univ) (fun j _ => h j)
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin] at hh ⊢
  simp_rw [sum_comm (s := T) (t := univ)]
  linarith only [hh]

end RhoFloor.Track93
