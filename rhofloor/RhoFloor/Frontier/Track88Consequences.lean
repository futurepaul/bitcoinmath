module

public import RhoFloor.Frontier.Track88Ball
public import RhoFloor.Frontier.Track88Width

@[expose] public section
noncomputable section
namespace RhoFloor.Track88
open RhoFloor.Track74 Finset

open Module
variable {n a d : ℕ}

theorem rank_error (f p : Cube n → F) (hp : Deg d p) (a : ℕ) :
    finrank F (augmented (low n a) f) ≤
      (∑ j ∈ range (a+d+1), n.choose j) + (univ.filter fun x => f x ≠ p x).card := by
  let S := {x : Cube n // f x ≠ p x}
  let ext : (S → F) →ₗ[F] (Cube n → F) :=
    { toFun := fun g x => if h : f x ≠ p x then g ⟨x,h⟩ else 0
      map_add' := by intro u v; funext x; split <;> simp_all
      map_smul' := by intro c u; funext x; split <;> simp_all }
  have e : ∀ v ∈ low n a, (f-p)*v ∈ ext.range := by
    intro v _
    refine ⟨fun x => ((f-p)*v) x.val,?_⟩
    funext x
    by_cases h : f x = p x <;> simp [ext,h]
  refine (rank_ceiling hp ext.range e).trans ?_
  rw [ball_dimension]
  apply Nat.add_le_add_left
  simpa [finrank_pi,S,Fintype.card_subtype] using ext.finrank_range_le

theorem rs_layers (t d : ℕ) (gate : ℕ → ℕ) (base : gate 0 ≤ 2)
    (step : ∀ i, gate (i+1) ≤ gate i*t) : gate d ≤ 2*t^d := by
  induction d with
  | zero => simpa
  | succ i ih =>
    rw [pow_succ,← mul_assoc]
    exact (step i).trans (Nat.mul_le_mul_right _ ih)

theorem linear_test_union (bad : Cube n → Cube a) :
    ∃ A : Fin (n+1) → Cube a, ∀ x, bad x ≠ 0 → orTest A (bad x) ≠ 0 := by
  classical
  let S := fun x => univ.filter fun A : Fin (n+1) → Cube a =>
    bad x ≠ 0 ∧ orTest A (bad x) = 0
  let N := Fintype.card (Fin (n+1) → Cube a)
  have h (x) : 2^(n+1)*(S x).card ≤ N := by
    by_cases hx : bad x = 0
    · simp [S,hx]
    · simpa [S,hx,N] using (local_failure (n+1) _ hx).le
  have e := sum_le_sum (s := univ) fun x _ => h x
  rw [← mul_sum,sum_const,card_univ,cube_size,smul_eq_mul] at e
  by_contra! h'
  have sub : univ ⊆ univ.biUnion S := by
    intro A _
    obtain ⟨x,hx,hA⟩ := h' A
    exact mem_biUnion.mpr ⟨x,mem_univ _,mem_filter.mpr ⟨mem_univ _,hx,hA⟩⟩
  have b : N ≤ ∑ x, (S x).card := (card_univ.symm.le.trans (card_le_card sub)).trans card_biUnion_le
  have c := (Nat.mul_le_mul_left _ b).trans e
  exact (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self n))
    (Fintype.card_pos (α := Fin (n+1) → Cube a))).not_ge c

theorem grid_bag (hn : 0 < n) (bag : ℕ → Finset (Fin n × Fin n))
    (lo hi : Fin n × Fin n → ℕ)
    (cross : ∀ p k, lo p ≤ k ∧ k ≤ hi p ↔
      ∃ x ∈ bag k, x.1 = p.1 ∨ x.2 = p.2)
    (cover : ∀ x, ∃ k, x ∈ bag k) : ∃ k, n ≤ (bag k).card := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have meet (p q) : lo p ≤ hi q := by
    obtain ⟨k,h⟩ := cover (p.1,q.2)
    exact ((cross p k).mpr ⟨_,h,Or.inl rfl⟩).1.trans ((cross q k).mpr ⟨_,h,Or.inr rfl⟩).2
  obtain ⟨k,hk⟩ := path_helly lo hi meet
  exact ⟨k,grid_hitting _ fun i j => (cross (i,j) k).mp (hk _)⟩

theorem copy_limits (n m : ℕ) (hn : 0 < n) :
    (m < n ↔ m ≤ n-1) ∧ (2*m < n ↔ m ≤ (n-1)/2) ∧
    (3*m < n ↔ m ≤ (n-1)/3) ∧ (2*m ≥ n → ¬(2*m < n ∨ 3*m < n)) := by omega

end RhoFloor.Track88
