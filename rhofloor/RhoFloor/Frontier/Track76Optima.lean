module

public import RhoFloor.Frontier.Track76Attainment

@[expose] public section
noncomputable section
namespace RhoFloor.Track76.Matus

def tight (f : Rank 4) (R U : ℝ) : Prop :=
  f 0 = 0 ∧ f 1 = 2*R ∧ f 2 = 2*R ∧ f 4 = 2*R ∧ f 8 = 2*R ∧
  f 3 = 3 ∧ f 5 = U ∧ f 6 = 3 ∧ f 9 = 3 ∧ f 10 = 3 ∧
  f 12 = 4*R ∧ f 7 = 4*R ∧ f 11 = 4*R ∧ f 13 = 4*R ∧ f 14 = 4*R ∧ f 15 = 4*R

def allOrders (f : Rank 4) (s : ℕ) :=
  ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    0 ≤ test f s (singleton i) (singleton j) (singleton k) (singleton l)

theorem tight1 (R : ℝ) : tight (mix 1 (1-16*(1-R)) (1-R)) R 3 := by
  unfold tight mix
  norm_num [ray]
  repeat' first | constructor | ring

theorem tight3 (R : ℝ) : tight (mix 2 (1-10*(1-R)) (1-R)) R (6*R-3) := by
  unfold tight mix
  norm_num [ray]
  repeat' first | constructor | ring

theorem tight_test {f : Rank 4} {R U : ℝ} (s : ℕ) (ht : tight f R U) :
    test f s 1 2 4 8 =
      s*(U+12-16*R) + (6-6*R) + s*((s:ℝ)+1)/2*(2*U+6-12*R) := by
  obtain ⟨e0,e1,e2,e4,e8,e3,e5,e6,e9,e10,e12,e7,e11,_⟩ := ht
  change (s:ℝ)*((f 5 + f 6 - f 4 - f 7) + (f 9 + f 10 - f 8 - f 11) +
    (f 4 + f 8 - f 0 - f 12) - (f 1 + f 2 - f 0 - f 3)) +
    (f 3 + f 6 - f 2 - f 7) + s*((s:ℝ)+1)/2 *
    ((f 3 + f 5 - f 1 - f 7) + (f 5 + f 6 - f 4 - f 7)) = _
  rw [e0,e1,e2,e4,e8,e3,e5,e6,e9,e10,e12,e7,e11]
  ring

theorem feasible {s : ℕ} (hs : 1 ≤ s) (t : Fin 3) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : test (mix t x y) s 1 2 4 8 = 0) :
    Poly (mix t x y) ∧ allOrders (mix t x y) s := by
  refine ⟨mix_poly t hx hy,?_⟩
  intro i j k l a b c d e g
  rw [← h]
  exact order_minimum t hx hy s hs _ _ _ _ (ray_orders 0 i j k l a b c d e g)
    (ray_orders t i j k l a b c d e g)

theorem attains_v1 {s : ℕ} (hs : 1 ≤ s) :
    ∃ f, tight f (v1 s) 3 ∧ Poly f ∧ allOrders f s := by
  refine ⟨_,tight1 _,feasible hs 1 ?_ ?_ ?_⟩
  · unfold v1
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) s]
  · unfold v1
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) s]
  rw [tight_test _ (tight1 _)]
  unfold v1
  field_simp
  ring

theorem attains_v3 {s : ℕ} (hs : 1 ≤ s) :
    ∃ f, tight f (v3 s) (6*v3 s-3) ∧ Poly f ∧ allOrders f s := by
  refine ⟨_,tight3 _,feasible hs 2 ?_ ?_ ?_⟩
  · unfold v3
    field_simp
    linarith
  · unfold v3
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) s]
  rw [tight_test _ (tight3 _)]
  unfold v3
  field_simp
  ring

end RhoFloor.Track76.Matus
