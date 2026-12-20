module

public import Challenge

/-!
# Exact fallback budgets for two shared keys
-/

public section

namespace Shrincs.SharedKeys

/-! ## Reduce arbitrary observed losses to three full-loss histories -/

private theorem cheaper {q : Budget} {a b i j : Nat} (hi : i ≤ a) (hj : j ≤ b)
    (h : Fits q a b) : Fits q i j := by
  unfold Fits at *
  omega

/-- With no crashes left, saving in any legal partition has the same cost -/
theorem no_crashes {n c i : Nat} (hi : i ≤ n) : cost n c i 0 = n - c := by
  unfold cost
  omega

private theorem tail_iff {k a b x y f : Nat} {h : Budget} :
    Tail k a b x y f h ↔
    Fits h (cost (2 * k) a x (f * (2 * k - x))) (cost (4 * k) b y (f * (4 * k - y))) := by
  constructor
  · intro t
    have full := t (min (f * (2 * k - x)) (a - x)) (min (f * (4 * k - y)) (b - y))
      (Nat.min_le_left ..) (Nat.min_le_right ..) (Nat.min_le_left ..) (Nat.min_le_right ..)
    apply cheaper _ _ full <;> unfold cost <;> omega
  · intro full r s hr _ hs _
    apply cheaper _ _ full <;> unfold cost <;> omega

private theorem cost_mono {n a b x r : Nat} (ab : a ≤ b) :
    cost n b x r ≤ cost n a x r := by
  unfold cost
  omega

/-- The retry on full loss is sufficient for every smaller loss as well -/
theorem three_paths {rule k h} : Play rule k h ↔ ∃ x y u v, Certificate rule k h x y u v := by
  constructor
  · rintro ⟨x, y, b, first, crash⟩
    obtain ⟨u, v, d, eq, retry, last⟩ := crash x y (Nat.le_refl _) (Nat.le_refl _)
    refine ⟨x, y, u, v, b, d, eq, tail_iff.mp first, ?_, ?_⟩
    · simpa only [splitCost, Nat.one_mul] using tail_iff.mp retry
    · have full := last (min u (3 * k - x)) (min v (5 * k - y))
        (Nat.min_le_left ..) (Nat.min_le_right ..) (Nat.min_le_left ..) (Nat.min_le_right ..)
      apply cheaper _ _ full <;> unfold early <;> omega
  · rintro ⟨x, y, u, v, b, d, eq, first, retry, last⟩
    refine ⟨x, y, b, tail_iff.mpr first, ?_⟩
    intro i j hi hj
    refine ⟨u, v, d, eq, tail_iff.mpr ?_, ?_⟩
    · simp only [Nat.one_mul]
      exact cheaper (cost_mono (Nat.sub_le_sub_left hi (3 * k)))
        (cost_mono (Nat.sub_le_sub_left hj (5 * k))) retry
    · intro r s hr _ hs _
      apply cheaper _ _ last <;> unfold early <;> omega

/-! ## Minimum number of saved fallbacks -/

-- split each truncated subtraction into linear bounds before combining the keys
private theorem path_bounds (n c x u : Nat) (hx : x ≤ c) :
    (n ≤ late n c x + x ∨ 3 * n ≤ late n c x + c + 2 * x) ∧
    (n ≤ splitCost n c x u + u ∨ (n + x ≤ c ∧ 2 * n + x ≤ splitCost n c x u + c + u)) ∧
    n + x ≤ splitCost n c x u + c ∧
    (n ≤ early n c x u ∨ n + x + u ≤ early n c x u + c) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold late cost
    omega
  · unfold splitCost cost
    omega
  · unfold splitCost cost
    omega
  · unfold early
    omega

private theorem cover {k x y u v h : Nat}
    (hx : x ≤ 2 * k) (hy : y ≤ 4 * k)
    (l : late (2 * k) (3 * k) x + late (4 * k) (5 * k) y ≤ h)
    (m : splitCost (2 * k) (3 * k) x u + splitCost (4 * k) (5 * k) y v ≤ h)
    (e : early (2 * k) (3 * k) x u + early (4 * k) (5 * k) y v ≤ h) :
    3 * k ≤ h ∧ (x + y = u + v → 16 * k ≤ 5 * h) := by
  obtain ⟨la, ma, ma0, ea⟩ := path_bounds (2 * k) (3 * k) x u (by omega)
  obtain ⟨lb, mb, mb0, eb⟩ := path_bounds (4 * k) (5 * k) y v (by omega)
  omega

private theorem win_of_certificate {rule k h h₀ x y u v} (bound : h₀ ≤ h)
    (t : Certificate rule k (.ofCount h₀) x y u v) : Win rule k h := by
  have relax {a b} (p : Fits (.ofCount h₀) a b) : Fits (.ofCount h) a b := by
    simp only [Fits, Budget.ofCount] at p ⊢
    omega
  obtain ⟨b, d, eq, l, m, e⟩ := t
  exact three_paths.mpr ⟨x, y, u, v, b, d, eq, relax l, relax m, relax e⟩

/-- Start with 3k jobs on B and switch to k jobs per key after a crash -/
theorem resize_policy {k : Nat} (hk : 0 < k) :
    Certificate .resize k (.ofCount (3 * k)) 0 (3 * k) k k := by
  simp only [Certificate, Budget.ofCount, Fits, Batch, late, splitCost, early, cost]
  refine ⟨by omega, by omega, by simp, by omega, by omega, by omega⟩

/-- A change in membership alone attains the fixed bound from scale two on -/
theorem fixed_policy {k : Nat} (hk : 2 ≤ k) :
    let h := fixedBudget k
    Certificate .fixed k (.ofCount h) (5 * k - h) (4 * k - h) 0 ((5 * k - h) + (4 * k - h)) := by
  simp only [fixedBudget, Certificate, Budget.ofCount, Fits, Batch, late, splitCost, early, cost]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Exact count under exhaustion with two saves, two crashes and variable sizes -/
theorem exact_resize {k h : Nat} (hk : 0 < k) : Win .resize k h ↔ 3 * k ≤ h := by
  constructor
  · intro t
    obtain ⟨x, y, u, v, ⟨hx, hy, _⟩, _, _, l, m, e⟩ := three_paths.mp t
    exact (cover hx hy l.1 m.1 e.1).1
  · exact fun bound => win_of_certificate bound (resize_policy hk)

/-- Exact count under exhaustion with two saves, two crashes and fixed sizes -/
theorem exact_fixed {k h : Nat} (hk : 0 < k) : Win .fixed k h ↔ fixedBudget k ≤ h := by
  constructor
  · intro t
    obtain ⟨x, y, u, v, ⟨hx, hy, _⟩, _, eq, l, m, e⟩ := three_paths.mp t
    have := (cover (h := h) hx hy l.1 m.1 e.1).2 (eq rfl)
    unfold fixedBudget
    omega
  · intro bound
    by_cases small : k = 1
    · subst k
      apply win_of_certificate (x := 1) (y := 2) (u := 1) (v := 2) bound
      simp [Certificate, Budget.ofCount, Fits, Batch, fixedBudget, late, splitCost, early, cost]
    · exact win_of_certificate bound (fixed_policy (by omega))

/-- The extra budget for fixed sizes is the ceiling of k divided by five -/
theorem gap (k : Nat) : fixedBudget k = 3 * k + (k + 4) / 5 := by
  unfold fixedBudget
  omega

/-! ## Joint limits on the count and the abstract surcharge -/

private theorem weighted {k x y u v h w : Nat}
    (hx : x ≤ 2 * k) (hy : y ≤ 4 * k)
    (l : late (2 * k) (3 * k) x + late (4 * k) (5 * k) y ≤ h)
    (m : splitCost (2 * k) (3 * k) x u + splitCost (4 * k) (5 * k) y v ≤ h)
    (e : early (2 * k) (3 * k) x u + early (4 * k) (5 * k) y v ≤ h)
    (wl : 2 * late (2 * k) (3 * k) x + late (4 * k) (5 * k) y ≤ w)
    (wm : 2 * splitCost (2 * k) (3 * k) x u + splitCost (4 * k) (5 * k) y v ≤ w)
    (we : 2 * early (2 * k) (3 * k) x u + early (4 * k) (5 * k) y v ≤ w) :
    (h = 3 * k → 5 * k ≤ w) ∧ 29 * k ≤ 8 * w ∧ (x + y = u + v → 4 * k ≤ w) := by
  obtain ⟨la, ma, ma0, ea⟩ := path_bounds (2 * k) (3 * k) x u (by omega)
  obtain ⟨lb, mb, mb0, eb⟩ := path_bounds (4 * k) (5 * k) y v (by omega)
  refine ⟨?_, ?_, ?_⟩
  · clear wm we
    intro eq
    subst h
    omega
  · clear l m e
    omega
  · clear l m e
    omega

/-- Lower bounds on price, including the cost of minimizing count first -/
theorem price_lower {rule k h w} (t : Play rule k ⟨h, w⟩) :
    (h = 3 * k → 5 * k ≤ w) ∧ 29 * k ≤ 8 * w ∧ (rule = .fixed → 4 * k ≤ w) := by
  obtain ⟨x, y, u, v, ⟨hx, hy, _⟩, _, eq, l, m, e⟩ := three_paths.mp t
  obtain ⟨p, q, r⟩ := weighted (h := h) (w := w) hx hy l.1 m.1 e.1 l.2 m.2 e.2
  exact ⟨p, q, fun a => r (eq a)⟩

/-- A tight count limit forces price 5k for positive k -/
theorem count_first {k w : Nat} (hk : 0 < k) :
    Play .resize k ⟨3 * k, w⟩ ↔ 5 * k ≤ w := by
  constructor
  · exact fun t => (price_lower t).1 rfl
  · intro hw
    apply three_paths.mpr
    refine ⟨0, 3 * k, k, k, ?_⟩
    simp only [Certificate, Batch, Fits, late, splitCost, early, cost]
    refine ⟨by omega, by omega, by simp, by omega, by omega, by omega⟩

/-- For positive k and count cap 4k, the best fixed-size price is 4k -/
theorem fixed_price {k w : Nat} (hk : 0 < k) :
    Play .fixed k ⟨4 * k, w⟩ ↔ 4 * k ≤ w := by
  constructor
  · exact fun t => (price_lower t).2.2 rfl
  · intro hw
    apply three_paths.mpr
    refine ⟨0, 4 * k, k, 3 * k, ?_⟩
    simp only [Certificate, Batch, Fits, late, splitCost, early, cost]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- For 96r jobs with positive r, the optimal price is 58r when at least 55r
fallbacks are permitted -/
theorem optimal_price {r h w : Nat} (hr : 0 < r) (hh : 55 * r ≤ h) :
    Play .resize (16 * r) ⟨h, w⟩ ↔ 58 * r ≤ w := by
  constructor
  · intro t
    have := (price_lower t).2.1
    omega
  · intro hw
    apply three_paths.mpr
    refine ⟨3 * r, 56 * r, 16 * r, 12 * r, ?_⟩
    simp only [Certificate, Batch, Fits, late, splitCost, early, cost]
    refine ⟨by omega, by omega, by simp, by omega, by omega, by omega⟩

private theorem alternatives {k x y u v h w : Nat}
    (hx : x ≤ 2 * k) (hy : y ≤ 4 * k)
    (l : late (2 * k) (3 * k) x + late (4 * k) (5 * k) y ≤ h)
    (m : splitCost (2 * k) (3 * k) x u + splitCost (4 * k) (5 * k) y v ≤ h)
    (e : early (2 * k) (3 * k) x u + early (4 * k) (5 * k) y v ≤ h)
    (wl : 2 * late (2 * k) (3 * k) x + late (4 * k) (5 * k) y ≤ w)
    (wm : 2 * splitCost (2 * k) (3 * k) x u + splitCost (4 * k) (5 * k) y v ≤ w)
    (we : 2 * early (2 * k) (3 * k) x u + early (4 * k) (5 * k) y v ≤ w) :
    ((17 * k ≤ w + 4 * h ∧ 21 * k ≤ 2 * w + 4 * h) ∨ (25 * k ≤ 8 * h ∧ 15 * k ≤ 2 * w + 2 * h)) := by
  obtain ⟨la, ma, ma0, ea⟩ := path_bounds (2 * k) (3 * k) x u (by omega)
  obtain ⟨lb, mb, mb0, eb⟩ := path_bounds (4 * k) (5 * k) y v (by omega)
  have base := (cover hx hy l m e).1
  have floor := (weighted hx hy l m e wl wm we).2.1
  rcases eb with eb | eb
  · omega
  rcases ea with ea | ea
  · clear wm wl
    omega
  · rcases ma with ma | ma <;> rcases mb with mb | mb
    · clear wl
      omega
    · clear wl
      right
      omega
    · clear wm we
      left
      omega
    · clear wm we
      omega

/-- All feasible count and price caps on 96r jobs, for every positive r -/
theorem frontier {r h w : Nat} (hr : 0 < r) :
    Play .resize (16 * r) ⟨h, w⟩ ↔ Region r h w := by
  constructor
  · intro t
    obtain ⟨x, y, u, v, ⟨hx, hy, _⟩, _, _, l, m, e⟩ := three_paths.mp t
    have bound := (cover (h := h) hx hy l.1 m.1 e.1).1
    have price := (price_lower t).2.1
    have shape := alternatives (h := h) (w := w) hx hy l.1 m.1 e.1 l.2 m.2 e.2
    unfold Region
    omega
  · rintro ⟨count, price, shape⟩
    by_cases high : 55 * r ≤ h
    · exact (optimal_price hr high).2 price
    apply three_paths.mpr
    by_cases mid : 52 * r ≤ h
    · have target : 168 * r ≤ w + 2 * h := by omega
      clear shape
      refine ⟨h - 52 * r, 56 * r, 16 * r, 12 * r, ?_⟩
      simp only [Certificate, Batch, Fits, late, splitCost, early, cost]
      refine ⟨by omega, by omega, by simp, by omega, by omega, by omega⟩
    rcases shape with branch | branch
    · refine ⟨0, 2 * h - 48 * r, 16 * r, 64 * r - h, ?_⟩
      simp only [Certificate, Batch, Fits, late, splitCost, early, cost]
      refine ⟨by omega, by omega, by simp, by omega, by omega, by omega⟩
    · refine ⟨24 * r, 64 * r - h, 12 * r, 32 * r, ?_⟩
      simp only [Certificate, Batch, Fits, late, splitCost, early, cost]
      refine ⟨by omega, by omega, by simp, by omega, by omega, by omega⟩

/-- With 96 jobs, raising the cap from 49 to 50 lowers the optimum by six units -/
theorem discontinuity (w : Nat) :
    (Play .resize 16 ⟨49, w⟩ ↔ 76 ≤ w) ∧
    (Play .resize 16 ⟨50, w⟩ ↔ 70 ≤ w) ∧
    (Play .resize 16 ⟨51, w⟩ ↔ 68 ≤ w) := by
  have t := fun h => frontier (h := h) (w := w) (r := 1) (by decide)
  simp only [Nat.mul_one, Region] at t
  rw [t 49, t 50, t 51]
  omega

/-- On 96r jobs, raising the cap from 50r − 1 to 50r saves 2r + 4 units at prices two and one -/
theorem jump {r w : Nat} (hr : 0 < r) :
    (Play .resize (16 * r) ⟨50 * r - 1, w⟩ ↔ 72 * r + 4 ≤ w) ∧
    (Play .resize (16 * r) ⟨50 * r, w⟩ ↔ 70 * r ≤ w) := by
  rw [frontier hr, frontier hr]
  unfold Region
  omega

/-! ## Early fallback -/

/-- Even pooling both keys requires enough slots for the full-loss average -/
theorem Can.pool {w a b c d l f h} (t : Can w a b c d l f h) :
    (l + f) * (a + b) ≤ l * (c + d) + (l + f) * h := by
  induction t with
  | done => simp
  | @step a b c d l f h p q i j _ _ save _ is ic =>
    cases f with
    | zero =>
      cases l with
      | zero =>
        cases save
        simp
        omega
      | succ l =>
        simp only [Nat.add_zero] at is
        rw [← Nat.mul_add] at is
        have h0 := Nat.le_of_mul_le_mul_left is (Nat.succ_pos _)
        rw [Nat.add_zero, ← Nat.mul_add]
        exact Nat.mul_le_mul_left _ (by omega)
    | succ f =>
      have full := ic f rfl 0 0 (Nat.zero_le _) (Nat.zero_le _)
      -- weighting the two outcomes cancels the number of slots offered
      have s1 := Nat.mul_le_mul_left (l + 1) is
      have s2 := Nat.mul_le_mul_left (f + 1) full
      apply Nat.le_of_mul_le_mul_left (c := l + f + 1) _ (by omega)
      simp only [Nat.add_zero, Nat.mul_add, Nat.mul_one,
        Nat.mul_left_comm, Nat.mul_comm] at s1 s2 ⊢
      omega

private theorem align {w a b c d l f h a1 b1 c1 d1 f1 h1} (t : Can w a b c d l f h)
    (ha : a = a1) (hb : b = b1) (hc : c = c1) (hd : d = d1) (hf : f = f1) (hh : h = h1) :
    Can w a1 b1 c1 d1 l f1 h1 := by
  subst_vars
  exact t

/-- Save k jobs on A and 2k on B per batch. Offer k slots from each
key until one save and no crashes remain, when B supplies all 2k slots -/
theorem rotate {k : Nat} (hk : 0 < k) {w : Option Nat}
    (width : ∀ z, w = some z → z = 3 * k) (l f c d h : Nat)
    (hc : (l + f) * k ≤ c + k) (hd : (l + f) * k + k ≤ d) (hh : l * k ≤ h) :
    Can w (l * k) (l * (2 * k)) c d l f h := by
  induction l generalizing f c d h with
  | zero => simpa using (Can.done (width := w) (l := 0) (f := f) (c := c) (d := d) (h := h))
  | succ l save =>
    induction f generalizing c d h with
    | zero =>
      cases l with
      | zero =>
        simp at hc hd hh ⊢
        have last := Can.step (width := w) (p := 0) (i := k) (q := 2 * k) (j := 0)
          (a := 0) (b := 0) (c := c) (d := d - 2 * k) (l := 0) (f := 0) (h := h - k)
          (by omega) (by intro z hz; have := width z hz; omega) .done (by intros; omega)
        rw [show d - 2 * k + 2 * k = d by omega, show k + 0 + (h - k) = h by omega] at last
        simpa using last
      | succ l =>
        simp only [Nat.add_mul, Nat.one_mul, Nat.add_zero] at hc hd hh ⊢
        have next := save 0 (c - k) (d - k) (h - k)
          (by simp only [Nat.add_zero, Nat.add_mul, Nat.one_mul]; omega)
          (by simp only [Nat.add_zero, Nat.add_mul, Nat.one_mul]; omega)
          (by rw [Nat.add_mul, Nat.one_mul]; omega)
        have t := Can.step (p := k) (i := 0) (q := k) (j := k) (f := 0)
          (by omega) (by intro z hz; have := width z hz; omega) next (by intros; omega)
        simp only [Nat.add_mul, Nat.one_mul] at t
        apply align t <;> omega
    | succ f crash =>
      simp only [Nat.add_mul, Nat.one_mul] at hc hd hh ⊢
      have next := save (f + 1) (c - k) (d - k) (h - k)
        (by simp only [Nat.add_mul, Nat.one_mul]; omega)
        (by simp only [Nat.add_mul, Nat.one_mul]; omega) (by omega)
      have t := Can.step (p := k) (i := 0) (q := k) (j := k) (f := f + 1)
        (by omega) (by intro z hz; have := width z hz; omega) next (by
          intro g hg r s _ _
          have prev := crash (c - k + r) (d - k + s) h
            (by simp only [Nat.add_mul, Nat.one_mul]; omega)
            (by simp only [Nat.add_mul, Nat.one_mul]; omega)
            (by simp only [Nat.add_mul, Nat.one_mul]; omega)
          simp only [Nat.add_mul, Nat.one_mul] at prev
          apply align prev <;> omega)
      apply align t <;> omega

/-- The rotation attains the pooled lower bound for arbitrary positive
save counts and arbitrary crash counts at this division of the slots -/
theorem exact_rotation {k l f h c d : Nat} (hk : 0 < k) (hl : 0 < l)
    (hc : c + k = (l + f) * k) (hd : d = (l + f) * k + k)
    {w : Option Nat} (width : ∀ z, w = some z → z = 3 * k) :
    Can w (l * k) (l * (2 * k)) c d l f h ↔ l * k ≤ h := by
  constructor
  · intro t
    have total : c + d = (l + f) * k + (l + f) * k := by omega
    have pooled := t.pool
    rw [total, show 2 * k = k + k by omega] at pooled
    apply Nat.le_of_mul_le_mul_left (c := l + f) _ (by omega)
    simp only [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm] at pooled ⊢
    omega
  · exact rotate hk width l f c d h (by omega) (by omega)

/-- For positive k, width 3k and unrestricted widths both require exactly 2k fallbacks -/
theorem two_saves {k h : Nat} (hk : 0 < k) {w : Option Nat}
    (width : ∀ z, w = some z → z = 3 * k) :
    Can w (2 * k) (4 * k) (3 * k) (5 * k) 2 2 h ↔ 2 * k ≤ h := by
  rw [show 4 * k = 2 * (2 * k) by omega]
  exact exact_rotation hk (by decide) (by omega) (by omega) width

end Shrincs.SharedKeys
