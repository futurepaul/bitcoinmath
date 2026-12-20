module

public import Challenge

namespace SaveCapacity
open List

/-! ## Counts and full loss -/

/-- Full loss is a legal response, including at zero -/
theorem Loss.full (xs : List Nat) : Loss xs (xs.map (fun a => a - 1)) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih => exact .cons (b := a - 1) (by omega) (by omega) ih

/-- The empty list has zero mass -/
@[simp] theorem mass_nil (w) : mass w [] = 0 := rfl
/-- One job contributes its own weight -/
@[simp] theorem mass_cons (w a xs) : mass w (a :: xs) = w a + mass w xs := rfl
/-- Weights add over two groups -/
@[simp] theorem mass_append (w xs ys) : mass w (xs ++ ys) = mass w xs + mass w ys := by
  simp [mass]
/-- Total weight of a uniform group -/
@[simp] theorem mass_rep (w n t) : mass w (replicate n t) = n * w t := by
  simp [mass, sum_replicate_nat]

/-- Reordering cannot change any weighted count -/
theorem mass_perm {xs ys : List Nat} (p : xs.Perm ys) (w) : mass w xs = mass w ys :=
  (p.map w).sum_nat

/-- The success path saves exactly the unfinished jobs -/
theorem Win.length {plan f d xs} (h : Win plan f d xs) : xs.length = plan.sum := by
  induction h with
  | done => rfl
  | step split size _ _ _ ih _ => rw [split.length_eq, length_append, size, ih, sum_cons]

/-! ## Necessary bounds -/

theorem zero_bill {xs ys : List Nat} (s : xs.Sublist ys) (h : xs.sum = 0) :
    xs.length ≤ mass emptyCost ys := by
  induction s with
  | slnil => simp
  | cons _ _ ih => rw [mass_cons]; have := ih h; omega
  | cons_cons a _ ih =>
    rw [sum_cons] at h
    rw [length_cons, mass_cons, show a = 0 by omega]
    have := ih (by omega)
    simp [emptyCost] at *
    omega

theorem decrease (xs : List Nat) (h : xs.sum > 0) :
    (xs.map (fun a => a - 1)).sum < xs.sum := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rw [sum_cons] at h
    rw [map_cons, sum_cons, sum_cons]
    by_cases h' : xs.sum = 0
    · have z : (xs.map (fun a => a - 1)).sum ≤ xs.sum := by
        clear ih h h'
        induction xs with
        | nil => simp
        | cons => simp only [map_cons, sum_cons]; omega
      omega
    · have := ih (by omega); omega

/-- The adversary can exhaust any sublist whose total remaining cost fits -/
theorem Win.threat {plan f d xs} (win : Win plan f d xs) :
    ∀ zs : List Nat, zs.Sublist xs → zs.sum ≤ f → zs.length ≤ d := by
  induction win with
  | done => intro zs sub _; simp [sublist_nil.mp sub]
  | @step plan f d xs k batch rest credit split _ bill _ _ save crash =>
    intro zs sub cost
    obtain ⟨ws, perm, sw⟩ := exists_perm_sublist sub split
    obtain ⟨u, v, rfl, su, sv⟩ := sublist_append_iff.mp sw
    rw [← perm.sum_nat, sum_append_nat] at cost
    rw [← perm.length_eq, length_append]
    by_cases hu : u.sum = 0
    · have := zero_bill su hu
      have := save v sv (by omega)
      omega
    · have dec := decrease u (by omega)
      have ih := crash (f - 1) (by omega) _ (Loss.full batch) _
        ((su.map (fun a => a - 1)).append sv) (by rw [sum_append_nat]; omega)
      rw [length_append, length_map] at ih
      exact ih

/-- Indicator for a balance at most a -/
def low (a b : Nat) := if b ≤ a then 1 else 0

theorem two_low {a : Nat} (xs : List Nat) (h : mass (low a) xs ≥ 2) :
    ∃ zs : List Nat, zs.Sublist xs ∧ zs.length = 2 ∧ zs.sum ≤ 2 * a := by
  let ys := xs.filter (fun b => decide (b ≤ a))
  have len : ys.length = mass (low a) xs := by
    unfold ys
    clear h ys
    induction xs with
    | nil => rfl
    | cons b xs ih => by_cases hb : b ≤ a <;> simp [low, hb, ih, Nat.add_comm]
  have s : (ys.take 2).Sublist xs := (take_sublist 2 ys).trans filter_sublist
  have hl : (ys.take 2).length = 2 := by rw [length_take, len]; omega
  refine ⟨_, s, hl, ?_⟩
  have hmem : ∀ b ∈ ys.take 2, b ≤ a := by
    intro b hb
    exact of_decide_eq_true (mem_filter.mp ((take_sublist 2 ys).subset hb)).2
  generalize ys.take 2 = zs at hl hmem ⊢
  match zs with
  | [b, c] => have := hmem b (by simp); have := hmem c (by simp); simp; omega
  | [] | [_] | _ :: _ :: _ :: _ => simp at hl

/-- With 2a−1 crashes, each save on the success path can take at most one low job -/
theorem Win.separate {plan f d xs a} (win : Win plan f d xs) (hd : d ≤ 1)
    (hf : 2 * a ≤ f + 1) : mass (low a) xs ≤ plan.length := by
  induction win with
  | done => simp
  | @step plan f d xs k batch rest credit split _ bill _ crash save _ =>
    rw [mass_perm split, mass_append, length_cons]
    have := save (by omega) hf
    suffices mass (low a) batch < 2 by omega
    apply Nat.lt_of_not_ge
    intro h
    obtain ⟨zs, s, len, cost⟩ := two_low batch h
    by_cases e : zs.sum = 0
    · have := zero_bill s e; omega
    · have hfpos : 0 < f := by omega
      have w := crash (f - 1) (Nat.sub_add_cancel hfpos).symm _ (Loss.full batch)
      have mapped : mass (low a) batch ≤ mass (low (a - 1)) (batch.map (fun b => b - 1)) := by
        generalize batch = bs
        induction bs with
        | nil => simp
        | cons b bs ih =>
          simp only [mass_cons, map_cons]
          exact Nat.add_le_add (by unfold low; split <;> split <;> omega) ih
      obtain ⟨us, sub, len', cost'⟩ := two_low _ (show mass (low (a - 1))
        (batch.map (fun b => b - 1)) ≥ 2 by omega)
      have sr := sub.append (nil_sublist rest)
      rw [append_nil] at sr
      have bad := w.threat _ sr (by omega)
      omega

/-- Twice the history count per job for one, two or three remaining saves -/
def weight (l f a : Nat) : Nat :=
  match l with
  | 1 => if a ≤ f then 2 else 0
  | 2 => 2 * (f + 1 - a)
  | 3 => (f + 1 - a) * (f + 2 - a)
  | _ => 0

theorem pascal (l f a : Nat) (hl : l ≤ 2) :
    weight (l + 1) (f + 1) a = weight l (f + 1) a + weight (l + 1) f a ∨ l = 0 := by
  match l with
  | 0 => exact Or.inr rfl
  | 1 => left; simp [weight]; split <;> omega
  | 2 =>
    left
    simp only [weight]
    by_cases h : a ≤ f + 1
    · rw [show f + 1 + 2 - a = (f + 1 - a) + 2 by omega, Nat.mul_add,
        Nat.mul_comm (f + 1 - a), show f + 1 + 1 = f + 2 by rfl]
      omega
    · rw [show f + 1 - a = 0 by omega, show f + 1 + 1 - a = 0 by omega]
      simp
  | _ + 3 => omega

theorem pascal_zero (l f : Nat) (hl : l ≤ 2) :
    weight (l + 1) (f + 1) 0 = weight l (f + 1) 0 + weight (l + 1) f 0 := by
  rcases pascal l f 0 hl with h | rfl
  · exact h
  · simp [weight]

theorem on_batch (l f : Nat) (hl : l ≤ 2) (xs : List Nat) :
    mass (weight (l + 1) (f + 1)) xs =
      mass emptyCost xs * weight l (f + 1) 0 +
      mass (weight (l + 1) f) (xs.map (fun a => a - 1)) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [mass_cons, mass_cons, map_cons, mass_cons, ih, Nat.add_mul]
    cases a with
    | zero =>
      rw [pascal_zero l f hl]
      simp only [emptyCost, ite_true, Nat.one_mul, Nat.zero_sub]
      omega
    | succ a =>
      have e : weight (l + 1) (f + 1) (a + 1) = weight (l + 1) f a := by
        match l with
        | 0 => simp [weight]
        | 1 => simp [weight]
        | 2 => simp [weight, Nat.add_right_comm f 1 2]
        | _ + 3 => omega
      rw [e]; simp [emptyCost]; omega

theorem on_rest {plan f d xs} (save : Win plan (f + 1) d xs) (hl : plan.length ≤ 2) :
    mass (weight (plan.length + 1) (f + 1)) xs =
      mass (weight plan.length (f + 1)) xs + mass (weight (plan.length + 1) f) xs := by
  by_cases h : plan.length = 0
  · have len := save.length
    rw [length_eq_zero_iff.mp h] at len
    simp at len
    simp [len]
  · clear save
    induction xs with
    | nil => simp
    | cons a xs ih =>
      simp only [mass_cons, ih, (pascal _ f a hl).resolve_right h]
      omega

theorem zeros {plan f d xs} (win : Win plan f d xs) : mass emptyCost xs ≤ d := by
  induction win with
  | done => simp
  | step split _ bill _ _ ih _ => rw [mass_perm split, mass_append]; omega

theorem at_zero (l : Nat) (hl : 1 ≤ l) (hu : l ≤ 3) (xs : List Nat) :
    mass (weight l 0) xs = mass emptyCost xs * weight l 0 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [mass_cons, mass_cons, ih, Nat.add_mul]
    congr 1
    match l with
    | 1 | 2 | 3 => cases a <;> simp [weight, emptyCost]
    | 0 | _ + 4 => omega

/-- For at most three saves, the total weight fits the remaining fallback budget -/
theorem Win.volume {plan f d xs} (win : Win plan f d xs) (hl : plan.length ≤ 3) :
    mass (weight plan.length f) xs ≤ d * weight plan.length f 0 := by
  induction win with
  | done => simp
  | @step plan f d xs k batch rest credit split size bill save crash si ci =>
    rw [length_cons] at hl ⊢
    rw [mass_perm split, mass_append]
    cases f with
    | zero =>
      rw [at_zero _ (by omega) hl, at_zero _ (by omega) hl, ← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by have := zeros save; omega)
    | succ f =>
      have hc := ci f rfl _ (Loss.full batch) hl
      rw [mass_append, length_cons] at hc
      have hs := si (by omega)
      rw [on_batch _ _ (by omega), on_rest save (by omega),
        pascal_zero _ _ (by omega), Nat.mul_add]
      rw [← bill] at hc
      rw [← bill, Nat.add_mul]
      omega

theorem two_saves {plan t n} (ht : t ≥ 3) (hl : plan.length = 2)
    (w : Win plan (2 * t - 2) 1 (replicate n t)) : n ≤ 2 := by
  have h := w.volume (by omega)
  rw [hl, mass_rep, Nat.one_mul] at h
  simp only [weight, Nat.sub_zero] at h
  by_cases hn : n ≥ 3
  · have := Nat.mul_le_mul_right (2 * (2 * t - 2 + 1 - t)) hn
    omega
  · omega

theorem three_saves {plan t x y} (ht : t ≥ 3) (hl : plan.length = 3)
    (w : Win plan (2 * t - 3) 1 (replicate x (t - 1) ++ replicate y t))
    (hx : x ≤ 3) (hy : y ≤ 2) : x + y ≤ 4 := by
  by_cases h : x + y ≤ 4
  · exact h
  have vol := w.volume (by omega)
  rw [hl, mass_append, mass_rep, mass_rep, Nat.one_mul, show x = 3 by omega,
    show y = 2 by omega] at vol
  simp only [weight, Nat.sub_zero] at vol
  let r := t - 3
  rw [show 2 * t - 3 + 1 - (t - 1) = r + 2 by omega, show 2 * t - 3 + 2 - (t - 1) = r + 3 by omega,
    show 2 * t - 3 + 1 - t = r + 1 by omega, show 2 * t - 3 + 2 - t = r + 2 by omega,
    show 2 * t - 3 + 1 = 2 * r + 4 by omega, show 2 * t - 3 + 2 = 2 * r + 5 by omega] at vol
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm r 2] at vol
  rw [Nat.mul_left_comm r 2 r] at vol
  omega

theorem uniform {n t : Nat} {batch rest : List Nat}
    (split : (replicate n t).Perm (batch ++ rest)) :
    batch.length + rest.length = n ∧ batch = replicate batch.length t ∧
    rest = replicate rest.length t := by
  apply append_eq_replicate_iff.mp
  have h := split.length_eq
  rw [length_replicate] at h
  conv => rhs; rw [h]
  exact eq_replicate_of_mem fun a ha => (mem_replicate.mp (split.mem_iff.mpr ha)).2

theorem first_bound {t n k plan} (ht : t ≥ 2)
    (w : Win (k :: plan) (2 * t - 2) 1 (replicate n t)) :
    k ≤ plan.length + 1 ∧ Win plan (2 * t - 2) 1 (replicate (n - k) t) ∧
      Win (k :: plan) (2 * t - 3) 1 (replicate k (t - 1) ++ replicate (n - k) t) := by
  cases w with
  | @step _ _ _ _ _ batch rest credit split size bill save crash =>
    obtain ⟨len, b, r⟩ := uniform split
    rw [size] at b
    rw [show rest.length = n - k by omega] at r
    rw [b, mass_rep, emptyCost, ite_eq_right (by omega), Nat.mul_zero] at bill
    rw [r, show credit = 1 by omega] at save
    have c := crash (2 * t - 3) (by omega) _ (Loss.full batch)
    rw [b, r, map_replicate] at c
    refine ⟨?_, save, c⟩
    have sep := c.separate (a := t - 1) (by omega) (by omega)
    rw [mass_append, mass_rep, low, ite_eq_left (Nat.le_refl _), Nat.mul_one, length_cons] at sep
    omega

/-- Extra saves cannot reduce the candidate capacity -/
theorem total_mono {t B l L} (h : l ≤ L) : total t B l ≤ total t B L := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [total]; omega

theorem upper_plan {t B plan n} (ht : 2 ≤ t) (hb : 1 ≤ B) (leg : Legal B plan)
    (w : Win plan (2 * t - 2) 1 (replicate n t)) : n ≤ total t B plan.length := by
  induction plan generalizing n with
  | nil => have := w.length; simp at this; simp [this, total]
  | cons k plan ih =>
    have hk := (leg k (by simp)).2
    obtain ⟨bound, save, crash⟩ := first_bound ht w
    have tail := ih (fun j hj => leg j (by simp [hj])) save
    rw [length_cons, total]
    by_cases small : t ≠ 2 ∧ B ≥ 2 ∧ (plan.length = 1 ∨ plan.length = 2)
    · obtain ⟨ht', hb', h|h⟩ := small
      · have := two_saves (by omega) (by simp [h]) w
        rw [h]; simp [total, width, ht']; omega
      · have hy := two_saves (by omega) h save
        have := three_saves (by omega) (by simp [h]) crash (by omega) hy
        rw [h]; simp [total, width, ht']; omega
    · unfold width
      split <;> first | omega | (split <;> first | omega | (split <;> omega))

/-- Upper bound at the quadratic threshold, including t = 2 -/
theorem upper {t B L n} (ht : 2 ≤ t) (hb : 1 ≤ B)
    (w : Feasible t L B (2 * t - 2) n) : n ≤ total t B L := by
  obtain ⟨plan, len, leg, win⟩ := w
  exact Nat.le_trans (upper_plan ht hb leg win) (total_mono len)

/-- Upper bound after one extra interruption -/
theorem drop_upper {t B L n} (w : Feasible t L B (2 * t - 1) n) : n ≤ L := by
  obtain ⟨plan, len, _, win⟩ := w
  have h := win.separate (a := t) (by omega) (by omega)
  rw [mass_rep, low, ite_eq_left (Nat.le_refl _), Nat.mul_one] at h
  omega

/-! ## Plans for all job counts up to the bound -/

/-- The first width, zero for the empty plan -/
def headSize (p : List Nat) := p.headD 0

/-- Only the two-interruption proof can omit the extra space for an even zero -/
inductive Regime where
  | short
  | general

/-- Select the short proof only at the exceptional quadratic threshold -/
def regime (t : Nat) := if t = 2 then Regime.short else Regime.general

/-- Local constraints on the batch sizes for the score policy -/
inductive Shape (mode : Regime) : List Nat → Prop
  | last : Shape mode [1]
  | more {k : Nat} {p : List Nat} (tail : Shape mode p)
      (pos : 1 ≤ k) (limit : k ≤ p.length + 1)
      (room : mode ≠ .short → k = p.length + 1 →
        2 * (p.length + 1) ≤ k + p.sum ∧ 2 ≤ headSize p) :
      Shape mode (k :: p)

/-- Each remaining batch has room for at least one job -/
theorem Shape.bounds {mode p} (h : Shape mode p) :
    1 ≤ p.length ∧ p.length ≤ p.sum ∧ 1 ≤ headSize p := by
  induction h with
  | last => decide
  | more _ _ _ _ ih => simp [headSize]; omega

/-- A positive entry respects both the cap and the number of remaining saves -/
theorem width_bounds {t B l : Nat} (hb : 1 ≤ B) (hl : 1 ≤ l) :
    1 ≤ width t B l ∧ width t B l ≤ l ∧ width t B l ≤ B := by
  unfold width
  split <;> first | omega | (split <;> first | omega | (split <;> omega))

theorem room_total {t B l : Nat} (hl : 4 ≤ l) (hb : l ≤ B) :
    2 * l ≤ total t B l := by
  induction l with
  | zero => omega
  | succ l ih =>
    by_cases e : l = 3
    · subst l; simp [total, width]; split <;> omega
    · have := ih (by omega) (by omega)
      rw [total]
      have w : width t B (l + 1) = l + 1 := by
        unfold width
        split <;> first | omega | (split <;> first | omega | (split <;> omega))
      omega

theorem room_step {t B l k : Nat} (hl : 1 ≤ l) (hk : k ≤ width t B (l + 1))
    (ht : t ≠ 2) (e : k = l + 1) :
    2 * (l + 1) ≤ k + total t B l ∧ 2 ≤ width t B l := by
  have hl' : 4 ≤ l + 1 ∧ l + 1 ≤ B ∧ k = width t B (l + 1) := by
    unfold width at *
    rw [ite_eq_right ht] at *
    by_cases h2 : l + 1 = 2
    · simp [h2] at hk; omega
    by_cases h3 : l + 1 = 3
    · simp [h3] at hk; omega
    simp only [ite_eq_right h2, ite_eq_right h3] at *; omega
  have r := room_total (t := t) hl'.1 hl'.2.1
  rw [total] at r
  constructor
  · omega
  · unfold width; rw [ite_eq_right ht]; split <;> first | omega | (split <;> omega)

/-- Length, size and order of the proposed plan -/
theorem layout {t B l : Nat} (hb : 1 ≤ B) :
    Legal B (batches t B l) ∧ (batches t B l).length = l ∧
      (batches t B l).sum = total t B l ∧ headSize (batches t B l) = width t B l := by
  induction l with
  | zero => simp [Legal, batches, total, headSize, width]
  | succ l ih =>
    have w := width_bounds (t := t) (l := l + 1) hb (by omega)
    rw [batches]
    refine ⟨?_, by simp [ih.2.1], by simp [ih.2.2.1, total, Nat.add_comm], rfl⟩
    intro j hj
    rcases mem_cons.mp hj with rfl | mem
    · exact ⟨w.1, w.2.2⟩
    · exact ih.1 j mem

/-- The first batch may be shortened to any positive size -/
theorem front {t B : Nat} (hb : 1 ≤ B) (l k : Nat)
    (pos : 1 ≤ k) (bound : k ≤ width t B (l + 1)) :
    Shape (regime t) (k :: batches t B l) := by
  induction l generalizing k with
  | zero =>
    have := (width_bounds (t := t) hb (l := 0 + 1) (by decide)).2.1
    rw [show k = 1 by omega]
    exact .last
  | succ l ih =>
    have prev := width_bounds (t := t) (l := l + 1) hb (by omega)
    have wk := width_bounds (t := t) (l := l + 1 + 1) hb (by omega)
    obtain ⟨_, len, sum, head⟩ := layout (t := t) (l := l + 1) hb
    refine .more (ih _ prev.1 (Nat.le_refl _)) pos ?_ ?_
    · rw [len]; omega
    · rw [len, sum, head]
      intro ne
      exact room_step (by omega) bound (by intro e; simp [regime, e] at ne)

/-- Every positive smaller instance has a fixed schedule with no dummy jobs -/
theorem schedule {t B L n : Nat} (hb : 1 ≤ B) (hn : 0 < n) (h : n ≤ total t B L) :
    ∃ p, Shape (regime t) p ∧ Legal B p ∧ p.length ≤ L ∧ p.sum = n := by
  induction L with
  | zero => simp [total] at h; omega
  | succ l ih =>
    by_cases e : n ≤ total t B l
    · obtain ⟨p, s, g, len, sum⟩ := ih e
      exact ⟨p, s, g, by omega, sum⟩
    · rw [total] at h
      obtain ⟨leg, len, sum, _⟩ := layout (t := t) (l := l) hb
      have w := width_bounds (t := t) (l := l + 1) hb (by omega)
      refine ⟨_, front (t := t) hb l (n - total t B l) (by omega) (by omega),
        ?_, by simp [len], by rw [sum_cons, sum]; omega⟩
      intro j hj
      rcases mem_cons.mp hj with rfl | mem
      · omega
      · exact leg j mem

/-- Singleton batches satisfy the general policy conditions at any interruption budget -/
theorem singletons {n : Nat} (hn : 0 < n) : Shape .general (replicate n 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => exact .last
    | succ n =>
      rw [replicate_succ]
      exact .more (ih (by omega)) (by decide) (by omega) (by simp)

/-! ## Adaptive membership by score -/

/-- For each job with balance `a`, the score `s` bounds `2a − f` from below -/
def Floor (f s : Nat) (xs : List Nat) : Prop := ∀ a ∈ xs, f + s ≤ 2 * a

/-- Groups with a common lower bound can be combined -/
theorem Floor.join {f s xs ys} (h : Floor f s xs) (g : Floor f s ys) :
    Floor f s (xs ++ ys) := by
  intro a ha
  exact (mem_append.mp ha).elim (h a) (g a)

/-- Waiting through an interruption gains one point before rounding -/
theorem Floor.wait {f s r xs} (h : Floor (f + 1) s xs) (hr : r ≤ s + 1) :
    Floor f r xs := by
  intro a ha
  have := h a ha
  omega

/-- Positive scores rule out fallback on a save -/
theorem Floor.free {f s xs} (h : Floor f s xs) (hs : 0 < s) : mass emptyCost xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha := h a (by simp)
    have tail : Floor f s xs := fun b hb => h b (mem_cons_of_mem a hb)
    simp [ih tail, emptyCost, show a ≠ 0 by omega]

/-- A crash retains every unfinished job -/
theorem Loss.length {xs ys} (h : Loss xs ys) : ys.length = xs.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => simp [ih]

/-- Split the adversary response along the two selected score groups -/
theorem Loss.cut {xs ys zs} (h : Loss (xs ++ ys) zs) :
    ∃ u v, zs = u ++ v ∧ Loss xs u ∧ Loss ys v := by
  induction xs generalizing zs with
  | nil => exact ⟨[], zs, rfl, .nil, h⟩
  | cons a xs ih =>
    cases h with
    | @cons _ b _ bs le ge h =>
      obtain ⟨u, v, rfl, hu, hv⟩ := ih h
      exact ⟨b :: u, v, rfl, .cons le ge hu, hv⟩

/-- The worst loss decreases the certified score by at most one -/
theorem Loss.lower {f s xs ys} (h : Loss xs ys) (b : Floor (f + 1) (s + 1) xs) :
    Floor f s ys := by
  induction h with
  | nil => simp [Floor]
  | @cons a c xs ys _ _ _ ih =>
    intro d hd
    rcases mem_cons.mp hd with rfl | hd
    · have := b a (by simp); omega
    · exact ih (fun i hi => b i (mem_cons_of_mem a hi)) d hd

theorem weave (a b c d : List Nat) :
    ((a ++ b) ++ (c ++ d)).Perm ((a ++ c) ++ (b ++ d)) := by
  have p := ((perm_append_comm (l₁ := b) (l₂ := c)).append_right d).append_left a
  simpa only [append_assoc] using p

theorem pick {f r s xs ys} (hx : Floor f r xs) (hy : Floor f s ys)
    (i j : Nat) (hi : i ≤ xs.length) (hj : j ≤ ys.length) :
    ∃ a b c d : List Nat, (xs ++ ys).Perm ((a ++ c) ++ (b ++ d)) ∧
      Floor f r a ∧ Floor f r b ∧ Floor f s c ∧ Floor f s d ∧
      a.length = i ∧ b.length + i = xs.length ∧
      c.length = j ∧ d.length + j = ys.length := by
  refine ⟨xs.take i, xs.drop i, ys.take j, ys.drop j, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [take_append_drop] using weave (xs.take i) (xs.drop i) (ys.take j) (ys.drop j)
  · exact fun _ h => hx _ (mem_of_mem_take h)
  · exact fun _ h => hx _ (mem_of_mem_drop h)
  · exact fun _ h => hy _ (mem_of_mem_take h)
  · exact fun _ h => hy _ (mem_of_mem_drop h)
  all_goals simp only [length_take, length_drop]; omega

/-- The classes are score certificates and need not be exact remaining balances -/
inductive Ready (mode : Regime) (l k f : Nat) (xs : List Nat) : Prop
  | even {z p q : List Nat}
      (order : xs.Perm (z ++ (p ++ q)))
      (zero : Floor f 0 z) (two : Floor f 2 p) (four : Floor f 4 q)
      (unique : z.length ≤ 1)
      (thin : z.length = 1 → f > 0 → mode ≠ .short ∧ p.length + 2 ≤ l + k)
      (early : mode = .short → f ≤ 2) : Ready mode l k f xs
  | odd {a b : List Nat}
      (order : xs.Perm (a ++ b))
      (one : Floor f 1 a) (three : Floor f 3 b)
      (few : a.length ≤ l)
      (late : mode = .short → f ≤ 1) : Ready mode l k f xs

/-- A selection safe on both branches, including every partial loss -/
def Move (mode : Regime) (l k j f : Nat) (xs : List Nat) : Prop :=
  ∃ batch rest : List Nat, xs.Perm (batch ++ rest) ∧ batch.length = k ∧
    mass emptyCost batch = 0 ∧ Ready mode (l - 1) j f rest ∧
    ∀ g, f = g + 1 → ∀ ys, Loss batch ys → Ready mode l k g (ys ++ rest)

theorem odd_move {mode : Regime} {l k j f : Nat} {xs a b : List Nat}
    (order : xs.Perm (a ++ b)) (one : Floor f 1 a) (three : Floor f 3 b)
    (few : a.length ≤ l) (late : mode = .short → f ≤ 1)
    (pos : 1 ≤ k) (big : 2 ≤ l) (space : l + k ≤ xs.length + 1) :
    Move mode l k j f xs := by
  have len := order.length_eq
  rw [length_append] at len
  let i := min 1 a.length
  obtain ⟨u, v, w, y, perm, hu, hv, hw, hy, lu, lv, lw, _⟩ :=
    pick one three i (k - i) (by unfold i; omega)
      (by by_cases h : a.length = 0
          · simp [i, h]; omega
          · rw [show i = 1 by unfold i; omega]; omega)
  unfold i at lu lv lw
  refine ⟨u ++ w, v ++ y, order.trans perm, by rw [length_append]; omega,
    by rw [mass_append, hu.free (by decide), hw.free (by decide)],
    .odd .rfl hv hy (by omega) late, ?_⟩
  intro g e zs loss
  subst f
  obtain ⟨u', w', rfl, du, dw⟩ := loss.cut
  refine .even (z := u') (p := w' ++ v) (q := y) (by simp [append_assoc])
    (du.lower hu) ((dw.lower hw).join (hv.wait (by decide))) (hy.wait (by decide))
    (by rw [du.length]; omega) ?_ (by intro h; have := late h; omega)
  rw [du.length, length_append, dw.length]
  intro e hg
  exact ⟨fun h => by have := late h; omega, by omega⟩

theorem even_move {mode : Regime} {l k j f : Nat} {xs z p q : List Nat}
    (order : xs.Perm (z ++ (p ++ q)))
    (zero : Floor f 0 z) (two : Floor f 2 p) (four : Floor f 4 q)
    (unique : z.length ≤ 1)
    (thin : z.length = 1 → f > 0 → mode ≠ .short ∧ p.length + 2 ≤ l + k)
    (early : mode = .short → f ≤ 2)
    (limit : k ≤ l) (big : l ≥ 2) (next : 1 ≤ j)
    (room : mode ≠ .short → k = l → 2 * l ≤ xs.length ∧ 2 ≤ j)
    (space : l + k ≤ xs.length + 1) : Move mode l k j f xs := by
  have len := order.length_eq
  simp only [length_append] at len
  let i := if f = 0 then min k p.length else min (min k p.length) (l - z.length)
  have enough : k - i ≤ q.length := by
    unfold i
    split
    · omega
    · by_cases e : z.length = 1 ∧ k = l
      · have h := thin e.1 (by omega)
        have := room h.1 e.2
        omega
      · omega
  have ub : i ≤ p.length := by unfold i; split <;> omega
  have cap : i ≤ k := by unfold i; split <;> omega
  obtain ⟨a, b, c, d, perm, ha, hb, hc, hd, la, lb, lc, _⟩ := pick two four i (k - i) ub enough
  have split : xs.Perm ((a ++ c) ++ (z ++ (b ++ d))) := by
    have swap := weave ([] : List Nat) z (a ++ c) (b ++ d)
    exact (order.trans (perm.append_left z)).trans (by simpa using swap)
  refine ⟨a ++ c, z ++ (b ++ d), split, by rw [length_append]; omega,
    by rw [mass_append, ha.free (by decide), hc.free (by decide)],
    .even .rfl zero hb hd unique ?_ early, ?_⟩
  · intro ez hf
    have h := thin ez hf
    refine ⟨h.1, ?_⟩
    unfold i at lb
    rw [ite_eq_right (by omega)] at lb
    by_cases ek : k = l
    · have := room h.1 ek
      omega
    · omega
  · intro g e ys loss
    subst f
    obtain ⟨a', c', rfl, da, dc⟩ := loss.cut
    refine .odd (weave a' c' z (b ++ d))
      ((da.lower ha).join (zero.wait (by decide)))
      ((dc.lower hc).join ((hb.wait (by decide)).join (hd.wait (by decide)))) ?_
      (by intro h; have := early h; omega)
    rw [length_append, da.length, la]
    unfold i
    rw [ite_eq_right (by omega)]
    omega

theorem last_job {xs : List Nat} (f : Nat) (h : xs.length = 1) :
    Win [1] f 1 xs := by
  have cost : mass emptyCost xs ≤ 1 := by
    match xs with
    | [a] => simp [emptyCost]; split <;> omega
    | [] | _ :: _ :: _ => simp at h
  refine .step (batch := xs) (rest := []) (credit := 1 - mass emptyCost xs)
    (by simp) h (by omega) .done ?_
  intro g e ys loss
  exact last_job g (by rw [append_nil, loss.length, h])
termination_by f
decreasing_by omega

/-- A score certificate yields a winning strategy for the actual balances -/
theorem policy {mode plan f xs} (shape : Shape mode plan) (len : xs.length = plan.sum)
    (ready : Ready mode plan.length (headSize plan) f xs) : Win plan f 1 xs := by
  cases shape with
  | last => exact last_job _ (by simpa using len)
  | @more k p tail pos limit room =>
    have bounds := tail.bounds
    rw [sum_cons] at len
    rw [length_cons, show headSize (k :: p) = k by rfl] at ready
    have move : Move mode (p.length + 1) k (headSize p) f xs := by
      cases ready with
      | even order z a b unique thin early =>
        exact even_move order z a b unique thin early limit (by omega) bounds.2.2
          (by rw [len]; exact room) (by omega)
      | odd order a b few late =>
        exact odd_move order a b few late pos (by omega) (by omega)
    obtain ⟨batch, rest, split, size, free, save, retry⟩ := move
    have sum := split.length_eq
    rw [length_append] at sum
    rw [Nat.add_sub_cancel] at save
    refine .step split size (credit := 1) (by omega) (policy tail (by omega) save) ?_
    intro g e ys loss
    exact policy (.more tail pos limit room)
      (by rw [length_append, loss.length, sum_cons]; omega) (retry _ e ys loss)
termination_by f + plan.length
decreasing_by all_goals subst plan; simp only [length_cons]; omega

/-! ## Exact capacities -/

theorem zero_jobs (t L B F : Nat) : Feasible t L B F 0 :=
  ⟨[], by simp, by simp [Legal], .done⟩

theorem initial {t n l k : Nat} (ht : 2 ≤ t) :
    Ready (regime t) l k (2 * t - 2) (replicate n t) := by
  refine .even (z := []) (p := replicate n t) (q := []) (by simp) (by simp [Floor])
    ?_ (by simp [Floor]) (by simp) (by simp) ?_
  · intro a mem
    have := (mem_replicate.mp mem).2
    omega
  · unfold regime
    split <;> first | omega | simp

/-- For `t ≥ 2` and positive cap, the reverse plan wins at capacity with `2t − 2` interruptions -/
public theorem full_schedule {t B L : Nat} (ht : 2 ≤ t) (hb : 1 ≤ B) :
    Legal B (batches t B L) ∧ (batches t B L).length = L ∧
      Win (batches t B L) (2 * t - 2) 1 (replicate (total t B L) t) := by
  obtain ⟨legal, len, sum, _⟩ := layout (t := t) (l := L) hb
  refine ⟨legal, len, ?_⟩
  cases L with
  | zero => exact .done
  | succ l =>
    have w := width_bounds (t := t) (l := l + 1) hb (by omega)
    have shape : Shape (regime t) (batches t B (l + 1)) := front hb l _ w.1 (Nat.le_refl _)
    exact policy shape (by simp [sum]) (initial ht)

/-- For `t ≥ 2` and positive cap, the sum of capped widths is necessary and sufficient at
`2t − 2` interruptions. For `t = 2` each width is the smaller of the cap and the saves left -/
public theorem exact_capacity {t B L n : Nat} (ht : 2 ≤ t) (hb : 1 ≤ B) :
    Feasible t L B (2 * t - 2) n ↔ n ≤ total t B L := by
  refine ⟨upper ht hb, fun h => ?_⟩
  by_cases hn : n = 0
  · subst n; exact zero_jobs ..
  obtain ⟨p, shape, legal, len, sum⟩ := schedule hb (by omega) h
  exact ⟨p, len, legal, policy shape (by simp [sum]) (initial ht)⟩

/-- For `t ≥ 1` and positive cap, singletons are optimal at `2t − 1` interruptions -/
public theorem exact_drop {t B L n : Nat} (ht : 1 ≤ t) (hb : 1 ≤ B) :
    Feasible t L B (2 * t - 1) n ↔ n ≤ L := by
  refine ⟨drop_upper, fun h => ?_⟩
  by_cases hn : n = 0
  · subst n; exact zero_jobs ..
  refine ⟨replicate n 1, by simpa using h, ?_,
    policy (singletons (by omega)) (by simp [sum_replicate_nat]) ?_⟩
  · intro k mem
    rw [(mem_replicate.mp mem).2]
    exact ⟨by decide, hb⟩
  · refine .odd (a := replicate n t) (b := []) (by simp) ?_ (by simp [Floor])
      (by simp) (by simp)
    intro a mem
    have := (mem_replicate.mp mem).2
    omega

theorem doubled {t B L : Nat} (hb : L ≤ B) :
    2 * total t B L + (if t = 2 then 0 else if L ≤ 1 then 0 else if L = 2 then 2 else 4)
      = L * (L + 1) := by
  induction L with
  | zero => simp [total]
  | succ l ih =>
    have prev := ih (by omega)
    rw [total, Nat.mul_add 2, Nat.succ_mul l (l + 1 + 1), Nat.mul_succ l (l + 1)]
    unfold width
    by_cases e : t = 2
    · simp only [ite_eq_left e] at prev ⊢; omega
    · simp only [ite_eq_right e] at prev ⊢
      match l with
      | 0 | 1 | 2 => simp at prev ⊢; omega
      | r + 3 =>
        simp (disch := omega) only [ite_eq_right] at prev ⊢
        omega

/-- With `t ≥ 3`, `L ≥ 3` and `B ≥ L`, the capacity at `2t − 2` is two below the triangular number -/
public theorem uncapped {t B L n : Nat} (ht : 3 ≤ t) (hl : 3 ≤ L) (hb : L ≤ B) :
    Feasible t L B (2 * t - 2) n ↔ n ≤ L * (L + 1) / 2 - 2 := by
  rw [exact_capacity (by omega) (by omega)]
  have h := doubled (t := t) hb
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at h
  omega

/-- With two attempts, two interruptions and `B ≥ max 1 L`, capacity is the triangular number -/
public theorem two_attempts {B L n : Nat} (hb : L ≤ B) (pos : 1 ≤ B) :
    Feasible 2 L B 2 n ↔ n ≤ L * (L + 1) / 2 := by
  rw [exact_capacity (t := 2) (by decide) pos]
  have h := doubled (t := 2) hb
  rw [ite_eq_left rfl] at h
  omega

/-- Feasibility at the limit and failure one job above it for both budgets -/
public theorem threshold_examples :
    Boundary 3 100 100 4 5048 ∧ Boundary 3 100 10 4 953 ∧
    Boundary 3 100 100 5 100 ∧ Boundary 3 100 10 5 100 ∧
    Boundary 11 10 10 20 53 ∧ Boundary 2 10 10 2 55 ∧
    Boundary 3 3 3 4 4 ∧ Boundary 3 2 2 4 2 ∧ Boundary 3 10 1 4 10 := by
  have quadratic (t L B n : Nat) (ht : 2 ≤ t) (hb : 1 ≤ B) (e : total t B L = n) :
      Boundary t L B (2 * t - 2) n := by
    unfold Boundary
    rw [exact_capacity ht hb, exact_capacity ht hb, e]
    omega
  have drop (B : Nat) (hb : 1 ≤ B) : Boundary 3 100 B (2 * 3 - 1) 100 := by
    unfold Boundary
    rw [exact_drop (by decide) hb, exact_drop (by decide) hb]
    decide
  exact ⟨quadratic 3 100 100 5048 (by decide) (by decide) (by decide),
    quadratic 3 100 10 953 (by decide) (by decide) (by decide),
    drop 100 (by decide), drop 10 (by decide),
    quadratic 11 10 10 53 (by decide) (by decide) (by decide),
    quadratic 2 10 10 55 (by decide) (by decide) (by decide),
    quadratic 3 3 3 4 (by decide) (by decide) (by decide),
    quadratic 3 2 2 2 (by decide) (by decide) (by decide),
    quadratic 3 10 1 10 (by decide) (by decide) (by decide)⟩

end SaveCapacity
