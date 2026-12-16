module
public import RhoFloor.Frontier.Track117Joint

@[expose] public section
noncomputable section
namespace RhoFloor.Track120
open Finset
open scoped Classical
variable {X : Type} [Fintype X]

def Top (q : X → ℝ) (s : Finset X) := ∀ x ∈ s, ∀ y ∉ s, q y ≤ q x

omit [Fintype X] in
theorem top_sum (q : X → ℝ) (s t : Finset X) (same : s.card = t.card) (h : Top q s) :
    ∑ i ∈ t, q i ≤ ∑ i ∈ s, q i := by
  by_cases e : s = t
  · rw [e]
  have ne : (s \ t).Nonempty := sdiff_nonempty.mpr (fun sub => e (eq_of_subset_of_card_le sub same.ge))
  obtain ⟨i,hi,lo⟩ := exists_min_image _ q ne
  have le := sum_le_card_nsmul (t \ s) q (q i) (fun j hj =>
    h i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).2)
  rw [card_sdiff_comm same.symm,← sum_const] at le
  have u := le.trans (sum_le_sum lo)
  have a := sum_sdiff (f := q) (show s ∩ t ⊆ s from inter_subset_left)
  have b := sum_sdiff (f := q) (show t ∩ s ⊆ t from inter_subset_left)
  simp only [sdiff_inter_self_left] at a b
  rw [inter_comm t s] at b
  linarith

omit [Fintype X] in
theorem order_stat (w q : X → ℝ) (s t : Finset X) (same : s.card = t.card)
    (top : Top q s) (x : X) (hx : x ∈ s) (a ε : ℝ) (lower : ∀ i ∈ t, a ≤ w i)
    (err : ∀ i, w i ≤ q i + ε) : a ≤ q x + ε := by
  by_cases sub : t ⊆ s
  · have eq := eq_of_subset_of_card_le sub same.le
    subst t
    exact (lower x hx).trans (err x)
  obtain ⟨y,hy,hys⟩ := not_subset.mp sub
  linarith [top x hx y hys,lower y hy,err y]

def Pass (q : X → ℝ) (L : ℝ) (B : ℕ) (s : Finset X) :=
  s.Nonempty ∧ s.card ≤ B ∧ ∀ i ∈ s, L/2 ≤ q i ∧ 1 - ∑ j ∈ s, q j ≤ q i/2

def First (q : X → ℝ) (L : ℝ) (B : ℕ) (s : Finset X) :=
  Pass q L B s ∧ ∀ t ⊂ s, ¬Pass q L B t

theorem strict_gap (q : X → ℝ) (nn : ∀ i, 0 ≤ q i) (L : ℝ) (pos : 0 < L)
    (mass : ∑ i, q i ≤ 1+L/16) {B : ℕ} {s : Finset X}
    (ok : Pass q L B s) (x : X) (hx : x ∈ s) (y : X) (hy : y ∉ s) : q y < q x := by
  have h := single_le_sum (f := q) (fun i _ => nn i)
    (show y ∈ univ \ s from mem_sdiff.mpr ⟨mem_univ _,hy⟩)
  have e := sum_sdiff (f := q) (subset_univ s)
  obtain ⟨l,r⟩ := ok.2.2 x hx
  linarith

theorem first_passage (q : X → ℝ) (nn : ∀ i, 0 ≤ q i) (L : ℝ) (pos : 0 < L)
    (mass : ∑ i, q i ≤ 1+L/16) (B : ℕ) (existsPass : ∃ s, Pass q L B s) :
    ∃! s, First q L B s := by
  obtain ⟨s,hs⟩ := existsPass
  let family := univ.filter (Pass q L B)
  obtain ⟨t,ht,least⟩ := exists_min_image family card ⟨s,mem_filter.mpr ⟨mem_univ _,hs⟩⟩
  have ok := (mem_filter.mp ht).2
  refine ⟨t,⟨ok,fun u sub h => (card_lt_card sub).not_ge
    (least u (mem_filter.mpr ⟨mem_univ _,h⟩))⟩,fun u hu => ?_⟩
  have tu : t ⊆ u := by
    by_contra notsub
    obtain ⟨x,hx,nx⟩ := not_subset.mp notsub
    have n : ¬u ⊆ t := fun sub => (card_lt_card (show u ⊂ t from ⟨sub,notsub⟩)).not_ge
      (least u (mem_filter.mpr ⟨mem_univ _,hu.1⟩))
    obtain ⟨y,hy,ny⟩ := not_subset.mp n
    exact (strict_gap q nn L pos mass ok x hx y ny).not_ge
      (strict_gap q nn L pos mass hu.1 y hy x nx).le
  exact Subset.antisymm (by by_contra bad; exact hu.2 t ⟨tu,bad⟩ ok) tu

omit [Fintype X] in
theorem estimate_sum (w q : X → ℝ) (ε : ℝ) (h : ∀ i, w i ≤ q i+ε) (s : Finset X) :
    ∑ i ∈ s, w i ≤ (∑ i ∈ s, q i) + s.card*ε := by
  simpa [sum_add_distrib] using sum_le_sum (s := s) (fun i _ => h i)

-- A lower bound at the i-th position is δ i. Each failed test leaves
-- enough mass to select one more maximum. T is the true heavy prefix.
theorem passage_exists (w q : X → ℝ) (nn : ∀ i, 0 ≤ q i) (L ε : ℝ)
    (pos : 0 < L) (ep : 0 ≤ ε) (err : ∀ i, w i ≤ q i + ε)
    (budget : Fintype.card X * ε ≤ L/16) (mass : 1-L/16 ≤ ∑ i, q i)
    (T : Finset X) (nonempty : T.Nonempty)
    (tail : ∀ i ∈ T, 1 - ∑ j ∈ T, w j ≤ w i/8)
    (B : ℕ) (bound : T.card ≤ B) (δ : ℕ → ℝ) (start : δ 0 = 1)
    (floor : ∀ i ≤ B, L ≤ δ i)
    (step : ∀ i < B, Fintype.card X * δ (i+1) ≤ δ i/4) :
    ∃ s, Pass q L B s := by
  by_contra! fail
  have l := floor 0 (Nat.zero_le _)
  rw [start] at l
  have small : ε ≤ L/16 := by
    have one : (1:ℝ) ≤ Fintype.card X := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (ne_of_gt (nonempty.card_pos.trans_le (card_le_univ T)))
    nlinarith
  have build (i : ℕ) (hi : i ≤ T.card) :
      ∃ s : Finset X, s.card = i ∧ Top q s ∧ ∀ j ∈ s, δ i ≤ q j := by
    induction i with
    | zero => exact ⟨∅,by simp,by simp [Top],by simp⟩
    | succ i ih =>
      obtain ⟨s,sz,top,heavy⟩ := ih (by omega)
      have fl := floor i (by omega)
      have rem : δ i/4 < ∑ j ∈ univ \ s, q j := by
        have add := sum_sdiff (f := q) (subset_univ s)
        by_cases emp : s = ∅
        · subst s; simp at sz; subst i; simp [start]; linarith
        have missing : ¬∀ j ∈ s, 1 - ∑ k ∈ s, q k ≤ q j/2 :=
          fun h => fail s ⟨nonempty_iff_ne_empty.mpr emp,by omega,fun j hj =>
            ⟨by linarith [heavy j hj],h j hj⟩⟩
        push Not at missing
        obtain ⟨j,hj,bad⟩ := missing
        linarith [heavy j hj]
      have ne : (univ \ s).Nonempty := by
        apply nonempty_iff_ne_empty.mpr
        intro eq; rw [eq,sum_empty] at rem; linarith
      obtain ⟨x,hx,mx⟩ := exists_max_image _ q ne
      have nx := (mem_sdiff.mp hx).2
      have upper := sum_le_card_nsmul _ _ _ mx
      rw [nsmul_eq_mul] at upper
      have le : ((univ \ s).card:ℝ) ≤ Fintype.card X := by exact_mod_cast card_le_univ (univ \ s)
      have next : δ (i+1) ≤ q x := by
        by_contra! bad
        nlinarith [step i (by omega),nn x,Nat.cast_nonneg (α := ℝ) (Fintype.card X)]
      refine ⟨insert x s,by rw [card_insert_of_notMem nx,sz],?_,?_⟩
      · intro j hj y hy
        simp only [mem_insert,not_or] at hy
        rcases mem_insert.mp hj with rfl|h
        · exact mx y (mem_sdiff.mpr ⟨mem_univ _,hy.2⟩)
        exact top j h y hy.2
      intro j hj
      rcases mem_insert.mp hj with rfl|h
      · exact next
      exact next.trans (top j h x nx)
  obtain ⟨s,sz,top,heavy⟩ := build T.card le_rfl
  obtain ⟨x,hx,minimal⟩ := exists_min_image _ w nonempty
  have e := estimate_sum w q ε err T
  have low := top_sum q s T sz top
  have size : (T.card:ℝ) ≤ Fintype.card X := by exact_mod_cast card_le_univ T
  apply fail s
  refine ⟨card_pos.mp (sz.symm ▸ nonempty.card_pos),sz.le.trans bound,fun i hi => ?_⟩
  have h := (floor T.card bound).trans (heavy i hi)
  have stat := order_stat w q s T sz top i hi (w x) ε minimal err
  constructor <;> nlinarith [tail x hx]

def scale (h i : ℕ) : ℝ := (1/2:ℝ)^((h+5)*i)

theorem exact_selection (w q : X → ℝ) (h B : ℕ) (size : Fintype.card X ≤ 2^h)
    (unit : ∑ i, w i = 1) (nn : ∀ i, 0 ≤ q i)
    (approx : ∀ i, |w i - q i| ≤ scale h B / 2^(h+10))
    (T : Finset X) (ne : T.Nonempty) (bound : T.card ≤ B)
    (tail : ∀ i ∈ T, 1 - ∑ j ∈ T, w j ≤ w i/8) :
    ∃! s, First q (scale h B) B s := by
  let L := scale h B
  let ε := L / 2^(h+10)
  have pos : 0 < L := by unfold L scale; positivity
  have ep : 0 ≤ ε := by unfold ε; positivity
  have sz : (Fintype.card X:ℝ) ≤ 2^h := by exact_mod_cast size
  have budget : Fintype.card X * ε ≤ L/16 := by
    apply (mul_le_mul_of_nonneg_right sz ep).trans
    unfold ε
    rw [pow_add]
    field_simp
    norm_num
  have lo (i) : w i ≤ q i + ε := by linarith [(abs_le.mp (approx i)).2]
  have hi (i) : q i ≤ w i + ε := by linarith [(abs_le.mp (approx i)).1]
  have lower := estimate_sum w q ε lo univ
  have upper := estimate_sum q w ε hi univ
  rw [card_univ,unit] at lower upper
  apply first_passage q nn _ pos (by linarith)
  refine passage_exists w q nn L ε pos ep lo budget (by linarith) T ne tail B bound
    (scale h) (by simp [scale]) ?_ ?_
  · intro i hi
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_le_mul_left _ hi)
  intro i _
  apply (mul_le_mul_of_nonneg_right sz (show 0 ≤ scale h (i+1) by unfold scale; positivity)).trans
  unfold scale
  rw [Nat.mul_succ,pow_add,pow_add (1/2:ℝ) h,one_div,inv_pow,inv_pow,inv_pow]
  field_simp
  norm_num

theorem polynomial_ambiguity (w q : X → ℝ) (h B : ℕ) (size : Fintype.card X ≤ 2^h)
    (unit : ∑ i, w i = 1) (positive : ∀ i, 0 < w i) (nn : ∀ i, 0 ≤ q i)
    (approx : ∀ i, |w i - q i| ≤ scale h B / 2^(h+10)) (amb : Fintype.card X ≤ B) :
    ∃! s, First q (scale h B) B s := by
  have ne : (univ : Finset X).Nonempty := by
    by_contra! e
    rw [e,sum_empty] at unit
    norm_num at unit
  exact exact_selection w q h B size unit nn approx univ ne (by simpa using amb)
    (fun i _ => by rw [unit,sub_self]; exact div_nonneg (positive i).le (by norm_num))

theorem unit_count (cert : X → Prop) (yes : ∃! x, cert x) :
    (∑ x, if cert x then 1 else 0 : ℕ) = 1 := by
  obtain ⟨x,h,u⟩ := yes
  have eq (y) : cert y ↔ y = x := ⟨fun v => u y v,fun e => e.symm ▸ h⟩
  simp [eq]

theorem no_enabled (w : X → ℝ) (nn : ∀ i, 0 ≤ w i) (no : ∑ i, w i = 0) :
    ¬∃ i, 0 < w i := by
  rintro ⟨i,h⟩
  exact h.ne ((sum_eq_zero_iff_of_nonneg (fun i _ => nn i)).mp no i (mem_univ i)).symm

-- The verifier need only check earlier prefixes within its own guess.
def LocalFirst (q : X → ℝ) (L : ℝ) (B : ℕ) (s : Finset X) :=
  Pass q L B s ∧ ∀ t ⊂ s, (∀ i ∈ t, ∀ j ∈ s, j ∉ t → q j ≤ q i) → ¬Pass q L B t

theorem local_first_iff (q : X → ℝ) (nn : ∀ i, 0 ≤ q i) (L : ℝ) (pos : 0 < L)
    (mass : ∑ i, q i ≤ 1+L/16) (B : ℕ) (s : Finset X) :
    LocalFirst q L B s ↔ First q L B s := by
  constructor
  · rintro ⟨ok,h⟩
    refine ⟨ok,fun t sub e => h t sub ?_ e⟩
    exact fun i hi j _ hj => (strict_gap q nn L pos mass e i hi j hj).le
  exact fun h => ⟨h.1,fun t sub _ => h.2 t sub⟩

theorem ambiguity_unit (w q : X → ℝ) (h B : ℕ) (size : Fintype.card X ≤ 2^h)
    (unit : ∑ i, w i = 1) (positive : ∀ i, 0 < w i) (nn : ∀ i, 0 ≤ q i)
    (approx : ∀ i, |w i - q i| ≤ scale h B / 2^(h+10)) (amb : Fintype.card X ≤ B) :
    (∑ s : Finset X, if LocalFirst q (scale h B) B s then 1 else 0 : ℕ) = 1 := by
  apply unit_count
  have e := polynomial_ambiguity w q h B size unit positive nn approx amb
  have pos : 0 < scale h B := by unfold scale; positivity
  have mass : ∑ i, q i ≤ 1 + scale h B/16 := by
    have le := estimate_sum q w (scale h B / 2^(h+10))
      (fun i => by linarith [(abs_le.mp (approx i)).1]) univ
    rw [unit,card_univ] at le
    apply le.trans
    apply add_le_add_right
    apply (mul_le_mul_of_nonneg_right (show (Fintype.card X:ℝ) ≤ 2^h by exact_mod_cast size)
      (by positivity : 0 ≤ scale h B / 2^(h+10))).trans
    rw [pow_add]
    field_simp
    norm_num
  simpa only [local_first_iff q nn _ pos mass] using e

end RhoFloor.Track120
