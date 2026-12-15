module
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RhoFloor.Track92
open Module Submodule
theorem eleven_prime : Fact (Nat.Prime 11) := ⟨by decide⟩
attribute [local instance] eleven_prime

abbrev Pad := ZMod 11

def step (honest : Bool) (i : ℕ) : Pad := if honest && (i % 8 == 7) then 4 else 1

def slope (t : Bool) (i n : ℕ) := ((List.range n).map fun k => step t (i+k)).sum

def padValue (t : Bool) (i n : ℕ) (x y : Pad) := y + slope t i n * x

def column (t : Bool) (i : Fin 8) (j : Fin 5) : Pad × Pad :=
  if j.val = 0 then (1,0) else (slope t i.val (j.val-1),1)

theorem pad_adjacent (t : Bool) (i n : ℕ) (x y : Pad) :
    padValue t i (n+1) x y = padValue t i n x y + step t (i+n) * x ∧
    (padValue t i (n+1) x y - padValue t i n x y) / step t (i+n) = x := by
  have nz : step t (i+n) ≠ 0 := by unfold step; split <;> decide
  have e : padValue t i (n+1) x y = padValue t i n x y + step t (i+n) * x := by
    simp [padValue,slope,List.range_succ,add_mul,add_assoc]
  exact ⟨e,by rw [e,add_sub_cancel_left,mul_div_cancel_left₀ _ nz]⟩

theorem distinct_columns : ∀ t : Bool, ∀ i : Fin 8,
    (∀ j : Fin 5, column t i j ≠ 0) ∧
    ∀ j k : Fin 5, j ≠ k →
      (column t i j).1 * (column t i k).2 ≠ (column t i j).2 * (column t i k).1 := by
  decide +kernel

theorem window_rank (t : Bool) (i : Fin 8) (s : Finset (Fin 5)) :
    finrank Pad ↥(span Pad (column t i '' (s : Set (Fin 5)))) = min 2 s.card := by
  by_cases z : s = ∅
  · subst s; simp
  by_cases h : s.card = 1
  · obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp h
    rw [Finset.coe_singleton,Set.image_singleton,finrank_span_singleton ((distinct_columns t i).1 a)]
    simp
  have hs := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr z)
  obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp (show 1 < s.card by omega)
  let V := span Pad (column t i '' (s : Set (Fin 5)))
  have sub : Pad ∙ column t i a < V := by
    refine lt_of_le_not_ge ((span_singleton_le_iff_mem _ _).mpr
      (subset_span (Set.mem_image_of_mem _ ha))) ?_
    intro bad
    have mem : column t i b ∈ V := subset_span (Set.mem_image_of_mem _ hb)
    obtain ⟨c,hc⟩ := mem_span_singleton.mp (bad mem)
    apply (distinct_columns t i).2 a b ne
    rw [← hc]
    simp; ring
  have lt := finrank_lt_finrank_of_lt sub
  rw [finrank_span_singleton ((distinct_columns t i).1 a)] at lt
  have hi := V.finrank_le
  rw [finrank_prod,finrank_self] at hi
  change finrank Pad V = _
  omega

def distance (i j : Fin 8) := (j.val + 8 - i.val) % 8

theorem window_shift : ∀ t : Bool, ∀ i j : Fin 8, ∃ d : Pad, ∀ k : Fin 8,
    distance i k < 4 → distance j k < 4 →
      slope t i.val (distance i k) = slope t j.val (distance j k) + d := by decide +kernel

/-- A relabelling of the 121 equally likely atoms preserves x and each common pad slot. -/
theorem window_marginals (t : Bool) (i j : Fin 8) :
    ∃ e : (Pad × Pad) ≃ (Pad × Pad), ∀ p, (e p).1 = p.1 ∧
      ∀ k : Fin 8, distance i k < 4 → distance j k < 4 →
      padValue t i.val (distance i k) p.1 p.2 =
        padValue t j.val (distance j k) (e p).1 (e p).2 := by
  obtain ⟨d,hd⟩ := window_shift t i j
  let e : (Pad × Pad) ≃ (Pad × Pad) :=
    { toFun := fun p => (p.1,p.2+d*p.1)
      invFun := fun p => (p.1,p.2-d*p.1)
      left_inv := by intro p; simp
      right_inv := by intro p; simp }
  refine ⟨e,fun p => ⟨rfl,fun k hi hj => ?_⟩⟩
  simp [e,padValue,hd k hi hj]
  ring

theorem pad_loop (y : Pad) : slope false 0 8 = 8 ∧ slope true 0 8 = 0 ∧
    padValue false 0 8 1 y ≠ y ∧ (∀ x, padValue true 0 8 x y = y) := by
  have u : slope false 0 8 = 8 := by decide +kernel
  have v : slope true 0 8 = 0 := by decide +kernel
  refine ⟨u,v,?_,?_⟩
  · simpa [padValue,u] using (show (8 : Pad) ≠ 0 by decide)
  simp [padValue,v]

theorem global_pad (t : Bool) (x : Pad) :
    (∃ y : Fin 8 → Pad, ∀ i, y (i+1) = y i + step t i.val * x) ↔ t = true ∨ x = 0 := by
  constructor
  · rintro ⟨y,h⟩
    have p (i : ℕ) (hi : i ≤ 8) :
        y (Fin.ofNat 8 i) = padValue t 0 i x (y 0) := by
      induction i with
      | zero => simp [padValue,slope]
      | succ n ih =>
        have e : Fin.ofNat 8 (n+1) = Fin.ofNat 8 n + 1 := by
          apply Fin.ext
          simp [Fin.val_add,Nat.add_mod]
        have d : (Fin.ofNat 8 n).val = 0+n := by
          rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [e,h,ih (by omega),d,(pad_adjacent t 0 n x _).1]
    cases t
    · have eq : y 0 = padValue false 0 8 x (y 0) := p 8 le_rfl
      have u : slope false 0 8 = 8 := by decide +kernel
      have nz : (8 : Pad) ≠ 0 := by decide
      right
      simpa [padValue,u,mul_eq_zero,nz] using eq.symm
    exact .inl rfl
  rintro (rfl|rfl)
  · refine ⟨fun i => padValue true 0 i.val x 0,fun i => ?_⟩
    have h : ∀ i : Fin 8, slope true 0 (i+1 : Fin 8).val =
        slope true 0 i.val + step true i.val := by decide +kernel
    simp [padValue,h i,add_mul]
  exact ⟨fun _ => 0,by simp⟩

end RhoFloor.Track92
