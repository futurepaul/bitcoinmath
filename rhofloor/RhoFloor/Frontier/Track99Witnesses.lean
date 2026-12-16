module

public import RhoFloor.Frontier.Track99Potential
public import RhoFloor.Frontier.Track99Cover
public import RhoFloor.Frontier.Track99Rank
public import RhoFloor.Frontier.Track99Readout
public import RhoFloor.Frontier.Track99Tree
public import RhoFloor.Frontier.Track99Threshold
public import RhoFloor.Frontier.Track99History
public import RhoFloor.Frontier.Track99Moments
public import RhoFloor.Frontier.Track99Tensor

@[expose] public section
open Finset Module
namespace RhoFloor.Track99

/-- On three bits the coefficient of the full monomial is parity.
This two-gate AND works even after an arbitrary permutation of points. -/
theorem cubic_flat_witness :
    let V := Fin 3 → ZMod 2
    let f := fun x : V => (x 0 * x 1) * x 2
    ∀ a : Equiv.Perm V, ∑ x, f (a x) = 1 := by
  intro V f a
  rw [Fintype.sum_equiv a (fun x => f (a x)) f (fun _ => rfl)]
  have e (x : V) : f x = if x = 1 then 1 else 0 := by
    revert x
    unfold V f
    decide
  simp [e]

theorem all_flats_witness (flats : Finset (Equiv.Perm (Fin 3 → ZMod 2))) :
    let V := Fin 3 → ZMod 2
    let f := fun x : V => (x 0 * x 1) * x 2
    let degree := fun g : V → ZMod 2 => if ∑ x, g x = 0 then 2 else (3:ℕ)
    ∃ c ∈ ({2} : Finset ℕ), (c : ℝ) ≤ (1+1/10)*3 ∧
      ∀ a ∈ flats, 2*1 < degree (fun x => f (a x)) := by
  classical
  intro V f degree
  exact all_flats {2} ∅ ∅ flats (fun _ => univ.filter (fun g => degree g ≤ 2))
    id (fun _ a x => f (a x)) degree 3 1 (Fintype.card (V → ZMod 2)) 0 (1/10)
    (by simp; norm_num) (by simp)
    (fun _ _ => (card_filter_le _ _).trans (by simp)) (by
      intro a _ y hy
      have ne : (fun x => f (a x)) ≠ y := by
        intro h
        subst y
        have := (mem_filter.mp hy).2
        have e : (∑ x, f (a x)) = 1 := cubic_flat_witness a
        unfold degree at this
        split at this
        · rename_i eq
          exact one_ne_zero (e.symm.trans eq)
        · omega
      simp
      exact ne) (by simp)

theorem seeding_growth_witness :
    let P : Finset (Finset ℕ) := {{0,1}}
    let U : Finset (Finset ℕ) := {{0,1,2,3}}
    P.card * 2 ≤ 4 * (2*1+2).choose 2 * U.card ∧
      1^2 ≤ 2^(4*1) * finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (ZMod 2)) := by
  intro P U
  let Q := fun _ : Finset ℕ => ({{2,3}} : Finset (Finset ℕ))
  have h := growth_example
  refine ⟨pivot_growth P P U Q 1 2 1 (by simp [P]) (by decide)
    (by simp [Q]) h.1 h.2.1,?_⟩
  let R : Submodule (ZMod 2) (ZMod 2) := ⊤
  let row : U → R := fun _ => ⟨1,Submodule.mem_top⟩
  apply restricted_products (R := R) P U Q 1 1 (by simp [P]) (by simp [Q])
    (fun p hp q hq => ⟨(h.1 p hp q hq).1,(h.1 p hp q hq).2.1⟩) h.2.1 row
    (fun _ => R.subtype) (fun _ => 0) (fun _ => rfl)
  intro i j ne _
  exact (ne (Subtype.ext ((mem_singleton.mp i.property).trans (mem_singleton.mp j.property).symm))).elim

theorem coset_witness :
    let V := Fin 2 → ZMod 2
    let L := LinearMap.lsmul (ZMod 2) V
    #{x | finrank (ZMod 2) (L x).range < 1} * 2^finrank (ZMod 2)
      (⊤ : Submodule (ZMod 2) (ZMod 2)) ≤ Fintype.card (ZMod 2) := by
  intro V L
  apply light_masks L ⊤ 1
  intro d _ ne
  have one : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  rw [one _ ne]
  have eq : L 1 = LinearMap.id := by
    apply LinearMap.ext
    intro v
    exact one_smul (ZMod 2) v
  rw [eq,LinearMap.range_id]
  simp [V]

theorem readout_witness :
    (1:ℝ)/16 ≤ 2^(2*1*1)/2^6 + 1/2^(1*4) ∧
    (1:ℝ)/16 ≤ 2^(2+1+2*1*(2*2))/2^16 + (2/2^2)^4 := by
  let a := fun _ : Fin 16 => (1:ℝ)/16
  constructor
  · apply product_readout 1 1 4 6 ∅ a
    all_goals norm_num [a]
  · apply triple_union (fun _ : Fin 2 => (∅ : Finset (Fin 16))) univ a 1 2 4 16
    all_goals norm_num [a]

theorem stack_witness :
    ∃ bad : Finset (Fin 4), bad.card ≤ 2^(1*1)*0 ∧
      ∀ x ∉ bad, ∀ z : Fin 1 → Fin 1 → ZMod 2, (∑ i, (z i 0 + (x.val : ZMod 2)*0)) = 0 → z = 0 := by
  apply horizontal_stack 1 1 (fun x _ z => z 0 + (x.val : ZMod 2)*0) 0
  intro z ne
  have h : z 0 0 ≠ 0 := by
    intro eq
    apply ne
    funext i j
    rw [Subsingleton.elim i 0,Subsingleton.elim j 0]
    exact eq
  simp [h]

theorem late_witness :
    (1/2:ℝ)^2 ≤ ((2:ℝ)^2/2^4 + 1/2^2)^2 ∧
    (∑ _i ∈ range 2, (1:ℝ)/32) ≤ 1 / 2^(2*1) := by
  constructor
  · apply late_moment 2 4 2 (fun i => (1/2:ℝ)^i)
      (fun i => (1/2:ℝ)^i*(2^2/2^4)) (fun i => (1/2:ℝ)^i*(1/2^2))
    exacts [by norm_num, history_examples.2.1, fun _ _ => le_rfl, fun _ _ => le_rfl]
  · exact discarded_mass (range 2) (fun _ => (1:ℝ)/32) 2 1 1 (by norm_num) (by intros; norm_num)

theorem moment_witness :
    (∑ _l ∈ ({List.replicate 8 ()} : Finset (List Unit)), (1:ℝ)) / (1:ℝ)^(2*4)
      ≤ (∏ i ∈ range 4, (2*i+1 : ℝ)) / (1:ℝ)^4 + 0 := by
  have e := even_moment (X := Unit) 4 {List.replicate 8 ()} (fun _ => 1) 0
    le_rfl (by simp) (by simp) (fun _ _ => le_rfl) (by
      simp only [mem_singleton]
      rintro _ rfl
      decide)
  simpa using e

theorem moment_resistance_witness :
    ((univ.filter (fun x : Fin 16 => 3/4 ≤ |if x.val = 0 then (1:ℝ) else 0|)).card : ℝ)
      * (3/4)^8 ≤ Fintype.card (Fin 16) * (105/(4:ℝ)^4+0) := by
  apply eighth_resistance (fun x : Fin 16 => if x.val = 0 then 1 else 0) 4 0
  norm_num [Fin.sum_univ_succ]

theorem tree_witness :
    ∃ code : (Fin 2 → ZMod 2) → ℕ, (univ.image code).card ≤ 2^(min 1 2) ∧
      ∀ j, flatCell {x | code x = j} ∧
        ready (fun _ x => x 0) (fun _ x => x 1) (fun _ x => x 0+1) (fun _ x => x 1+1)
          1 {x | code x = j} := by
  apply joint_leaf_bound
  intro i _ S _ _
  constructor
  · simpa using wire_input S (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 2 => ZMod 2) 0) 0 1
  · simpa using wire_input S (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 2 => ZMod 2) 1) 0 1

theorem exponent_witness :
    (1/2:ℝ) = min (1/2) 1 ∧ (1/2:ℝ) = min (1/2) 1 :=
  leaf_exponents _ _ _ (by norm_num) (by norm_num) pin_examples.2.1

theorem covering_witness :
    Nat.card (LinearMap.ker (LinearMap.id : (Fin 1 → ZMod 2) →ₗ[ZMod 2] (Fin 1 → ZMod 2))) =
      2^(1-1:ℕ) ∧
    (2:ℝ) < 1 + 2*Real.sqrt 4 := by
  refine ⟨(radius_one 1 1 LinearMap.id id (fun _ => rfl) cover_examples.2.2.2).1,?_⟩
  exact character_agreement (range 3) (fun _ => 1/2) (fun _ => 2) 4 2
    (by norm_num) (by norm_num) potential_examples.2.2.2.2.2
    (fun _ _ => potential_examples.2.2.2.2.1) potential_examples.2.2.2.1

end RhoFloor.Track99
