module

public import RhoFloor.Frontier.Track99Flats
public import RhoFloor.Frontier.Track99Mixture
public import RhoFloor.Frontier.Track99Wedge

@[expose] public section
open Finset Module
namespace RhoFloor.Track99

theorem wedge_trial :
    let V := Cube 4
    let U : Submodule (ZMod 2) (Dual (ZMod 2) V →ₗ[ZMod 2] V) := ⊥
    (∑ a : V, Nat.card (U.comap (exteriorRow a))) ≤ 2 * 2^2 * Fintype.card V :=
  wedge_seeding _ 2 wedge_example

theorem kernel_trial :
    let A := LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 3 => ZMod 2) 0
    let f := fun x : Cube 3 => x 0
    let U : Submodule (ZMod 2) (Cube 3) := ⊤
    let P := periods f
    let best := finrank (ZMod 2) U - finrank (ZMod 2) ((P ⊓ P).comap U.subtype)
    best ≤ finrank (ZMod 2) ((A.prod A).domRestrict U).range ∧
    finrank (ZMod 2) ((P.mkQ.prod P.mkQ).domRestrict U).range = best := by
  intro A f U P best
  have look : ∃ t : ZMod 2 → ZMod 2, ∀ x, t (A x) = f x := ⟨id,fun _ => rfl⟩
  have h := stacked_rank f f U A A look look
  exact ⟨h.1,h.2.1⟩

theorem tensor_trial :
    ∃ mask : Fin 16 → Dual (ZMod 2) (ZMod 2 × ZMod 2),
      (∑ y ∈ ({(1,0),(0,1),(1,1)} : Finset (ZMod 2 × ZMod 2)), ∏ i, mask i y) = 1 := by
  apply tensor_contraction _ (1,0) (by simp) (by decide) 16
    (fun i => if i = 0 then (1,0) else if i = 1 then (0,1) else (1,1))
  decide

theorem tensor_bias_trial :
    |((1:ℝ)-15)/(1+15)| ≤ 1-2/(2:ℝ)^(2*2) := by
  exact_mod_cast tensor_bias 2 1 15 (by decide) (by decide) (by decide)

theorem history_trial :
    (1/2:ℝ)^3 ≤ 1/2^3 ∧
    (∑ _s ∈ ({({0,1} : Finset (Fin 2))} : Finset (Finset (Fin 2))), (1:ℝ)/16) ≤
      2^2 * (1/4:ℝ)^(2-0:ℕ) := by
  constructor
  · exact prefix_bound (fun i => (1/2:ℝ)^i) id 3 (by norm_num) rfl
      (fun i hi => Or.inr ⟨rfl,history_examples.1 i hi⟩)
  · apply exposure_subsets 2 2 0 _ (fun _ => 1/16) (1/4) (by norm_num) (by norm_num)
    · decide
    simp
    norm_num

theorem adaptive_trial :
    #{x : Fin 4 | x ∈ ({x} : Finset (Fin 4))} ≤ (univ : Finset (Fin 4)).card * 1 :=
  adaptive_completion univ (fun t => {t}) id (fun _ => mem_univ _) 1 (by simp)

theorem edit_trial :
    let f := fun x : ZMod 2 => x
    let g := fun _ : ZMod 2 => (0:ZMod 2)
    3 * Fintype.card (ZMod 2) ≤ 10 * 2^1 * #{x | f x ≠ g x} :=
  edit_transfer 1 _ _ 1 edit_example.1

theorem leaf_trial :
    (3:ℕ) ≤ 5-2 ∧
    ((univ : Finset (Fin 2)).biUnion (fun i => ({(i,false),(i,true)} : Finset (Fin 2 × Bool)))).card
      ≤ (({(0,false),(1,false)} : Finset (Fin 2 × Bool))).card * 2^1 := by
  refine ⟨residual_codimension (fun i => 5-i) 2 3 pin_examples.1 le_rfl, ?_⟩
  apply edit_tiling
  all_goals decide

theorem charge_trial :
    |∑ _i ∈ range 2, (1:ℝ) * (1/16)| ≤ 1/8 :=
  asymmetric_charge (range 2) (fun _ => 1) (fun _ => 1/16) 2
    (by norm_num) (by norm_num) (fun _ _ => pin_examples.2.2)

theorem cover_trial :
    IsGreatest {q : ℝ | ∃ S : Finset (ZMod 2), S.Nonempty ∧ q = (S.card : ℝ) / ((min 1 S.card : ℕ) : ℝ)}
      ((Fintype.card (ZMod 2) : ℝ) / ({0} : Finset (ZMod 2)).card) ∧
    (∃ D : Finset (ZMod 2), (∀ x ∈ univ, ∃ d ∈ D, x ∈ moved {0} d) ∧
      (D.card : ℝ) ≤ 1 + Real.log (univ : Finset (ZMod 2)).card *
        ((Fintype.card (ZMod 2) : ℝ)/({0} : Finset (ZMod 2)).card)) := by
  exact ⟨hereditary_ratio {0} cover_examples.1 (fun S => min 1 S.card)
    cover_examples.2.1 cover_examples.2.2.1,greedy_cover {0} univ cover_examples.1 univ_nonempty⟩

theorem block_trial :
    (1:ℝ) ≤ ∏ _i : Fin 2, ∑ _a : Fin 1, (1 / Real.sqrt 2)^(0:ℕ) := by
  apply cross_block (fun (_ : Fin 2) (_ : Fin 1) => 0)
  simp

end RhoFloor.Track99
