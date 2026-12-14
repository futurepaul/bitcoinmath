module

public import RhoFloor.Frontier.Track61WildGates
public import RhoFloor.Frontier.Track61TwoEnd
public import RhoFloor.Frontier.Track61Teleportation

@[expose] public section

namespace RhoFloor.Track61
noncomputable section
open Module Submodule Finset Equiv RhoFloor.Track58

variable {V : Type} [AddCommGroup V] {d r A : ℕ}

namespace Wild
variable {m : ℕ}

def order (m : ℕ) : List (Option (Fin m)) := none :: (List.finRange m).map some
def circuit (m : ℕ) : Circuit (X m) := ⟨gates (order m),(build _).1⟩
def U (m : ℕ) := generated ((order m).map out)

theorem ordered (p : Option (Fin m)) : p ∈ order m := by cases p <;> simp [order]

omit [AddCommGroup V] in
theorem mem_generated {l : List (BoolFn V)} {x : BoolFn V} (h : x ∈ l) :
    x ∈ generated l := by
  induction l with
  | nil => contradiction
  | cons f l ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact mem_sup_right (mem_span_singleton_self _)
    · exact mem_sup_left (ih h)

theorem out_mem (p : Option (Fin m)) : out p ∈ U m :=
  mem_generated (List.mem_map_of_mem (ordered p))

theorem compute (t : ℕ) : S₂ (2*t+1) ∈ wires (circuit (2*t)).gates := by
  obtain ⟨_,_,hs,ho⟩ := build (order (2*t))
  rw [← cancel t]
  exact add_mem hs (Submodule.sum_mem _ fun p _ => ho p (ordered p))

theorem detect_rank (m : ℕ) :
    m + finrank Bit (U m ⊓ RM (X m) 2 : Wires (X m)) ≤ finrank Bit (U m) := by
  let L := (detect m).comp (U m).subtype
  have hs : Function.Surjective L := by
    intro x
    have he : x = ∑ i, x i • detect m (out (some i)) := by
      funext j
      simp [Finset.sum_apply,detect_out]
    refine ⟨∑ i, x i • (⟨_,out_mem (some i)⟩ : U m),?_⟩
    rw [map_sum]; simp only [map_smul]
    exact he.symm
  have hk : (RM (X m) 2).submoduleOf (U m) ≤ L.ker := fun x hx => detect_low _ hx
  have hd := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_pi,Fintype.card_fin] at hd
  rw [← ((RM (X m) 2).submoduleOfEquivInf (U m)).finrank_eq]
  exact (Nat.add_le_add_left (finrank_mono hk) m).trans hd.le

theorem wild_rank (t : ℕ) (ht : 1 ≤ t) :
    wildExcessRank 2 (circuit (2*t)) = 2*t := by
  have hm : 1 ≤ 2*t := by omega
  let s := ∑ p : Option (Fin (2*t)), out p
  have hu : s ∈ U (2*t) := Submodule.sum_mem _ fun p _ => out_mem p
  have hl : s ∈ RM _ 2 := by
    have he : s = S₂ (2*t+1) - seed (2*t) := by rw [← cancel t,add_sub_cancel_left]
    rw [he]; exact sub_mem (pair_low _) seed_low
  have hn : s ≠ 0 := by
    intro h
    have he : seed (2*t) + s = S₂ (2*t+1) := cancel t
    rw [h,add_zero] at he
    let i : Fin (2*t) := ⟨0,hm⟩
    have hv := congrFun he (Pi.single i.succ 1,Pi.single i.succ 1)
    simp [seed,left,right,S₂,Pi.single_apply] at hv
  have hpos := finrank_mono ((span_singleton_le_iff_mem _ _).mpr
    (show s ∈ U (2*t) ⊓ RM _ 2 from ⟨hu,hl⟩))
  rw [finrank_span_singleton hn] at hpos
  have hcost : finrank Bit (U (2*t)) ≤ 2*t+1 := by
    apply (generated_cost _).trans; simp [order]
  have hd := detect_rank (2*t)
  unfold wildExcessRank
  rw [show (circuit (2*t)).gates = gates (order (2*t)) from rfl,wild_list hm]
  change finrank Bit (U (2*t)) - finrank Bit (U (2*t) ⊓ RM _ 2 : Wires _) = _
  omega

theorem quadratic_gap (t : ℕ) :
    let O := Bit ∙ S₂ (2*t+1)
    finrank Bit O = 1 ∧ O ≤ wires (circuit (2*t)).gates ∧ Gap 2 (4*t+2) O := by
  have hb : bias 2 (S₂ (2*t+1)) = (1/2 : ℚ)^(4*t+2) := by
    rw [pair_bias,show 2*(2*t+1) = 4*t+2 by omega]
  have hn : S₂ (2*t+1) ≠ 0 := by
    intro h
    rw [h,bias_zero] at hb
    exact (pow_lt_one₀ (by norm_num : (0:ℚ) ≤ 1/2) (by norm_num) (by omega : 4*t+2 ≠ 0)).ne hb.symm
  refine ⟨finrank_span_singleton hn,(span_singleton_le_iff_mem _ _).mpr (compute t),
    (span_singleton_le_iff_mem _ _).mpr (pair_low _),?_⟩
  intro x hx hne
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp hx
  rcases bit_cases c with rfl|rfl
  · exact (hne (zero_smul _ _)).elim
  simpa using hb.le

end Wild

open Wild

theorem wildCancellation_J2tMinusI_sharpness (t : ℕ) (ht : 1 ≤ t) :
    let C := circuit (2*t)
    let O := Bit ∙ S₂ (2*t+1)
    let h := (wild 2 C.gates).length
    let ρ := wildExcessRank 2 C
    let a := 4*t+2
    cross (2*t) * cross (2*t) = 1 ∧
    finrank Bit (X (2*t)) = a ∧ C.mcSize = 2*t+2 ∧
    finrank Bit O = 1 ∧ O ≤ wires C.gates ∧ Gap 2 a O ∧
    bias 2 (S₂ (2*t+1)) = (1/2 : ℚ)^a ∧
    h = 2*t+1 ∧ ρ = 2*t ∧ h-ρ = 1 ∧
    1 + ρ + (a+2^2-1)/2^2 - 1 = C.mcSize + (t-1) ∧
    (2 ≤ t → C.mcSize < 1 + ρ + (a+2^2-1)/2^2 - 1) ∧
    C.mcSize < 1 + ρ + (a+2-1)/2 - 1 := by
  have hs : (circuit (2*t)).mcSize = 2*t+2 := by simp [Circuit.mcSize,circuit,gates,order]
  have hh : (wild 2 (circuit (2*t)).gates).length = 2*t+1 := by
    change (wild 2 (gates (order (2*t)))).length = _
    rw [wild_list (by omega)]
    simp [order]
  obtain ⟨hr,ho,hg⟩ := quadratic_gap t
  dsimp only
  refine ⟨cross_sq _,?_,hs,hr,ho,hg,?_,hh,wild_rank _ ht,?_⟩
  · simp only [X,Pairs,Cube,Module.finrank_prod,Module.finrank_pi,Fintype.card_fin]
    omega
  · rw [pair_bias,show 2*(2*t+1) = 4*t+2 by omega]
  rw [wild_rank _ ht]
  omega

end
end RhoFloor.Track61
