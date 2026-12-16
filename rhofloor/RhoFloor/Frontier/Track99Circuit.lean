module

public import RhoFloor.Frontier.Track99Threshold

@[expose] public section
open Finset Module
namespace RhoFloor.Track99

abbrev Cube (n : ℕ) := Fin n → ZMod 2

/-- Every input occurrence is in one of 2s operand forms or the final
affine form. Constants and coefficients of earlier gates are free. -/
def realizes (n s : ℕ) (f : Cube n → ZMod 2) : Prop :=
  ∃ (raw : Cube n →ₗ[ZMod 2] Cube (2*s+1))
    (g : ℕ → Cube n → ZMod 2) (b : ℕ → ZMod 2) (w : ℕ → ℕ → ZMod 2),
    let form := fun (i : ℕ) (k : Fin (2*s+1)) (x : Cube n) =>
      raw x k + b k.val + ∑ j ∈ range i, w k.val j * g j x
    (∀ i : Fin s, ∀ x, g i.val x =
      form i.val ⟨2*i.val,by omega⟩ x * form i.val ⟨2*i.val+1,by omega⟩ x) ∧
    ∀ x, f x = form s ⟨2*s,by omega⟩ x

theorem circuit_factor (n s : ℕ) (f : Cube n → ZMod 2) (build : realizes n s f) :
    ∃ (raw : Cube n →ₗ[ZMod 2] Cube (2*s+1)) (readout : Cube (2*s+1) → ZMod 2),
      f = readout ∘ raw := by
  obtain ⟨raw,g,b,w,h⟩ := build
  dsimp only at h
  obtain ⟨gate,out⟩ := h
  have sub : LinearMap.ker raw ≤ periods f := by
    intro v hv x
    have e : raw (x+v) = raw x := by rw [map_add, LinearMap.mem_ker.mp hv,add_zero]
    have fixed : ∀ i < s, g i (x+v) = g i x := by
      intro i
      induction i using Nat.strong_induction_on with
      | ind i ih =>
        intro hi
        have sum (k : ℕ) : ∑ j ∈ range i, w k j * g j (x+v) =
            ∑ j ∈ range i, w k j * g j x := by
          apply sum_congr rfl
          intro j hj
          rw [ih j (mem_range.mp hj) (by have := mem_range.mp hj; omega)]
        have eq := gate ⟨i,hi⟩
        dsimp only at eq
        rw [eq,eq x,e,sum,sum]
    rw [out,out x,e]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [fixed j (mem_range.mp hj)]
  obtain ⟨readout,h⟩ := (full_lookup f raw).mpr sub
  exact ⟨raw,readout,funext fun x => (h x).symm⟩

/-- Count anchors. Since each fiber of a fixed W has the same size,
a fraction of anchors is exactly the same fraction of cosets. -/
def resistant (n edits loss : ℕ) (f : Cube n → ZMod 2) : Prop :=
  ∀ g : Cube n → ZMod 2, #{x | f x ≠ g x} ≤ edits →
    ∀ W : Submodule (ZMod 2) (Cube n),
      2^n ≤ 2^loss * Nat.card {x : Cube n //
        ∀ v ∈ W, (∀ w ∈ W, g (x+w+v) = g (x+w)) → v = 0}

theorem resistant_full (n edits loss : ℕ) (f : Cube n → ZMod 2)
    (good : resistant n edits loss f) : periods f = ⊥ := by
  have bound := good f (by simp) ⊤
  have pos := lt_of_lt_of_le (show 0 < 2^n by positivity) bound
  obtain ⟨x,hx⟩ := Nat.card_pos_iff.mp (Nat.pos_of_mul_pos_left pos) |>.1
  exact eq_bot_iff.mpr fun v hv => hx v (Submodule.mem_top) (fun w _ => hv (x+w))

theorem circuit_threshold (n edits loss s : ℕ) (f : Cube n → ZMod 2)
    (bill : realizes n s f) (good : resistant n edits loss f) : n ≤ 2*s+1 := by
  obtain ⟨raw,out,rfl⟩ := circuit_factor _ _ _ bill
  exact period_necessity n s raw out (resistant_full n edits loss _ good)

/-- The rate set allows the success fraction to depend on the rate.
The edit count can be chosen as 2^n divided by 2^(ceil(log₂ n)^2). -/
def obstructionRates (edits : ℕ → ℕ) : Set ℝ :=
  {c | ∃ loss, c ∈ rates (fun n s => ∃ f, realizes n s f ∧ resistant n (edits n) loss f)}

theorem circuit_infimum (edits : ℕ → ℕ)
    (sampler : ∀ ε : ℝ, 0 < ε → ∃ loss N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ (s : ℕ) (f : ℕ → Cube n → ZMod 2) (pool small middle large : Finset ℕ),
        (s : ℝ) ≤ (1/2+ε)*n ∧ small.card + middle.card + large.card < pool.card ∧
        (∀ i ∈ pool, realizes n s (f i)) ∧
        (∀ i ∈ pool, i ∉ small → i ∉ middle → i ∉ large → resistant n (edits n) loss (f i))) :
    IsGLB (obstructionRates edits) (1/2) := by
  constructor
  · rintro c ⟨loss,h⟩
    refine half_lower _ ?_ c h
    rintro n s ⟨f,b,g⟩
    exact circuit_threshold n _ loss s f b g
  intro x hx
  by_contra! lt
  let ε := (x-1/2)/2
  obtain ⟨loss,N,h⟩ := sampler ε (by unfold ε; linarith)
  have upper : 1/2+ε ∈ obstructionRates edits := by
    refine ⟨loss,N,fun n hn => ?_⟩
    obtain ⟨s,f,p,a,b,c,bill,few,valid,good⟩ := h n hn
    have bound := (card_union_le (a ∪ b) c).trans (Nat.add_le_add_right (card_union_le a b) _)
    obtain ⟨i,hi,ok⟩ := exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt bound few)
    simp only [mem_union,not_or] at ok
    exact ⟨s,⟨f i,valid i hi,good i hi ok.1.1 ok.1.2 ok.2⟩,bill⟩
  have le := hx upper
  unfold ε at le
  linarith

theorem circuit_witness :
    let f := fun x : Cube 1 => x 0
    realizes 1 0 f ∧ resistant 1 0 0 f := by
  classical
  intro f
  constructor
  · refine ⟨LinearMap.id,0,0,0,?_⟩
    simp [f]
  intro g edit W
  have eq : f = g := by
    funext x
    by_contra ne
    have p := card_pos.mpr (show (univ.filter (fun x => f x ≠ g x)).Nonempty from
      ⟨x,mem_filter.mpr ⟨mem_univ _,ne⟩⟩)
    omega
  subst g
  have all (x : Cube 1) : ∀ v ∈ W, (∀ w ∈ W, f (x+w+v) = f (x+w)) → v = 0 := by
    intro v _ fix
    have e := fix 0 W.zero_mem
    simp [f] at e
    funext j
    rw [Subsingleton.elim j 0]
    exact e
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [filter_true_of_mem (fun x _ => all x)]
  simp [Cube,ZMod.card]

end RhoFloor.Track99
