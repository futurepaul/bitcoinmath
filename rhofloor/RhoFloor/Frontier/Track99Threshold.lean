module

public import RhoFloor.Frontier.Track99Periods
public import RhoFloor.Frontier.Track99Pinning
public import RhoFloor.Frontier.Track99Fourier

@[expose] public section
open Finset Module
namespace RhoFloor.Track99

variable {V : Type} [AddCommGroup V] [Fintype V] [DecidableEq V]

/-- A single word edit can change at most two derivative bits. -/
theorem derivative_edits (f g : V → ZMod 2) (d : V) :
    #{x | f (x+d) + f x ≠ g (x+d) + g x} ≤ 2 * #{x | f x ≠ g x} := by
  let E := univ.filter (fun x => f x ≠ g x)
  have sub : univ.filter (fun x => f (x+d) + f x ≠ g (x+d) + g x) ⊆
      E ∪ E.image (fun y => y-d) := by
    intro x hx
    by_cases h : f x = g x
    · have ne : f (x+d) ≠ g (x+d) := fun e => (mem_filter.mp hx).2 (by rw [h,e])
      exact mem_union_right _ (mem_image.mpr ⟨x+d,mem_filter.mpr ⟨mem_univ _,ne⟩,add_sub_cancel_right _ _⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

theorem paired_anchors (good : Finset V) (d : V)
    (fraction : 4 * Fintype.card V < 5 * good.card) :
    3 * Fintype.card V < 5 * (good.filter (fun x => x+d ∈ good)).card := by
  let shifted := good.image (fun y => y-d)
  have eq : shifted.card = good.card := card_image_of_injective _ (fun _ _ h => sub_left_injective h)
  have le := card_le_univ (good ∪ shifted)
  have sum := card_union_add_card_inter good shifted
  have e : good.filter (fun x => x+d ∈ good) = good ∩ shifted := by
    ext x
    simp only [mem_filter,mem_inter,shifted,mem_image]
    exact and_congr_right (fun _ => ⟨fun hx => ⟨x+d,hx,add_sub_cancel_right _ _⟩,
      by rintro ⟨y,hy,rfl⟩; simpa⟩)
  rw [e]
  omega

theorem anchor_average (total weak good : ℕ)
    (average : 98*total ≤ 100*good) (bad : 5*good + weak ≤ 5*total) :
    5*weak ≤ total := by omega

theorem edit_transfer (r : ℕ) (f g : V → ZMod 2) (d : V)
    (tiles : 3 * Fintype.card V ≤ 5 * 2^r * #{x | f (x+d) + f x ≠ g (x+d) + g x}) :
    3 * Fintype.card V ≤ 10 * 2^r * #{x | f x ≠ g x} := by
  apply tiles.trans
  exact (Nat.mul_le_mul_left _ (derivative_edits f g d)).trans (le_of_eq (by ring))

omit [DecidableEq V] in
/-- A tilt with nonzero last coordinate cuts dimension by exactly one.
An edge preserving that coordinate stays on the upper slice. -/
theorem tilt_dimension [Module (ZMod 2) V] (last : V →ₗ[ZMod 2] ZMod 2)
    (tilt : ∃ v, last v = 1) :
    finrank (ZMod 2) (LinearMap.ker last) + 1 = finrank (ZMod 2) V := by
  obtain ⟨v,h⟩ := tilt
  exact pin_dimension last (fun e => by simp [e] at h)

/-- A budget relation records which finite bills have passed a specified
obstruction test. A rate must work at every sufficiently large length. -/
def rates (passes : ℕ → ℕ → Prop) : Set ℝ :=
  {c | ∃ N, ∀ n : ℕ, N ≤ n → ∃ s : ℕ, passes n s ∧ (s : ℝ) ≤ c*n}

theorem half_lower (passes : ℕ → ℕ → Prop)
    (necessary : ∀ n s, passes n s → n ≤ 2*s+1) (c : ℝ) (hc : c ∈ rates passes) :
    1/2 ≤ c := by
  obtain ⟨N,ok⟩ := hc
  by_contra! h
  obtain ⟨k,hk⟩ := exists_nat_gt (1/(1-2*c))
  have gap := (div_lt_iff₀ (by linarith : 0 < 1-2*c)).mp hk
  obtain ⟨s,pay,bound⟩ := ok (k+N) (by omega)
  have n : ((k+N : ℕ) : ℝ) ≤ 2*(s:ℝ)+1 := by exact_mod_cast necessary _ _ pay
  push_cast at n bound
  nlinarith [mul_nonneg (show (0:ℝ) ≤ N by positivity) (show 0 ≤ 1-2*c by linarith)]

theorem period_necessity (n s : ℕ)
    (A : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (2*s+1) → ZMod 2))
    (decode : (Fin (2*s+1) → ZMod 2) → ZMod 2)
    (full : periods (decode ∘ A) = ⊥) : n ≤ 2*s+1 := by
  obtain ⟨dim,le,_⟩ := common_kernel s A decode
  rw [full] at le
  rw [eq_bot_iff.mpr le] at dim
  simp at dim
  omega

/-- Small, middle and large fiber tests are on the same sample space.
Their finite counts are inputs. The construction need not work at equality. -/
theorem period_infimum (passes : ℕ → ℕ → Prop)
    (necessary : ∀ n s, passes n s → n ≤ 2*s+1)
    (banks : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n : ℕ, N ≤ n →
      ∃ (s : ℕ) (pool small middle large : Finset ℕ),
        (s : ℝ) ≤ (1/2+ε)*n ∧ small.card + middle.card + large.card < pool.card ∧
        (∀ i ∈ pool, i ∉ small → i ∉ middle → i ∉ large → passes n s)) :
    IsGLB (rates passes) (1/2) := by
  refine ⟨fun c hc => half_lower passes necessary c hc,?_⟩
  intro x hx
  by_contra! lt
  let ε := (x-1/2)/2
  obtain ⟨N,h⟩ := banks ε (by unfold ε; linarith)
  have rate : 1/2+ε ∈ rates passes := by
    refine ⟨N,fun n hn => ?_⟩
    obtain ⟨s,p,a,b,c,bill,few,good⟩ := h n hn
    have bound := (card_union_le (a ∪ b) c).trans (Nat.add_le_add_right (card_union_le a b) _)
    obtain ⟨i,hi,ok⟩ := exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt bound few)
    simp only [mem_union,not_or] at ok
    exact ⟨s,good i hi ok.1.1 ok.1.2 ok.2,bill⟩
  have le := hx rate
  unfold ε at le
  linarith

/-- A consistency test of the rate argument with rounded bills. -/
theorem half_example : IsGLB (rates (fun n s => n ≤ 2*s+1)) (1/2) := by
  apply period_infimum _ (fun _ _ h => h)
  intro ε pos
  refine ⟨0, fun n _ => ⟨n/2, {0,1,2,3}, {0}, {1}, {2}, ?_, by decide, ?_⟩⟩
  · have h : 2 * ((n/2 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show 2*(n/2) ≤ n by omega)
    nlinarith [mul_nonneg pos.le (Nat.cast_nonneg (α := ℝ) n)]
  · intros; omega

theorem edit_example :
    let f := fun x : ZMod 2 => x
    let g := fun _ : ZMod 2 => (0:ZMod 2)
    3 * Fintype.card (ZMod 2) ≤ 5 * 2^1 * #{x | f (x+1) + f x ≠ g (x+1) + g x} ∧
    4 * Fintype.card (ZMod 2) < 5 * (univ : Finset (ZMod 2)).card := by decide

end RhoFloor.Track99
