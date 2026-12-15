module

public import RhoFloor.Frontier.Track81Kikuchi

@[expose] public section
namespace RhoFloor.Track81
open Track73 Track73.Atlas
noncomputable section

open Finset

def threshold (k : ℕ) : ℕ := 4 * 2^(k+1) * 400000000^3

private theorem adaptive_scale (k m n : ℕ) (hm : 0 < m)
    (hp : 45*m^2 < 2^(2^(k+1))) (hl : threshold k*m ≤ n)
    (hs : 2*(threshold k)^2*m^3 ≤ n^2) :
    ∃ g : Scale m n, 45*g.budget < tol^g.power := by
  let r := (1 / 400000000 : ℚ)
  have ht : 100000000 ≤ (threshold k:ℚ) := by
    have e : 100000000 ≤ threshold k := by
      unfold threshold
      have h : 0 < (2:ℕ)^(k+1) := by positivity
      omega
    exact_mod_cast e
  have hn : 0 < n := lt_of_lt_of_le (by unfold threshold; positivity) hl
  have he : 2*((2*2^(k+1) : ℕ):ℚ) ≤ threshold k*r^3 := by
    unfold r threshold; push_cast; exact le_of_eq (by ring)
  let g : Scale m n := ⟨k,r,threshold k,by positivity,by positivity,by unfold r; norm_num,
    by unfold r; norm_num,ht,he,by exact_mod_cast hl,by exact_mod_cast hs⟩
  refine ⟨g,?_⟩
  change 45*((m:ℚ)^2 * (2*r)^(2^(k+1))) < tol^(2^(k+1))
  rw [show 2*r = tol/2 by norm_num [tol,r],div_pow,← mul_div_assoc,← mul_div_assoc,
    div_lt_iff₀ (by positivity),← mul_assoc,mul_comm (tol ^ _)]
  apply mul_lt_mul_of_pos_right _ (by unfold tol; positivity)
  exact_mod_cast hp

/-- The power parameter can grow. The statement bounds stretch, independently
of the work needed to sum all walks at that power. -/
theorem adaptive_kikuchi {I J : Type} [Fintype I] [Fintype J]
    (pred : J → ℕ) (hp : ∀ j, pred j < 65536) (w : J → Fin 4 → I) (k n : ℕ)
    (hk : 45*(Fintype.card I + 1)^2 < 2^(2^(k+1)))
    (hl : threshold k*(Fintype.card I + 1) ≤ n)
    (hs : 2*(threshold k)^2*(Fintype.card I + 1)^3 ≤ n^2)
    (hn : 19495 * Fintype.card I + 19494 + n ≤ Fintype.card J) :
    Avoid (fun (x : Cube I) j => table (pred j) (x ∘ w j)) := by
  classical
  choose r hrow hnp using fun j => all_tables _ (hp j)
  let C := univ.filter fun j => (r j).covered
  by_cases h : 19495 * Fintype.card I + 19494 ≤ C.card
  · apply project_avoid _ (fun j : C => j.val) Subtype.val_injective
    apply coverage (fun j : C => table (pred j)) (fun j => w j) _ (by rwa [Fintype.card_coe])
    exact fun j => ⟨r j,hrow j,(mem_filter.mp j.property).2,hnp j⟩
  have en : n ≤ Fintype.card ↥(Cᶜ) := by rw [Fintype.card_coe,card_compl]; omega
  apply project_avoid _ (fun j : ↥(Cᶜ) => j.val) Subtype.val_injective
  have he : ∃ g : Scale (Fintype.card (Option I)) (Fintype.card ↥(Cᶜ)), 45*g.budget < tol^g.power := by
    rw [Fintype.card_option]; exact adaptive_scale k _ _ (by positivity) hk (hl.trans en)
      (hs.trans (Nat.pow_le_pow_left en _))
  obtain ⟨t,ht⟩ := he
  refine simultaneous t ht _ augment fun j => survivor_wiring (r j) (hrow j) ?_ (hnp j) (w j)
  have hc : (r j).covered ≠ true := fun e =>
    mem_compl.mp j.property (mem_filter.mpr ⟨mem_univ _,e⟩)
  simpa [Row.hard] using hc
