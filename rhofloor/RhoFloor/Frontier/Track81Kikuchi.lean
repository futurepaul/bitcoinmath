module

public import RhoFloor.Frontier.Track81Cubic

@[expose] public section
namespace RhoFloor.Track81
open Track73 Track73.Atlas
noncomputable section

open Finset

def stretch (R : ℕ) : ℕ := 256 * 400000000^3 * R^27

private theorem parameters {m n R : ℚ} (hm : 0 < m) (hR : 1 ≤ R)
    (hM : m ≤ R^16) (hn : 256 * 400000000^3 * R^27 ≤ n) :
    ∃ g : Scale m n, 45*g.budget < tol^g.power := by
  have hr : 0 < R := by linarith
  let r := 1 / (400000000*R)
  let τ := 128 * (400000000*R)^3
  have ht : 0 < τ := by unfold τ; positivity
  have hN : 2*τ*R^24 ≤ n := by unfold τ; linarith only [hn]
  have hp : 0 < n := lt_of_lt_of_le (by positivity) hN
  have hL : 100000000 ≤ τ := by
    unfold τ
    linarith only [one_le_pow₀ hR (n := 3)]
  have hs : 2*((2*2^(4+1) : ℕ):ℚ) ≤ τ*r^3 := by
    unfold r τ; norm_num; field_simp; norm_num
  have hlin : τ*m ≤ n := by
    have e : R^16 ≤ R^24 := pow_le_pow_right₀ hR (by decide)
    exact (mul_le_mul (show τ ≤ 2*τ by linarith) (hM.trans e) hm.le (by positivity)).trans hN
  have hsq : 2*τ^2*m^3 ≤ n^2 := by
    have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le hM 3)
      (show 0 ≤ 2*τ^2 by positivity)
    apply hu.trans
    apply le_trans _ (pow_le_pow_left₀ (by positivity) hN 2)
    linarith only [show 0 ≤ τ^2*R^48 by positivity]
  let g : Scale m n := ⟨4,r,τ,hm,hp,by unfold r; positivity,
    (div_le_one (by positivity)).mpr (by linarith),hL,hs,hlin,hsq⟩
  refine ⟨g,?_⟩
  change 45*(m^2*(2*r)^32) < tol^32
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hm.le hM 2) (show 0 ≤ (2*r)^32 by positivity)) (by norm_num))
  rw [← pow_mul,show 16*2 = 32 by decide,← mul_pow,
    show R * (2*r) = tol/2 by unfold r tol; field_simp; ring,div_pow]
  have ht' : 0 < tol := by norm_num [tol]
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),mul_comm]
  exact mul_lt_mul_of_pos_left (by norm_num) (by positivity)

variable {I J : Type} [Fintype I] [Fintype J]

theorem scale_exists (R : ℕ) (hr : 1 ≤ R) (hm : Fintype.card I + 1 ≤ R^16)
    (hn : stretch R ≤ Fintype.card J) :
    ∃ g : Scale (Fintype.card (Option I)) (Fintype.card J), 45*g.budget < tol^g.power := by
  rw [Fintype.card_option]
  unfold stretch at hn
  exact parameters (R := R) (by positivity) (by exact_mod_cast hr)
    (by exact_mod_cast hm) (by exact_mod_cast hn)

/-- The only partition is by the imported atlas. The first branch is Track 73,
and the second branch uses one joint sign choice for all 45 matrices. -/
theorem universal_kikuchi (pred : J → ℕ) (hp : ∀ j, pred j < 65536) (w : J → Fin 4 → I)
    (R : ℕ) (hr : 1 ≤ R) (hm : Fintype.card I + 1 ≤ R^16)
    (hn : 19495 * Fintype.card I + 19494 + stretch R ≤ Fintype.card J) :
    Avoid (fun (x : Cube I) j => table (pred j) (x ∘ w j)) := by
  classical
  choose r hrow hnp using fun j => all_tables _ (hp j)
  let C := univ.filter fun j => (r j).covered
  by_cases h : 19495 * Fintype.card I + 19494 ≤ C.card
  · apply project_avoid _ (fun j : C => j.val) Subtype.val_injective
    apply coverage (fun j : C => table (pred j)) (fun j => w j) _ (by rwa [Fintype.card_coe])
    exact fun j => ⟨r j,hrow j,(mem_filter.mp j.property).2,hnp j⟩
  have en : stretch R ≤ Fintype.card ↥(Cᶜ) := by rw [Fintype.card_coe,card_compl]; omega
  obtain ⟨g,hg⟩ := scale_exists R hr hm en
  apply project_avoid _ (fun j : ↥(Cᶜ) => j.val) Subtype.val_injective
  refine simultaneous g hg _ augment fun j => survivor_wiring (r j) (hrow j) ?_ (hnp j) (w j)
  have he : (r j).covered ≠ true := fun e =>
    mem_compl.mp j.property (mem_filter.mpr ⟨mem_univ _,e⟩)
  simpa [Row.hard] using he

theorem subquadratic_gap (R : ℕ) :
    stretch R * R^5 = 256 * 400000000^3 * (R^16)^2 := by unfold stretch; ring
