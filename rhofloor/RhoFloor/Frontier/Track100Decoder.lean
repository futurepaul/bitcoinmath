module

public import RhoFloor.Frontier.Track67Program
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

@[expose] public section
noncomputable section
open Module RhoFloor.Track67 Submodule
namespace RhoFloor.Track100

open Finset

theorem half_condition {n r : ℕ} (S : Finset (Cube n × Cube r))
    (half : 2*S.card = 2^n * 2^r) (u : Cube n) :
    ((S.filter (fun z => z.1 = u)).card : ℝ) / S.card ≤ 2 / (2:ℝ)^n := by
  have bound : (S.filter (fun z => z.1 = u)).card ≤ 2^r := by
    have inc : S.filter (fun z => z.1 = u) ⊆ ({u} : Finset _ ) ×ˢ (univ : Finset (Cube r)) := by
      intro z hz
      exact mem_product.mpr ⟨mem_singleton.mpr (mem_filter.mp hz).2,mem_univ _⟩
    simpa [Cube,Word,B,ZMod.card] using card_le_card inc
  have hp : 0 < S.card := by
    have : 0 < 2^n*2^r := by positivity
    omega
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast (show (S.filter (fun z => z.1 = u)).card * 2^n ≤ 2*S.card by
    rw [half,mul_comm]; exact Nat.mul_le_mul_left _ bound)

/-- The collision union is over the conditional sample space. For each
test expose all other positions and then the one left coordinate. -/
theorem conditional_union {X : Type} [Fintype X] [DecidableEq X] (T n : ℕ)
    (bad : Fin (2*T*T) → Finset X)
    (single : ∀ i, (bad i).card * 2^n ≤ 2*Fintype.card X) :
    let good := (univ.biUnion bad)ᶜ
    Fintype.card X * 2^n ≤ good.card * 2^n + 4*T*T*Fintype.card X := by
  classical
  have ub := Nat.mul_le_mul_right (2^n) (card_biUnion_le (s := univ) (t := bad))
  rw [sum_mul] at ub
  have h := ub.trans (sum_le_sum fun i _ => single i)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
  have eq := congrArg (· * 2^n) (card_add_card_compl (univ.biUnion bad))
  dsimp
  nlinarith

/-- Uniform mass on eligible paths only. W is the distinct-left mass, G
the fresh-control mass and E the eligible fraction *inside* the half set.
No absolute error is subtracted from the probability of the rare event. -/
theorem rare_keys (L T : ℕ) (c δ W G E keys : ℝ)
    (hc : 0 < c) (hc' : c ≤ 1) (err : 0 ≤ δ) (tiny : δ ≤ c/3)
    (left : c-δ ≤ W) (fresh : 1-δ ≤ G) (eligible : 1-δ ≤ E)
    (transcripts : W*G*E * (2:ℝ)^L ≤ keys * 2^T) :
    (c-3*δ) * (2:ℝ)^L / 2^T ≤ keys := by
  have hw : 0 ≤ c-δ := by linarith
  have hg : 0 ≤ 1-δ := by linarith
  have w0 := hw.trans left
  have g0 := hg.trans fresh
  have bound : (c-δ)*(1-δ)*(1-δ) ≤ W*G*E := by gcongr
  have lower : c-3*δ ≤ (c-δ)*(1-δ)*(1-δ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hc') err,mul_nonneg hw (sq_nonneg δ)]
  exact (div_le_iff₀ (by positivity)).mpr ((mul_le_mul_of_nonneg_right
    (lower.trans bound) (by positivity)).trans transcripts)

theorem original_keys (L T : ℕ) (δ W G E keys : ℝ) (err : 0 ≤ δ) (tiny : δ ≤ 1/3)
    (left : 1-δ ≤ W) (fresh : 1-δ ≤ G) (eligible : 1-δ ≤ E)
    (transcripts : W*G*E * (2:ℝ)^L ≤ keys * 2^T) :
    (1-3*δ) * (2:ℝ)^L / 2^T ≤ keys :=
  rare_keys L T 1 δ W G E keys (by norm_num) le_rfl err tiny left fresh eligible transcripts

theorem stretch_ceiling (L T r t : ℕ) (factor keys : ℝ) (length : r ≤ L)
    (mass : 1 ≤ factor * 2^t)
    (fail : factor * (2:ℝ)^L / 2^T ≤ keys) (cover : keys ≤ 2^(L-r)) :
    r ≤ T+t := by
  have bound := (div_le_iff₀ (by positivity : 0 < (2:ℝ)^T)).mp (fail.trans cover)
  have power : (2:ℝ)^L ≤ 2^(L-r+T+t) := by
    rw [pow_add,pow_add]
    nlinarith [mul_le_mul_of_nonneg_right mass (by positivity : 0 ≤ (2:ℝ)^L),
      mul_le_mul_of_nonneg_right bound (by positivity : 0 ≤ (2:ℝ)^t)]
  have := (pow_right_strictMono₀ (by norm_num : (1:ℝ)<2)).le_iff_le.mp power
  omega

theorem list_optimum (A L r : ℕ) (δ W G E keys : ℝ) (length : r ≤ L)
    (err : 0 ≤ δ) (tiny : δ ≤ 1/6)
    (left : 1-δ ≤ W) (fresh : 1-δ ≤ G) (eligible : 1-δ ≤ E)
    (transcripts : W*G*E * (2:ℝ)^L ≤ keys * 2^(16*A))
    (cover : keys ≤ 2^(L-r)) (attained : A ≤ r) :
    A ≤ r ∧ r ≤ 16*A+1 :=
  ⟨attained,stretch_ceiling L (16*A) r 1 (1-3*δ) keys length (by linarith)
    (original_keys L _ δ W G E keys err (by linarith) left fresh eligible transcripts) cover⟩

theorem subfamily_ceiling (L T r t : ℕ) (c δ W G E keys : ℝ) (length : r ≤ L)
    (hc : 0 < c) (hc' : c ≤ 1) (err : 0 ≤ δ) (tiny : δ ≤ c/6)
    (left : c ≤ W) (fresh : 1-δ ≤ G) (eligible : 1-δ ≤ E)
    (transcripts : W*G*E * (2:ℝ)^L ≤ keys * 2^T) (cover : keys ≤ 2^(L-r))
    (rounding : 2 ≤ c * 2^t) :
    (c-3*δ) * (2:ℝ)^L / 2^T ≤ keys ∧ r ≤ T+t := by
  have bound := rare_keys L T c δ W G E keys hc hc' err (by linarith) (by linarith)
    fresh eligible transcripts
  exact ⟨bound,stretch_ceiling L T r t _ keys length
    (by nlinarith [mul_le_mul_of_nonneg_right tiny (by positivity : 0 ≤ (2:ℝ)^t)]) bound cover⟩

theorem decoder_witness :
    (∃ S : Finset (Cube 2 × Cube 1), 2*S.card = 2^2*2^1) ∧
    (1:ℝ)*1*1*2^20 ≤ 16 * 2^(16*1) ∧ (16 : ℝ) ≤ 2^(20-16) ∧
    (1/2 : ℝ)*1*1*2^20 ≤ 8 * 2^16 ∧ (8 : ℝ) ≤ 2^(20-17) ∧
    (2:ℝ) ≤ 1/2*2^2 := by
  refine ⟨⟨univ ×ˢ {0},by simp [Cube,Word,B,ZMod.card]⟩,?_⟩
  norm_num


/-- Once fresh controls are fixed, different eligible ordered transcripts
give disjoint fibers of the actual key map. Count only the all-zero event. -/
theorem path_mass {X Y : Type} [Fintype X] [DecidableEq Y] (observe : X → Y)
    (eligible : Finset Y) (failure : Finset X) (mark : Y → Bool)
    (zero : ∀ y ∈ eligible, mark y = false)
    (fail : ∀ x, mark (observe x) = false → x ∈ failure)
    (T N : ℕ) (uniform : ∀ y ∈ eligible,
      Fintype.card X = (univ.filter fun x => observe x = y).card * 2^(N*T)) :
    eligible.card * Fintype.card X ≤ failure.card * 2^(N*T) := by
  classical
  let fiber := fun y => univ.filter fun x => observe x = y
  have disj : Set.PairwiseDisjoint (↑eligible) fiber := by
    intro a _ b _ ne
    exact disjoint_left.mpr fun _ hx hy => ne ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  have inc : eligible.biUnion fiber ⊆ failure := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := mem_biUnion.mp hx
    exact fail x (by rw [(mem_filter.mp hxy).2,zero _ hy])
  have le := card_le_card inc
  rw [card_biUnion disj] at le
  apply le_trans _ (Nat.mul_le_mul_right _ le)
  rw [sum_mul]
  exact le_of_eq (by simpa using (sum_congr (s₁ := eligible) rfl uniform))

theorem path_example :
    let S := ({false} : Finset Bool)
    (∀ y ∈ S, y = false) ∧ (∀ x : Bool, x = false → x ∈ S) ∧
    ∀ y ∈ S, Fintype.card Bool = (univ.filter fun x : Bool => x = y).card * 2^(1*1) := by
  decide

end RhoFloor.Track100
