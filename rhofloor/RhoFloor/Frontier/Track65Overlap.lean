module
public import RhoFloor.Frontier.Track65Box

@[expose] public section
namespace RhoFloor.Track65
open AlmanSuperlogRigidityFloor RangeAvoidanceDeepFloor Finset
open scoped Matrix
noncomputable section
variable {B k N r : ℕ}

def loss (B : ℕ) := B/32 + 1
def delta (B k : ℕ) : ℝ := B / (112 * (k:ℝ))
def entropy (B : ℕ) := B-B/3

lemma signal (hb : 127 ≤ B) (hk : B ≤ k) :
    0 ≤ delta B k ∧ delta B k ≤ 1/112 ∧
    ((2:ℝ)^loss B)⁻¹ ≤ (1-2*delta B k)^k := by
  have hk' : 0 < k := by omega
  let x := delta B k
  have h0 : 0 ≤ x := by unfold x delta; positivity
  have h1 : x ≤ 1/112 := by
    unfold x delta
    rw [div_le_iff₀ (by positivity)]
    linarith [show (B:ℝ) ≤ k by exact_mod_cast hk]
  refine ⟨h0,h1,?_⟩
  have hx : 0 < 1-2*x := by linarith
  have hstep : (1-2*x)⁻¹ ≤ Real.exp (9/4*x) := by
    apply le_trans _ (Real.add_one_le_exp _)
    rw [inv_le_iff_one_le_mul₀ hx]
    nlinarith
  have he : Real.exp (2/3) ≤ 2 := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by norm_num : (0:ℝ) ≤ 2)
    rw [← Real.exp_nat_mul,show (3:ℕ)*(2/3:ℝ) = 1+1 by norm_num,Real.exp_add]
    nlinarith [Real.exp_one_lt_d9,Real.exp_pos 1]
  have hl : (B:ℝ) ≤ 32*loss B := by
    exact_mod_cast (by unfold loss; omega : B ≤ 32*loss B)
  have harg : (k:ℝ)*(9/4*x) ≤ loss B * (2/3:ℝ) := by
    unfold x delta
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) B]
  rw [inv_le_comm₀ (by positivity) (pow_pos hx _),← inv_pow]
  exact (pow_le_pow_left₀ (by positivity) hstep k).trans (by
    rw [← Real.exp_nat_mul]
    exact (Real.exp_le_exp.mpr harg).trans (by
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) he _))

lemma tail_moment {ε : ℝ} (hn : 2^B ≤ N) (he : 0 ≤ ε)
    (hu : ε ≤ (2:ℝ)^(B/3) / Real.sqrt N) :
    ε ^ (4*k) ≤ 1 / (2:ℝ)^(entropy B*k) := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by positivity) hn : 0 < N)
  have h : ε ^ 4 ≤ 1 / (2:ℝ)^entropy B := by
    apply (pow_le_pow_left₀ he hu 4).trans
    rw [div_pow,show (Real.sqrt N)^4 = (N:ℝ)^2 by
      rw [show 4 = 2*2 from rfl,pow_mul,Real.sq_sqrt hp.le],
      div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_mul,← pow_add]
    apply le_trans _ (pow_le_pow_left₀ (by positivity)
      (show (2:ℝ)^B ≤ N by exact_mod_cast hn) 2)
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by unfold entropy; omega)
  rw [pow_mul,pow_mul,← one_pow k (M := ℝ),← div_pow]
  exact pow_le_pow_left₀ (by positivity) h _

lemma moment_budget {ε : ℝ} (hb : 127 ≤ B) (hn : 2^B ≤ N)
    (hk : B ≤ k) (hu : k ≤ 2^(B/3)) (hr : 4*r ≤ B*k)
    (he : 0 ≤ ε) (hε : ε ≤ (2:ℝ)^(B/3) / Real.sqrt N) :
    (2:ℝ)^r * (1 / (N.choose k : ℝ) + ε ^ (4*k)) ≤
      ((1/2:ℝ)*(1-2*delta B k)^k) ^ (2*(4*k)) := by
  have hkn := hu.trans ((Nat.pow_le_pow_right (by decide) (by omega : B/3 ≤ B)).trans hn)
  have hp : 0 < k := by omega
  have hc : 1 / (N.choose k : ℝ) ≤ 1 / (2:ℝ)^(entropy B*k) := by
    apply one_div_le_one_div_of_le (by positivity)
    apply le_trans _ (choose_ge_pow_div hp hkn)
    rw [pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast (calc
      _ ≤ 2^entropy B * 2^(B/3) := Nat.mul_le_mul_left _ hu
      _ ≤ N := by rw [← pow_add,show entropy B + B/3 = B by unfold entropy; omega]; exact hn)
  have ht := tail_moment (k := k) hn he hε
  have hx : B + 4 + 32*(loss B+1) ≤ 4*entropy B := by unfold loss entropy; omega
  have h : r+1 + (loss B + 1)*(2*(4*k)) ≤ entropy B*k := by
    nlinarith [Nat.mul_le_mul_right k hx]
  calc
    _ ≤ 2^(r+1) / (2:ℝ)^(entropy B*k) := by
      rw [pow_succ,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [← add_div, one_add_one_eq_two] using add_le_add hc ht) (by positivity)
    _ ≤ ((2:ℝ)^((loss B+1)*(2*(4*k))))⁻¹ := by
      rw [div_le_iff₀ (by positivity),← div_eq_inv_mul,le_div_iff₀ (by positivity),← pow_add]
      exact pow_le_pow_right₀ (by norm_num) h
    _ ≤ _ := by
      rw [pow_mul,← inv_pow,pow_succ,mul_inv,mul_comm,one_div]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (signal hb hk).2.2 (by positivity)) _

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def SmallOverlap (A : Matrix ι ι (ZMod 2)) (B : ℕ) :=
  ∀ t, lowerScale B ≤ t → t ≤ upperScale B →
  ∀ S T : Finset ι, S.card = 2^t → T.card = 2^t → S ≠ T →
    ‖cInner (encF2 (A *ᵥ subsetVec S)) (encF2 (A *ᵥ subsetVec T))‖ ≤
      (2:ℝ)^(B/3) / Real.sqrt (Fintype.card ι)

lemma scale_rigidity (A : Matrix ι ι (ZMod 2)) (hb : 127 ≤ B)
    (hn : 2^B ≤ Fintype.card ι) (hov : SmallOverlap A B)
    (t : ℕ) (hl : lowerScale B ≤ t) (hu : t ≤ upperScale B) (hr : r ≤ testRank B t) :
    delta B (2^t) * (Fintype.card ι:ℝ)^2 < matrixRigidity A r := by
  obtain ⟨hl',_,hk',_⟩ := scale_spec hb
  have hk : B ≤ 2^t := hk'.trans (Nat.pow_le_pow_right (by decide) hl)
  have hk2 : 2^t ≤ 2^(B/3) := Nat.pow_le_pow_right (by decide) (by unfold upperScale at hu; omega)
  have hp : 0 < Fintype.card ι := (by positivity : 0 < 2^B).trans_le hn
  have : Nonempty ι := Fintype.card_pos_iff.mp hp
  obtain ⟨h0,h1,hx⟩ := signal hb hk
  have hc : ((2^t * (2^t-1) : ℕ):ℝ) < Fintype.card ι * (1-2*delta B (2^t))^(2^t) := by
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _))
    rw [← div_eq_mul_inv,lt_div_iff₀ (by positivity)]
    exact_mod_cast (calc
      (2^t * (2^t-1)) * 2^loss B ≤ (2^t * 2^t) * 2^loss B := by gcongr; omega
      _ < 2^B := by
        rw [← pow_add,← pow_add]
        apply Nat.pow_lt_pow_right (by decide)
        unfold upperScale at hu; unfold loss; omega
      _ ≤ _ := hn)
  have hw : 4*r ≤ B*2^t := (Nat.mul_le_mul_left 4 hr).trans_eq (rank_scale (by omega))
  rw [sq]
  exact f2_weil_overlap_rigidity_master A _ _ r (2^t) (4*2^t)
    h0 (by linarith) (by positivity) (Even.pow_of_ne_zero (by decide : Even 2) (by omega))
    (by positivity) (le_trans hk2 ((Nat.pow_le_pow_right (by decide) (by omega : B/3 ≤ B)).trans hn))
    (by positivity) (hov t hl hu) hc (moment_budget hb hn hk hk2 hw (by positivity) le_rfl)

end
end RhoFloor.Track65
