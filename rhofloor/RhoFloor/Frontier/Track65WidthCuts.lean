module
public import RhoFloor.Frontier.Track65Blocks

@[expose] public section
namespace RhoFloor.Track65
open Finset
noncomputable section

def deleted (B m : ℕ) := ∑ i ∈ blocks B with m ≤ 5+i, block B i
def paths (B m : ℕ) := ∑ i ∈ blocks B with 5+i < m, block B i * degree i ^ 3
def slack (B m : ℕ) : ℝ := paths B m / 4

variable {B i m r : ℕ}

lemma deleted_ge (hi : i ≤ lastBlock B) (h : m ≤ 5+i) :
    block B i ≤ deleted B m :=
  single_le_sum (f := block B) (fun _ _ => Nat.zero_le _) (mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le hi),h⟩)

lemma paths_ge (hi : i ≤ lastBlock B) (h : 5+i < m) :
    block B i * degree i ^ 3 ≤ paths B m :=
  single_le_sum (f := fun j => block B j * degree j ^ 3) (fun _ _ => Nat.zero_le _)
    (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hi),h⟩)

lemma middle_r (hi : i+1 ≤ lastBlock B) :
    (1/16:ℝ)*2^B*(3/8)^i ≤ deleted B (6+i) := by
  have h : (block B (i+1):ℝ) ≤ deleted B (6+i) := by exact_mod_cast deleted_ge hi (by omega)
  have h1 := block_lo B (i+1)
  rw [body,pow_succ] at h1
  linarith [show (0:ℝ) ≤ 2^B*(3/8)^i by positivity]

lemma middle_log (hi : i+1 ≤ lastBlock B) : 2^B ≤ 2^(4+2*i)*deleted B (6+i) := by
  have h := middle_r hi
  have he : (1:ℝ) ≤ (2^2* (3/8:ℝ))^i := one_le_pow₀ (by norm_num)
  rw [mul_pow,← pow_mul] at he
  have ht : (2:ℝ)^B ≤ 2^(4+2*i)*deleted B (6+i) := by
    rw [pow_add]
    linarith [mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 2^(2*i)),
      mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 2^B)]
  exact_mod_cast ht

lemma middle_bias (hi : i+1 ≤ lastBlock B) (h : deleted B (6+i)^8 ≤ (2^B)^7) :
    B ≤ 12*(i+3) := by
  have he : (1:ℝ) ≤ (2^3* (3/8:ℝ)^2)^i := one_le_pow₀ (by norm_num)
  rw [mul_pow,← pow_mul,← pow_mul, Nat.mul_comm 2 i,pow_mul (3/8:ℝ)] at he
  have ht : ((2:ℝ)^B)^2 ≤ 2^(8+3*i)*(deleted B (6+i):ℝ)^2 := by
    rw [pow_add]
    have hx := pow_le_pow_left₀ (by positivity) (middle_r hi) 2
    linarith [mul_le_mul_of_nonneg_left hx (by positivity : (0:ℝ) ≤ 2^(3*i)),
      mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ (2^B)^2)]
  have hn : (2^B)^2 ≤ 2^(8+3*i)*deleted B (6+i)^2 := by exact_mod_cast ht
  have hz : ((2^B)^2)^4 ≤ (2^(8+3*i))^4*(2^B)^7 := (Nat.pow_le_pow_left hn 4).trans (by
    rw [mul_pow,← pow_mul (deleted _ _)]
    exact Nat.mul_le_mul_left _ h)
  simp only [← pow_mul,← pow_add] at hz
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hz
  omega

lemma middle_product (hi : i+1 ≤ lastBlock B) :
    (256:ℝ)*(9/8)^i*(2^B)^2 < (deleted B (6+i):ℝ) * slack B (6+i) := by
  have h1 := (block_lo B (i+1)).trans (show (block B (i+1):ℝ) ≤ deleted B (6+i) by
    exact_mod_cast deleted_ge hi (by omega))
  have h2 := (mul_le_mul_of_nonneg_right (block_lo B i)
      (show (0:ℝ) ≤ (degree i:ℝ)^3 by positivity)).trans
    (show (block B i:ℝ)*(degree i:ℝ)^3 ≤ paths B (6+i) by
      exact_mod_cast paths_ge (by omega) (by omega))
  have h := mul_le_mul h1 h2 (by unfold body; positivity) (by positivity)
  unfold body degree at h
  push_cast at h
  rw [pow_succ,pow_add,mul_pow,← pow_mul (2:ℝ) i,Nat.mul_comm i 3,pow_mul (2:ℝ) 3] at h
  rw [slack,show (9/8:ℝ) = 3/8*(3/8)*8 by norm_num,mul_pow,mul_pow]
  norm_num at h
  linarith [show (0:ℝ) < ((3/8)^i)^2*8^i*(2^B)^2 by positivity]

lemma beats_quad (i : ℕ) : (12*((i:ℝ)+3))^2 < 32*256*(9/8:ℝ)^i := by
  by_cases ht : i < 14
  · interval_cases i <;> norm_num
  push Not at ht
  induction i,ht using Nat.le_induction with
  | base => norm_num
  | succ i hi ih =>
    rw [pow_succ (9/8:ℝ),Nat.cast_succ]
    have h : (14:ℝ) ≤ i := by exact_mod_cast hi
    nlinarith [sq_nonneg ((i:ℝ)-14)]

def CutWall (B r : ℕ) (s : ℝ) : Prop :=
  (2^B < 4*r ∧ (2^B)^7 < r^8) ∨ (2^B:ℝ)^2 < s ∨
  (0 < r ∧
    (∀ l : ℕ, 2^l*r ≤ 2*2^B → (2^B:ℝ)^2*l < 10*r*s) ∧
    (r^8 ≤ (2^B)^7 → (2^B:ℝ)^2*B^2 < 32*r*s))

theorem widthN_allCuts (hb : 128 ≤ B) (j k : ℕ) :
    CutWall B (deleted B (min j k)) (slack B (min j k)) := by
  generalize min j k = m
  by_cases hm : m ≤ 5
  · left
    have h := (block_lo B 0).trans (show (block B 0:ℝ) ≤ deleted B m by
      exact_mod_cast deleted_ge (Nat.zero_le _) (by omega))
    rw [body,pow_zero] at h
    have h1 : 2^B < 4 * deleted B m := by
      exact_mod_cast (show (2:ℝ)^B < 4*deleted B m by linarith [show (0:ℝ) < 2^B by positivity])
    refine ⟨h1,lt_of_not_ge fun hv => ?_⟩
    have hx : (2^B)^8 ≤ 4^8*(2^B)^7 := (Nat.pow_le_pow_left h1.le 8).trans (by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ hv)
    rw [show 4^8 = 2^16 by decide,← pow_mul,← pow_mul,← pow_add] at hx
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hx
    omega
  by_cases hc : 5+lastBlock B < m
  · right; left
    have hp : block B (lastBlock B)*degree (lastBlock B)^3 < paths B m := by
      unfold paths
      refine single_lt_sum (f := fun i => block B i * degree i ^ 3)
        (show 0 ≠ lastBlock B by unfold lastBlock; omega)
        (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_self _),hc⟩)
        (mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩) ?_ (fun _ _ _ => Nat.zero_le _)
      exact Nat.mul_pos (NeZero.pos _) (by unfold degree; positivity)
    have hx := (cap_degree hb).2.2.trans_lt (lt_of_le_of_lt (by
      rw [pow_succ']; exact Nat.mul_le_mul_right _ (capacity _ _)) hp)
    rw [slack,lt_div_iff₀ (by norm_num),mul_comm]
    exact_mod_cast hx
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 6 ≤ m by omega)
  have hi : i+1 ≤ lastBlock B := by omega
  have h := middle_product hi
  have hv := middle_log hi
  have hq := beats_quad i
  have h2 : (0:ℝ) < (2^B)^2 := by positivity
  right; right
  refine ⟨Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at hv; exact (by positivity : 0 < 2^B).not_ge hv),?_,?_⟩
  · intro l hl
    have hr : 0 < deleted B (6+i) := lt_of_lt_of_le (NeZero.pos _) (deleted_ge hi (by omega))
    have hw : 2^l ≤ 2^(4+2*i+1) := Nat.le_of_mul_le_mul_right (hl.trans ((Nat.mul_le_mul_left 2 hv).trans
      (le_of_eq (by rw [← mul_assoc,← pow_succ'])))) hr
    have hw' := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hw
    have hl' : (l:ℝ) ≤ 4+2*i+1 := by exact_mod_cast hw'
    have hx : (l:ℝ) < 10*256*(9/8:ℝ)^i := by nlinarith [Nat.cast_nonneg (α := ℝ) i]
    linarith [mul_lt_mul_of_pos_right hx h2]
  · intro hr
    have hl : (B:ℝ) ≤ 12*((i:ℝ)+3) := by exact_mod_cast middle_bias hi hr
    linarith [mul_lt_mul_of_pos_right ((pow_le_pow_left₀ (by positivity) hl 2).trans_lt hq) h2]
theorem widthN_cut_mono (hb : 128 ≤ B) (j k : ℕ) {s : ℝ}
    (hr : deleted B (min j k) ≤ r) (hs : slack B (min j k) ≤ s) : CutWall B r s := by
  have hr8 := Nat.pow_le_pow_left hr 8
  have h0 : 0 ≤ slack B (min j k) := by unfold slack; positivity
  rcases widthN_allCuts hb j k with ⟨h,h'⟩|h|⟨hp,hl,hq⟩
  · exact Or.inl ⟨by omega,by omega⟩
  · exact Or.inr (Or.inl (h.trans_le hs))
  right; right
  refine ⟨hp.trans_le hr,fun l he => ?_,fun he => ?_⟩
  · apply (hl l ((Nat.mul_le_mul_left _ hr).trans he)).trans_le
    gcongr
  · apply (hq (hr8.trans he)).trans_le
    gcongr

end
end RhoFloor.Track65
