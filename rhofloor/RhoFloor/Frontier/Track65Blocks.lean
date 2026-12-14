module
public import RhoFloor.Frontier.Track65Diagonal

@[expose] public section
namespace RhoFloor.Track65
open Finset
noncomputable section

def lastBlock (B : ℕ) := B/2 - 4
def degree (i : ℕ) : ℕ := 2^(5+i)
def body (B i : ℕ) : ℝ := 3/10 * 2^B * (3/8)^i
def block (B i : ℕ) := max (degree i) ⌊body B i⌋₊
def blocks (B : ℕ) := range (lastBlock B + 1)
def width (B : ℕ) := ∑ i ∈ blocks B, block B i
def gates (B : ℕ) := ∑ i ∈ blocks B, block B i * degree i

lemma capacity (B i : ℕ) : degree i ≤ block B i := le_max_left ..

instance (B i : ℕ) : NeZero (block B i) :=
  ⟨ne_of_gt ((show 0 < degree i by unfold degree; positivity).trans_le (capacity B i))⟩

lemma block_lo (B i : ℕ) : 31/32 * body B i ≤ block B i := by
  have h : (32:ℝ) ≤ block B i := by
    exact_mod_cast (show 32 ≤ block B i from le_trans
      (Nat.pow_le_pow_right (by decide) (by omega : 5 ≤ 5+i) : 2^5 ≤ degree i) (capacity B i))
  have h' : (⌊body B i⌋₊:ℝ) ≤ block B i := by exact_mod_cast le_max_right ..
  linarith [Nat.lt_floor_add_one (body B i)]

lemma block_hi (B i : ℕ) : (block B i:ℝ) ≤ body B i + degree i := by
  unfold block
  rw [Nat.cast_max,max_le_iff]
  have h : 0 ≤ body B i := by unfold body; positivity
  exact ⟨by linarith,by linarith [Nat.floor_le h, Nat.cast_nonneg (α := ℝ) (degree i)]⟩

lemma degree_step (i : ℕ) : degree (i+1) = degree i * 2 := by
  rw [degree,degree,← Nat.add_assoc,pow_succ]

lemma budget_geo (t : ℕ) (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) :
    ∑ i ∈ range t, r^i ≤ 1/(1-r) := by
  rw [le_div_iff₀ (by linarith),mul_sub,mul_one]
  have he := geom_sum_mul r t
  rw [mul_sub,mul_one] at he
  linarith [pow_nonneg hr t]

lemma degree_sums (t : ℕ) :
    (∑ i ∈ range (t+1), degree i) ≤ 2 * degree t ∧
    3 * (∑ i ∈ range (t+1), (degree i)^2) ≤ 4 * (degree t)^2 := by
  induction t with
  | zero => decide
  | succ t ih =>
    simp only [sum_range_succ _ (t+1), degree_step t, mul_pow]
    omega

variable {B : ℕ}

lemma cap_degree (hb : 128 ≤ B) :
    100 * degree (lastBlock B) ≤ 2^B ∧ (degree (lastBlock B))^2 ≤ 4 * 2^B ∧
    4 * (2^B)^2 ≤ (degree (lastBlock B))^4 := by
  unfold degree lastBlock
  refine ⟨?_,?_,?_⟩
  · apply (Nat.mul_le_mul_right _ (show 100 ≤ 2^7 by decide)).trans
    rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [← pow_mul,show 4 = 2^2 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [← pow_mul,← pow_mul,show 4 = 2^2 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem block_budget (hb : 128 ≤ B) : 2 * width B ≤ 2^B ∧ 3 * gates B ≤ 132 * 2^B := by
  obtain ⟨hs,ht,_⟩ := cap_degree hb
  obtain ⟨hu,hv⟩ := degree_sums (lastBlock B)
  have hu' : (∑ i ∈ blocks B, (degree i:ℝ)) * 100 ≤ 2 * 2^B := by
    exact_mod_cast (show (∑ i ∈ blocks B, degree i) * 100 ≤ 2*2^B by unfold blocks; omega)
  have hv' : 3 * (∑ i ∈ blocks B, (degree i:ℝ)^2) ≤ 16 * 2^B := by
    exact_mod_cast (show 3 * (∑ i ∈ blocks B, (degree i)^2) ≤ 16*2^B by unfold blocks; omega)
  have h1 : (∑ i ∈ blocks B, body B i) ≤ (12/25:ℝ)*2^B := by
    unfold body blocks
    rw [← Finset.mul_sum]
    linarith [mul_le_mul_of_nonneg_left
      (budget_geo (lastBlock B+1) (3/8) (by norm_num) (by norm_num))
        (by positivity : (0:ℝ) ≤ 2^B)]
  have h2 : (∑ i ∈ blocks B, body B i * degree i) ≤ (192/5:ℝ)*2^B := by
    have e (i : ℕ) : body B i * degree i = 48/5 * 2^B * (3/4:ℝ)^i := by
      unfold body degree
      push_cast
      rw [pow_add,show (3/4:ℝ) = 3/8*2 by norm_num,mul_pow]
      ring
    simp_rw [e]
    rw [← Finset.mul_sum]
    unfold blocks
    linarith [mul_le_mul_of_nonneg_left
      (budget_geo (lastBlock B+1) (3/4) (by norm_num) (by norm_num))
        (by positivity : (0:ℝ) ≤ 2^B)]
  have h3 := sum_le_sum (s := blocks B) (fun i _ => block_hi B i)
  have h4 := sum_le_sum (s := blocks B) (fun i _ =>
    mul_le_mul_of_nonneg_right (block_hi B i) (Nat.cast_nonneg (degree i)))
  rw [sum_add_distrib] at h3
  simp only [add_mul,sum_add_distrib,← sq] at h4
  constructor
  · unfold width
    exact_mod_cast (show 2*(∑ i ∈ blocks B, (block B i:ℝ)) ≤ 2^B by linarith)
  · unfold gates
    exact_mod_cast (show 3*(∑ i ∈ blocks B, (block B i:ℝ)*degree i) ≤ 132*2^B by
      linarith [show (0:ℝ) ≤ 2^B by positivity])
end
end RhoFloor.Track65
