module

public import RhoFloor.Frontier.Track73Trace

@[expose] public section
namespace RhoFloor.Track73
open Matrix Finset
open scoped Matrix
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R E B : Mat ι} {k : ℚ}

/-- Polarized Gershgorin domination. -/
structure Major (B E : Mat ι) : Prop where
  psd : B.PosSemidef
  sym : E.IsHermitian
  bound : ∀ x y : Vec ι, 2 * (x ⬝ᵥ E *ᵥ y) ≤ x ⬝ᵥ B *ᵥ x + y ⬝ᵥ B *ᵥ y

theorem cov_le (h : R.PosDef) (hb : B.PosSemidef) (x : Vec ι) :
    x ⬝ᵥ B *ᵥ x ≤ (R⁻¹ * B).trace * (x ⬝ᵥ R *ᵥ x) := by
  have ht : (B * vecMulVec x x).trace ≤ (B * ((x ⬝ᵥ R *ᵥ x) • R⁻¹)).trace := by
    apply weighted_mono hb
    intro a
    rw [vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul,
      dotProduct_comm x a, ← sq, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_comm]
    exact inverse_cs h a x
  rwa [mul_vecMulVec, trace_vecMulVec, dotProduct_comm, mul_smul_comm, trace_smul,
    smul_eq_mul, trace_mul_comm, mul_comm] at ht

theorem good_pd (h : R.PosDef) (hb : Major B E) (hk : (R⁻¹ * B).trace ≤ k)
    (hk1 : k < 1) : (R - E).PosDef ∧ (R + E).PosDef := by
  have both (x : Vec ι) (hx : x ≠ 0) :
      x ⬝ᵥ E *ᵥ x < x ⬝ᵥ R *ᵥ x ∧ -(x ⬝ᵥ E *ᵥ x) < x ⬝ᵥ R *ᵥ x := by
    have lt := (cov_le h hb.psd x).trans_lt (mul_lt_of_lt_one_left (qpos h hx) (hk.trans_lt hk1))
    have hn := hb.bound (-x) x
    simp only [neg_dotProduct, mulVec_neg, dotProduct_neg, neg_neg] at hn
    constructor <;> linarith only [lt, hn, hb.bound x x]
  constructor
  · refine posDef_iff_dotProduct_mulVec.mpr ⟨h.1.sub hb.sym, fun x hx => ?_⟩
    rw [star_trivial, sub_mulVec, dotProduct_sub]
    exact sub_pos.mpr (both x hx).1
  refine posDef_iff_dotProduct_mulVec.mpr ⟨h.1.add hb.sym, fun x hx => ?_⟩
  rw [star_trivial, add_mulVec, dotProduct_add]
  linarith only [(both x hx).2]

/-- Test the polarized estimate at (q x, Q E x). This avoids any factorization of B. -/
theorem sandwich (h : R.PosDef) (hb : Major B E) (x : Vec ι) :
    (E *ᵥ x) ⬝ᵥ R⁻¹ *ᵥ E *ᵥ x ≤ (R⁻¹ * B).trace * (x ⬝ᵥ B *ᵥ x) := by
  let y := R⁻¹ *ᵥ E *ᵥ x
  let q := (R⁻¹ * B).trace
  have hy := cov_le h hb.psd y
  rw [show R *ᵥ y = E *ᵥ x from solve h _, dotProduct_comm y (E *ᵥ x)] at hy
  have hq : 0 ≤ q := weighted_nonneg h.inv.posSemidef (qnn hb.psd)
  rcases hq.eq_or_lt with hz | hp
  · have hn := hb.bound x y
    have hx := cov_le h hb.psd x
    rw [← move hb.sym] at hn
    change 0 = (R⁻¹ * B).trace at hz
    rw [← hz, zero_mul] at hy hx ⊢
    exact le_trans (show (E *ᵥ x) ⬝ᵥ y ≤ 0 by linarith only [hy,hx,hn]) le_rfl
  have hn := hb.bound (q • x) y
  rw [smul_dotProduct, smul_eq_mul, ← move hb.sym, smul_dotProduct, mulVec_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul] at hn
  apply le_of_mul_le_mul_left _ hp
  dsimp only [q,y] at *
  linarith only [hy,hn]

theorem square_le (h : R.PosDef) (hb : Major B E) (hk : (R⁻¹ * B).trace ≤ k)
    (x : Vec ι) :
    (E *ᵥ x) ⬝ᵥ R⁻¹ *ᵥ E *ᵥ x ≤ k^2 * (x ⬝ᵥ R *ᵥ x) := by
  have hq := weighted_nonneg h.inv.posSemidef (qnn hb.psd)
  refine (sandwich h hb x).trans ?_
  rw [sq, mul_assoc]
  exact mul_le_mul hk ((cov_le h hb.psd x).trans
    (mul_le_mul_of_nonneg_right hk (qnn h.posSemidef _))) (qnn hb.psd _) (hq.trans hk)

theorem trace_product {W : Mat ι} (hw : W.PosDef) (h : R.PosDef) (hb : Major B E) :
    (W * E * R⁻¹ * E).trace ≤ (R⁻¹ * B).trace * (W * B).trace := by
  rw [mul_assoc, mul_assoc, ← smul_eq_mul (R⁻¹ * B).trace, ← trace_smul, ← mul_smul_comm]
  apply weighted_mono hw.posSemidef
  intro x
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← move hb.sym, smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact sandwich h hb x

private theorem mean_le (h : R.PosDef) (he : E.IsHermitian) (hc : 0 < 1 - k^2)
    (hb : ∀ y, (E *ᵥ y) ⬝ᵥ R⁻¹ *ᵥ E *ᵥ y ≤ k^2 * (y ⬝ᵥ R *ᵥ y)) (v x y : Vec ι) :
    2 * (v ⬝ᵥ x) - x ⬝ᵥ R *ᵥ x - y ⬝ᵥ R *ᵥ y + 2 * (x ⬝ᵥ E *ᵥ y) ≤
    v ⬝ᵥ R⁻¹ *ᵥ v + (1 - k^2)⁻¹ * ((E *ᵥ R⁻¹ *ᵥ v) ⬝ᵥ R⁻¹ *ᵥ E *ᵥ R⁻¹ *ᵥ v) := by
  have ht := res_variational h (v + E *ᵥ y) x
  simp only [mulVec_add, add_dotProduct, dotProduct_add,
    h.inv.1.isSymm.dotProduct_mulVec_comm (x := v) (y := E *ᵥ y),
    dotProduct_comm (E *ᵥ y) x, move he, he.isSymm.dotProduct_mulVec_comm (x := y)] at ht
  have hs := res_variational h (E *ᵥ R⁻¹ *ᵥ v) ((1 - k^2) • y)
  simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, move he] at hs
  rw [← sub_le_iff_le_add', inv_mul_eq_div, le_div_iff₀ hc]
  rw [dotProduct_comm (R⁻¹ *ᵥ E *ᵥ y) (E *ᵥ y)] at ht
  rw [move he (R⁻¹ *ᵥ v)]
  linarith only [mul_le_mul_of_nonneg_right ht hc.le, mul_le_mul_of_nonneg_right (hb y) hc.le, hs]

private theorem avg_quad (h : R.PosDef) (he : E.IsHermitian) (hc : 0 < 1 - k^2)
    (hb : ∀ y, (E *ᵥ y) ⬝ᵥ R⁻¹ *ᵥ E *ᵥ y ≤ k^2 * (y ⬝ᵥ R *ᵥ y))
    (hm : (R - E).PosDef) (hp : (R + E).PosDef) (v : Vec ι) :
    v ⬝ᵥ ((1/2 : ℚ) • ((R - E)⁻¹ + (R + E)⁻¹) - R⁻¹) *ᵥ v ≤
    v ⬝ᵥ ((1 - k^2)⁻¹ • (R⁻¹ * E * R⁻¹ * E * R⁻¹)) *ᵥ v := by
  let p := (R - E)⁻¹ *ᵥ v
  let n := (R + E)⁻¹ *ᵥ v
  have cp : p ⬝ᵥ R *ᵥ p - p ⬝ᵥ E *ᵥ p = v ⬝ᵥ p := by
    rw [← dotProduct_sub, ← sub_mulVec, show (R - E) *ᵥ p = v from solve hm _, dotProduct_comm]
  have cn : n ⬝ᵥ R *ᵥ n + n ⬝ᵥ E *ᵥ n = v ⬝ᵥ n := by
    rw [← dotProduct_add, ← add_mulVec, show (R + E) *ᵥ n = v from solve hp _, dotProduct_comm]
  have ht := mean_le h he hc hb v ((1/2 : ℚ) • (p+n)) ((1/2 : ℚ) • (p-n))
  simp only [mulVec_smul, mulVec_add, mulVec_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub,
    he.isSymm.dotProduct_mulVec_comm (x := n) (y := p)] at ht
  simp only [sub_mulVec, smul_mulVec, add_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    dotProduct_add, ← mulVec_mulVec]
  rw [← move h.inv.1 v (E *ᵥ _), ← move he]
  dsimp only [p, n] at cp cn ht
  linarith only [cp, cn, ht]

theorem traceAvg_le {D : Mat ι} (hd : D.PosSemidef) (h : R.PosDef)
    (hb : Major B E) (hk : (R⁻¹ * B).trace ≤ k) (hk0 : 0 ≤ k) (hk1 : k < 1) :
    let W := R⁻¹ * D * R⁻¹
    (phi D (R - E) + phi D (R + E))/2 - phi D R ≤
      (1-k^2)⁻¹ * (W * E * R⁻¹ * E).trace := by
  intro W
  obtain ⟨hm, hp⟩ := good_pd h hb hk hk1
  have hc : 0 < 1-k^2 := by nlinarith
  have ht := weighted_mono hd (avg_quad h hb.sym hc (square_le h hb hk) hm hp)
  rw [mul_sub, mul_smul_comm, mul_add, trace_sub, trace_smul, trace_add, smul_eq_mul,
    mul_smul_comm, trace_smul, smul_eq_mul, ← mul_assoc, trace_mul_cycle] at ht
  simp only [W, phi, mul_assoc] at ht ⊢
  linarith only [ht]
