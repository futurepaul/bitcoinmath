module

public import RhoFloor.Frontier.Track66TraceOrder
@[expose] public section
namespace RhoFloor.Track66
open Matrix Finset
open scoped Matrix
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R E : Mat ι} {k : ℚ}

theorem cov_le (h : R.PosDef) {a b : Vec ι} (hk : (R⁻¹ * cov a b).trace ≤ k)
    (x : Vec ι) : (a ⬝ᵥ x)^2 + (b ⬝ᵥ x)^2 ≤ k * (x ⬝ᵥ R *ᵥ x) := by
  rw [cov_trace] at hk
  apply le_trans (add_le_add (inverse_cs h a x) (inverse_cs h b x))
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right hk (qnn h.posSemidef _)

theorem good_pd (h : R.PosDef) {a b : Vec ι} (hk : (R⁻¹ * cov a b).trace ≤ k)
    (hk1 : k < 1) : (R - cross a b).PosDef ∧ (R + cross a b).PosDef := by
  have both (x : Vec ι) (hx : x ≠ 0) :
      x ⬝ᵥ cross a b *ᵥ x < x ⬝ᵥ R *ᵥ x ∧ -(x ⬝ᵥ cross a b *ᵥ x) < x ⬝ᵥ R *ᵥ x := by
    have lt := (cov_le h hk x).trans_lt (mul_lt_of_lt_one_left (qpos h hx) hk1)
    rw [cross_mv, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dotProduct_comm x a, dotProduct_comm x b]
    constructor <;> linarith only [lt, sq_nonneg (a ⬝ᵥ x - b ⬝ᵥ x), sq_nonneg (a ⬝ᵥ x + b ⬝ᵥ x)]
  constructor
  · refine posDef_iff_dotProduct_mulVec.mpr ⟨h.1.sub (cross_symm _ _), fun x hx => ?_⟩
    rw [star_trivial, sub_mulVec, dotProduct_sub]
    exact sub_pos.mpr (both x hx).1
  refine posDef_iff_dotProduct_mulVec.mpr ⟨h.1.add (cross_symm _ _), fun x hx => ?_⟩
  rw [star_trivial, add_mulVec, dotProduct_add]
  linarith only [(both x hx).2]

theorem cross_square_le (h : R.PosDef) {a b : Vec ι} (hk : (R⁻¹ * cov a b).trace ≤ k)
    (x : Vec ι) :
    (cross a b *ᵥ x) ⬝ᵥ R⁻¹ *ᵥ cross a b *ᵥ x ≤ k^2 * (x ⬝ᵥ R *ᵥ x) := by
  let y := R⁻¹ *ᵥ cross a b *ᵥ x
  have hc : ((cross a b *ᵥ x) ⬝ᵥ y)^2 ≤
      ((a ⬝ᵥ x)^2 + (b ⬝ᵥ x)^2) * ((a ⬝ᵥ y)^2 + (b ⬝ᵥ y)^2) := by
    rw [cross_mv, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    linarith only [sq_nonneg ((a ⬝ᵥ x) * (a ⬝ᵥ y) - (b ⬝ᵥ x) * (b ⬝ᵥ y))]
  have hh := hc.trans (mul_le_mul (cov_le h hk x) (cov_le h hk y)
    (by positivity) ((show 0 ≤ (a ⬝ᵥ x)^2 + (b ⬝ᵥ x)^2 by positivity).trans (cov_le h hk x)))
  rw [show R *ᵥ y = cross a b *ᵥ x from solve h _, dotProduct_comm y] at hh
  by_cases hz : cross a b *ᵥ x = 0
  · rw [hz, zero_dotProduct]
    exact mul_nonneg (sq_nonneg _) (qnn h.posSemidef _)
  apply le_of_mul_le_mul_right _ (qpos h.inv hz)
  dsimp [y] at hh
  linarith only [hh]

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

theorem signedRank2_traceAvg_le {D : Mat ι} (hd : D.PosSemidef) (h : R.PosDef)
    {u v : Vec ι} (hk : (R⁻¹ * cov u v).trace ≤ k) (hk0 : 0 ≤ k) (hk1 : k < 1) :
    let W := R⁻¹ * D * R⁻¹
    (phi D (R - cross u v) + phi D (R + cross u v))/2 - phi D R ≤
      (1-k^2)⁻¹ * (W * cross u v * R⁻¹ * cross u v).trace := by
  intro W
  obtain ⟨hm, hp⟩ := good_pd h hk hk1
  have hc : 0 < 1-k^2 := by nlinarith
  have ht := weighted_mono hd (avg_quad h (cross_symm u v) hc (cross_square_le h hk) hm hp)
  rw [mul_sub, mul_smul_comm, mul_add, trace_sub, trace_smul, trace_add, smul_eq_mul,
    mul_smul_comm, trace_smul, smul_eq_mul, ← mul_assoc, trace_mul_cycle] at ht
  simp only [W, phi, mul_assoc] at ht ⊢
  linarith only [ht]
