module

public import RhoFloor.Frontier.Track73Resolvent
@[expose] public section
namespace RhoFloor.Track73
open Matrix Finset
open scoped Matrix
noncomputable section

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] {R S : Mat ι}
variable (B E : J → Mat ι) (hb : ∀ i, Major (B i) (E i))

include hb in
omit [Fintype J] in
theorem mass_nn (h : R.PosDef) (i : J) : 0 ≤ (R * B i).trace :=
  weighted_nonneg h.posSemidef (qnn (hb i).psd)

variable {D : Mat ι}

include hb in
theorem mass_le (hdom : (D - ∑ i, B i).PosSemidef) (h : R.PosDef) (L : Finset J) :
    ∑ i ∈ L, (R * B i).trace ≤ (D * R).trace := by
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ L) (fun i _ _ => mass_nn B E hb h i)).trans
  have ht := weighted_nonneg hdom (qnn h.posSemidef)
  rw [sub_mul, trace_sub, trace_mul_comm _ R, trace_mul_comm _ R, Finset.mul_sum, trace_sum,
    trace_mul_comm R D] at ht
  exact sub_nonneg.mp ht

omit [Fintype J] in
theorem shift_decrease (hD : D.PosDef) (hS : S.PosDef) (δ : ℚ) (h : (S + δ • D).PosDef) :
    let R := S + δ • D
    phi D R + δ * (D * (R⁻¹ * D * R⁻¹)).trace ≤ phi D S := by
  intro R
  have hh (v : Vec ι) :
      v ⬝ᵥ (R⁻¹ + δ • (R⁻¹ * D * R⁻¹)) *ᵥ v ≤ v ⬝ᵥ S⁻¹ *ᵥ v := by
    have hu := res_variational hS v (R⁻¹ *ᵥ v)
    have he : S *ᵥ R⁻¹ *ᵥ v + δ • (D *ᵥ R⁻¹ *ᵥ v) = v := by
      rw [← smul_mulVec, ← add_mulVec]
      exact solve h _
    rw [eq_sub_of_add_eq he, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      dotProduct_comm (R⁻¹ *ᵥ v) v, move (show R⁻¹.IsHermitian from h.inv.1)] at hu
    simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec]
    linarith only [hu]
  simpa only [phi, mul_add, mul_smul_comm, trace_add, trace_smul, smul_eq_mul] using
    weighted_mono hD.posSemidef hh

/- Averaging a weighted sum controls the product by AM-GM, saving a factor four. -/
omit [Fintype J] in
theorem select_product (L : Finset J) (hl : L.Nonempty) (q w : J → ℚ) {P H k δ : ℚ}
    (hnq : ∀ i, 0 ≤ q i) (hnw : ∀ i, 0 ≤ w i) (hp : 0 < P) (hh : 0 < H)
    (hq : ∑ i ∈ L, q i ≤ P) (hw : ∑ i ∈ L, w i ≤ H)
    (hk : 2 * P ≤ k * L.card) (hd : P ≤ (1-k^2) * δ * (L.card : ℚ)^2) :
    ∃ i ∈ L, q i ≤ k ∧ q i * w i ≤ (1-k^2) * (δ * H) := by
  let n := (L.card : ℚ)
  have hn : 0 < n := by unfold n; exact_mod_cast card_pos.mpr hl
  have ht : ∑ i ∈ L, n * (q i * H + w i * P) ≤ ∑ _i ∈ L, 2 * P * H := by
    rw [← Finset.mul_sum, sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, sum_const,
      nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ hn.le
    linarith only [mul_le_mul_of_nonneg_right hq hh.le, mul_le_mul_of_nonneg_right hw hp.le]
  obtain ⟨i,hi,he⟩ := exists_le_of_sum_le hl ht
  refine ⟨i,hi,?_,?_⟩
  · apply le_of_mul_le_mul_right _ (mul_pos hn hh)
    change 2 * P ≤ k * n at hk
    linarith only [he, mul_le_mul_of_nonneg_right hk hh.le,
      mul_nonneg hn.le (mul_nonneg (hnw i) hp.le)]
  apply le_of_mul_le_mul_right _ (show 0 < n^2 * P * H by positivity)
  have hs := pow_le_pow_left₀ (mul_nonneg hn.le (add_nonneg
    (mul_nonneg (hnq i) hh.le) (mul_nonneg (hnw i) hp.le))) he 2
  change P ≤ (1-k^2) * δ * n^2 at hd
  linarith only [hs, sq_nonneg (n * (q i * H - w i * P)),
    mul_le_mul_of_nonneg_right hd (show 0 ≤ P * H^2 by positivity)]

variable [Nonempty ι]

include hb in
theorem bss_barrier_step_exists (hD : D.PosDef)
    (hdom : (D - ∑ i, B i).PosSemidef) (L : Finset J) (hl : L.Nonempty)
    (hs : S.PosDef) {P k δ : ℚ} (hp : 0 < P) (hphi : phi D S ≤ P)
    (hk0 : 0 ≤ k) (hk1 : k < 1) (hδ : 0 < δ)
    (hk : 2 * P ≤ k * L.card) (hd : P ≤ (1-k^2) * δ * (L.card : ℚ)^2) :
    ∃ i ∈ L, ∃ s : ℚ, s^2 = 1 ∧
      (S + δ • D - s • E i).PosDef ∧
      phi D (S + δ • D - s • E i) ≤ phi D S := by
  let R := S + δ • D
  let W := R⁻¹ * D * R⁻¹
  have hr : R.PosDef := hs.add (hD.smul hδ)
  have hw : W.PosDef := by
    have h := hD.conjTranspose_mul_mul_same hr.inv.mulVec_injective
    rwa [hr.inv.1.eq] at h
  have hh : 0 < (D * W).trace := weighted_pos hD hw
  have hs' : phi D R + δ * (D * W).trace ≤ phi D S := shift_decrease hD hs δ hr
  have ht : phi D R ≤ P := (le_add_of_nonneg_right (mul_pos hδ hh).le).trans (hs'.trans hphi)
  obtain ⟨i,hi,hlow,hprod⟩ := select_product L hl _ _ (mass_nn B E hb hr.inv)
    (mass_nn B E hb hw) hp hh ((mass_le B E hb hdom hr.inv L).trans ht) (mass_le B E hb hdom hw L) hk hd
  have hc : 0 < 1-k^2 := by nlinarith
  have hav := traceAvg_le hD.posSemidef hr (hb i) hlow hk0 hk1
  have hf := trace_product hw hr (hb i)
  have hv := hav.trans ((inv_mul_le_iff₀ hc).mpr (hf.trans hprod))
  obtain ⟨hm, ha⟩ := good_pd hr (hb i) hlow hk1
  refine ⟨i,hi,?_⟩
  by_cases he : phi D (R - E i) ≤ phi D S
  · exact ⟨1, by norm_num, by rw [one_smul]; exact hm, by rw [one_smul]; exact he⟩
  refine ⟨-1, by norm_num, ?_, ?_⟩
  · rw [neg_one_smul, sub_neg_eq_add]; exact ha
  rw [neg_one_smul, sub_neg_eq_add]
  change phi D (R + E i) ≤ phi D S
  change (phi D (R - E i) + phi D (R + E i)) / 2 -
    phi D R ≤ δ * (D * W).trace at hv
  linarith only [hv, hs', he]


def signedSum (L : Finset J) (s : J → ℚ) : Mat ι :=
  ∑ i ∈ L, s i • E i

omit [Nonempty ι] [Fintype J] in
theorem start_phi (hD : D.PosDef) {u : ℚ} (hu : 0 < u) :
    phi D (u • D) = Fintype.card ι / u := by
  have h := hD.smul hu
  have he := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h.isUnit)
  rw [eq_div_iff hu.ne', mul_comm, phi, ← smul_eq_mul, ← trace_smul, ← Matrix.smul_mul,
    he, trace_one]

include hb in
/-- A schedule is checked at the actual number of remaining coordinates. -/
theorem bss_schedule (hD : D.PosDef) (hdom : (D - ∑ i, B i).PosSemidef)
    (u : ℕ → ℚ) (T : ℕ) (ht : T < Fintype.card J)
    {P : ℚ} (hp : 0 < P)
    (hu : 0 < u 0) (hstart : Fintype.card ι / u 0 ≤ P)
    (hstep : ∀ t < T, let n := (Fintype.card J : ℚ) - t
      ∃ k : ℚ, 0 ≤ k ∧ k < 1 ∧ 0 < u (t+1) - u t ∧ 2 * P ≤ k * n ∧ P ≤ (1-k^2) * (u (t+1) - u t) * n^2) :
    ∃ L : Finset J, L.card = T ∧ ∃ s : J → ℚ, (∀ i, s i ^ 2 = 1) ∧
      (u T • D - signedSum E L s).PosDef ∧
      phi D (u T • D - signedSum E L s) ≤ P := by
  classical
  induction T with
  | zero =>
    refine ⟨∅,rfl,fun _ => 1, fun _ => by norm_num, ?_, ?_⟩
    · simpa [signedSum] using hD.smul hu
    simpa [signedSum, start_phi hD hu] using hstart
  | succ T ih =>
    obtain ⟨L,hL,s,hs,hpd,hphi⟩ := ih (by omega) (fun t hh => hstep t (by omega))
    have hcard : (Lᶜ.card : ℚ) = (Fintype.card J : ℚ) - T := by
      rw [card_compl, hL, Nat.cast_sub (by omega)]
    have hl : Lᶜ.Nonempty := card_pos.mp (by rw [card_compl, hL]; omega)
    obtain ⟨k,hk0,hk1,hd,hk,hsz⟩ := hstep T (by omega)
    obtain ⟨i,hi,z,hz,hp',hr⟩ := bss_barrier_step_exists B E hb hD hdom Lᶜ hl hpd hp
      hphi hk0 hk1 hd (hcard ▸ hk) (hcard ▸ hsz)
    have hi' := mem_compl.mp hi
    let s' := Function.update s i z
    have he : signedSum E (insert i L) s' =
        z • E i + signedSum E L s := by
      rw [signedSum, sum_insert hi', show s' i = z from Function.update_self ..]
      exact congrArg (_ + ·) (sum_congr rfl fun j hj => by
        rw [show s' j = s j from Function.update_of_ne (by rintro rfl; contradiction) ..])
    refine ⟨insert i L, by rw [card_insert_of_notMem hi', hL], s', fun j => ?_, ?_⟩
    · by_cases hj : j = i <;> simp [s', hj, hz, hs]
    have hid : u (T+1) • D - signedSum E (insert i L) s' =
        u T • D - signedSum E L s + (u (T+1) - u T) • D -
          z • E i := by rw [he, sub_smul]; abel
    rw [hid]
    exact ⟨hp',hr.trans hphi⟩
