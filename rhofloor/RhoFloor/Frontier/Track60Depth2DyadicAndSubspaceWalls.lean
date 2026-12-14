module

public import RhoFloor.Frontier.Track57PolyRankWeilAndKernelWalls

public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section
namespace RhoFloor.Track60
open AlmanSuperlogRigidityFloor Track57 Finset
open scoped Matrix
noncomputable section

section Wires
variable {ι κ : Type} [Fintype ι] [Fintype κ] {m : ℕ}

private def colCost (c : Depth2LinearCircuit ι κ (ZMod 2) m) (j : Fin m) :=
  #{i | c.U i j ≠ 0}
private def rowCost (c : Depth2LinearCircuit ι κ (ZMod 2) m) (j : Fin m) :=
  #{k | c.V j k ≠ 0}

private theorem split_cost (c : Depth2LinearCircuit ι κ (ZMod 2) m)
    (H : Finset (Fin m)) {r : ℕ} (hr : H.card ≤ r) :
    matrixRigidity c.toMatrix r ≤ matNnz c.S + ∑ j ∈ Hᶜ, colCost c j * rowCost c j := by
  classical
  let U := c.U.submatrix id (fun j : H => j.val)
  let V := c.V.submatrix (fun j : H => j.val) id
  have h : (U * V).rank ≤ r := (Matrix.rank_mul_le_left U V).trans
    ((Matrix.rank_le_card_width U).trans (by simpa using hr))
  apply (matrixRigidity_le_of_rank_le h).trans
  let T (j : Fin m) : Finset (ι × κ) := ({i | c.U i j ≠ 0} : Finset ι) ×ˢ ({k | c.V j k ≠ 0} : Finset κ)
  let S : Finset (ι × κ) := {p | c.S p.1 p.2 ≠ 0}
  have he : S.card = matNnz c.S := by simp [S, matNnz]
  rw [← he]
  apply le_trans _ ((card_union_le S (Hᶜ.biUnion T)).trans
    (Nat.add_le_add_left (card_biUnion_le.trans (by simp [T, colCost, rowCost])) _))
  apply card_le_card
  rintro ⟨i,k⟩ hx
  simp only [mem_filter, mem_univ, true_and] at hx
  by_contra hbad
  simp only [S,T,mem_union,mem_filter,mem_univ,true_and,mem_biUnion,mem_product,
    not_or,not_not,not_exists,not_and] at hbad
  apply hx
  change (c.U * c.V + c.S) i k = (U * V) i k
  rw [Matrix.add_apply, hbad.1, add_zero, Matrix.mul_apply, Matrix.mul_apply,
    ← sum_add_sum_compl H, sum_subtype H (fun j => Iff.rfl)]
  rw [sum_eq_zero (s := Hᶜ), add_zero]
  · rfl
  · intro j hj
    by_cases h0 : c.U i j = 0
    · rw [h0, zero_mul]
    rw [hbad.2 j hj h0, mul_zero]

/- The two branches pay respectively for a retained rank and a discarded rectangle.
At the crossing (2*d ≤ w < 4*d), the slack is 2*w - 2*d - w^2/(4*d) = ((4*d - w)*(w - 2*d) + 2*d*w)/(4*d). -/
private def reserve (w d : ℝ) := if 2*d ≤ w then 2*w-d else w^2/(2*d)

private theorem reserve_bounds {w d : ℝ} (hw : 0 ≤ w) (hd : 0 < d) :
    0 ≤ reserve w d ∧ reserve w d ≤ 2*w ∧ (reserve w d = 0 → w = 0) := by
  unfold reserve
  split
  · constructor
    · linarith
    exact ⟨by linarith, fun _ => by linarith⟩
  · refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_, ?_⟩
    · nlinarith
    · intro h
      exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp h).resolve_right (by positivity))

private theorem pay_gate {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < d) :
    (if 2*d ≤ a+b then d else a*b/d) ≤ reserve (a+b) d - reserve (a+b) (d*2) := by
  unfold reserve
  split_ifs with h h'
  · linarith
  · rw [le_sub_comm, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (le_of_not_ge h'))]
  · linarith
  · field_simp
    nlinarith [sq_nonneg (a-b)]

private def budget (c : Depth2LinearCircuit ι κ (ZMod 2) m) (d : ℝ) :=
  2 * matNnz c.S / d + ∑ j, reserve (colCost c j + (rowCost c j : ℝ)) d

private theorem pay_scale (c : Depth2LinearCircuit ι κ (ZMod 2) m) {d : ℝ} (hd : 0 < d)
    (H : Finset (Fin m))
    (hh : ∀ j, j ∈ H ↔ 2*d ≤ colCost c j + (rowCost c j : ℝ)) :
    d * H.card + ((matNnz c.S + ∑ j ∈ Hᶜ, colCost c j * rowCost c j : ℕ) : ℝ) / d ≤
      budget c d - budget c (d*2) := by
  unfold budget
  rw [add_sub_add_comm, ← sum_sub_distrib]
  have hs : 2 * (matNnz c.S : ℝ) / d - 2 * matNnz c.S / (d*2) = matNnz c.S / d := by ring
  rw [hs, Nat.cast_add, add_div, add_left_comm, Nat.cast_sum, sum_div]
  apply add_le_add le_rfl
  rw [← sum_add_sum_compl H (fun j => reserve _ d - reserve _ (d*2))]
  refine add_le_add ?_ (sum_le_sum fun j hj => ?_)
  · rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun j hj => by
      simpa only [ite_eq_left ((hh j).mp hj)] using
        pay_gate (a := colCost c j) (b := rowCost c j) (by positivity) (by positivity) hd
  · simpa only [Nat.cast_mul, ite_eq_right (mt (hh j).mpr (mem_compl.mp hj))] using
      pay_gate (a := colCost c j) (b := rowCost c j) (by positivity) (by positivity) hd

private theorem scale_lb {x d : ℝ} (hx : 0 ≤ x) (hd : 0 < d) {l u r s : ℕ}
    (hl : 1 ≤ l) (hlo : 2*x ≤ d*u) (hhi : 2*d*l ≤ x)
    (h : ∀ j : ℕ, l ≤ j → j ≤ u → r ≤ j → x^2 / j ≤ s) (hlu : l < u) :
    2*x ≤ d*r + s/d := by
  by_cases hu : u < r
  · exact le_add_of_le_of_nonneg (hlo.trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hu.le) hd.le)) (by positivity)
  by_cases hr : r < l
  · have he := (div_le_iff₀ (by positivity : (0:ℝ) < l)).mp (h l le_rfl hlu.le hr.le)
    apply le_add_of_nonneg_of_le (by positivity)
    rw [le_div_iff₀ hd]
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < l)
    nlinarith [mul_le_mul_of_nonneg_left hhi hx]
  · have hr' := le_of_not_gt hr
    have hp : 0 < r := hl.trans hr'
    have he := (div_le_iff₀ (by positivity : (0:ℝ) < r)).mp (h r hr' (by omega) le_rfl)
    rw [← sub_le_iff_le_add', le_div_iff₀ hd]
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < r)
    nlinarith [sq_nonneg (x-d*r)]

private theorem budget_bounds (c : Depth2LinearCircuit ι κ (ZMod 2) m)
    {d e : ℝ} (hd : 1 ≤ d) (he : 0 < e) (hp : 0 < budget c d - budget c e) :
    budget c d - budget c e < 2*((matNnz c.U + matNnz c.V + matNnz c.S : ℕ) : ℝ) := by
  have hd' : 0 < d := by linarith
  let w (j : Fin m) : ℝ := colCost c j + (rowCost c j : ℝ)
  have hw (j) : 0 ≤ w j := by unfold w; positivity
  have hsum : ∑ j, w j = ((matNnz c.U + matNnz c.V : ℕ) : ℝ) := by
    simp only [w, sum_add_distrib, ← Nat.cast_sum, ← Nat.cast_add]
    congr 2
    · simp [matNnz, colCost, card_filter, Fintype.sum_prod_type_right]
    · simp [matNnz, rowCost, card_filter, Fintype.sum_prod_type]
  rw [Nat.cast_add, ← hsum, add_comm, mul_add, mul_sum]
  have h0 : 0 < budget c e := by
    have hs := sum_nonneg (s := univ) (fun j _ => (reserve_bounds (hw j) he).1)
    by_contra! hn
    change 2 * (matNnz c.S : ℝ) / e + ∑ j, reserve (w j) e ≤ 0 at hn
    have hz : (matNnz c.S : ℝ) = 0 := by
      have := (div_le_iff₀ he).mp (by linarith : 2 * (matNnz c.S : ℝ) / e ≤ 0)
      linarith [Nat.cast_nonneg (α := ℝ) (matNnz c.S)]
    have hall (j) : w j = 0 := by
      apply (reserve_bounds (hw j) he).2.2
      have := single_le_sum (f := fun j => reserve (w j) e)
        (fun i _ => (reserve_bounds (hw i) he).1) (mem_univ j)
      simp only [hz,mul_zero,zero_div,zero_add] at hn
      linarith [(reserve_bounds (hw j) he).1]
    change 0 < (2 * (matNnz c.S : ℝ) / d + ∑ j, reserve (w j) d) -
      (2 * (matNnz c.S : ℝ) / e + ∑ j, reserve (w j) e) at hp
    simp [hz, hall, reserve, show ¬ 2*d ≤ 0 by linarith, show ¬ 2*e ≤ 0 by linarith] at hp
  apply (sub_lt_self _ h0).trans_le
  exact add_le_add (div_le_self (by positivity) hd)
    (sum_le_sum fun j _ => (reserve_bounds (hw j) hd').2.1)

theorem dyadic_rigidity_to_depth2_wire_lb
    {A : Matrix ι κ (ZMod 2)} {r_min r_max K : ℕ} {C d0 : ℝ}
    (C_pos : 0 < C) (hK : 1 ≤ K) (hr_min : 1 ≤ r_min) (hr_ord : r_min < r_max)
    (hd0_ge_one : (1 : ℝ) ≤ d0)
    (hd0_lo : 2 * Real.sqrt C * (Fintype.card ι : ℝ) / r_max ≤ d0)
    (hd0_hi : d0 * 2 ^ K ≤ Real.sqrt C * (Fintype.card ι : ℝ) / r_min)
    (hrig : ∀ r : ℕ, r_min ≤ r → r ≤ r_max →
      C * (Fintype.card ι : ℝ) ^ 2 / r ≤ (matrixRigidity A r : ℝ))
    (circ : Depth2LinearCircuit ι κ (ZMod 2) m) (hcomp : circ.toMatrix = A) :
    (K : ℝ) * Real.sqrt C * Fintype.card ι <
      ((matNnz circ.U + matNnz circ.V + matNnz circ.S : ℕ) : ℝ) := by
  subst A
  let x := Real.sqrt C * (Fintype.card ι : ℝ)
  let d (t : ℕ) := d0 * 2^t
  have hd : 0 < d0 := by linarith
  have dp (t) : 0 < d t := by unfold d; positivity
  have hp : 0 < r_max := by omega
  have lo : 2*x ≤ d0*r_max := by
    rw [mul_assoc] at hd0_lo
    exact (div_le_iff₀ (by positivity)).mp hd0_lo
  have hi : d K * r_min ≤ x := (le_div_iff₀ (by positivity)).mp hd0_hi
  have hx : 0 < x := lt_of_lt_of_le (by have := dp K; positivity) hi
  have ht (t) (ht : t ∈ range K) : 2*x ≤ budget circ (d t) - budget circ (d (t+1)) := by
    let H : Finset (Fin m) := {j | 2*d t ≤ colCost circ j + (rowCost circ j : ℝ)}
    have hu : 2*x ≤ d t * r_max := lo.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hd.le (one_le_pow₀ (by norm_num))) (by positivity))
    have hl : 2*d t*r_min ≤ x := by
      rw [show 2*d t = d (t+1) by unfold d; rw [pow_succ]; ring]
      exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) (mem_range.mp ht)) hd.le) (by positivity)) hi
    rw [show d (t+1) = d t * 2 by simp [d,pow_succ,mul_assoc]]
    apply le_trans _ (pay_scale circ (dp t) H (by simp [H]))
    apply scale_lb hx.le (dp t) hr_min hu hl _ hr_ord
    intro j hj hj' hr
    rw [show x^2 = C * (Fintype.card ι : ℝ)^2 by unfold x; rw [mul_pow,Real.sq_sqrt C_pos.le]]
    exact (hrig j hj hj').trans (Nat.cast_le.mpr (split_cost circ H hr))
  have hs := sum_le_sum ht
  rw [sum_range_sub' (fun t => budget circ (d t)), sum_const, card_range, nsmul_eq_mul,
    show d 0 = d0 by simp [d]] at hs
  have hb := budget_bounds circ hd0_ge_one (dp K) (lt_of_lt_of_le (by positivity) hs)
  unfold x at hs
  linarith
end Wires

section Legendre
variable {B p m : ℕ} [Fact p.Prime]

private theorem scale_room (hB : 256 ≤ B) :
    16*(2^(B/4+1)*(B*B)) + 2*B ≤ 2^width B 2 * B ∧ 64*2^width B 2 ≤ 2^B := by
  have h : B ≤ 2^(B/64+6) := by
    rw [pow_add]
    have := Nat.lt_two_pow_self (n := B/64)
    norm_num
    omega
  have hw : width B 2 = B/3-3 := by simp [width]
  constructor
  · have he : 4 + (B/4+1) + (B/64+6) + 1 ≤ width B 2 := by omega
    have ha := Nat.pow_le_pow_right (by decide : 0 < 2) he
    rw [pow_add, pow_add, pow_add 2 4] at ha
    have hu := Nat.mul_le_mul_left (16*2^(B/4+1)) h
    have hc : 2 ≤ 16*2^(B/4+1)*B :=
      le_trans (by omega : 2 ≤ B) (Nat.le_mul_of_pos_left _ (by positivity))
    have hh : 16*2^(B/4+1)*B + 2 ≤ 2^width B 2 := by norm_num at ha; omega
    convert Nat.mul_le_mul_right B hh using 1
    ring
  · convert Nat.pow_le_pow_right (by decide : 0 < 2) (show 6 + width B 2 ≤ B by omega) using 1
    rw [pow_add]; norm_num

private theorem legendre_transfer (hB : 256 ≤ B) (hp : 2^B ≤ p)
    (c : Depth2LinearCircuit (ZMod p) (ZMod p) (ZMod 2) m)
    (h : c.toMatrix = legendreHankelF2 p ∨ c.toMatrix = circulantLegendreToeplitzF2 p) :
    ((B / 4 : ℕ) : ℝ) * B / 92 * p < ((matNnz c.U + matNnz c.V + matNnz c.S : ℕ) : ℝ) := by
  let K := B/4
  let l := B*B
  let u := 2^(K+1)*l
  let C := ((B:ℝ)/92)^2
  have hb : 0 < B := by omega
  have hl : 1 ≤ l := Nat.mul_pos hb hb
  have hu : l < u := lt_mul_of_one_lt_left hl (one_lt_pow₀ (by decide) (by omega))
  have hc : 0 < C := by unfold C; positivity
  have hs : Real.sqrt C = B/92 := Real.sqrt_sq (by positivity)
  obtain ⟨ha,hp'⟩ := scale_room hB
  change 16*u + 2*B ≤ _ at ha
  have hh : 46*u ≤ B*p := by
    have ht := Nat.mul_le_mul_right B (hp'.trans hp)
    rw [mul_comm p, mul_assoc] at ht
    omega
  have hz : 0 < u := by omega
  let d := 2 * Real.sqrt C * (Fintype.card (ZMod p) : ℝ) / u
  have hd : 1 ≤ d := by
    unfold d
    rw [hs,ZMod.card,le_div_iff₀ (by positivity)]
    linarith [show 46*(u:ℝ) ≤ (B:ℝ)*p by exact_mod_cast hh]
  have hi : d*2^K ≤ Real.sqrt C * (Fintype.card (ZMod p) : ℝ) / l := by
    have he : (u:ℝ) = 2^(K+1)*(l:ℝ) := by unfold u; push_cast; rfl
    unfold d
    rw [he,pow_succ]
    have : 0 < l := hl
    field_simp
    exact le_rfl
  have hr (r : ℕ) (h1 : l ≤ r) (h2 : r ≤ u) :
      C * (Fintype.card (ZMod p) : ℝ)^2 / r ≤ matrixRigidity c.toMatrix r := by
    have hw := legendre_entire_spectrum (M := 2) (r := r) (by decide) (by omega) hp
      (by unfold l at h1; omega) (by omega)
    rw [ZMod.card]
    apply le_trans _ (show (B:ℝ)^2 / (4096*(2:ℕ)) * ((p:ℝ)^2 / r) ≤
      matrixRigidity c.toMatrix r from by rcases h with e|e <;> rw [e]; exact hw.1.le; exact hw.2.le)
    unfold C
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (by push_cast; nlinarith [sq_nonneg (B:ℝ)]) (by positivity)
  have hw := dyadic_rigidity_to_depth2_wire_lb hc (show 1 ≤ K by unfold K; omega)
    hl hu hd le_rfl hi hr c rfl
  rw [hs,ZMod.card] at hw
  unfold K at hw
  linarith

theorem legendreHankelF2_depth2_wire_lb_logSq (hB : 256 ≤ B) (hp : 2^B ≤ p)
    (c : Depth2LinearCircuit (ZMod p) (ZMod p) (ZMod 2) m) (h : c.toMatrix = legendreHankelF2 p) :
    ((B / 4 : ℕ) : ℝ) * B / 92 * p < ((matNnz c.U + matNnz c.V + matNnz c.S : ℕ) : ℝ) :=
  legendre_transfer hB hp c (.inl h)

theorem circulantLegendreToeplitzF2_depth2_wire_lb_logSq (hB : 256 ≤ B) (hp : 2^B ≤ p)
    (c : Depth2LinearCircuit (ZMod p) (ZMod p) (ZMod 2) m)
    (h : c.toMatrix = circulantLegendreToeplitzF2 p) :
    ((B / 4 : ℕ) : ℝ) * B / 92 * p < ((matNnz c.U + matNnz c.V + matNnz c.S : ℕ) : ℝ) :=
  legendre_transfer hB hp c (.inr h)
end Legendre

section Subspace
variable {N m k : ℕ}

abbrev Probes (N m : ℕ) := Matrix (Fin N) (Fin m) (ZMod 2)
def wt (x : G N) := #{i | x i ≠ 0}

def rowLaw (V : Probes N m) (δ : ℝ) (y : G m) :=
  ∑ x : G N, if x ᵥ* V = y then ∏ i, (if x i = 0 then 1-δ else δ) else 0

def chi2 {α : Type} [Fintype α] (P : α → ℝ) :=
  (Fintype.card α : ℝ) * ∑ x, P x ^ 2 - 1

def weightEnum (V : Probes N m) (δ : ℝ) :=
  ∑ a ∈ univ.erase (0 : G m), ((1-2*δ)^wt (V *ᵥ a))^2

def productLaw (V : Probes N m) (δ : ℝ) (x : Fin N → G m) := ∏ i, rowLaw V δ (x i)

private theorem wt_prod (a : ℝ) (x : G N) :
    a^wt x = ∏ i, if x i = 0 then 1 else a := by
  rw [wt, ← prod_const, prod_filter]
  simp

theorem rowLaw_walsh (V : Probes N m) (δ : ℝ) (a : G m) :
    ∑ y, rowLaw V δ y * walshSign y a = (1-2*δ)^wt (V *ᵥ a) := by
  have hw (x : G N) : walshSign (x ᵥ* V) a = ∏ i, zmod2SignR (x i * (V *ᵥ a) i) := by
    change zmod2SignR ((x ᵥ* V) ⬝ᵥ a) = _
    rw [← Matrix.dotProduct_mulVec, dotProduct, zmod2SignR_sum]
  unfold rowLaw
  simp only [sum_mul,ite_mul,zero_mul]
  rw [sum_comm,wt_prod]
  simp_rw [sum_ite_eq,mem_univ,ite_true,hw,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (b : ZMod 2) =>
    (if b = 0 then 1-δ else δ) * zmod2SignR (b * (V *ᵥ a) i))]
  refine prod_congr rfl fun i _ => ?_
  rw [show (univ : Finset (ZMod 2)) = {0,1} by decide, sum_pair (by decide)]
  by_cases h : (V *ᵥ a) i = 0
  · simp [h,zmod2SignR_zero]
  · simp [zmod2_eq_one_of_ne_zero h,zmod2SignR_zero,zmod2SignR_one]; ring

private theorem ortho (x y : G m) :
    ∑ a, walshSign x a * walshSign y a = if x = y then (2:ℝ)^m else 0 := by
  have h (z a : G m) : walshSign z a = walshSign a z := by
    unfold walshSign
    rw [show dotF2 z a = dotF2 a z from dotProduct_comm z a]
  simp_rw [h x, h y, ← walshSign_add_right, sum_walshSign]
  have he : x+y = 0 ↔ x = y :=
    ⟨fun hh => funext fun i => zmod2_eq_of_add_eq_zero (congrFun hh i),
      fun hh => hh ▸ funext fun _ => zmod2_add_self _⟩
  simp only [he]

private theorem parseval (P : G m → ℝ) :
    ∑ a, (∑ x, P x * walshSign x a)^2 = (2:ℝ)^m * ∑ x, P x ^ 2 := by
  simp only [sq,sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp_rw [show ∀ y a, P y * walshSign y a * (P x * walshSign x a) =
      P x * P y * (walshSign x a * walshSign y a) from fun y a => by ring,
    ← mul_sum, ortho]
  simp [mul_ite,mul_comm]

private theorem enum_total (V : Probes N m) (δ : ℝ) :
    ∑ a, ((1-2*δ)^wt (V *ᵥ a))^2 = 1 + weightEnum V δ := by
  rw [← add_sum_erase _ _ (mem_univ 0)]
  simp [wt, weightEnum]

theorem subspace_noise_chi2_eq_weightEnum (V : Probes N m) (δ : ℝ) :
    1 + chi2 (rowLaw V δ) = 1 + weightEnum V δ ∧
    1 + chi2 (productLaw V δ) = (1 + weightEnum V δ)^N := by
  have hh := parseval (rowLaw V δ)
  simp_rw [rowLaw_walsh, enum_total] at hh
  have he : ∑ x : Fin N → G m, productLaw V δ x ^ 2 = (∑ y, rowLaw V δ y ^ 2)^N := by
    simp only [productLaw, ← prod_pow]
    rw [← Fintype.prod_sum (fun (_ : Fin N) (y : G m) => rowLaw V δ y ^ 2), prod_const,card_univ,Fintype.card_fin]
  simp only [chi2, he, Fintype.card_fun, Fintype.card_fin, G, ZMod.card,
    Nat.cast_pow, Nat.cast_ofNat,add_sub_cancel, ← mul_pow]
  constructor <;> rw [← hh]

private theorem binary_sum (ι : Type) [Fintype ι] [DecidableEq ι] (a : ℝ) :
    ∑ x : ι → ZMod 2, (∏ j, if x j = 0 then (1:ℝ) else a) = (1+a)^Fintype.card ι := by
  rw [← Fintype.prod_sum (fun (_ : ι) (b : ZMod 2) => if b = 0 then (1:ℝ) else a)]
  simp [show (univ : Finset (ZMod 2)) = {0,1} by decide]

private theorem systematic (V : Probes N m) (hin : Function.Injective V.mulVecLin)
    {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) :
    ∑ x, a ^ wt (V *ᵥ x) ≤ (1+a)^m := by
  classical
  obtain ⟨J,hJ,hp⟩ := exists_injective_coord_proj (LinearMap.range V.mulVecLin)
  rw [LinearMap.finrank_range_of_inj hin, Module.finrank_pi, Fintype.card_fin] at hJ
  let f (x : G m) (i : J) := (V *ᵥ x) i
  have hf : Function.Injective f := by
    intro x y h
    apply hin
    apply sub_eq_zero.mp
    apply hp _ (Submodule.sub_mem _ ⟨x,rfl⟩ ⟨y,rfl⟩)
    exact fun i hi => sub_eq_zero.mpr (congrFun h ⟨i,hi⟩)
  let g (y : J → ZMod 2) := ∏ i, if y i = 0 then (1:ℝ) else a
  calc
    _ ≤ ∑ x, g (f x) := by
      refine sum_le_sum fun x _ => ?_
      have he : g (f x) = ∏ i ∈ J, if (V *ᵥ x) i = 0 then (1:ℝ) else a :=
        prod_attach J (fun i => if (V *ᵥ x) i = 0 then (1:ℝ) else a)
      rw [he, wt_prod, ← prod_mul_prod_compl J]
      apply mul_le_of_le_one_right
      · exact prod_nonneg fun _ _ => by split <;> first | assumption | norm_num
      · exact prod_le_one₀ (fun _ _ => by split <;> first | assumption | norm_num)
          (fun _ _ => by split <;> first | assumption | norm_num)
    _ = ∑ y ∈ univ.image f, g y := (sum_image hf.injOn).symm
    _ ≤ ∑ y, g y := sum_le_univ_sum_of_nonneg fun y =>
      prod_nonneg fun i _ => by split <;> first | assumption | norm_num
    _ = _ := by rw [show ∑ y, g y = _ from binary_sum J a, Fintype.card_coe, hJ]

theorem subspace_systematic_basis_bounds (V : Probes N m) (hin : Function.Injective V.mulVecLin)
    {δ : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1/2) :
    rowLaw V δ 0 ≤ (1-δ)^m ∧ 1 + weightEnum V δ ≤ (1+(1-2*δ)^2)^m := by
  constructor
  · have h := systematic V (a := 1-2*δ) hin (by linarith) (by linarith)
    simp_rw [← rowLaw_walsh] at h
    rw [sum_comm] at h
    have hs (x : G m) : ∑ a, walshSign x a = if x = 0 then (2:ℝ)^m else 0 := by
      simpa [walshSign,dotF2] using ortho x 0
    simp_rw [← mul_sum,hs] at h
    simp only [mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true] at h
    rw [show 1+ (1-2*δ) = (1-δ)*2 by ring,mul_pow] at h
    exact le_of_mul_le_mul_right h (by positivity)
  · rw [← enum_total]
    simp_rw [← pow_mul, mul_comm _ 2, pow_mul]
    exact systematic V hin (sq_nonneg _) (by nlinarith)

def DisjointWeight (V : Probes N m) (k : ℕ) := ∀ x, wt (V *ᵥ x) = k * wt x

theorem disjoint_enumerator (V : Probes N m) (h : DisjointWeight V k) (δ : ℝ) :
    1 + weightEnum V δ = (1 + ((1-2*δ)^k)^2)^m := by
  rw [← enum_total]
  have he (x : G m) : ((1-2*δ)^wt (V *ᵥ x))^2 = (((1-2*δ)^k)^2)^wt x := by
    rw [h x,pow_mul,← pow_mul,← pow_mul ( (1-2*δ)^k),mul_comm (wt x)]
  simp_rw [he,wt_prod]
  simpa using binary_sum (Fin m) (((1-2*δ)^k)^2)

abbrev Rows (N m : ℕ) := Fin N → G m
def rowChar (a x : Rows N m) := ∏ i, walshSign (x i) (a i)
def rowSpectrum (f : Rows N m → ℝ) (a : Rows N m) :=
  (∑ x, f x * rowChar a x) / ((2:ℝ)^m)^N
def ShiftPSD (f : Rows N m → ℝ) :=
  ∀ c : Rows N m → ℝ, 0 ≤ ∑ x, ∑ y, f (x+y) * (c x * c y)

private theorem rowChar_add (a x y : Rows N m) :
    rowChar a (x+y) = rowChar a x * rowChar a y := by
  have he (b u v : G m) : walshSign (u+v) b = walshSign u b * walshSign v b := by
    change zmod2SignR (dotF2 (u+v) b) = zmod2SignR _ * zmod2SignR _
    rw [dotF2_add_left,zmod2SignR_add]
  simp only [rowChar, Pi.add_apply, he, prod_mul_distrib]

private theorem row_inv (f : Rows N m → ℝ) (x : Rows N m) :
    ∑ a, rowSpectrum f a * rowChar a x = f x := by
  have ho (y : Rows N m) :
      ∑ a, rowChar a y * rowChar a x = if y = x then ((2:ℝ)^m)^N else 0 := by
    simp only [rowChar, ← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i (b : G m) => walshSign (y i) b * walshSign (x i) b)]
    simp_rw [ortho]
    split
    · subst y; simp
    · rename_i h
      obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      exact prod_eq_zero (mem_univ i) (by simp [hi])
  simp only [rowSpectrum, div_mul_eq_mul_div, ← sum_div,sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum,ho]
  simp [mul_ite]

private theorem row_pos {f : Rows N m → ℝ} (pd : ShiftPSD f) (a : Rows N m) :
    0 ≤ rowSpectrum f a := by
  have h := pd (rowChar a)
  simp_rw [← rowChar_add] at h
  have he (x : Rows N m) : ∑ y, f (x+y) * rowChar a (x+y) = ∑ y, f y * rowChar a y :=
    Equiv.sum_comp (Equiv.addLeft x) (fun y => f y * rowChar a y)
  simp_rw [he,sum_const,card_univ,nsmul_eq_mul] at h
  exact div_nonneg (nonneg_of_mul_nonneg_right h (Nat.cast_pos.mpr Fintype.card_pos)) (by positivity)

variable {Ω : Type} [Fintype Ω]
private theorem row_diag (μ : Ω → ℝ) (h1 : ∑ a, μ a = 1)
    (v : Ω → Rows N m) {f : Rows N m → ℝ} (pd : ShiftPSD f) :
    ∑ S, rowSpectrum f S ^ 2 ≤ moment μ (fun a b => f (v a + v b)) 1 := by
  let w := rowSpectrum f
  let g (S T : Rows N m) (a : Ω) := μ a * (rowChar S (v a) * rowChar T (v a))
  let F (q : Ω × Ω) (u : Rows N m × Rows N m) :=
    (w u.1 * w u.2) * (g u.1 u.2 q.1 * g u.1 u.2 q.2)
  have he : moment μ (fun a b => f (v a + v b)) 1 =
      ∑ S, ∑ T, w S * w T * (∑ a, g S T a)^2 := by
    trans ∑ q, ∑ u, F q u
    · unfold moment
      refine sum_congr rfl fun q _ => ?_
      dsimp only
      rw [Fintype.sum_prod_type, mul_one, sq, ← row_inv f (v q.1 + v q.2),
        sum_mul, mul_sum]
      refine sum_congr rfl fun S _ => ?_
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun T _ => ?_
      simp only [F, w, g, rowChar_add]
      ring
    · rw [sum_comm, Fintype.sum_prod_type]
      refine sum_congr rfl fun S _ => sum_congr rfl fun T _ => ?_
      rw [Fintype.sum_prod_type, sq, sum_mul, mul_sum]
      simp only [F, mul_sum]
  rw [he]
  refine sum_le_sum fun S _ => ?_
  have hg : ∑ a, g S S a = 1 := by
    have h (a : Ω) : v a + v a = 0 := funext fun _ => funext fun _ => zmod2_add_self _
    simp only [g, ← rowChar_add, h]
    simp [rowChar, walshSign, dotF2, h1]
  have hn (T) : 0 ≤ w S * w T * (∑ a, g S T a)^2 :=
    mul_nonneg (mul_nonneg (row_pos pd _) (row_pos pd _)) (sq_nonneg _)
  simpa only [hg, one_pow, mul_one, sq, w] using single_le_sum (fun T _ => hn T) (mem_univ S)

def noiseMean (f : Rows N m → ℝ) (V : Probes N m) (δ : ℝ) :=
  ∑ x, productLaw V δ x * f x

private def bias (V : Probes N m) (δ : ℝ) (a : Rows N m) :=
  ∏ i, (1-2*δ)^wt (V *ᵥ a i)

private theorem mean_formula (f : Rows N m → ℝ) (V : Probes N m) (δ : ℝ) :
    noiseMean f V δ = ∑ a, rowSpectrum f a * bias V δ a := by
  have he (a : Rows N m) : bias V δ a = ∑ x, productLaw V δ x * rowChar a x := by
    unfold bias
    simp_rw [← rowLaw_walsh]
    rw [Fintype.prod_sum]
    simp only [productLaw,rowChar,prod_mul_distrib]
  simp_rw [he,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← row_inv f x,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

private theorem bias_energy (V : Probes N m) (δ : ℝ) :
    ∑ a, bias V δ a ^ 2 = (1 + weightEnum V δ)^N := by
  simp only [bias, ← prod_pow]
  rw [← Fintype.prod_sum (fun (_ : Fin N) (b : G m) => ((1-2*δ)^wt (V *ᵥ b))^2),
    enum_total,prod_const,card_univ,Fintype.card_fin]

private theorem enum_nn (V : Probes N m) (δ : ℝ) : 0 ≤ weightEnum V δ :=
  sum_nonneg fun _ _ => sq_nonneg _

private theorem half_bias (V : Probes N m) {δ : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1/2)
    (hn : 2 ≤ N) (hc : (1+weightEnum V δ)^N ≤ 3/2) (a : Rows N m) (ha : a ≠ 0) :
    bias V δ a ≤ 1/2 := by
  have hw := enum_nn V δ
  have hh := (pow_le_pow_right₀ (by linarith : 1 ≤ 1+weightEnum V δ) hn).trans hc
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  have he := single_le_sum (f := fun b => ((1-2*δ)^wt (V *ᵥ b))^2)
    (fun _ _ => sq_nonneg _) (mem_erase.mpr ⟨hi,mem_univ _⟩)
  change _ ≤ weightEnum V δ at he
  have hb : (1-2*δ)^wt (V *ᵥ a i) ≤ 1/2 := by nlinarith [sq_nonneg (weightEnum V δ)]
  unfold bias
  rw [← mul_prod_erase _ _ (mem_univ i)]
  have hp : 0 ≤ 1-2*δ := by linarith
  exact le_trans (mul_le_of_le_one_right (pow_nonneg hp _)
    (prod_le_one₀ (fun _ _ => pow_nonneg hp _)
      (fun _ _ => pow_le_one₀ hp (by linarith)))) hb

private theorem mean_bound {f : Rows N m → ℝ} (pd : ShiftPSD f) (hf : f 0 = 1)
    (V : Probes N m) {δ : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1/2) (hn : 2 ≤ N)
    (hc : (1+weightEnum V δ)^N ≤ 3/2) :
    noiseMean f V δ ≤ 1 ∧ noiseMean f V δ ^ 4 ≤ ∑ a, rowSpectrum f a ^ 2 := by
  let E := (univ : Finset (Rows N m)).erase 0
  let w := rowSpectrum f
  let u := ∑ a ∈ E, w a * bias V δ a
  have hw : ∀ a, 0 ≤ w a := row_pos pd
  have ht : w 0 + ∑ a ∈ E, w a = 1 := by
    rw [← add_sum_erase univ w (mem_univ 0) |>.symm]
    simpa [w,rowChar,walshSign,dotF2,hf] using row_inv f 0
  have hz : bias V δ 0 = 1 := by simp [bias,wt]
  have he : noiseMean f V δ = w 0 + u := by
    rw [mean_formula, ← add_sum_erase _ _ (mem_univ 0),hz,mul_one]
  have hp : 0 ≤ 1-2*δ := by linarith
  have h0 : 0 ≤ u := sum_nonneg fun a _ => mul_nonneg (hw _) (prod_nonneg fun _ _ => pow_nonneg hp _)
  have h1 : u ≤ (1-w 0)/2 := by
    calc
      _ ≤ ∑ a ∈ E, w a * (1/2) := sum_le_sum fun a ha =>
        mul_le_mul_of_nonneg_left (half_bias V hd hu hn hc a (mem_erase.mp ha).1) (hw a)
      _ = _ := by rw [← sum_mul]; linarith
  have h2 : 2*u^2 ≤ ∑ a ∈ E, w a ^ 2 := by
    have hh := bias_energy V δ
    rw [← add_sum_erase _ _ (mem_univ 0),hz,one_pow] at hh
    have hs : ∑ a ∈ E, bias V δ a ^ 2 ≤ 1/2 := by unfold E; linarith
    have h := (sum_mul_sq_le_sq_mul_sq E w (bias V δ)).trans
      (mul_le_mul_of_nonneg_left hs (sum_nonneg fun _ _ => sq_nonneg _))
    change u^2 ≤ _ at h
    linarith
  rw [he]
  refine ⟨by linarith, ?_⟩
  change _ ≤ ∑ a, w a ^ 2
  rw [← add_sum_erase _ _ (mem_univ 0), show 4 = 2*2 by decide,pow_mul]
  have ha := hw 0
  have hb : (w 0+u)^2 ≤ w 0+u^2 := by nlinarith
  apply (pow_le_pow_left₀ (sq_nonneg _) hb 2).trans
  have hh : 2*w 0+u^2 ≤ 2 := by nlinarith
  change _ ≤ w 0 ^ 2 + ∑ a ∈ E, w a ^ 2
  nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg u)]

private theorem small_pow {n : ℕ} {a : ℝ} (ha : 0 ≤ a) (h : n*a ≤ 1/4) :
    (1+a)^n ≤ 3/2 := by
  apply (pow_le_pow_left₀ (by positivity)
    (show 1+a ≤ Real.exp a by linarith [Real.add_one_le_exp a]) n).trans
  rw [← Real.exp_nat_mul]
  apply (Real.exp_le_exp.mpr h).trans
  by_contra! hh
  have ht := pow_le_pow_left₀ (by norm_num) hh.le 4
  rw [← Real.exp_nat_mul] at ht
  norm_num at ht
  linarith [Real.exp_one_lt_d9]

private theorem averaged_bound (μ : Ω → ℝ) (hμ : ∀ a, 0 ≤ μ a) (h1 : ∑ a, μ a = 1)
    (v : Ω → Rows N m) {f : Rows N m → ℝ} (pd : ShiftPSD f) (hf : f 0 = 1)
    (V : Ω → Probes N m) {δ b : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1/2) (hn : 2 ≤ N)
    (hb : 0 ≤ b) (hs : b ≤ ∑ a, μ a * noiseMean f (V a) δ)
    (hc : ∀ a, μ a ≠ 0 → (1+weightEnum (V a) δ)^N ≤ 3/2) (t : ℕ) :
    b^(4*t) ≤ moment μ (fun a c => f (v a + v c)) t := by
  obtain ⟨a,ha,hh⟩ : ∃ a, μ a ≠ 0 ∧ b ≤ noiseMean f (V a) δ := by
    by_contra! he
    have hnz : ∃ a, μ a ≠ 0 := by
      by_contra! h
      simp [h] at h1
    obtain ⟨a,ha⟩ := hnz
    have hlt : ∑ x, μ x * noiseMean f (V x) δ < ∑ x, μ x * b := by
      refine sum_lt_sum (fun x _ => ?_) ⟨a,mem_univ _,mul_lt_mul_of_pos_left (he a ha)
        ((hμ a).lt_of_ne (Ne.symm ha))⟩
      by_cases hx : μ x = 0
      · simp [hx]
      exact mul_le_mul_of_nonneg_left (he x hx).le (hμ x)
    rw [← sum_mul,h1,one_mul] at hlt
    exact hlt.not_ge hs
  rw [pow_mul]
  apply le_trans _ (moment_jensen μ hμ h1 _ t)
  exact pow_le_pow_left₀ (by positivity) ((pow_le_pow_left₀ hb hh 4).trans
    ((mean_bound pd hf (V a) hd hu hn (hc a ha)).2.trans (row_diag μ h1 v pd))) _

theorem mTuple_shiftInvariant_chi2_welch_ceiling (μ : Ω → ℝ) (hμ : ∀ a, 0 ≤ μ a)
    (h1 : ∑ a, μ a = 1) (v : Ω → Rows N m) {f : Rows N m → ℝ} (pd : ShiftPSD f)
    (hf : f 0 = 1) (V : Ω → Probes N m) {δ b : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1/2)
    (hn : 2 ≤ N) (hb : 0 ≤ b) (hs : b ≤ ∑ a, μ a * noiseMean f (V a) δ)
    (hc : ∀ a, μ a ≠ 0 → weightEnum (V a) δ ≤ 1/(4*N)) (t : ℕ) :
    b^(4*t) ≤ moment μ (fun a c => f (v a + v c)) t := by
  apply averaged_bound μ hμ h1 v pd hf V hd hu hn hb hs _ t
  intro a ha
  apply small_pow (enum_nn _ _)
  have hn' : 0 < N := by omega
  linarith [(le_div_iff₀ (by positivity)).mp (hc a ha)]

private theorem decay {δ z : ℝ} {k : ℕ} (hu : δ ≤ 1/2) (hz : 0 < z)
    (hk : Real.log (4*z) ≤ 4*δ*k) : z * ((1-2*δ)^k)^2 ≤ 1/4 := by
  have ht := pow_le_pow_left₀ (by linarith : 0 ≤ 1-2*δ) (Real.one_sub_le_exp_neg (2*δ)) k
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg (by linarith) _) ht 2) hz.le)
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul]
  have he : Real.exp ((2:ℕ) * ((k:ℝ) * -(2*δ))) ≤ (4*z)⁻¹ := by
    rw [← Real.exp_log (by positivity : 0 < 4*z), ← Real.exp_neg, Real.exp_le_exp]
    push_cast
    linarith
  exact (mul_le_mul_of_nonneg_left he hz.le).trans (by field_simp; exact le_rfl)

theorem overlapping_light_word (μ : Ω → ℝ) (hμ : ∀ a, 0 ≤ μ a) (h1 : ∑ a, μ a = 1)
    (v : Ω → Rows N m) {f : Rows N m → ℝ} (pd : ShiftPSD f) (hf : f 0 = 1)
    (V : Ω → Probes N m) {δ b : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/2) (hn : 2 ≤ N)
    (hb : 0 ≤ b) (hs : b ≤ ∑ a, μ a * noiseMean f (V a) δ) (t : ℕ)
    (gain : moment μ (fun a c => f (v a + v c)) t < b^(4*t)) :
    ∃ a, μ a ≠ 0 ∧ ∃ x : G m, x ≠ 0 ∧
      (wt (V a *ᵥ x) : ℝ) < (Real.log (4*N) + m * Real.log 2) / (4*δ) := by
  by_contra! h
  apply gain.not_ge
  apply mTuple_shiftInvariant_chi2_welch_ceiling μ hμ h1 v pd hf V hd.le hu hn hb hs _ t
  intro a ha
  have hp : 0 < N := by omega
  let z : ℝ := N * 2^m
  have hz : 0 < z := by unfold z; positivity
  have he : Real.log (4*z) = Real.log (4*N) + m * Real.log 2 := by
    unfold z
    rw [← mul_assoc,Real.log_mul (by positivity) (by positivity),Real.log_pow]
  calc
    _ ≤ ∑ _x ∈ univ.erase (0 : G m), (1/4:ℝ)/z := by
      refine sum_le_sum fun x hx => ?_
      rw [le_div_iff₀ hz,mul_comm]
      exact decay hu hz (by rw [he,mul_comm (4*δ)]; exact
        (div_le_iff₀ (by positivity)).mp (h a ha x (mem_erase.mp hx).1))
    _ ≤ ∑ _x : G m, (1/4:ℝ)/z := sum_le_univ_sum_of_nonneg fun _ => by positivity
    _ = _ := by rw [sum_const,card_univ,card_G,nsmul_eq_mul]; unfold z; push_cast; field_simp

theorem disjoint_mTuple_ceiling {r : ℕ} (μ : Ω → ℝ) (hμ : ∀ a, 0 ≤ μ a)
    (h1 : ∑ a, μ a = 1) (v : Ω → Rows N m) {f : Rows N m → ℝ} (pd : ShiftPSD f)
    (hf : f 0 = 1) (V : Ω → Probes N m) {δ b : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/2)
    (hn : 2 ≤ N) (hm : 1 ≤ m) (hmn : m ≤ N) (hb : 0 ≤ b) (h1b : b ≤ 1)
    (hs : b ≤ ∑ a, μ a * noiseMean f (V a) δ)
    (hw : ∀ a, μ a ≠ 0 → DisjointWeight (V a) k)
    (hc : Fintype.card Ω ≤ (N.choose k)^m) (t : ℕ)
    (gain : moment μ (fun a c => f (v a + v c)) t < b^(4*t))
    (cert : (2:ℝ)^(m*r)*moment μ (fun a c => f (v a + v c)) t ≤ b^(4*t)) :
    (r:ℝ) ≤ k * Real.log N / Real.log 2 ∧
      (k:ℝ) < Real.log (4*(m:ℝ)*N) / (4*δ) ∧ (k:ℝ) < Real.log (2*N) / (2*δ) := by
  have hp : 0 < N := by omega
  have hm' : 0 < m := hm
  constructor
  · let M := moment μ (fun a c => f (v a + v c)) t
    have hh := diagonal_collision μ hμ (fun a c => f (v a + v c))
      (fun a => by rw [show v a + v a = 0 from funext fun _ => funext fun _ => zmod2_add_self _,hf])
      univ t
    rw [h1,one_pow,card_univ] at hh
    change 1 ≤ (Fintype.card Ω : ℝ) * M at hh
    have hpos : 0 < M := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one hh) (by positivity)
    have ht : (2:ℝ)^(m*r) ≤ ((N:ℝ)^k)^m := by
      apply le_trans (b := (Fintype.card Ω : ℝ))
      · exact le_of_mul_le_mul_right ((cert.trans (pow_le_one₀ hb h1b)).trans hh) hpos
      exact_mod_cast hc.trans (Nat.pow_le_pow_left (Nat.choose_le_pow N k) m)
    have hl := Real.log_le_log (by positivity) ht
    simp only [Real.log_pow,Nat.cast_mul] at hl
    rw [le_div_iff₀ (Real.log_pos (by norm_num))]
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < m)
    linarith
  · have hk : (k:ℝ) < Real.log (4*(m:ℝ)*N) / (4*δ) := by
      by_contra! h
      apply gain.not_ge
      apply averaged_bound μ hμ h1 v pd hf V hd.le hu hn hb hs _ t
      intro a ha
      rw [disjoint_enumerator _ (hw a ha), ← pow_mul]
      apply small_pow (sq_nonneg _)
      apply decay hu (by positivity)
      rw [Nat.cast_mul,← mul_assoc,mul_comm (4*δ)]
      exact (div_le_iff₀ (by positivity)).mp h
    refine ⟨hk,hk.trans_le ?_⟩
    have hx : 4*(m:ℝ)*N ≤ (2*(N:ℝ))^2 := by
      nlinarith [mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ N by exact_mod_cast hmn)
        (Nat.cast_nonneg (α := ℝ) N)]
    have hl := Real.log_le_log (by positivity) hx
    rw [Real.log_pow] at hl
    push_cast at hl
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hl hd.le]

theorem odd_triple_obstruction (a b c : G 8) (ha : wt a = 3) (hb : wt b = 3) (hc : wt c = 3) :
    let L : Probes 8 8 := fun _ _ => 1
    L.rank = 1 ∧ L *ᵥ (a+b+c) ≠ 0 := by
  intro L
  have he (x : G 8) (h : wt x = 3) : L *ᵥ x = fun _ => 1 := by
    funext i
    change ∑ j, (1:ZMod 2) * x j = 1
    have hsum : ∑ j, x j = (wt x : ZMod 2) := by
      simp only [wt,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
      refine sum_congr rfl fun j _ => ?_
      by_cases h0 : x j = 0
      · simp [h0]
      simp [zmod2_eq_one_of_ne_zero h0]
    simp only [one_mul,hsum,h]
    decide
  constructor
  · have h0 : L ≠ 0 := fun h => one_ne_zero (α := ZMod 2) (congrArg (fun M : Probes 8 8 => M 0 0) h)
    have hl : L.rank ≤ 1 := by
      change (Matrix.of (fun _ _ : Fin 8 => (1:ZMod 2))).rank ≤ 1
      simpa [Matrix.vecMulVec] using Matrix.rank_vecMulVec_le
        (fun _ : Fin 8 => (1:ZMod 2)) (fun _ : Fin 8 => (1:ZMod 2))
    refine le_antisymm hl (Nat.pos_of_ne_zero fun h => ?_)
    obtain ⟨U,V,e⟩ := (RangeAvoidanceDeepFloor.hasRankLe_iff_rank_le 0 L).mpr h.le
    exact h0 (by rw [e]; ext; simp [Matrix.mul_apply])
  · rw [Matrix.mulVec_add,Matrix.mulVec_add,he a ha,he b hb,he c hc]
    intro h
    exact (by decide : (1:ZMod 2)+1+1 ≠ 0) (congrFun h 0)

theorem even_convolution_collapse (A L : Probes N N) (a b : Fin m → G N) :
    (∑ i, (∏ j, zmod2SignR ((A *ᵥ a j) i)) * (∏ j, zmod2SignR ((A *ᵥ b j) i))) =
      ∑ i, zmod2SignR ((A *ᵥ ∑ j, a j) i) * zmod2SignR ((A *ᵥ ∑ j, b j) i) ∧
    (L *ᵥ ((∑ j, a j) + ∑ j, b j) = 0 ↔ L *ᵥ (∑ j, a j) = L *ᵥ (∑ j, b j)) := by
  constructor
  · have he (x : Fin m → G N) (i : Fin N) : (A *ᵥ ∑ j, x j) i = ∑ j, (A *ᵥ x j) i := by
      rw [Matrix.mulVec_sum]; exact Finset.sum_apply _ _ _
    simp only [he,zmod2SignR_sum]
  · rw [Matrix.mulVec_add]
    exact ⟨fun h => funext fun i => zmod2_eq_of_add_eq_zero (congrFun h i),
      fun h => by rw [h]; exact funext fun _ => zmod2_add_self _⟩
/-- A positive kernel in any finite complex feature dimension has the required real form. -/
theorem feature_shiftPSD {D : Type} [Fintype D] (Φ : Rows N m → D → ℂ)
    {f : Rows N m → ℝ} (h : ∀ x y, (f (x+y) : ℂ) = cInner (Φ x) (Φ y)) :
    ShiftPSD f := by
  intro c
  let v (x : Rows N m) (j : D) := (c x : ℂ) * Φ x j
  let u (j : D) := ∑ x, v x j
  have he : (↑(∑ x, ∑ y, f (x+y) * (c x * c y)) : ℂ) = cNormSq u := by
    rw [← cInner_self_eq_cNormSq, cInner_sum_left univ v u]
    simp only [Complex.ofReal_sum,Complex.ofReal_mul,h]
    refine sum_congr rfl fun x _ => ?_
    rw [cInner_sum_right univ (v x) v]
    refine sum_congr rfl fun y _ => ?_
    unfold v
    rw [cInner_smul_left,cInner_smul_right,Complex.conj_ofReal]
    ring
  rw [Complex.ofReal_inj.mp he]
  exact cNormSq_nonneg _

abbrev SupportTuple (N m k : ℕ) := Fin m → ↥(powersetCard k (univ : Finset (Fin N)))

def probeMatrix (T : SupportTuple N m k) : Probes N m :=
  fun i j => if i ∈ (T j).val then 1 else 0

theorem disjoint_support_weight (T : SupportTuple N m k)
    (hd : Pairwise fun i j => Disjoint (T i).val (T j).val) :
    DisjointWeight (probeMatrix T) k := by
  intro x
  let S := ({j | x j ≠ 0} : Finset (Fin m))
  have he : ({i | (probeMatrix T *ᵥ x) i ≠ 0} : Finset _) = S.biUnion fun j => (T j).val := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_biUnion,S]
    constructor
    · intro hm
      by_contra! hn
      apply hm
      rw [Matrix.mulVec,dotProduct]
      refine sum_eq_zero fun j _ => ?_
      by_cases hj : x j = 0
      · rw [hj,mul_zero]
      simp [probeMatrix,hn j hj]
    · rintro ⟨j,hj,hi⟩
      rw [Matrix.mulVec,dotProduct,sum_eq_single_of_mem j (mem_univ _)]
      · simp [probeMatrix,hi,hj]
      intro l _ hl
      have hn := disjoint_left.mp (hd (Ne.symm hl)) hi
      simp [probeMatrix,hn]
  change #({i | (probeMatrix T *ᵥ x) i ≠ 0} : Finset _) = k * S.card
  rw [he,card_biUnion (fun i _ j _ hij => hd hij)]
  have ht (j) : (T j).val.card = k := (mem_powersetCard.mp (T j).property).2
  simp [ht,mul_comm]

theorem disjoint_sparse_rank_bound {r : ℕ} (μ : SupportTuple N m k → ℝ)
    (hμ : ∀ a, 0 ≤ μ a) (h1 : ∑ a, μ a = 1) (v : SupportTuple N m k → Rows N m)
    {f : Rows N m → ℝ} (pd : ShiftPSD f) (hf : f 0 = 1)
    {δ b : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/2) (hn : 2 ≤ N) (hm : 1 ≤ m) (hmn : m ≤ N)
    (hb : 0 ≤ b) (hs : b ≤ ∑ a, μ a * noiseMean f (probeMatrix a) δ)
    (hw : ∀ a, μ a ≠ 0 → Pairwise fun i j => Disjoint (a i).val (a j).val)
    (t : ℕ) (gain : moment μ (fun a c => f (v a + v c)) t < b^(4*t))
    (cert : (2:ℝ)^(m*r)*moment μ (fun a c => f (v a + v c)) t ≤ b^(4*t)) :
    (r:ℝ) ≤ k * Real.log N / Real.log 2 ∧
      (k:ℝ) < Real.log (4*(m:ℝ)*N) / (4*δ) ∧ (k:ℝ) < Real.log (2*N) / (2*δ) := by
  have hle (V : Probes N m) : noiseMean f V δ ≤ 1 := by
    rw [mean_formula]
    have ht : ∑ a, rowSpectrum f a = 1 := by
      simpa [rowChar,walshSign,dotF2,hf] using row_inv f 0
    apply le_trans _ ht.le
    have hp : 0 ≤ 1-2*δ := by linarith
    exact sum_le_sum fun a _ => mul_le_of_le_one_right (row_pos pd _)
      (prod_le_one₀ (fun _ _ => pow_nonneg hp _) (fun _ _ => pow_le_one₀ hp (by linarith)))
  have h1b : b ≤ 1 := hs.trans ((sum_le_sum fun a _ =>
    mul_le_of_le_one_right (hμ a) (hle (probeMatrix a))).trans h1.le)
  exact disjoint_mTuple_ceiling μ hμ h1 v pd hf probeMatrix hd hu hn hm hmn hb h1b hs
    (fun a ha => disjoint_support_weight a (hw a ha))
    (by simp [SupportTuple]) t gain cert

theorem convolution_collision {r : ℕ} (L : Probes N N) (h : L.rank ≤ r)
    (a : Ω → Fin m → G N) (μ : Ω → ℝ) (h1 : ∑ x, μ x = 1) :
    let out (x : Ω) := L *ᵥ ∑ i, a x i
    1 ≤ (2:ℝ)^r * ∑ z : G N, (∑ x with out x = z, μ x)^2 := by
  intro out
  let S := univ.image out
  let mass (z) := ∑ x with out x = z, μ x
  have hc : S.card ≤ 2^r := by
    simpa [S,out] using card_image_mulVec_le_card_pow_rank L h
      (fun x => ∑ i, a x i) id
  have ht : ∑ z ∈ S, mass z = 1 :=
    (sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem out hx) μ).trans h1
  have hh := finset_sq_sum_le_card_mul_sum_sq S mass
  rw [ht,one_pow] at hh
  apply hh.trans
  exact mul_le_mul (by exact_mod_cast hc) (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
end Subspace
end
end RhoFloor.Track60
