module
public import RhoFloor.Frontier.Track97Growth

@[expose] public section
noncomputable section
namespace RhoFloor.Track97
open Real Filter Finset

-- A decomposition on elementary inputs gives the powered coefficient identity.
theorem tensor_power {X Y Z : Type} (r j : ℕ)
    (a : X → Fin r → ZMod 2) (b : Y → Fin r → ZMod 2) (c : Z → Fin r → ZMod 2)
    (M : X → Y → Z → ZMod 2)
    (h : ∀ x y z, ∑ i, a x i * b y i * c z i = M x y z)
    (x : Fin j → X) (y : Fin j → Y) (z : Fin j → Z) :
    ∑ p : Fin j → Fin r, (∏ i, a (x i) (p i)) * (∏ i, b (y i) (p i)) *
      (∏ i, c (z i) (p i)) = ∏ i, M (x i) (y i) (z i) := by
  simp_rw [← h, ← Finset.prod_mul_distrib]
  rw [prod_univ_sum]
  simp

theorem axis_size {r src dst j i : ℕ} (hi : i ≤ j) (hs : src ≤ r) (hd : dst ≤ r) :
    dst^i * src^(j-i) ≤ r^j := by
  calc
    _ ≤ r^i * r^(j-i) := by gcongr
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hi]

-- Per output use max(support - 1, 0) XOR gates, or one constant for empty support.
theorem xor_rows {r : ℕ} (d : Fin r → ℕ) (hr : 1 ≤ r) (hd : ∀ i, d i ≤ r) :
    ∑ i, (d i - 1 + if d i = 0 then 1 else 0) ≤ r*r := by
  calc
    _ ≤ ∑ _i : Fin r, r := by
      apply sum_le_sum
      intro i _
      have := hd i
      split <;> omega
    _ = _ := by simp

-- A binary splitter has two children. Its two subtrees can be joined with one node.
theorem tree_account {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    (u-1)+(v-1)+1 = u+v-1 := by omega

theorem copy_count {s g : ℕ} (uses : Fin s → ℕ) (h : ∑ i, uses i ≤ 2*g) :
    ∑ i, (uses i - 1) ≤ 2*g ∧ ∑ i, (if uses i = 0 then 1 else 0) ≤ s := by
  refine ⟨le_trans (sum_le_sum fun i _ => Nat.sub_le (uses i) 1) h, ?_⟩
  simpa using (sum_le_sum (s := univ) (f := fun i : Fin s => if uses i = 0 then 1 else 0)
    (g := fun _ => (1:ℕ)) (by intros; split <;> omega))

-- Three maps, r^j products, r^j comparisons. One hardwired and two padded arrays,
-- a pin per tested result, at most gates + 3 arrays of unused sources, and named legs.
def ledger (r j : ℕ) : ℝ :=
  let D := (r:ℝ)^j
  let g := 3*j*D*(r:ℝ)^2 + 2*D
  let tables := g + 2*g + 4*D + (g + 3*D)
  tables + 3*tables + 2*D

theorem charged (r j : ℕ) :
    ledger r j ≤ (48*(r:ℝ)^2 + 62)*((j:ℝ)+1)*(r:ℝ)^j := by
  unfold ledger
  dsimp
  nlinarith [show 0 ≤ (r:ℝ)^2 * (r:ℝ)^j by positivity,
    show 0 ≤ (j:ℝ)*(r:ℝ)^j by positivity]

def level (m : ℕ) (q : ℝ) := ⌈logb m q⌉₊

theorem pad_level {m : ℕ} (hm : 1 < (m:ℝ)) {q : ℝ} (hq : 1 ≤ q) :
    q ≤ (m:ℝ)^level m q ∧ (m:ℝ)^level m q ≤ m*q ∧
    (level m q : ℝ) ≤ log q/log m + 1 := by
  have hp : 0 < (m:ℝ) := by linarith
  have hq' : 0 < q := by linarith
  have hc := Nat.ceil_lt_add_one (show 0 ≤ logb m q from
    div_nonneg (log_nonneg hq) (log_nonneg hm.le))
  have eq := rpow_logb hp hm.ne' hq'
  refine ⟨?_,?_,hc.le⟩
  · rw [← rpow_natCast]
    exact eq.ge.trans (rpow_le_rpow_of_exponent_le hm.le (Nat.le_ceil _))
  · rw [← rpow_natCast]
    have h := rpow_le_rpow_of_exponent_le hm.le hc.le
    rw [rpow_add hp, eq, rpow_one, mul_comm] at h
    exact h

theorem pay_level {m r : ℕ} {θ τ : ℝ} (hm : 1 < (m:ℝ)) (ht : 0 < τ)
    (hp : 0 ≤ θ) (hr : (r:ℝ) ≤ (m:ℝ)^(θ+τ/2)) :
    ∀ᶠ q : ℝ in atTop, ledger r (level m q) ≤ q^(θ+τ) := by
  let e := θ+τ/2
  let c := 48*(r:ℝ)^2+62
  have hc : 0 < c := by unfold c; positivity
  have he : 0 ≤ e := by unfold e; positivity
  have hl := log_pos hm
  have hm' : 0 < (m:ℝ) := by linarith
  filter_upwards [eventually_ge_atTop (1:ℝ), tendsto_log_atTop.eventually (eventually_ge_atTop 2),
    absorb_log (c * (1/log m + 1) * (m:ℝ)^e) (show 0 < τ/2 by linarith)] with q hq hlog hsmall
  have hq' : 0 < q := by linarith
  obtain ⟨_,hmq,hj⟩ := pad_level hm hq
  have hj' : (level m q:ℝ)+1 ≤ (1/log m+1)*log q := by
    rw [add_mul, one_mul, div_mul_eq_mul_div, one_mul]
    linarith
  have hb : (r:ℝ)^level m q ≤ (m:ℝ)^e*q^e := by
    rw [← mul_rpow hm'.le hq'.le]
    refine le_trans (pow_le_pow_left₀ (by positivity) hr _) ?_
    rw [← rpow_mul_natCast hm'.le, mul_comm (θ+τ/2), rpow_natCast_mul hm'.le]
    exact rpow_le_rpow (by positivity) hmq he
  refine (charged r _).trans ?_
  calc
    _ ≤ c*((1/log m+1)*log q)*((m:ℝ)^e*q^e) := by unfold c at *; gcongr
    _ = (c * (1/log m + 1) * (m:ℝ)^e * log q) * q^e := by ring
    _ ≤ q^(τ/2) * q^e := by gcongr
    _ = _ := by rw [← rpow_add hq', show τ/2+e = θ+τ by unfold e; ring]

abbrev Price := (q : ℕ) → (Fin q → Fin q → ZMod 2) → ℕ → ℝ

-- Elementary coefficient identity of rectangular multiplication.
def Rank (k m r : ℕ) : Prop :=
  ∃ (a : Fin m × Fin m → Fin r → ZMod 2)
    (b c : Fin m × Fin (m^k) → Fin r → ZMod 2),
    ∀ x y z, ∑ i, a x i * b y i * c z i =
      if x.2 = y.1 ∧ x.1 = z.1 ∧ y.2 = z.2 then 1 else 0

theorem rank_floor {k m r : ℕ} (hm : 1 ≤ m) (h : Rank k m r) : m^(k+1) ≤ r := by
  obtain ⟨a,b,c,base⟩ := h
  let I := Fin m × Fin (m^k)
  let j : Fin m := ⟨0,hm⟩
  let enc := fun (f : I → ZMod 2) (i : Fin r) => ∑ z, c z i * f z
  let dec := fun (g : Fin r → ZMod 2) (u : I) => ∑ i, a (u.1,j) i * b (j,u.2) i * g i
  have back : Function.LeftInverse dec enc := by
    intro f
    funext u
    change ∑ i, a (u.1,j) i * b (j,u.2) i * (∑ z, c z i * f z) = f u
    simp_rw [mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp_rw [← sum_mul, base]
    rw [Fintype.sum_eq_single u]
    · simp
    intro z hz
    have hn : ¬ (True ∧ u.1 = z.1 ∧ u.2 = z.2) :=
      fun e => hz (Prod.ext e.2.1.symm e.2.2.symm)
    rw [ite_eq_right hn,zero_mul]
  have hc := Fintype.card_le_of_injective enc back.injective
  simp only [I, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card] at hc
  rw [pow_succ, mul_comm]
  exact (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp hc

def Rectangular : Prop :=
  ∀ k : ℕ, 0 < k → ∀ τ : ℝ, 0 < τ → ∃ m r : ℕ, 1 < (m:ℝ) ∧ Rank k m r ∧
    (r:ℝ) ≤ (m:ℝ)^(((2*(k:ℝ)+1)^2/(4*k))+τ/2)

def fiberBill {r j : ℕ} (rows : Fin (3*j*r^j) → Fin r → ℕ) : ℕ :=
  ∑ i, ∑ a, (rows i a - 1 + if rows i a = 0 then 1 else 0)

def graphBill {s : ℕ} (g D : ℕ) (load : Fin s → ℕ) : ℕ :=
  let nodes := g + (∑ i, (load i-1)) + 4*D + ∑ i, (if load i = 0 then 1 else 0)
  nodes + 3*nodes + 2*D

theorem bill_bound {r j g s : ℕ} (hr : 1 ≤ r)
    (rows : Fin (3*j*r^j) → Fin r → ℕ) (load : Fin s → ℕ)
    (hd : ∀ i a, rows i a ≤ r) (hg : g ≤ fiberBill (j := j) rows + 2*r^j)
    (hs : s ≤ g + 3*r^j) (hu : ∑ i, load i ≤ 2*g) :
    (graphBill g (r^j) load : ℝ) ≤ ledger r j := by
  have hf : fiberBill (j := j) rows ≤ 3*j*r^j*(r*r) := by
    unfold fiberBill
    have h := sum_le_sum (s := univ) (fun i _ => xor_rows (rows i) hr (hd i))
    simpa using h
  obtain ⟨h1,h2⟩ := copy_count load hu
  let D := r^j
  let G := 3*j*D*(r*r)+2*D
  have hn : graphBill g D load ≤ 4*(G+2*G+4*D+(G+3*D))+2*D := by
    unfold graphBill G D
    dsimp
    omega
  refine le_trans (Nat.cast_le.mpr hn) ?_
  unfold ledger G D
  push_cast
  exact le_of_eq (by ring)

-- Interface to a graph model. Only local implementation counts are required.
def Wired (v : Price) : Prop :=
  ∀ k m r : ℕ, 0 < k → 1 < (m:ℝ) → Rank k m r → m^(k+1) ≤ r →
  ∀ q : ℕ, 1 ≤ q → ∀ B T, q^k ≤ T →
    let j := level m q
    ∃ g s : ℕ, ∃ rows : Fin (3*j*r^j) → Fin r → ℕ, ∃ load : Fin s → ℕ,
    (∀ i a, rows i a ≤ r) ∧ g ≤ fiberBill (j := j) rows + 2*r^j ∧
    s ≤ g + 3*r^j ∧ ∑ i, load i ≤ 2*g ∧
    v q B T ≤ (⌈(T:ℝ)/(q:ℝ)^k⌉₊ : ℝ) * graphBill g (r^j) load

theorem graph_price {v : Price}
    (rank : Rectangular) (compile : Wired v) {ε : ℝ} (he : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ q : ℕ in atTop, ∀ B T, q^k ≤ T →
      v q B T ≤ 2*T*(q:ℝ)^(1+ε) := by
  obtain ⟨k,hk,τ,ht,hsl⟩ := choose_block he
  obtain ⟨m,r,hm,base,hr⟩ := rank k hk τ ht
  have flat := rank_floor (by exact_mod_cast hm.le) base
  rw [(exponent k (by exact_mod_cast hk)).2] at hr
  refine ⟨k,hk,?_⟩
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (pay_level hm ht (by positivity) hr)] with q hq hcost
  intro B T hT
  obtain ⟨g,s,rows,load,hd,hg,hS,hu,hv⟩ := compile k m r hk hm base flat q hq B T hT
  have hm1 : (1:ℕ) ≤ m := by exact_mod_cast hm.le
  have hb := bill_bound ((one_le_pow₀ hm1).trans flat) rows load hd hg hS hu
  refine (hv.trans (mul_le_mul_of_nonneg_left hb (by positivity))).trans ?_
  exact (mul_le_mul_of_nonneg_left hcost (by positivity)).trans
    (blocking k (by exact_mod_cast hq) (by exact_mod_cast hT) hsl.le)

theorem unit_price {v : Price} (rank : Rectangular) (wire : Wired v)
    {ε ξ : ℝ} (he : 0 < ε) (hx : 0 < ξ) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ q : ℕ in atTop,
      ((q^k:ℕ):ℝ) ≤ (2:ℝ)^((q:ℝ)^ξ) ∧ ∀ B T, q^k ≤ T →
      v q B T ≤ T*(q:ℝ)^(1+ε) := by
  obtain ⟨k,hk,h⟩ := graph_price rank wire (show 0 < ε/2 by positivity)
  refine ⟨k,hk,?_⟩
  filter_upwards [h,tendsto_natCast_atTop_atTop.eventually (poly_batch k 1 hx one_pos),
    tendsto_natCast_atTop_atTop.eventually (absorb 2 (show 1+ε/2 < 1+ε by linarith))]
    with q cheap fits slack
  refine ⟨by simpa using fits,?_⟩
  intro B T ht
  refine (cheap B T ht).trans ?_
  rw [mul_comm 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left slack.le (by positivity)

end RhoFloor.Track97
