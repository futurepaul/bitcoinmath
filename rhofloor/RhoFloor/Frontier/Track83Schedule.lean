module

public import RhoFloor.Frontier.Track83Woodbury
public import RhoFloor.Frontier.Track83Factor

@[expose] public section
namespace RhoFloor.Track83
open Track73 Finset Matrix
open scoped Matrix
noncomputable section

def tilt (q : ℚ) := (q+q^2)/(1+q+q^2)

theorem tilt_identity {q : ℚ} (h : 0 ≤ q) :
    0 ≤ tilt q ∧ tilt q < 1 ∧
    tilt q / (1 - tilt q ^ 2) - q = q^4 / (1+2*q+2*q^2) ∧
    (1 - tilt q ^ 2)*q ≤ tilt q ∧ tilt q ≤ q := by
  have hp : 0 < 1+q+q^2 := by positivity
  have hn : 0 ≤ tilt q := by unfold tilt; positivity
  have hl : tilt q < 1 := (div_lt_iff₀ hp).mpr (by linarith)
  have hu : 0 < 1 - tilt q ^ 2 := by nlinarith
  have h₁ : (1-tilt q ^ 2) * (1+q+q^2)^2 = 1+2*q+2*q^2 := by
    unfold tilt; field_simp; ring
  have he : tilt q / (1 - tilt q ^ 2) - q = q^4 / (1+2*q+2*q^2) := by
    rw [← h₁]; field_simp; unfold tilt; field_simp; ring
  refine ⟨hn,hl,he,?_,(div_le_iff₀ hp).mpr (by linarith [show 0 ≤ q^3 by positivity])⟩
  rw [mul_comm,← le_div_iff₀ hu,← sub_nonneg,he]
  positivity

def payment (greedy : Bool) (q : ℚ) := if greedy then q else charge q (tilt q)

variable {ι J : Type} [Fintype ι] [DecidableEq ι] {S D B E : Mat ι}

theorem shrink_step (greedy : Bool) (hs : S.PosDef) (hd : D.PosSemidef)
    (h : Major B E) {q : ℚ} (he : (S⁻¹*B).trace = q) :
    let c := tilt q
    let W := if greedy then D else D+B
    let y := decide (phi W (S+c • B+E) < phi W (S+c • B-E))
    let R := S+c • B-sign y • E
    R.PosDef ∧ phi D R + payment greedy q ≤ phi (D+B) S ∧
    charge q c ≤ payment greedy q := by
  intro c W y R
  have hq : 0 ≤ q := he ▸ weighted_nonneg hs.inv.posSemidef (qnn h.psd)
  obtain ⟨hc,hl,_,ht,_⟩ := tilt_identity hq
  have hw : W.PosSemidef := by unfold W; split; exact hd; exact hd.add h.psd
  obtain ⟨hm,hp,ha⟩ := weighted_woodbury hs hw h he hc hl ht
  have hm' : R.PosDef ∧ phi W R ≤ phi W S := by
    unfold R y sign
    simp only [decide_eq_true_eq]
    change phi W (S+c • B-E) + phi W (S+c • B+E) ≤ _ at ha
    split
    · rw [neg_one_smul,sub_neg_eq_add]; exact ⟨hp,by linarith⟩
    rw [one_smul]; exact ⟨hm,by linarith⟩
  obtain ⟨hr,hw'⟩ := hm'
  have hb : phi B S = q := by rw [phi,trace_mul_comm,he]
  have hb' := charge_le hs h he hc (sign_square y) hr
  have hv (U : Mat ι) : phi (D+B) U = phi D U + phi B U := by
    rw [phi,add_mul,trace_add]; rfl
  refine ⟨hr,?_,?_⟩
  · by_cases hg : greedy = true
    · rw [show W = D by simp [W,hg]] at hw'
      rw [hv,hb]; simp only [payment,hg,ite_true]; exact add_le_add_left hw' _
    rw [show W = D+B by simp [W,hg],hv,hv] at hw'
    rw [hv,show payment greedy q = charge q c by simp [payment,hg,c]]
    exact (add_le_add le_rfl hb').trans hw'
  unfold payment
  split
  · apply div_le_self hq
    exact le_add_of_nonneg_right (mul_nonneg (by change 0 ≤ 1+tilt q; positivity) hq)
  exact le_rfl

structure Pricing (greedy : Bool) (u p : ℚ) (d : ℕ) (F : ℚ → ℚ) (g : ℕ → ℚ) : Prop where
  price : 0 ≤ p
  zero : g 0 = 0
  step : ∀ (n : ℕ) (q : ℚ), 0 ≤ q → (greedy = true → (n+1:ℚ)*q ≤ d/u) →
    F (tilt q) + g n ≤ g (n+1) + p * payment greedy q

variable {greedy : Bool} {u p : ℚ} {F : ℚ → ℚ} {g : ℕ → ℚ}
  (B E : J → Mat ι) (hb : ∀ i, Major (B i) (E i))

def minima (A : Finset J) (v : J → ℚ) :=
  A.filter fun j => ∀ i ∈ A, v j ≤ v i

/-- The trace records the supplied order, or a minimum leverage coordinate.
The sign comparison breaks ties in favor of the positive sign. -/
inductive Run [DecidableEq J] (greedy : Bool) (pick : ∀ L : Finset J, L.Nonempty → J) :
    Finset J → Mat ι → (J → Bool) → (J → ℚ) → Prop
  | nil (S : Mat ι) : Run greedy pick ∅ S (fun _ => false) (fun _ => 0)
  | step (A : Finset J) (ha : A.Nonempty) (S : Mat ι) (i : J) (hi : i ∈ A)
      (ho : greedy = false → i = pick A ha)
      (hm : greedy = true → ∀ j ∈ A, (S⁻¹ * B i).trace ≤ (S⁻¹ * B j).trace)
      (tie : greedy = true → ∃ h, i = pick (minima A (fun j => (S⁻¹*B j).trace)) h)
      (y : J → Bool) (q : J → ℚ) (t : ℚ) (W : Mat ι) (b : Bool)
      (ht : t = (S⁻¹ * B i).trace)
      (hw : W = if greedy then (∑ j ∈ A.erase i, B j) else (∑ j ∈ A.erase i, B j)+B i)
      (hb : b = decide (phi W (S + tilt t • B i+E i) < phi W (S + tilt t • B i-E i)))
      (tail : Run greedy pick (A.erase i) (S + tilt t • B i - sign b • E i) y q) :
      Run greedy pick A S (Function.update y i b) (Function.update q i t)

private theorem pick_gate (A : Finset J) (ha : A.Nonempty) (v : J → ℚ)
    (pick : ∀ L : Finset J, L.Nonempty → J) (hpick : ∀ L h, pick L h ∈ L)
    (greedy : Bool) :
    ∃ i ∈ A, (greedy = false → i = pick A ha) ∧
      (greedy = true → ∃ h, i = pick (minima A v) h) ∧
      (greedy = true → (∀ j ∈ A, v i ≤ v j) ∧ A.card * v i ≤ ∑ j ∈ A, v j) := by
  cases greedy
  · exact ⟨_,hpick _ ha,fun _ => rfl,by simp⟩
  obtain ⟨i,hi,h⟩ := exists_min_image A v ha
  have hn : (minima A v).Nonempty := ⟨i,mem_filter.mpr ⟨hi,h⟩⟩
  obtain ⟨hj,hv⟩ := mem_filter.mp (hpick _ hn)
  refine ⟨_,hj,by simp,fun _ => ⟨hn,rfl⟩,fun _ => ⟨hv,?_⟩⟩
  simpa [nsmul_eq_mul] using sum_le_sum (s := A) (fun j hj' => hv j hj')

include hb in
theorem shrinking_schedule [DecidableEq J] (pick : ∀ L : Finset J, L.Nonempty → J)
    (hpick : ∀ L h, pick L h ∈ L) (A : Finset J)
    (hs : S.PosDef) (hψ : phi (∑ i ∈ A, B i) S ≤ Fintype.card ι/u)
    (pr : Pricing greedy u p (Fintype.card ι) F g) :
    ∃ (y : J → Bool) (q : J → ℚ), Run B E greedy pick A S y q ∧
      (∀ i ∈ A, 0 ≤ q i) ∧
      (S + ∑ i ∈ A, (tilt (q i) • B i - sign (y i) • E i)).PosDef ∧
      (∑ i ∈ A, charge (q i) (tilt (q i))) ≤ phi (∑ i ∈ A, B i) S ∧
      (∑ i ∈ A, payment greedy (q i)) ≤ phi (∑ i ∈ A, B i) S ∧
      (∑ i ∈ A, F (tilt (q i))) ≤ g A.card + p * phi (∑ i ∈ A, B i) S := by
  classical
  induction A using Finset.strongInductionOn generalizing S
  case _ A ih =>
    by_cases ha : A.Nonempty
    · let v (i : J) := (S⁻¹ * B i).trace
      obtain ⟨i,hi,ho,tie,hm⟩ := pick_gate A ha v pick hpick greedy
      let L := A.erase i
      let D := ∑ j ∈ L, B j
      let W := if greedy then D else D+B i
      let c := tilt (v i)
      let b := decide (phi W (S+c • B i+E i) < phi W (S+c • B i-E i))
      let R := S+c • B i-sign b • E i
      have hd : D.PosSemidef := posSemidef_sum _ (fun j _ => (hb j).psd)
      have hn : 0 ≤ v i := weighted_nonneg hs.inv.posSemidef (qnn (hb i).psd)
      have he : ∑ j ∈ A, B j = D+B i := (sum_erase_add _ _ hi).symm
      have hcard : A.card = L.card+1 := (card_erase_add_one hi).symm
      have ht : ∑ j ∈ A, v j = phi (∑ j ∈ A, B j) S := by
        rw [phi,trace_mul_comm,Finset.mul_sum,trace_sum]
      have hv := pr.step L.card (v i) hn (fun hg => by
        have h := (hm hg).2.trans (ht.le.trans hψ)
        rw [hcard,Nat.cast_add,Nat.cast_one] at h
        exact h)
      rw [he] at hψ ⊢
      obtain ⟨hr,hstep,hpay⟩ := shrink_step greedy hs hd (hb i) (q := v i) rfl
      change phi D R + payment greedy (v i) ≤ _ at hstep
      have hnn : 0 ≤ charge (v i) c := by
        have hc : 0 ≤ c := (tilt_identity hn).1
        unfold charge; positivity
      obtain ⟨y,q,run,hq,hpd,hch,hpm,hf⟩ := ih L (erase_ssubset hi) (S := R) hr
        ((le_add_of_nonneg_right (hnn.trans hpay)).trans (hstep.trans hψ))
      let q' := Function.update q i (v i)
      let y' := Function.update y i b
      have e {M : Type} [AddCommMonoid M] (f : J → ℚ → Bool → M) :
          ∑ j ∈ A, f j (q' j) (y' j) =
            f i (v i) b + ∑ j ∈ L, f j (q j) (y j) := by
        rw [← add_sum_erase A _ hi]
        simp only [q',y',Function.update_self]
        exact congrArg (_ + ·) (sum_congr rfl fun j hj => by
          simp only [Function.update_of_ne (mem_erase.mp hj).1])
      refine ⟨y',q',Run.step A ha S i hi ho (fun h => (hm h).1) tie y q (v i) W b rfl rfl rfl run,fun j hj => ?_,?_,?_,?_,?_⟩
      · by_cases h : j = i
        · simpa [q',h] using hn
        rw [show q' j = q j from Function.update_of_ne h ..]
        exact hq j (mem_erase.mpr ⟨h,hj⟩)
      · rw [e (fun j t z => tilt t • B j - sign z • E j),← add_assoc,
          ← add_sub_assoc]
        exact hpd
      · rw [e (fun _ t _ => charge t (tilt t))]
        exact (add_le_add hpay hch).trans ((add_comm ..).le.trans hstep)
      · rw [e (fun _ t _ => payment greedy t),add_comm]
        exact (add_le_add hpm le_rfl).trans hstep
      rw [e (fun _ t _ => F (tilt t)),hcard]
      change _ ≤ _ + p * phi D R at hf
      linarith only [hv,hf,mul_le_mul_of_nonneg_left hstep pr.price]
    rw [not_nonempty_iff_eq_empty.mp ha]
    exact ⟨fun _ => false,fun _ => 0,Run.nil _,by simp [hs,phi,pr.zero]⟩

/-- Once a priority rule and an initial state are fixed, all signs and
recorded leverages are determined, including ties and unused coordinates. -/
theorem run_unique [DecidableEq J] {pick : ∀ L : Finset J, L.Nonempty → J}
    {A : Finset J} {y z : J → Bool} {q r : J → ℚ}
    (hy : Run B E greedy pick A S y q) (hz : Run B E greedy pick A S z r) :
    y = z ∧ q = r := by
  induction hy generalizing z r with
  | nil =>
    cases hz with
    | nil => exact ⟨rfl,rfl⟩
    | step _ ha => exact False.elim (not_nonempty_empty ha)
  | step A ha S i hi ho _ ht y q t W b he hw heq _ ih =>
    cases hz with
    | nil => exact False.elim (not_nonempty_empty ha)
    | step _ ha' _ j _ ho' _ ht' z r u V c he' hw' heq' tail =>
      have e : i = j := by
        cases greedy
        · exact (ho rfl).trans (ho' rfl).symm
        obtain ⟨_,hx⟩ := ht rfl
        obtain ⟨_,hx'⟩ := ht' rfl
        exact hx.trans hx'.symm
      subst j t u W V b c
      obtain ⟨rfl,rfl⟩ := ih tail
      exact ⟨rfl,rfl⟩
