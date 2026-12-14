module

public import RhoFloor.SemaevRoABPIPSAndSplitFloor
public import RhoFloor.SemaevAdvancedIPSAndS5Floor
public import RhoFloor.SemaevPCGroebnerFloor

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-! Coefficient cuts, freezing, and filtered polynomial calculus with extension gates. -/
noncomputable section
set_option exponentiation.threshold 1024
open RhoFloor.SemaevVNPAndRepoBridge
namespace RhoFloor.Frontier.Track47
open RhoFloor.SemaevRoABPIPSAndSplitFloor RhoFloor.SemaevTensorIPSBridge
open RhoFloor.SemaevAdvancedIPSAndS5Floor RhoFloor.SemaevS3S4Identities
open RhoFloor.BitcoinPQShrincsVsP521Floor
open Finset

section Cuts
variable {K A B : Type} [Field K] {d l r t W : ℕ}

abbrev Exps (t d : ℕ) := Fin t → Fin (d + 1)

def weights (d : ℕ) (z : Fin t → A → B → K) : Matrix (A × Exps t d) B K :=
  fun x b => ∏ j, z j x.1 b ^ (x.2 j).val

def Mixed (z : A → B → K) : Prop :=
  ∃ (u v : A → K) (s w : B → K), ∀ a b, z a b = (u a + s b) * (v a + w b)

def Cross (z : A → B → K) : Prop :=
  ∃ (u : A → K) (s : B → K), ∀ a b, z a b = u a * s b

private theorem binom (x y : K) (n : Fin (d+1)) :
    (x + y) ^ n.val = ∑ i : Fin (d+1),
      (x ^ (n.val - i.val) * (n.val.choose i.val : K)) * y ^ i.val := by
  rw [add_comm, add_pow, Finset.sum_fin_eq_sum_range]
  rw [← sum_range_add_sum_Ico _ (show n.val + 1 ≤ d + 1 by omega)]
  rw [sum_eq_zero (s := Ico (n.val + 1) (d+1)) (by
    intro i hi
    obtain ⟨h, h'⟩ := mem_Ico.mp hi
    simp [h', Nat.choose_eq_zero_of_lt (show n.val < i by omega)]), add_zero]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  simp only [dite_eq_left (show i < d+1 by omega)]
  ring

private theorem weights_rank {q : ℕ} {z : Fin t → A → B → K}
    (h : ∀ j, HasFactorRank (fun (x : A × Fin (d+1)) b => z j x.1 b ^ x.2.val) q) :
    HasFactorRank (weights d z) (q ^ t) := by
  choose L R e using h
  let f := Fintype.equivFinOfCardEq (α := Fin t → Fin q)
    (show Fintype.card (Fin t → Fin q) = q ^ t by simp)
  refine ⟨fun x k => ∏ j, L j (x.1, x.2 j) (f.symm k j),
    fun k b => ∏ j, R j (f.symm k j) b, fun x b => ?_⟩
  unfold weights
  have h1 (j : Fin t) := e j (x.1, x.2 j) b
  simp only at h1
  simp_rw [h1]
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv f _ _ fun p => by simp [prod_mul_distrib]

private theorem mixed_rank {z : Fin t → A → B → K} (h : ∀ j, Mixed (z j)) :
    HasFactorRank (weights d z) (((d+1)*(d+1)) ^ t) := by
  apply weights_rank
  intro j
  obtain ⟨u,v,s,w,e⟩ := h j
  have ha (u : A → K) (s : B → K) :
      HasFactorRank (fun (x : A × Fin (d+1)) b => (u x.1 + s b) ^ x.2.val) (d+1) :=
    ⟨fun x i => u x.1 ^ (x.2.val-i.val) * (x.2.val.choose i.val : K),
     fun i b => s b ^ i.val, fun x b => binom _ _ _⟩
  exact hasFactorRank_congr (hasFactorRank_hadamard (ha u s) (ha v w))
    fun x b => by simp only [e, mul_pow]

private theorem cross_rank {z : Fin t → A → B → K} (h : ∀ j, Cross (z j)) :
    HasFactorRank (weights d z) ((d+1) ^ t) := by
  apply weights_rank
  intro j
  obtain ⟨u,s,e⟩ := h j
  exact ⟨fun x i => if x.2 = i then u x.1 ^ x.2.val else 0,
    fun i b => s b ^ i.val, fun x b => by simp [e, mul_pow]⟩

/-- Rows and columns retain precisely the exponents of the gates on their side.
The two groups may be interleaved arbitrarily with the original variables. -/
def ExtCut (kind : (A → B → K) → Prop) (rev : (B → A → K) → Prop)
    (d t W : ℕ) (M : Matrix A B K) : Prop :=
  ∃ (l r : ℕ) (_ : l + r = t) (z : Fin l → A → B → K) (w : Fin r → B → A → K)
    (H : Matrix (A × Exps l d) (B × Exps r d) K),
    (∀ j, kind (z j)) ∧ (∀ j, rev (w j)) ∧ HasBorderFactorRank H W ∧
    ∀ a b, M a b = ∑ i, ∑ j, H (a,i) (b,j) * weights d z (a,i) b * weights d w (b,j) a

private theorem contract {I : Type} [Fintype I] {q : ℕ} {U : Matrix (A × I) B K}
    (hu : HasFactorRank U q) (c : A × I → K) :
    HasFactorRank (fun a b => ∑ i, c (a,i) * U (a,i) b) q := by
  obtain ⟨L,R,e⟩ := hu
  refine ⟨fun a k => ∑ i, c (a,i) * L (a,i) k, R, fun a b => ?_⟩
  simp_rw [e, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

variable [Fintype A] [Fintype B]

private theorem both_rank {I J : Type} [Fintype I] [Fintype J] {p q : ℕ}
    {U : Matrix (A × I) B K} {V : Matrix (B × J) A K} {H : Matrix (A × I) (B × J) K}
    (hu : HasFactorRank U p) (hv : HasFactorRank V q) (hh : HasBorderFactorRank H W)
    {M : Matrix A B K} (e : ∀ a b, M a b = ∑ i, ∑ j, H (a,i) (b,j) * U (a,i) b * V (b,j) a) :
    HasFactorRank M (W * (p*q)) := by
  obtain ⟨L,R,hr⟩ := hasFactorRank_of_hasBorderFactorRank hh
  let P : Fin W → Matrix A B K := fun k a b =>
    (∑ i, L (a,i) k * U (a,i) b) * (∑ j, R k (b,j) * V (b,j) a)
  have aux := hasFactorRank_sum_pieces P (fun _ => p*q) (fun k =>
    hasFactorRank_hadamard (contract hu (fun x => L x k))
      (hasFactorRank_transpose (contract hv (R k))))
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at aux
  refine hasFactorRank_congr aux fun a b => ?_
  rw [e, Matrix.sum_apply]
  simp only [P, hr, sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

theorem quadExt_hasFactorRank_mul_bound {M : Matrix A B K}
    (h : ExtCut Mixed Mixed d t W M) : HasFactorRank M (W * (d+1) ^ (2*t)) := by
  obtain ⟨l,r,rfl,z,w,H,hz,hw,hh,e⟩ := h
  rw [pow_mul, sq, pow_add]
  exact both_rank (mixed_rank hz) (mixed_rank hw) hh e

theorem crossExt_hasFactorRank_mul_bound {M : Matrix A B K}
    (h : ExtCut Cross Cross d t W M) : HasFactorRank M (W * (d+1) ^ t) := by
  obtain ⟨l,r,rfl,z,w,H,hz,hw,hh,e⟩ := h
  rw [pow_add]
  exact both_rank (cross_rank hz) (cross_rank hw) hh e

theorem multilinear_quadExt_bound {M : Matrix A B K}
    (h : ExtCut Mixed Mixed 1 t W M) : HasFactorRank M (W * 4 ^ t) := by
  simpa only [pow_mul, show (1+1:ℕ)^2 = 4 by decide] using quadExt_hasFactorRank_mul_bound h

end Cuts

/-- Functional extensions in a fixed, arbitrary order of the original bits.
Each prefix uses the corresponding split of gate exponents in the coefficient cut. -/
def ExtOrder {K ι : Type} [Field K] {n : ℕ} (ord : ι ≃ Fin n) (t W : ℕ)
    (C : (ι → Bool) → K) : Prop :=
  ∀ c : ℕ, ExtCut Mixed Mixed 1 t W
    (fun (u : {v : ι // (ord v).val < c} → Bool) (w : {v : ι // c ≤ (ord v).val} → Bool) =>
      C (fun v => if h : (ord v).val < c then u ⟨v,h⟩ else w ⟨v,Nat.not_lt.mp h⟩))

theorem extOrder_compile {K ι : Type} [Field K] [Fintype ι] {n t W : ℕ}
    {ord : ι ≃ Fin n} {C : (ι → Bool) → K} (h : ExtOrder ord t W C) :
    AnyOrderRoABP K ι ord (W * 4 ^ t) C :=
  by classical exact ⟨fun c => multilinear_quadExt_bound (h c)⟩

theorem extIPS_specialize {K ι : Type} [Field K] {t : ℕ} (P : (ι → Bool) → K)
    (z : (ι → Bool) → Fin t → K) (C : (ι → Bool) → (Fin t → K) → K)
    (Q : Fin t → (ι → Bool) → (Fin t → K) → K)
    (h : ∀ x v, C x v * P x + ∑ j, Q j x v * (v j - z x j) = 1) :
    IsFunctionalIPSLin P (fun x => C x (z x)) :=
  fun x => by simpa using h x (z x)

theorem secp256k1_S3_ext_roABP_IPS_lb
    (x_R : ZMod Secp256k1.p) (hR : x_R ^ 3 + 0 * x_R + 7 ≠ 0)
    {t W : ℕ} (ord : (Fin 85 ⊕ Fin 85) ≃ Fin 170)
    {enc₁ enc₂ : (Fin 85 → Bool) → ZMod Secp256k1.p}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {C : (Fin 85 ⊕ Fin 85 → Bool) → ZMod Secp256k1.p}
    (hips : IsFunctionalIPSLin
      (fun z => semaevS3 0 7 (enc₁ (fun i => z (Sum.inl i))) (enc₂ (fun j => z (Sum.inr j))) x_R) C)
    (hro : ExtOrder ord t W C) :
    2 ^ 41 < W * 4 ^ t := by
  have : Fact (Nat.Prime Secp256k1.p) := ⟨Secp256k1.p_prime⟩
  exact secp256k1_S3_anyOrder_roABP_IPS_gt_2_pow_41 x_R hR ord h1_inj h2_inj hips (extOrder_compile hro)

theorem p521_S3_ext_roABP_IPS_lb
    (x_R : ZMod p521_p) (hR : x_R ^ 3 + (-3 : ZMod p521_p) * x_R + (p521_b : ZMod p521_p) ≠ 0)
    {t W : ℕ} (ord : (Fin 174 ⊕ Fin 174) ≃ Fin 348)
    {enc₁ enc₂ : (Fin 174 → Bool) → ZMod p521_p}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {C : (Fin 174 ⊕ Fin 174 → Bool) → ZMod p521_p}
    (hips : IsFunctionalIPSLin
      (fun z => semaevS3 (-3) (p521_b : ZMod p521_p)
        (enc₁ (fun i => z (Sum.inl i))) (enc₂ (fun j => z (Sum.inr j))) x_R) C)
    (hro : ExtOrder ord t W C) :
    2 ^ 85 < W * 4 ^ t := by
  have : Fact (Nat.Prime p521_p) := ⟨p521_p_prime⟩
  exact p521_S3_anyOrder_roABP_IPS_gt_2_pow_85 x_R hR ord h1_inj h2_inj hips (extOrder_compile hro)

theorem secp256k1_S4_ext_roABP_IPS_lb
    (x_R : ZMod Secp256k1.p) (hR : x_R ^ 3 + 0 * x_R + 7 ≠ 0)
    {t W : ℕ} (ord : ((Fin 64 ⊕ Fin 64) ⊕ Fin 64) ≃ Fin 192)
    {enc₁ enc₂ enc₃ : (Fin 64 → Bool) → ZMod Secp256k1.p}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    (w₀ : Fin 64 → Bool)
    (hc₀ : (enc₃ w₀) ^ 3 + 0 * (enc₃ w₀) + 7 ≠ 0)
    {C : ((Fin 64 ⊕ Fin 64) ⊕ Fin 64 → Bool) → ZMod Secp256k1.p}
    (hips : IsFunctionalIPSLin
      (fun z => semaevS4 0 7
        (enc₁ (fun i => z (Sum.inl (Sum.inl i))))
        (enc₃ (fun l => z (Sum.inr l)))
        (enc₂ (fun j => z (Sum.inl (Sum.inr j))))
        x_R) C)
    (hro : ExtOrder ord t W C) :
    2 ^ 28 < W * 4 ^ t := by
  have : Fact (Nat.Prime Secp256k1.p) := ⟨Secp256k1.p_prime⟩
  exact secp256k1_S4_anyOrder_roABP_IPS_gt_2_pow_28 x_R hR ord h1_inj h2_inj w₀ hc₀ hips (extOrder_compile hro)

theorem p521_S4_ext_roABP_IPS_lb
    (x_R : ZMod p521_p) (hR : x_R ^ 3 + (-3 : ZMod p521_p) * x_R + (p521_b : ZMod p521_p) ≠ 0)
    {t W : ℕ} (ord : ((Fin 130 ⊕ Fin 130) ⊕ Fin 130) ≃ Fin 390)
    {enc₁ enc₂ enc₃ : (Fin 130 → Bool) → ZMod p521_p}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    (w₀ : Fin 130 → Bool)
    (hc₀ : (enc₃ w₀) ^ 3 + (-3 : ZMod p521_p) * (enc₃ w₀) + (p521_b : ZMod p521_p) ≠ 0)
    {C : ((Fin 130 ⊕ Fin 130) ⊕ Fin 130 → Bool) → ZMod p521_p}
    (hips : IsFunctionalIPSLin
      (fun z => semaevS4 (-3) (p521_b : ZMod p521_p)
        (enc₁ (fun i => z (Sum.inl (Sum.inl i))))
        (enc₃ (fun l => z (Sum.inr l)))
        (enc₂ (fun j => z (Sum.inl (Sum.inr j))))
        x_R) C)
    (hro : ExtOrder ord t W C) :
    2 ^ 61 < W * 4 ^ t := by
  have : Fact (Nat.Prime p521_p) := ⟨p521_p_prime⟩
  exact p521_S4_anyOrder_roABP_IPS_gt_2_pow_61 x_R hR ord h1_inj h2_inj w₀ hc₀ hips (extOrder_compile hro)

theorem S5_ext_roABP_IPS_lb {K : Type} [Field K] [DecidableEq K] {t W : ℕ}
    (h2 : (2 : K) ≠ 0) (a b c₀ x_R : K)
    (hc₀ : c₀ ^ 3 + a * c₀ + b ≠ 0)
    (hR : x_R ^ 3 + a * x_R + b ≠ 0)
    (h2R : (doubleAbscissa a b x_R) ^ 3 + a * (doubleAbscissa a b x_R) + b ≠ 0)
    (A₁ A₃ : Finset K)
    (hnz : ∀ x₁ ∈ A₁, ∀ x₃ ∈ A₃, semaevS5 a b x₁ c₀ x₃ x_R x_R ≠ 0)
    (h : ExtCut Mixed Mixed 1 t W (fun (x : ↥A₁) (y : ↥A₃) =>
      (semaevS5 a b x.val c₀ y.val x_R x_R)⁻¹)) :
    min (((A₁.card - 3) + 40) / 41) ((A₃.card + 7) / 8) ≤ W * 4 ^ t :=
  semaevS5_inv_evalMatrix_factorRank_lb h2 a b c₀ x_R hc₀ hR h2R A₁ A₃ hnz _
    (multilinear_quadExt_bound h)


theorem secp256k1_S5_ext_roABP_IPS_lb {t W : ℕ}
    (x_R : ZMod Secp256k1.p)
    (hR : x_R ^ 3 + 0 * x_R + 7 ≠ 0)
    (h2R : (doubleAbscissa (0 : ZMod Secp256k1.p) 7 x_R) ^ 3 +
      0 * (doubleAbscissa (0 : ZMod Secp256k1.p) 7 x_R) + 7 ≠ 0)
    (A₁ A₃ : Finset (ZMod Secp256k1.p))
    (hA₁ : 2 ^ 51 ≤ A₁.card) (hA₃ : 2 ^ 51 ≤ A₃.card)
    (c₀ : ZMod Secp256k1.p)
    (hc₀ : c₀ ^ 3 + 0 * c₀ + 7 ≠ 0)
    (hnz : ∀ x ∈ A₁, ∀ z ∈ A₃, semaevS5 0 7 x c₀ z x_R x_R ≠ 0)
    (h : ExtCut Mixed Mixed 1 t W (fun (x : ↥A₁) (z : ↥A₃) =>
      (semaevS5 0 7 x.val c₀ z.val x_R x_R)⁻¹)) :
    2^45 < W * 4^t := by
  have h2 : (2 : ZMod Secp256k1.p) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff 2 Secp256k1.p).mp h0
    exact (by decide : 2 % Secp256k1.p ≠ 0) (Nat.mod_eq_zero_of_dvd hdvd)
  have hl := S5_ext_roABP_IPS_lb h2 0 7 c₀ x_R hc₀ hR h2R A₁ A₃ hnz h
  omega

theorem p521_S5_ext_roABP_IPS_lb {t W : ℕ}
    (x_R : ZMod p521_p)
    (hR : x_R ^ 3 + (-3 : ZMod p521_p) * x_R + (p521_b : ZMod p521_p) ≠ 0)
    (h2R : (doubleAbscissa (-3 : ZMod p521_p) (p521_b : ZMod p521_p) x_R) ^ 3 +
      (-3 : ZMod p521_p) * (doubleAbscissa (-3 : ZMod p521_p) (p521_b : ZMod p521_p) x_R) +
      (p521_b : ZMod p521_p) ≠ 0)
    (A₁ A₃ : Finset (ZMod p521_p))
    (hA₁ : 2 ^ 104 ≤ A₁.card) (hA₃ : 2 ^ 104 ≤ A₃.card)
    (c₀ : ZMod p521_p)
    (hc₀ : c₀ ^ 3 + (-3 : ZMod p521_p) * c₀ + (p521_b : ZMod p521_p) ≠ 0)
    (hnz : ∀ x ∈ A₁, ∀ z ∈ A₃, semaevS5 (-3) (p521_b : ZMod p521_p) x c₀ z x_R x_R ≠ 0)
    (h : ExtCut Mixed Mixed 1 t W (fun (x : ↥A₁) (z : ↥A₃) =>
      (semaevS5 (-3) (p521_b : ZMod p521_p) x.val c₀ z.val x_R x_R)⁻¹)) :
    2^98 < W * 4^t := by
  have h2 : (2 : ZMod p521_p) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff 2 p521_p).mp h0
    exact (by decide : 2 % p521_p ≠ 0) (Nat.mod_eq_zero_of_dvd hdvd)
  have hl := S5_ext_roABP_IPS_lb h2 (-3) (p521_b : ZMod p521_p) c₀ x_R hc₀ hR h2R A₁ A₃ hnz h
  omega

private theorem bigFiber {A I : Type} [Fintype I] [Nonempty I] (X : Finset A) (f : A → I) :
    ∃ Y ⊆ X, ∃ i, X.card ≤ Fintype.card I * Y.card ∧ ∀ a ∈ Y, f a = i := by
  classical
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i : I => (X.filter (fun a => f a = i)).card)
    univ_nonempty
  refine ⟨_, filter_subset (fun a => f a = i) X, i, ?_, fun a ha => (mem_filter.mp ha).2⟩
  calc X.card = ∑ j : I, (X.filter (fun a => f a = j)).card :=
        card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
    _ ≤ ∑ _j : I, (X.filter (fun a => f a = i)).card := sum_le_sum hi
    _ = _ := by simp

/-- Gate j may use the two labels from each side and all earlier outputs.
The labels can encode the two local contributions to the affine factors. -/
theorem chainedQuadExt_rectangle_freeze {A B K : Type} [Field K] [Fintype A] [Fintype B]
    {t b W : ℕ} [NeZero b] (X : Finset A) (Y : Finset B)
    (u : A → Fin t → Fin b × Fin b) (v : B → Fin t → Fin b × Fin b)
    (z : A → B → Fin t → K)
    (step : ∀ a a' y y' j, u a j = u a' j → v y j = v y' j →
      (∀ i < j, z a y i = z a' y' i) → z a y j = z a' y' j)
    (C : (Fin t → K) → Matrix A B K) (h : ∀ γ, HasBorderFactorRank (C γ) W) :
    ∃ X' ⊆ X, ∃ Y' ⊆ Y, ∃ γ, X.card ≤ b^(2*t) * X'.card ∧ Y.card ≤ b^(2*t) * Y'.card ∧
      (∀ a ∈ X', ∀ y ∈ Y', z a y = γ) ∧
      HasFactorRank (fun (a : ↥X') (y : ↥Y') => C (z a.val y.val) a.val y.val) W := by
  classical
  obtain ⟨X',hx,i,h1,hi⟩ := bigFiber X u
  obtain ⟨Y',hy,k,h2,hk⟩ := bigFiber Y v
  have hc : Fintype.card (Fin t → Fin b × Fin b) = b^(2*t) := by simp [pow_mul, sq]
  rw [hc] at h1 h2
  have e : ∃ γ, ∀ a ∈ X', ∀ y ∈ Y', z a y = γ := by
    by_cases hn : X'.Nonempty ∧ Y'.Nonempty
    · obtain ⟨⟨a',ha'⟩,y',hy'⟩ := hn
      refine ⟨z a' y', fun a ha y hyy => ?_⟩
      funext j
      induction j using WellFoundedLT.induction with
      | ind j ih =>
        exact step a a' y y' j (congrFun ((hi a ha).trans (hi a' ha').symm) j)
          (congrFun ((hk y hyy).trans (hk y' hy').symm) j) ih
    · exact ⟨0, fun a ha y hyy => (hn ⟨⟨a,ha⟩,y,hyy⟩).elim⟩
  obtain ⟨γ,hγ⟩ := e
  refine ⟨X',hx,Y',hy,γ,h1,h2,hγ,?_⟩
  exact hasFactorRank_congr (hasFactorRank_submatrix (hasFactorRank_of_hasBorderFactorRank
    (h γ)) Subtype.val Subtype.val) fun a y => by rw [hγ _ a.property _ y.property]; rfl

theorem affine_cut_trap (x : Fin 4 → Bool) :
    ((x 0).toNat + 2 * (x 1).toNat + 4 * (x 2).toNat + 8 * (x 3).toNat : ZMod 31) = 5 ↔
    x = ![true,false,true,false] := by
  simp only [funext_iff, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  change _ ↔ x 0 = true ∧ x 1 = false ∧ x 2 = true ∧ x 3 = false
  generalize x 0 = a
  generalize x 1 = b
  generalize x 2 = c
  generalize x 3 = d
  cases a <;> cases b <;> cases c <;> cases d <;> decide

section Calculus
variable {K R S : Type} [CommRing R] [CommRing S]
  {c : K → R} {e : K → S} {V : Set R} {U : Set S} {D d Δ : ℕ}

/-- The degree filtration generated by variables and scalar constants in any
commutative quotient ring. Membership permits cancellation before the next rule. -/
inductive Low (c : K → R) (V : Set R) : ℕ → R → Prop
  | scalar (k : K) : Low c V 0 (c k)
  | var {x} : x ∈ V → Low c V 1 x
  | add {p q d} : Low c V d p → Low c V d q → Low c V d (p + q)
  | mul {p q d b} : Low c V d p → Low c V b q → Low c V (d+b) (p * q)
  | up {p d b} : Low c V d p → d ≤ b → Low c V b p

/-- Each layer can compute arbitrarily many degree-two polynomials of earlier values. -/
def QuadDepth (c : K → R) (V : Set R) : ℕ → Set R
  | 0 => V
  | j+1 => {x | Low c (QuadDepth c V j) 2 x}

theorem low_map {p : S} (h : Low e U d p) (φ : S →+* R)
    (hc : ∀ k, φ (e k) = c k) {b : ℕ} (hu : ∀ x ∈ U, Low c V b (φ x)) :
    Low c V (b*d) (φ p) := by
  induction h with
  | scalar k => rw [mul_zero,hc]; exact .scalar _
  | var hx => rw [mul_one]; exact hu _ hx
  | add _ _ ih ig => rw [map_add]; exact .add ih ig
  | mul _ _ ih ig => rw [map_mul,mul_add]; exact .mul ih ig
  | up _ h ih => exact .up ih (Nat.mul_le_mul_left _ h)

theorem quadDepth_degree (x : R) (hx : x ∈ QuadDepth c V Δ) : Low c V (2^Δ) x := by
  induction Δ generalizing x with
  | zero => exact .var hx
  | succ i ih =>
    rw [pow_succ]
    exact low_map (show Low c (QuadDepth c V i) 2 x from hx) (RingHom.id R) (fun _ => rfl) ih

/-- Ordinary dynamic PC. A variable step uses a representative of degree below D. -/
inductive Dyn (c : K → R) (V I : Set R) (D : ℕ) : R → Prop
  | start {p} : p ∈ I → Low c V D p → Dyn c V I D p
  | zero : Dyn c V I D 0
  | add {p q} : Dyn c V I D p → Dyn c V I D q → Dyn c V I D (p+q)
  | scale (k : K) {p} : Dyn c V I D p → Dyn c V I D (c k * p)
  | step {p x d} : Dyn c V I D p → x ∈ V → Low c V d p → d + 1 ≤ D → Dyn c V I D (x*p)

private theorem multiply_low {I : Set R} {p q : R} {b : ℕ}
    (hp : Dyn c V I D p) (hq : Low c V b q) (hl : Low c V d p) (hd : b+d ≤ D) :
    Dyn c V I D (q*p) := by
  induction hq generalizing d p with
  | scalar k => exact .scale k hp
  | var hx => exact .step hp hx hl (by omega)
  | add _ _ ih ig => rw [add_mul]; exact .add (ih hp hl hd) (ig hp hl hd)
  | mul _ h ih ig =>
    rw [mul_assoc]
    exact ih (ig hp hl (by omega)) (.mul h hl) (by omega)
  | up _ _ ih => exact ih hp hl (by omega)

/-- Substitution may send any gate equation to zero, and any input equation
to a base equation. No gate count occurs in the bound. -/
theorem depthDelta_quadExt_PC_deg_lb {I : Set R} {J : Set S} {p : S}
    (φ : S →+* R) (hc : ∀ k, φ (e k) = c k)
    (hu : ∀ x ∈ U, φ x ∈ QuadDepth c V Δ)
    (hI : ∀ x ∈ J, φ x ∈ I ∨ φ x = 0) (h : Dyn e U J D p) :
    Dyn c V I (2^Δ*D) (φ p) := by
  have hv := fun x hx => quadDepth_degree _ (hu x hx)
  induction h with
  | start hj hl =>
    rcases hI _ hj with h | h
    · exact .start h (low_map hl φ hc hv)
    · rw [h]; exact .zero
  | zero => rw [map_zero]; exact .zero
  | add _ _ ih ig => rw [map_add]; exact .add ih ig
  | scale k _ ih => rw [map_mul,hc]; exact .scale k ih
  | step _ hx hl hd ih =>
    rw [map_mul]
    refine multiply_low ih (hv _ hx) (low_map hl φ hc hv) ?_
    rw [add_comm, ← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hd

/-- Static degree-bounded ideal membership with the same filtration. -/
inductive Static (c : K → R) (V I : Set R) (D : ℕ) : R → Prop
  | term {p q d b} : p ∈ I → Low c V d p → Low c V b q → d+b ≤ D → Static c V I D (q*p)
  | zero : Static c V I D 0
  | add {p q} : Static c V I D p → Static c V I D q → Static c V I D (p+q)

theorem depthDelta_quadExt_NS_deg_lb {I : Set R} {J : Set S} {p : S}
    (φ : S →+* R) (hc : ∀ k, φ (e k) = c k)
    (hu : ∀ x ∈ U, φ x ∈ QuadDepth c V Δ)
    (hI : ∀ x ∈ J, φ x ∈ I ∨ φ x = 0) (h : Static e U J D p) :
    Static c V I (2^Δ*D) (φ p) := by
  have hv := fun x hx => quadDepth_degree _ (hu x hx)
  induction h with
  | zero => rw [map_zero]; exact .zero
  | add _ _ ih ig => rw [map_add]; exact .add ih ig
  | term hj hp hq hd =>
    rw [map_mul]
    rcases hI _ hj with h | h
    · exact .term h (low_map hp φ hc hv) (low_map hq φ hc hv)
        (by rw [← mul_add]; exact Nat.mul_le_mul_left _ hd)
    · rw [h,mul_zero]; exact .zero
end Calculus

open RhoFloor.SemaevPCGroebnerFloor

-- Local versions of the private digit estimates in SemaevPCGroebnerFloor.
private lemma boxDeg_boxDec {n : ℕ} {B : Fin n → ℕ} (e : BoxIdx B) (i : Fin n) (h : 0 < (e i).val) :
    boxDeg (boxDec e i h) + 1 = boxDeg e := by
  unfold boxDeg boxDec
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun j => (e j).val) (Finset.mem_univ i)]
  have hsum : ∑ j ∈ Finset.univ.erase i, (Function.update e i ⟨(e i).val - 1, by
      have := (e i).isLt; omega⟩ j).val =
      ∑ j ∈ Finset.univ.erase i, (e j).val := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hsum, Function.update_self]
  dsimp only
  omega

private lemma mBoxTotalDeg_mBoxDec {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (e : MBoxIdx B) (a : Fin t) (j : Fin (k a))
    (h : 0 < (e a j).val) :
    mBoxTotalDeg (mBoxDec e a j h) + 1 = mBoxTotalDeg e := by
  unfold mBoxTotalDeg
  have hsplit : ∀ f : Fin t → ℕ, ∑ b : Fin t, f b = f a + ∑ b ∈ Finset.univ.erase a, f b := by
    intro f; exact (Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)).symm
  rw [hsplit (fun b => boxDeg (mBoxDec e a j h b)), hsplit (fun b => boxDeg (e b))]
  have hrest : ∑ b ∈ Finset.univ.erase a, boxDeg (mBoxDec e a j h b) =
      ∑ b ∈ Finset.univ.erase a, boxDeg (e b) := by
    refine Finset.sum_congr rfl fun b hb => ?_
    have hne : b ≠ a := (Finset.mem_erase.mp hb).1
    simp [mBoxDec, Function.update_of_ne hne]
  rw [hrest]
  have ha_dec : boxDeg (mBoxDec e a j h a) + 1 = boxDeg (e a) := by
    simp only [mBoxDec, Function.update_self]
    exact boxDeg_boxDec (e a) j h
  omega

private lemma boxDeg_le_boxDeg_mBoxTop {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (e : MBoxIdx B) (a : Fin t) (j : Fin (k a)) :
    boxDeg (e a) ≤ boxDeg (mBoxTop hB e a j a) := by
  unfold boxDeg mBoxTop
  simp only [Function.update_self]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i = j
  · subst hi; simp; have := (e a i).isLt; omega
  · simp [Function.update_of_ne hi]

private lemma mBoxTotalDeg_le_mBoxTop {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (e : MBoxIdx B) (a : Fin t) (j : Fin (k a)) :
    mBoxTotalDeg e ≤ mBoxTotalDeg (mBoxTop hB e a j) := by
  unfold mBoxTotalDeg
  refine Finset.sum_le_sum fun b _ => ?_
  by_cases hb : b = a
  · subst hb; exact boxDeg_le_boxDeg_mBoxTop hB e b j
  · simp [mBoxTop, Function.update_of_ne hb]

private lemma hasTotalDegLe_varMul {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (a : Fin t) (j : Fin (k a))
    {d : ℕ} {f : MBoxPoly K B} (hf : HasTotalDegLe d f) :
    HasTotalDegLe (d + 1) (varMul hB rem a j f) := by
  intro e he
  unfold varMul
  have htop : f (mBoxTop hB e a j) = 0 := by
    apply hf; have := mBoxTotalDeg_le_mBoxTop hB e a j; omega
  rw [htop, mul_zero, add_zero]
  split_ifs with hpos
  · apply hf; have := mBoxTotalDeg_mBoxDec e a j hpos; omega
  · rfl

section Box
variable {K : Type} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
  {B : ∀ a : Fin t, Fin (k a) → ℕ} {hB : ∀ a i, 1 ≤ B a i}
  {rem : ∀ a j, Fin (B a j) → K} {D d : ℕ}

def boxVars (hB : ∀ a i, 1 ≤ B a i) (rem : ∀ a j, Fin (B a j) → K) :
    Set (BoxAlg K hB rem) :=
  {x | ∃ a j, x.val = varMul hB rem a j (mBoxOne hB)}

private theorem boxScalarMul (c : K) (p : BoxAlg K hB rem) :
    (boxConst hB rem c * p).val = c • p.val := by
  change polyMul hB rem (c • mBoxOne hB) p.val = _
  rw [polyMul_smul_left, polyMul_one_left]

private theorem boxVarMul {x : BoxAlg K hB rem} {a : Fin t} {j : Fin (k a)}
    (h : x.val = varMul hB rem a j (mBoxOne hB)) (p : BoxAlg K hB rem) :
    (x*p).val = varMul hB rem a j p.val := by
  change polyMul hB rem x.val p.val = _
  rw [h, ← varMul_polyMul, polyMul_one_left]

private theorem low_box_mul {x : BoxAlg K hB rem}
    (h : Low (boxConst hB rem) (boxVars hB rem) d x)
    (p : BoxAlg K hB rem) (hp : HasTotalDegLe D p.val) :
    HasTotalDegLe (d+D) (x*p).val := by
  induction h generalizing D p with
  | scalar c =>
    rw [boxScalarMul,zero_add]
    intro i hi
    simp [hp i hi]
  | var hx =>
    obtain ⟨a,j,hx⟩ := hx
    rw [boxVarMul hx,add_comm]
    exact hasTotalDegLe_varMul _ _ _ _ hp
  | add _ _ ih ig =>
    rw [add_mul]
    intro i hi
    exact (congrArg₂ (· + ·) (ih p hp i hi) (ig p hp i hi)).trans (zero_add _)
  | mul _ _ ih ig =>
    rw [mul_assoc,add_assoc]
    exact ih _ (ig p hp)
  | up _ _ ih => exact fun i hi => ih p hp i (by omega)

private theorem low_box {x : BoxAlg K hB rem}
    (h : Low (boxConst hB rem) (boxVars hB rem) d x) : HasTotalDegLe d x.val := by
  have hu : HasTotalDegLe 0 (1 : BoxAlg K hB rem).val := by
    intro i hi
    change mBoxOne hB i = (0 : K)
    have hn : i ≠ mBoxZero hB := by
      rintro rfl
      simp [mBoxTotalDeg,boxDeg,mBoxZero,boxZero] at hi
    simp [mBoxOne,mBoxDelta,hn]
  simpa using low_box_mul h 1 hu

theorem dyn_box_compile {P p : BoxAlg K hB rem}
    (h : Dyn (boxConst hB rem) (boxVars hB rem) {P} d p) (hd : d ≤ D) :
    TotalDegPC hB rem D P.val p.val := by
  induction h with
  | start hj hl =>
    obtain rfl : _ = P := hj
    exact .axiom_P (low_box (.up hl hd))
  | zero => exact .zero
  | add _ _ ih ig => exact .add ih ig
  | scale c _ ih => rw [boxScalarMul]; exact .smul c ih
  | step _ hx hl hb ih =>
    obtain ⟨a,j,hx⟩ := hx
    rw [boxVarMul hx]
    exact .varMul a j ih fun i hi => hasTotalDegLe_varMul hB rem a j (low_box hl) i (by omega)

/-- A depth-one refutation in an arbitrary extension algebra with the indicated
specialization to the mixed-radix quotient. -/
def BoxExtRefutation (P : BoxAlg K hB rem) (D : ℕ) : Prop :=
  ∃ (S : Type) (_ : CommRing S) (e : K → S) (U J : Set S) (φ : S →+* BoxAlg K hB rem),
    (∀ a, φ (e a) = boxConst hB rem a) ∧
    (∀ x ∈ U, φ x ∈ QuadDepth (boxConst hB rem) (boxVars hB rem) 1) ∧
    (∀ x ∈ J, φ x ∈ ({P} : Set _) ∨ φ x = 0) ∧ Dyn e U J D 1

theorem box_ext_floor {P : BoxAlg K hB rem}
    (h : ¬ TotalDegPC hB rem d P.val (mBoxOne hB)) (he : BoxExtRefutation P D) :
    d < 2*D := by
  obtain ⟨S,inst,e,U,J,φ,hc,hu,hI,hp⟩ := he
  have hh := depthDelta_quadExt_PC_deg_lb φ hc hu hI hp
  rw [map_one, pow_one] at hh
  exact lt_of_not_ge fun hd => h (dyn_box_compile hh hd)
end Box

theorem secp256k1_S3_ext_PC_lb
    (rem : ∀ (_ : Fin 2) (_ : Fin 85), Fin 2 → ZMod Secp256k1.p)
       (hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
       (xR c₀ c₁ : ZMod Secp256k1.p) (w : ∀ _ : Fin 2, Fin 85 → ZMod Secp256k1.p)
       (hw : ∀ i j, w i j ≠ 0) (D : ℕ) :
      let hB2 : ∀ (_ : Fin 2) (_ : Fin 85), 1 ≤ (2 : ℕ) := fun _ _ => by omega
      let P := (semaevS3 (boxConst hB2 rem 0) (boxConst hB2 rem 7)
        (boxAffine hB2 rem c₀ w 0) (boxAffine hB2 rem c₁ w 1) (boxConst hB2 rem xR))
      BoxExtRefutation P D → 23 ≤ D := by
  intro hB2 P h
  have hn := (secp256k1_and_p521_semaev_pc_and_macaulay_floors.2.1 rem hrem0 xR c₀ c₁ w hw).1
  have := box_ext_floor hn h
  omega

theorem secp256k1_S4_ext_PC_lb
    (rem : ∀ (_ : Fin 3) (_ : Fin 64), Fin 2 → ZMod Secp256k1.p)
       (hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
       (xR c₀ c₁ c₂ : ZMod Secp256k1.p) (w : ∀ _ : Fin 3, Fin 64 → ZMod Secp256k1.p)
       (hw : ∀ i j, w i j ≠ 0) (D : ℕ) :
      let hB2 : ∀ (_ : Fin 3) (_ : Fin 64), 1 ≤ (2 : ℕ) := fun _ _ => by omega
      let P := (semaevS4 (boxConst hB2 rem 0) (boxConst hB2 rem 7)
        (boxAffine hB2 rem c₀ w 0) (boxAffine hB2 rem c₁ w 1) (boxAffine hB2 rem c₂ w 2)
        (boxConst hB2 rem xR))
      BoxExtRefutation P D → 21 ≤ D := by
  intro hB2 P h
  have hn := (secp256k1_and_p521_semaev_pc_and_macaulay_floors.2.2.1 rem hrem0 xR c₀ c₁ c₂ w hw).1
  have := box_ext_floor hn h
  omega

theorem p521_S3_ext_PC_lb
    (rem : ∀ (_ : Fin 2) (_ : Fin 174), Fin 2 → ZMod p521_p)
       (hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
       (xR c₀ c₁ : ZMod p521_p) (w : ∀ _ : Fin 2, Fin 174 → ZMod p521_p)
       (hw : ∀ i j, w i j ≠ 0) (D : ℕ) :
      let hB2 : ∀ (_ : Fin 2) (_ : Fin 174), 1 ≤ (2 : ℕ) := fun _ _ => by omega
      let P := (semaevS3 (boxConst hB2 rem (-3 : ZMod p521_p)) (boxConst hB2 rem (p521_b : ZMod p521_p))
        (boxAffine hB2 rem c₀ w 0) (boxAffine hB2 rem c₁ w 1) (boxConst hB2 rem xR))
      BoxExtRefutation P D → 45 ≤ D := by
  intro hB2 P h
  have hn := (secp256k1_and_p521_semaev_pc_and_macaulay_floors.2.2.2.1 rem hrem0 xR c₀ c₁ w hw).1
  have := box_ext_floor hn h
  omega

theorem p521_S4_ext_PC_lb
    (rem : ∀ (_ : Fin 3) (_ : Fin 130), Fin 2 → ZMod p521_p)
       (hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
       (xR c₀ c₁ c₂ : ZMod p521_p) (w : ∀ _ : Fin 3, Fin 130 → ZMod p521_p)
       (hw : ∀ i j, w i j ≠ 0) (D : ℕ) :
      let hB2 : ∀ (_ : Fin 3) (_ : Fin 130), 1 ≤ (2 : ℕ) := fun _ _ => by omega
      let P := (semaevS4 (boxConst hB2 rem (-3 : ZMod p521_p)) (boxConst hB2 rem (p521_b : ZMod p521_p))
        (boxAffine hB2 rem c₀ w 0) (boxAffine hB2 rem c₁ w 1) (boxAffine hB2 rem c₂ w 2)
        (boxConst hB2 rem xR))
      BoxExtRefutation P D → 38 ≤ D := by
  intro hB2 P h
  have hn := (secp256k1_and_p521_semaev_pc_and_macaulay_floors.2.2.2.2 rem hrem0 xR c₀ c₁ c₂ w hw).1
  have := box_ext_floor hn h
  omega

end RhoFloor.Frontier.Track47
