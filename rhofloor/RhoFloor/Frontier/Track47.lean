module

public import RhoFloor.Frontier.Track47ExtRoABP
public import RhoFloor.Frontier.Track47Mod2SliceRank
public import RhoFloor.Frontier.Track47Mod3Ext
public import RhoFloor.Frontier.Track47Maj5PC

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-! Collected extension, slice-rank, Tseitin and majority results. -/
set_option exponentiation.threshold 1024
namespace RhoFloor.Frontier.Track47
open RhoFloor.SemaevRoABPIPSAndSplitFloor RhoFloor.SemaevTensorIPSBridge
open RhoFloor.SemaevAdvancedIPSAndS5Floor RhoFloor.SemaevS3S4Identities
open RhoFloor.BitcoinPQShrincsVsP521Floor RhoFloor.SemaevVNPAndRepoBridge
open RhoFloor.SemaevPCGroebnerFloor RhoFloor.SyzygyAvoidFloor RhoFloor.BeamAvoidFloor
open Finset Module BoolPoly

theorem track47_master_capstone :
    (∀ {K A B : Type} [Field K] {d t W : ℕ} [Fintype A] [Fintype B] {M : Matrix A B K}
      (_h : ExtCut Mixed Mixed d t W M), HasFactorRank M (W * (d+1) ^ (2*t))) ∧
    (∀ {K A B : Type} [Field K] {d t W : ℕ} [Fintype A] [Fintype B] {M : Matrix A B K}
      (_h : ExtCut Cross Cross d t W M), HasFactorRank M (W * (d+1) ^ t)) ∧
    (∀ {K ι : Type} [Field K] {t : ℕ} (P : (ι → Bool) → K)
      (z : (ι → Bool) → Fin t → K) (C : (ι → Bool) → (Fin t → K) → K)
      (Q : Fin t → (ι → Bool) → (Fin t → K) → K)
      (_h : ∀ x v, C x v * P x + ∑ j, Q j x v * (v j - z x j) = 1),
      IsFunctionalIPSLin P (fun x => C x (z x))) ∧
    (∀ (x_R : ZMod Secp256k1.p) (_hR : x_R ^ 3 + 0 * x_R + 7 ≠ 0)
      {t W : ℕ} (ord : (Fin 85 ⊕ Fin 85) ≃ Fin 170)
      {enc₁ enc₂ : (Fin 85 → Bool) → ZMod Secp256k1.p}
      (_h1_inj : Function.Injective enc₁) (_h2_inj : Function.Injective enc₂)
      {C : (Fin 85 ⊕ Fin 85 → Bool) → ZMod Secp256k1.p}
      (_hips : IsFunctionalIPSLin
        (fun z => semaevS3 0 7 (enc₁ (fun i => z (Sum.inl i))) (enc₂ (fun j => z (Sum.inr j))) x_R) C)
      (_hro : ExtOrder ord t W C),
      2 ^ 41 < W * 4 ^ t) ∧
    (∀ (x_R : ZMod p521_p) (_hR : x_R ^ 3 + (-3 : ZMod p521_p) * x_R + (p521_b : ZMod p521_p) ≠ 0)
      {t W : ℕ} (ord : (Fin 174 ⊕ Fin 174) ≃ Fin 348)
      {enc₁ enc₂ : (Fin 174 → Bool) → ZMod p521_p}
      (_h1_inj : Function.Injective enc₁) (_h2_inj : Function.Injective enc₂)
      {C : (Fin 174 ⊕ Fin 174 → Bool) → ZMod p521_p}
      (_hips : IsFunctionalIPSLin
        (fun z => semaevS3 (-3) (p521_b : ZMod p521_p)
          (enc₁ (fun i => z (Sum.inl i))) (enc₂ (fun j => z (Sum.inr j))) x_R) C)
      (_hro : ExtOrder ord t W C),
      2 ^ 85 < W * 4 ^ t) ∧
    (∀ (x_R : ZMod Secp256k1.p) (_hR : x_R ^ 3 + 0 * x_R + 7 ≠ 0)
      {t W : ℕ} (ord : ((Fin 64 ⊕ Fin 64) ⊕ Fin 64) ≃ Fin 192)
      {enc₁ enc₂ enc₃ : (Fin 64 → Bool) → ZMod Secp256k1.p}
      (_h1_inj : Function.Injective enc₁) (_h2_inj : Function.Injective enc₂)
      (w₀ : Fin 64 → Bool)
      (_hc₀ : (enc₃ w₀) ^ 3 + 0 * (enc₃ w₀) + 7 ≠ 0)
      {C : ((Fin 64 ⊕ Fin 64) ⊕ Fin 64 → Bool) → ZMod Secp256k1.p}
      (_hips : IsFunctionalIPSLin
        (fun z => semaevS4 0 7
          (enc₁ (fun i => z (Sum.inl (Sum.inl i))))
          (enc₃ (fun l => z (Sum.inr l)))
          (enc₂ (fun j => z (Sum.inl (Sum.inr j))))
          x_R) C)
      (_hro : ExtOrder ord t W C),
      2 ^ 28 < W * 4 ^ t) ∧
    (∀ (x_R : ZMod p521_p) (_hR : x_R ^ 3 + (-3 : ZMod p521_p) * x_R + (p521_b : ZMod p521_p) ≠ 0)
      {t W : ℕ} (ord : ((Fin 130 ⊕ Fin 130) ⊕ Fin 130) ≃ Fin 390)
      {enc₁ enc₂ enc₃ : (Fin 130 → Bool) → ZMod p521_p}
      (_h1_inj : Function.Injective enc₁) (_h2_inj : Function.Injective enc₂)
      (w₀ : Fin 130 → Bool)
      (_hc₀ : (enc₃ w₀) ^ 3 + (-3 : ZMod p521_p) * (enc₃ w₀) + (p521_b : ZMod p521_p) ≠ 0)
      {C : ((Fin 130 ⊕ Fin 130) ⊕ Fin 130 → Bool) → ZMod p521_p}
      (_hips : IsFunctionalIPSLin
        (fun z => semaevS4 (-3) (p521_b : ZMod p521_p)
          (enc₁ (fun i => z (Sum.inl (Sum.inl i))))
          (enc₃ (fun l => z (Sum.inr l)))
          (enc₂ (fun j => z (Sum.inl (Sum.inr j))))
          x_R) C)
      (_hro : ExtOrder ord t W C),
      2 ^ 61 < W * 4 ^ t) ∧
    (∀ {K : Type} [Field K] [DecidableEq K] {t W : ℕ}
      (_h2 : (2 : K) ≠ 0) (a b c₀ x_R : K)
      (_hc₀ : c₀ ^ 3 + a * c₀ + b ≠ 0)
      (_hR : x_R ^ 3 + a * x_R + b ≠ 0)
      (_h2R : (doubleAbscissa a b x_R) ^ 3 + a * (doubleAbscissa a b x_R) + b ≠ 0)
      (A₁ A₃ : Finset K)
      (_hnz : ∀ x₁ ∈ A₁, ∀ x₃ ∈ A₃, semaevS5 a b x₁ c₀ x₃ x_R x_R ≠ 0)
      (_h : ExtCut Mixed Mixed 1 t W (fun (x : ↥A₁) (y : ↥A₃) =>
        (semaevS5 a b x.val c₀ y.val x_R x_R)⁻¹)),
      min (((A₁.card - 3) + 40) / 41) ((A₃.card + 7) / 8) ≤ W * 4 ^ t) ∧
    (∀ {t W : ℕ}
      (x_R : ZMod Secp256k1.p)
      (_hR : x_R ^ 3 + 0 * x_R + 7 ≠ 0)
      (_h2R : (doubleAbscissa (0 : ZMod Secp256k1.p) 7 x_R) ^ 3 +
        0 * (doubleAbscissa (0 : ZMod Secp256k1.p) 7 x_R) + 7 ≠ 0)
      (A₁ A₃ : Finset (ZMod Secp256k1.p))
      (_hA₁ : 2 ^ 51 ≤ A₁.card) (_hA₃ : 2 ^ 51 ≤ A₃.card)
      (c₀ : ZMod Secp256k1.p)
      (_hc₀ : c₀ ^ 3 + 0 * c₀ + 7 ≠ 0)
      (_hnz : ∀ x ∈ A₁, ∀ z ∈ A₃, semaevS5 0 7 x c₀ z x_R x_R ≠ 0)
      (_h : ExtCut Mixed Mixed 1 t W (fun (x : ↥A₁) (z : ↥A₃) =>
        (semaevS5 0 7 x.val c₀ z.val x_R x_R)⁻¹)),
      2^45 < W * 4^t) ∧
    (∀ {t W : ℕ}
      (x_R : ZMod p521_p)
      (_hR : x_R ^ 3 + (-3 : ZMod p521_p) * x_R + (p521_b : ZMod p521_p) ≠ 0)
      (_h2R : (doubleAbscissa (-3 : ZMod p521_p) (p521_b : ZMod p521_p) x_R) ^ 3 +
        (-3 : ZMod p521_p) * (doubleAbscissa (-3 : ZMod p521_p) (p521_b : ZMod p521_p) x_R) +
        (p521_b : ZMod p521_p) ≠ 0)
      (A₁ A₃ : Finset (ZMod p521_p))
      (_hA₁ : 2 ^ 104 ≤ A₁.card) (_hA₃ : 2 ^ 104 ≤ A₃.card)
      (c₀ : ZMod p521_p)
      (_hc₀ : c₀ ^ 3 + (-3 : ZMod p521_p) * c₀ + (p521_b : ZMod p521_p) ≠ 0)
      (_hnz : ∀ x ∈ A₁, ∀ z ∈ A₃, semaevS5 (-3) (p521_b : ZMod p521_p) x c₀ z x_R x_R ≠ 0)
      (_h : ExtCut Mixed Mixed 1 t W (fun (x : ↥A₁) (z : ↥A₃) =>
        (semaevS5 (-3) (p521_b : ZMod p521_p) x.val c₀ z.val x_R x_R)⁻¹)),
      2^98 < W * 4^t) ∧
    (∀ {A B K : Type} [Field K] [Fintype A] [Fintype B]
      {t b W : ℕ} [NeZero b] (X : Finset A) (Y : Finset B)
      (u : A → Fin t → Fin b × Fin b) (v : B → Fin t → Fin b × Fin b)
      (z : A → B → Fin t → K)
      (_step : ∀ a a' y y' j, u a j = u a' j → v y j = v y' j →
        (∀ i < j, z a y i = z a' y' i) → z a y j = z a' y' j)
      (C : (Fin t → K) → Matrix A B K) (_h : ∀ γ, HasBorderFactorRank (C γ) W),
      ∃ X' ⊆ X, ∃ Y' ⊆ Y, ∃ γ, X.card ≤ b^(2*t) * X'.card ∧ Y.card ≤ b^(2*t) * Y'.card ∧
        (∀ a ∈ X', ∀ y ∈ Y', z a y = γ) ∧
        HasFactorRank (fun (a : ↥X') (y : ↥Y') => C (z a.val y.val) a.val y.val) W) ∧
    (∀ {K R S : Type} [CommRing R] [CommRing S] {c : K → R} {e : K → S}
      {V : Set R} {U : Set S} {D Δ : ℕ} {I : Set R} {J : Set S} {p : S}
      (φ : S →+* R) (_hc : ∀ k, φ (e k) = c k)
      (_hu : ∀ x ∈ U, φ x ∈ QuadDepth c V Δ)
      (_hI : ∀ x ∈ J, φ x ∈ I ∨ φ x = 0) (_h : Dyn e U J D p),
      Dyn c V I (2^Δ*D) (φ p)) ∧
    (∀ {K R S : Type} [CommRing R] [CommRing S] {c : K → R} {e : K → S}
      {V : Set R} {U : Set S} {D Δ : ℕ} {I : Set R} {J : Set S} {p : S}
      (φ : S →+* R) (_hc : ∀ k, φ (e k) = c k)
      (_hu : ∀ x ∈ U, φ x ∈ QuadDepth c V Δ)
      (_hI : ∀ x ∈ J, φ x ∈ I ∨ φ x = 0) (_h : Static e U J D p),
      Static c V I (2^Δ*D) (φ p)) ∧
    (∀ (rem : ∀ (_ : Fin 2) (_ : Fin 85), Fin 2 → ZMod Secp256k1.p)
         (_hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
         (xR c₀ c₁ : ZMod Secp256k1.p) (w : ∀ _ : Fin 2, Fin 85 → ZMod Secp256k1.p)
         (_hw : ∀ i j, w i j ≠ 0) (D : ℕ),
        let hB2 : ∀ (_ : Fin 2) (_ : Fin 85), 1 ≤ (2 : ℕ) := fun _ _ => by omega
        let P := (semaevS3 (boxConst hB2 rem 0) (boxConst hB2 rem 7)
          (boxAffine hB2 rem c₀ w 0) (boxAffine hB2 rem c₁ w 1) (boxConst hB2 rem xR))
        BoxExtRefutation P D → 23 ≤ D) ∧
    (∀ (rem : ∀ (_ : Fin 2) (_ : Fin 174), Fin 2 → ZMod p521_p)
         (_hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
         (xR c₀ c₁ : ZMod p521_p) (w : ∀ _ : Fin 2, Fin 174 → ZMod p521_p)
         (_hw : ∀ i j, w i j ≠ 0) (D : ℕ),
        let hB2 : ∀ (_ : Fin 2) (_ : Fin 174), 1 ≤ (2 : ℕ) := fun _ _ => by omega
        let P := (semaevS3 (boxConst hB2 rem (-3 : ZMod p521_p)) (boxConst hB2 rem (p521_b : ZMod p521_p))
          (boxAffine hB2 rem c₀ w 0) (boxAffine hB2 rem c₁ w 1) (boxConst hB2 rem xR))
        BoxExtRefutation P D → 45 ≤ D) ∧
    (∀ (rem : ∀ (_ : Fin 3) (_ : Fin 64), Fin 2 → ZMod Secp256k1.p)
         (_hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
         (xR c₀ c₁ c₂ : ZMod Secp256k1.p) (w : ∀ _ : Fin 3, Fin 64 → ZMod Secp256k1.p)
         (_hw : ∀ i j, w i j ≠ 0) (D : ℕ),
        let hB2 : ∀ (_ : Fin 3) (_ : Fin 64), 1 ≤ (2 : ℕ) := fun _ _ => by omega
        let P := (semaevS4 (boxConst hB2 rem 0) (boxConst hB2 rem 7)
          (boxAffine hB2 rem c₀ w 0) (boxAffine hB2 rem c₁ w 1) (boxAffine hB2 rem c₂ w 2)
          (boxConst hB2 rem xR))
        BoxExtRefutation P D → 21 ≤ D) ∧
    (∀ (rem : ∀ (_ : Fin 3) (_ : Fin 130), Fin 2 → ZMod p521_p)
         (_hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
         (xR c₀ c₁ c₂ : ZMod p521_p) (w : ∀ _ : Fin 3, Fin 130 → ZMod p521_p)
         (_hw : ∀ i j, w i j ≠ 0) (D : ℕ),
        let hB2 : ∀ (_ : Fin 3) (_ : Fin 130), 1 ≤ (2 : ℕ) := fun _ _ => by omega
        let P := (semaevS4 (boxConst hB2 rem (-3 : ZMod p521_p)) (boxConst hB2 rem (p521_b : ZMod p521_p))
          (boxAffine hB2 rem c₀ w 0) (boxAffine hB2 rem c₁ w 1) (boxAffine hB2 rem c₂ w 2)
          (boxConst hB2 rem xR))
        BoxExtRefutation P D → 38 ≤ D) ∧
    (∀ (x : Fin 4 → Bool),
      ((x 0).toNat + 2 * (x 1).toNat + 4 * (x 2).toNat + 8 * (x 3).toNat : ZMod 31) = 5 ↔
      x = ![true,false,true,false]) ∧
    (∀ {n m : ℕ} (M : Matrix (Fin m) (Fin n) ℤ),
      (M.map (Int.castRingHom (ZMod 2))).rank ≤ (M.map (Int.castRingHom ℚ)).rank) ∧
    (∀ {n : ℕ} (V : Submodule ℚ (Fin n → ℚ)),
      finrank ℚ V ≤ finrank (ZMod 2) (modSpace V)) ∧
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d : ι → ℕ}
      (Z : (∀ i, Fin (d i)) → ℤ),
      sliceRank (liftTensor (ZMod 2) Z) ≤ sliceRank (liftTensor ℚ Z)) ∧
    (∀ {n : ℕ} (_hn : 4 ≤ n) (G : (Fin 3 → Fin n) → ℤ),
      letI : NeZero n := ⟨by omega⟩
      n ≤ sliceRank (d := fun _ => n) (liftTensor (d := fun _ => n) ℚ (ghost G)) ∧
        3 < n ∧ sliceRank (d := fun _ => n) (littleCW n) ≤ 3) ∧
    ((parityCP ℚ 2 ∧ ∀ r < 2, ¬ parityCP ℚ r) ∧
      (parityCP (ZMod 2) 3 ∧ ∀ r < 3, ¬ parityCP (ZMod 2) r)) ∧
    (∀ {α : Type} (S : Finset α) (_h : S.card % 2 = 1)
      (P : α → Bool), ∃ b : Bool, (S.filter fun x => P x = b).card % 2 = 1) ∧
    (∀ {t D s : ℕ} {n E c_num c_den : ℕ}
      (H : Reg3Graph n E) (_hn : 2 ≤ n) (_hExp : H.IsEdgeExpander c_num c_den)
      (r : Fin n → ZMod 3) (_hunbal : ∑ w : Fin n, r w ≠ 0)
      (inputs : Fin t → Finset (Fin (2*E))) (_hs : ∀ i, (inputs i).card ≤ 2*s)
      (z : (Fin (2*E) → ZMod 2) → Fin t → ZMod 2) (_hc : Chained inputs z)
      (F : QuadPrinter (2*E+t) (E+2*n+t)) (_hf : GateLift (mod3TseitinPrinter H r) F z)
      (_hD : 3 * c_den * (2*s*t + D + 1) < c_num * n),
      IsEmpty (SyzygyDegDCert D F 0)) ∧
    (∀ {t D : ℕ} {n E c_num c_den a b : ℕ}
      (H : Reg3Graph n E) (_hn : 2 ≤ n) (_hExp : H.IsEdgeExpander c_num c_den)
      (r : Fin n → ZMod 3) (_hunbal : ∑ w : Fin n, r w ≠ 0)
      (F : QuadPrinter a b) (_hc : QuadChain (mod3TseitinPrinter H r) F t)
      (_hD : 3*c_den*(D+t+1) < c_num*n), IsEmpty (SyzygyDegDCert D F 0)) ∧
    (∀ {m N s : ℕ} (G : Maj5Spec m N) (_h : IsMaj5BoundaryExpander G s)
      {A B : Finset (Fin m)} (_hb : 16*B.card ≤ s) (_hab : A ⊆ footprint G s B),
      closure G s A ⊆ closure G s B) ∧
    (∀ {m N s : ℕ} (G : Maj5Spec m N) (y : Fin N → ZMod 2)
      (_h : IsMaj5BoundaryExpander G s)
      {A M : Finset (Fin m)} (_ha : 16*A.card ≤ s) (_hm : M ⊆ footprint G s A)
      (W : Finset (Fin N)) (_hw : W.card ≤ s/2) (_hd : Disjoint (closure G s A) W)
      (_hl : Leading G y (closure G s A ∪ W) M), Leading G y (closure G s A) M) ∧
    (∀ {m s : ℕ} (_hm : 5 ≤ m) (_hs : majScale*s ≤ m),
      ∃ G : Maj5Spec m (m+1), IsMaj5BoundaryExpander G s) ∧
    (∀ {m N s D : ℕ} (G : Maj5Spec m N) (y : Fin N → ZMod 2)
      (_h : IsMaj5BoundaryExpander G s)
      (_hd : 16*(D+5) ≤ s),
      (∃ E : DualLinear m, E.evalMon ∅ = 1 ∧ ∀ i M, M.card ≤ D →
        E.eval (monomial M * majPin G y i) = 0) ∧
      IsEmpty (MajSyzygyDegDCert G y D) ∧ ¬ MajPC G y D 1) ∧
    (∀ {m D : ℕ} (_hm : 5 ≤ m) (_hs : majScale * (16*(D+5)) ≤ m),
      ∃ (H : Maj5Spec m (m+1)) (b : Fin (m+1) → ZMod 2),
        IsMaj5BoundaryExpander H (16*(D+5)) ∧
        (∀ x, ¬ Solves H b univ x) ∧ IsEmpty (MajSyzygyDegDCert H b D) ∧ ¬ MajPC H b D 1) ∧
    (∀ (A : Finset (Fin 4 → ZMod 2)) (_h : A.card = 8),
      ∃ p : BoolPoly 4, p ≠ 0 ∧ p.deg ≤ 2 ∧ ∀ x ∈ A, p.eval x = 0) ∧
    (∀ (b : ZMod 2),
      (∃ p : BoolPoly 4, p ≠ 0 ∧ p.deg ≤ 2 ∧ ∀ x, gold4 x = b → p.eval x = 0) ∧
      (∀ p : BoolPoly 4, p.deg ≤ 1 → (∀ x, gold4 x = b → p.eval x = 0) → p = 0)) := by
  exact ⟨@quadExt_hasFactorRank_mul_bound,
    @crossExt_hasFactorRank_mul_bound,
    @extIPS_specialize,
    @secp256k1_S3_ext_roABP_IPS_lb,
    @p521_S3_ext_roABP_IPS_lb,
    @secp256k1_S4_ext_roABP_IPS_lb,
    @p521_S4_ext_roABP_IPS_lb,
    @S5_ext_roABP_IPS_lb,
    @secp256k1_S5_ext_roABP_IPS_lb,
    @p521_S5_ext_roABP_IPS_lb,
    @chainedQuadExt_rectangle_freeze,
    @depthDelta_quadExt_PC_deg_lb,
    @depthDelta_quadExt_NS_deg_lb,
    @secp256k1_S3_ext_PC_lb,
    @p521_S3_ext_PC_lb,
    @secp256k1_S4_ext_PC_lb,
    @p521_S4_ext_PC_lb,
    @affine_cut_trap,
    @mod2_cutRank_rigidity,
    @z2_localized_subspace_mod2_dim,
    @mod2_sliceRank_rigidity,
    @mod2_diagonal_ghost_separates_cw,
    @odd_parity_CP_counterexample,
    @odd_card_hyperplane_split,
    @mod3Tseitin_chained_sparseExt_syzygy_deg_lower,
    @mod3Tseitin_quadChain_lower,
    @maj5_submodular_closure_mono,
    @maj5_graded_groebner_LM_stability,
    @exists_expanding_maj5_spec,
    @maj5_zmod2_syzygy_and_pc_omega_m,
    @stretching_maj5_lower,
    @four_bit_immunity_ceiling,
    @gold4_immunity_two⟩

end RhoFloor.Frontier.Track47
