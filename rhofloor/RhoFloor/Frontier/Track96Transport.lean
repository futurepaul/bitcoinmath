module

public import RhoFloor.Frontier.Track96Adversary
public import RhoFloor.Frontier.Track96Signed

@[expose] public section
namespace RhoFloor.Track96

open Finset
noncomputable section

/-- A null vector of the transposed coefficient map gives a target by
toggling just one offset. This covers repeated and constant XOR rows. -/
theorem affine_dependency {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (A : J → I → Bit) (b : J → Bit) (h : Fintype.card I < Fintype.card J) :
    ∃ (u : J → Bit) (j : J), u j ≠ 0 ∧ (∀ i, ∑ k, u k*A k i = 0) ∧
    ∀ x : I → Bit, (fun k => (∑ i, A k i*x i)+b k) ≠ fun k => (Pi.single j 1 : J → Bit) k+b k := by
  classical
  let T := fun (v : J → Bit) i => ∑ k, v k*A k i
  have hn : ¬Function.Injective T := by
    intro he
    have hc := Fintype.card_le_of_injective T he
    simp only [Fintype.card_fun,Bit,ZMod.card] at hc
    exact (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) h).not_ge hc
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨v,w,he,hne⟩ := hn
  let u := v-w
  have hu (i) : ∑ k, u k*A k i = 0 := by
    simp only [u,Pi.sub_apply,sub_mul,sum_sub_distrib]
    exact sub_eq_zero.mpr (congrFun he i)
  obtain ⟨j,hj⟩ : ∃ j, u j ≠ 0 := by
    by_contra! hh
    exact hne (sub_eq_zero.mp (funext hh))
  refine ⟨u,j,hj,hu,fun x eq => ?_⟩
  have hk (k) : ∑ i, A k i*x i = (Pi.single j 1 : J → Bit) k :=
    add_right_cancel (congrFun eq k)
  apply hj
  calc
    u j = ∑ k, u k * (Pi.single j 1 : J → Bit) k := by simp [Pi.single_apply,mul_ite]
    _ = ∑ k, ∑ i, u k * A k i*x i := by simp only [← hk,mul_sum,mul_assoc]
    _ = 0 := by rw [sum_comm]; simp [← sum_mul,hu]

variable {I : Type} [Fintype I] [DecidableEq I] [AddCommGroup I] {k : ℕ}
    {L : I → Fin k → Bit} {a b c : Pin I}

def flipPin (σ : Pin I → ℝ) (w : Wire I) := w.elim (fun _ => (1 : ℝ)) σ

def signedMoment (L : I → Fin k → Bit) (σ : Pin I → ℝ) (τ : Signs I) (u v w : Wire I) :=
  flipPin σ u * flipPin σ v * flipPin σ w * moment L (normalize σ τ) u v w

omit [Fintype I] [DecidableEq I] [AddCommGroup I] in
theorem signed_fiber (σ : Pin I → ℝ) (hσ : ∀ p, σ p ^ 2 = 1) (p : Pin I)
    (x : Sample I) :
    σ p * (flipPin σ (.inr p) * spin (.inr p) x) =
      1-2*bit (.inl p.1) x*bit (.inr p.2) x := by
  rw [← mul_assoc,show flipPin σ (.inr p) = σ p from rfl,← sq,hσ,one_mul]
  rfl

theorem signed_parity (inj : Function.Injective L) (g : Line L a b c)
    (σ : Pin I → ℝ) (hσ : ∀ p, σ p ^ 2 = 1) (τ : Signs I) (w : Wire I) :
    signedMoment L σ τ (.inr a) (.inr b) w =
      τ {a,b,c} * (σ c * flipPin σ w * pair (.inr c) w) ∧
    signedMoment L σ τ (.inr a) (.inr b) (.inr c) = τ {a,b,c} := by
  have hab : a ≠ b := fun h => g.2.2.1.1 (congrArg Prod.fst h)
  have hbc : b ≠ c := fun h => g.2.2.2.1.1 (congrArg Prod.fst h)
  have hca : c ≠ a := fun h => g.2.2.2.2.1.1 (congrArg Prod.fst h)
  have law (z : Wire I) : signedMoment L σ τ (.inr a) (.inr b) z =
      τ {a,b,c} * (σ c * flipPin σ z * pair (.inr c) z) := by
    rw [signedMoment,xor_multiple inj g,normalize,prod_insert (by simp [hab,hca.symm]),
      prod_insert (by simp [hbc]),prod_singleton]
    change σ a * σ b * _ * _ = _
    calc
      _ = σ a ^ 2 * σ b ^ 2 * (τ {a,b,c} * (σ c * flipPin σ z * pair (.inr c) z)) := by ring
      _ = _ := by rw [hσ,hσ,one_mul,one_mul]
  refine ⟨law w,?_⟩
  rw [law,pair_self,show flipPin σ (.inr c) = σ c from rfl,← sq,hσ,mul_one,mul_one]

theorem signed_marginal (inj : Function.Injective L) (σ : Pin I → ℝ) (hσ : ∀ p, σ p ^ 2 = 1)
    (τ : Signs I) (hτ : ∀ s, τ s ^ 2 = 1) (u v w : Wire I)
    (x y z : ℝ) (hx : x^2 = 1) (hy : y^2 = 1) (hz : z^2 = 1) :
    let X := x*flipPin σ u
    let Y := y*flipPin σ v
    let Z := z*flipPin σ w
    0 ≤ (1+X*mean u+Y*mean v+Z*mean w+X*Y*pair u v+X*Z*pair u w+Y*Z*pair v w+
      x*y*z*signedMoment L σ τ u v w)/8 := by
  intro X Y Z
  have hf (a) : flipPin σ a ^ 2 = 1 := by cases a <;> simp [flipPin,hσ]
  have hs (s) : normalize σ τ s ^ 2 = 1 := by simp [normalize,mul_pow,← prod_pow,hσ,hτ]
  have ht := triple_law inj _ hs u v w X Y Z (by simp [X,mul_pow,hx,hf])
    (by simp [Y,mul_pow,hy,hf]) (by simp [Z,mul_pow,hz,hf])
  unfold fourier at ht
  dsimp only [X,Y,Z,signedMoment] at ht ⊢
  linarith only [ht]

/-- No linear fiber equation can give additional constraints when multiplied
by two wires. The third spin may carry either output sign. -/
theorem affine_fibers (a b c d s : ℝ) (hs : s^2 = 1) (prod : Bool)
    (h : ∀ x y : ℝ, x^2 = 1 → y^2 = 1 →
      a+b*x+c*y+d*s*(if prod then (1+x+y-x*y)/2 else x*y) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have e₁ := h 1 1 (by norm_num) (by norm_num)
  have e₂ := h 1 (-1) (by norm_num) (by norm_num)
  have e₃ := h (-1) 1 (by norm_num) (by norm_num)
  have e₄ := h (-1) (-1) (by norm_num) (by norm_num)
  have hh : a = 0 ∧ b = 0 ∧ c = 0 ∧ d*s = 0 := by
    cases prod <;> norm_num at e₁ e₂ e₃ e₄ <;> repeat' constructor
    all_goals linarith only [e₁,e₂,e₃,e₄]
  exact ⟨hh.1,hh.2.1,hh.2.2.1,(mul_eq_zero.mp hh.2.2.2).resolve_right
    (fun e => by rw [e] at hs; norm_num at hs)⟩

omit [AddCommGroup I] in
theorem signed_gram (σ : Pin I → ℝ) (hσ : ∀ p, σ p ^ 2 = 1)
    (c : ℝ) (a b : I → ℝ) (v : Pin I → ℝ) (hne : c ≠ 0 ∨ a ≠ 0 ∨ b ≠ 0 ∨ v ≠ 0) :
    0 < avg (fun x => (c + (∑ i, a i * spin (.inl (.inl i)) x) +
      (∑ j, b j * spin (.inl (.inr j)) x) +
      ∑ i, ∑ j, v (i,j)*σ (i,j)*spin (.inr (i,j)) x)^2) := by
  let C := c + (∑ i, a i) + (∑ j, b j) + ∑ i, ∑ j, v (i,j)*σ (i,j)
  let A := fun i => -(a i*2)
  let B := fun i => -(b i*2)
  let V := fun p => -(v p*σ p*2)
  have ne : C ≠ 0 ∨ A ≠ 0 ∨ B ≠ 0 ∨ V ≠ 0 := by
    by_contra! h
    have ha : a = 0 := by funext i; simpa [A] using congrFun h.2.1 i
    have hb : b = 0 := by funext i; simpa [B] using congrFun h.2.2.1 i
    have hv : v = 0 := by
      funext p
      have hs : σ p ≠ 0 := fun e => by have := hσ p; rw [e] at this; norm_num at this
      simpa [V,hs] using congrFun h.2.2.2 p
    have hc : c = 0 := by simpa [C,ha,hb,hv] using h.1
    simp [ha,hb,hc,hv] at hne
  have eq (x : Sample I) :
      c + (∑ i, a i * spin (.inl (.inl i)) x) + (∑ j, b j * spin (.inl (.inr j)) x) +
        (∑ i, ∑ j, v (i,j)*σ (i,j)*spin (.inr (i,j)) x) = affineWire C A B V x := by
    simp only [spin,Sum.elim_inl,Sum.elim_inr,mul_sub,mul_one,sum_sub_distrib,affineWire,
      A,B,V,C,neg_mul,sum_neg_distrib,mul_assoc]
    ring
  simp_rw [eq]
  exact positive_gram C A B V ne

open Matrix Track73
open scoped Matrix

/-- Polarization recovers the matrix identity with the same numerator
as the affine minimum change. -/
theorem inverse_matrix {ι : Type} [DecidableEq ι] [Fintype ι] {S : Mat ι} {u v : Vec ι}
    {a b c : ℚ} (hs : S.PosDef) (ht : (updateForm S u v a b c).PosDef) :
    let U := S⁻¹ *ᵥ u
    let V := S⁻¹ *ᵥ v
    let g := u ⬝ᵥ U
    let f := v ⬝ᵥ V
    let j := u ⬝ᵥ V
    let δ := c^2-a*b
    denom g j f a b c • (S⁻¹-(updateForm S u v a b c)⁻¹) =
      (a-δ*f) • vecMulVec U U + (b-δ*g) • vecMulVec V V +
      (δ*j-c) • (vecMulVec U V + vecMulVec V U) := by
  intro U V g f j δ
  let T := updateForm S u v a b c
  have bil (x y : Vec ι) :
      denom g j f a b c * (x ⬝ᵥ S⁻¹ *ᵥ y - x ⬝ᵥ T⁻¹ *ᵥ y) =
        (a-δ*f)*(x ⬝ᵥ U)*(y ⬝ᵥ U) + (b-δ*g)*(x ⬝ᵥ V)*(y ⬝ᵥ V) +
        (δ*j-c)*((x ⬝ᵥ U)*(y ⬝ᵥ V)+(x ⬝ᵥ V)*(y ⬝ᵥ U)) := by
    have e := update_inverse hs ht (x+y)
    have ex := update_inverse hs ht x
    have ey := update_inverse hs ht y
    simp only [mulVec_add,add_dotProduct,dotProduct_add,
      hs.inv.1.isSymm.dotProduct_mulVec_comm (x := y) (y := x),
      ht.inv.1.isSymm.dotProduct_mulVec_comm (x := y) (y := x)] at e
    simp only [T,g,j,f,U,V,δ,hs.inv.1.isSymm.dotProduct_mulVec_comm (x := x) (y := u),
      hs.inv.1.isSymm.dotProduct_mulVec_comm (x := y) (y := u),
      hs.inv.1.isSymm.dotProduct_mulVec_comm (x := x) (y := v),
      hs.inv.1.isSymm.dotProduct_mulVec_comm (x := y) (y := v)]
    linear_combination (e-ex-ey)/2
  ext i k
  have e := bil (Pi.single i 1) (Pi.single k 1)
  simp only [single_one_dotProduct,mulVec_single_one,col_apply] at e
  change denom g j f a b c * (S⁻¹ i k - T⁻¹ i k) =
    (a-δ*f)*(U i*U k)+(b-δ*g)*(V i*V k)+(δ*j-c)*(U i*V k+V i*U k)
  linarith only [e]
