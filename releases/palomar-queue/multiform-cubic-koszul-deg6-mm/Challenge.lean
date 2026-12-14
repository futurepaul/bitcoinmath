module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MultiformCubicKoszul

open scoped BigOperators Matrix

/-! ### Bilinear Matrix-Multiplication Tensor Rank -/

/-- Formal bilinear tensor decomposition of rectangular `MM_{p, k, q}` over any field `K`. -/
structure MMRectBilinearDecomp (K : Type*) [Field K] (p k q R : ℕ) : Type _ where
  U : Fin R → Fin p → Fin k → K
  V : Fin R → Fin k → Fin q → K
  W : Fin R → Fin p → Fin q → K
  spec : ∀ (i : Fin p) (j : Fin q) (a : Fin p) (b : Fin k) (c : Fin k) (d : Fin q),
    ∑ t : Fin R, U t a b * V t c d * W t i j =
      if i = a ∧ b = c ∧ d = j then 1 else 0

/-- Schoolbook rank-`p * k * q` bilinear decomposition of `MM_{p, k, q}` over any field `K`. -/
def mmRectBilinearDecomp_schoolbook (K : Type*) [Field K] (p k q : ℕ) :
    MMRectBilinearDecomp K p k q (p * k * q) :=
  let e : Fin (p * k * q) ≃ (Fin p × Fin k) × Fin q :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl (Fin q)))
  { U := fun t a b => if (e t).1.1 = a ∧ (e t).1.2 = b then 1 else 0
    V := fun t c d => if (e t).1.2 = c ∧ (e t).2 = d then 1 else 0
    W := fun t i j => if (e t).1.1 = i ∧ (e t).2 = j then 1 else 0
    spec := fun i j a b c d => by
      rw [← Equiv.sum_comp e.symm]
      by_cases h : i = a ∧ b = c ∧ d = j
      · rcases h with ⟨rfl, rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        rw [Finset.sum_eq_single ((i, b), d)]
        · simp
        · intro x _ hx
          simp only [Equiv.apply_symm_apply]
          by_cases h1 : x.1.1 = i ∧ x.1.2 = b
          · by_cases h2 : x.1.2 = b ∧ x.2 = d
            · exact absurd (Prod.ext (Prod.ext h1.1 h1.2) h2.2) hx
            · simp [h2]
          · simp [h1]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp only [h, ↓reduceIte]
        refine Finset.sum_eq_zero fun x _ => ?_
        simp only [Equiv.apply_symm_apply]
        by_cases h1 : x.1.1 = a ∧ x.1.2 = b
        · by_cases h2 : x.1.2 = c ∧ x.2 = d
          · by_cases h3 : x.1.1 = i ∧ x.2 = j
            · exact absurd ⟨h3.1.symm.trans h1.1, h1.2.symm.trans h2.1, h2.2.symm.trans h3.2⟩ h
            · simp [h3]
          · simp [h2]
        · simp [h1] }

open Classical in
/-- Exact bilinear tensor rank `R_K(MM_{p, k, q})` over any field `K`. -/
noncomputable def mmRectTensorRank (K : Type*) [Field K] (p k q : ℕ) : ℕ :=
  Nat.find (⟨p * k * q, ⟨mmRectBilinearDecomp_schoolbook K p k q⟩⟩ :
    ∃ R, Nonempty (MMRectBilinearDecomp K p k q R))

/-- Exact bilinear tensor rank `R_K(MM_n)` of square `n × n` matrix multiplication over `K`. -/
noncomputable abbrev mmTensorRank (K : Type*) [Field K] (n : ℕ) : ℕ := mmRectTensorRank K n n n

/-- Exact bilinear tensor rank `R_{𝔽₂}(MM_n)` of square `n × n` matrix multiplication over `𝔽₂`. -/
noncomputable abbrev f2MMTensorRank (n : ℕ) : ℕ := mmTensorRank (ZMod 2) n

/-! ### Multiplicative-Complexity Boolean Circuit Model Over `𝔽₂` -/

/-- Map a Boolean bit to the corresponding element of `𝔽₂ = ZMod 2`. -/
def boolToZ2 (b : Bool) : ZMod 2 := if b then 1 else 0

/-- Map an element of `𝔽₂ = ZMod 2` back to `Bool`. -/
def z2ToBool (z : ZMod 2) : Bool := decide (z = 1)

/-- Affine Boolean form over `𝔽₂` (free wiring in the multiplicative-complexity model). -/
structure MCAffine (k : ℕ) : Type where
  const : Bool
  mask : Fin k → Bool

def MCAffine.evalZ2 {k : ℕ} (a : MCAffine k) (v : Fin k → Bool) : ZMod 2 :=
  boolToZ2 a.const + ∑ i : Fin k, boolToZ2 (a.mask i) * boolToZ2 (v i)

def MCAffine.eval {k : ℕ} (a : MCAffine k) (v : Fin k → Bool) : Bool :=
  z2ToBool (a.evalZ2 v)

/-- Single `AND` gate multiplying two affine forms in the available wires. -/
structure MCGate (n g : ℕ) : Type where
  lhs : MCAffine (n + g)
  rhs : MCAffine (n + g)

/-- Straight-line multiplicative-complexity program with `n` inputs and `g` `AND` gates. -/
inductive MCProgram (n : ℕ) : ℕ → Type where
  | empty : MCProgram n 0
  | gate {g : ℕ} (prev : MCProgram n g) (line : MCGate n g) : MCProgram n (g + 1)

/-- Multiplicative-complexity Boolean circuit with `n` inputs, `m` outputs, and `mcSize` `AND` gates. -/
structure MCCircuit (n m : ℕ) : Type where
  mcSize : ℕ
  program : MCProgram n mcSize
  outputs : Fin m → MCAffine (n + mcSize)

def MCProgram.allWires {n : ℕ} : ∀ {g : ℕ}, MCProgram n g → (Fin n → Bool) → Fin (n + g) → Bool
  | 0, .empty, x => x
  | _ + 1, .gate prev line, x =>
      let w := prev.allWires x
      Fin.snoc w (line.lhs.eval w && line.rhs.eval w)

def MCProgram.wireZ2 {n g : ℕ} (P : MCProgram n g) (i : Fin (n + g))
    (x : Fin n → ZMod 2) : ZMod 2 :=
  boolToZ2 (P.allWires (fun j => z2ToBool (x j)) i)

def MCCircuit.eval {n m : ℕ} (C : MCCircuit n m) (x : Fin n → Bool) : Fin m → Bool :=
  fun j => (C.outputs j).eval (C.program.allWires x)

def MCCircuit.computes {n m : ℕ} (C : MCCircuit n m) (F : (Fin n → Bool) → Fin m → Bool) : Prop :=
  ∀ x, C.eval x = F x

/-- Rectangular binary matrix multiplication with row-major inputs and outputs. -/
def f2MMRect (p k q : ℕ) (x : Fin (p * k + k * q) → Bool) : Fin (p * q) → Bool := fun idx =>
  if hq : 0 < q then
    let i := idx.1 / q
    let j := idx.1 % q
    have hi : i < p := Nat.div_lt_of_lt_mul (mul_comm p q ▸ idx.isLt)
    have hj : j < q := Nat.mod_lt _ hq
    (List.finRange k).foldl
      (fun acc r =>
        xor acc (x (Fin.castAdd (k * q) ⟨i * k + r.1,
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.isLt (i * k))
            (Nat.succ_mul i k ▸ Nat.mul_le_mul_right k (Nat.succ_le_of_lt hi))⟩) &&
        x (Fin.natAdd (p * k) ⟨r.1 * q + j,
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj (r.1 * q))
            (Nat.succ_mul r.1 q ▸ Nat.mul_le_mul_right q (Nat.succ_le_of_lt r.isLt))⟩)))
      false
  else false

/-- Square `n × n` binary matrix multiplication over `𝔽₂`. -/
abbrev f2MM (n : ℕ) : (Fin (n * n + n * n) → Bool) → Fin (n * n) → Bool := f2MMRect n n n

/-- Binary `n × n` matrix squaring `A ↦ A²` (`f2MM n (A, A)`). -/
def f2MatSq (n : ℕ) (x : Fin (n * n) → Bool) : Fin (n * n) → Bool :=
  f2MM n (fun idx => if h : idx.1 < n * n then x ⟨idx.1, h⟩ else x ⟨idx.1 - n * n, by omega⟩)


/-! ### Discrete Boolean Derivatives, Algebraic Degree, Polar Form, & Quotient Dimensions -/

/-- Discrete directional derivative `D_a f(x) = f(x + a) + f(x)` over `𝔽₂`. -/
def f2Deriv {E : Type*} [AddCommGroup E] (a : E) (f : E → ZMod 2) : E → ZMod 2 :=
  fun x => f (x + a) + f x

/-- Iterated `k`-th discrete directional derivative over `𝔽₂`. -/
def f2DerivIter {E : Type*} [AddCommGroup E] :
    ∀ {k : ℕ}, (Fin k → E) → (E → ZMod 2) → (E → ZMod 2)
  | 0, _, f => f
  | _ + 1, dirs, f => f2Deriv (dirs 0) (f2DerivIter (fun i => dirs i.succ) f)

/-- Semantic algebraic degree `≤ d` over `𝔽₂`, characterized by vanishing `(d + 1)`-st discrete derivatives. -/
def IsDegLe {E : Type*} [AddCommGroup E] (d : ℕ) (f : E → ZMod 2) : Prop :=
  ∀ (dirs : Fin (d + 1) → E) (x : E), f2DerivIter dirs f x = 0

/-- Two-argument polar form `polarForm f x y = f(x + y) + f(x) + f(y) + f(0)` over `𝔽₂`. -/
def polarForm {E : Type*} [AddCommGroup E] (f : E → ZMod 2) (x y : E) : ZMod 2 :=
  f (x + y) + f x + f y + f 0

/-- Submodule of functions `V → 𝔽₂` of semantic algebraic degree `≤ d`. -/
def degLeSubmodule {N : ℕ} (V : Submodule (ZMod 2) (Fin N → ZMod 2)) (d : ℕ) :
    Submodule (ZMod 2) (V → ZMod 2) where
  carrier := { f | IsDegLe d f }
  zero_mem' := by
    have hzero : ∀ (k : ℕ) (dirs : Fin k → V) (x : V),
        f2DerivIter dirs (0 : V → ZMod 2) x = 0 := by
      intro k; induction k with
      | zero => intro _ _; rfl
      | succ k ih =>
          intro dirs x
          simp only [f2DerivIter, f2Deriv, ih, add_zero]
    exact fun dirs x => hzero (d + 1) dirs x
  add_mem' := by
    intro f g hf hg
    have hadd : ∀ (k : ℕ) (dirs : Fin k → V) (x : V),
        f2DerivIter dirs (f + g) x = f2DerivIter dirs f x + f2DerivIter dirs g x := by
      intro k; induction k with
      | zero => intro _ _; rfl
      | succ k ih =>
          intro dirs x
          simp only [f2DerivIter, f2Deriv, ih]
          exact add_add_add_comm _ _ _ _
    intro dirs x
    rw [hadd (d + 1) dirs x, hf dirs x, hg dirs x, add_zero]
  smul_mem' := by
    intro c f hf
    have hsmul : ∀ (k : ℕ) (dirs : Fin k → V) (x : V),
        f2DerivIter dirs (c • f) x = c * f2DerivIter dirs f x := by
      intro k; induction k with
      | zero => intro _ _; rfl
      | succ k ih =>
          intro dirs x
          simp only [f2DerivIter, f2Deriv, ih, mul_add]
    intro dirs x
    rw [hsmul (d + 1) dirs x, hf dirs x, mul_zero]

/-- Quotient dimension of the wire span of `P` restricted to a subspace `V`, modulo algebraic degree `≤ d`. -/
noncomputable def degQuotDimOn {N m : ℕ} (P : MCProgram N m) (d : ℕ)
    (V : Submodule (ZMod 2) (Fin N → ZMod 2)) : ℕ :=
  Module.finrank (ZMod 2)
    (Submodule.span (ZMod 2)
      (Set.range fun i : Fin (N + m) =>
        Submodule.Quotient.mk (p := degLeSubmodule V d) (fun x : V => P.wireZ2 i x.1)))

/-- Global quotient dimension of the wire span of `P` modulo algebraic degree `≤ d`. -/
noncomputable def degQuotDim {N m : ℕ} (P : MCProgram N m) (d : ℕ) : ℕ :=
  degQuotDimOn P d ⊤

/-! ### Alternating Forms & All-Degree Exterior Wedge Product -/

/-- A coordinate-free alternating 2-form on an `𝔽₂`-vector space `E`. -/
structure Alt2FormOn (E : Type*) [AddCommGroup E] [Module (ZMod 2) E] : Type _ where
  bilin : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2
  alt : ∀ x : E, bilin x x = 0


/-- Coordinate-free alternating `m`-form on an `𝔽₂`-vector space `E`. -/
abbrev AltFormOn (E : Type*) [AddCommGroup E] [Module (ZMod 2) E] (m : ℕ) : Type _ :=
  AlternatingMap (ZMod 2) E (ZMod 2) (Fin m)

/-- Convert an `Alt2FormOn E` to a coordinate-free `AltFormOn E 2`. -/
def alt2ToAltForm {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (ω : Alt2FormOn E) : AltFormOn E 2 where
  toFun v := ω.bilin (v 0) (v 1)
  map_update_add' := fun v i x y => by
    fin_cases i
    · simp [map_add]
    · simp [map_add]
  map_update_smul' := fun v i c x => by
    fin_cases i
    · simp [map_smul]
    · simp [map_smul]
  map_eq_zero_of_eq' := fun v i j hv hij => by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change ω.bilin (v 0) (v 1) = 0
      have hv' : v 0 = v 1 := hv; rw [hv']; exact ω.alt _
    · change ω.bilin (v 0) (v 1) = 0
      have hv' : v 1 = v 0 := hv; rw [hv']; exact ω.alt _
    · exact absurd rfl hij

/-- Coordinate-free exterior wedge product `Λ^p(E) × Λ^q(E) → Λ^{p + q}(E)` over `𝔽₂`. -/
def wedgeAlt {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] {p q : ℕ}
    (α : AltFormOn E p) (β : AltFormOn E q) : AltFormOn E (p + q) where
  toFun v :=
    ∑ S ∈ Finset.powersetCard p (Finset.univ : Finset (Fin (p + q))),
      if h : S.card = p then
        α (fun a => v (S.orderEmbOfFin h a)) *
        β (fun b => v (Sᶜ.orderEmbOfFin (by have hc := Finset.card_compl S; rw [Fintype.card_fin, h] at hc; omega) b))
      else 0
  map_update_add' := @fun inst v k x y => by
    cases Subsingleton.elim inst (instDecidableEqFin (p + q))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hcard : S.card = p := (Finset.mem_powersetCard.mp hS).2
    have hcardC : Sᶜ.card = q := by have hc := Finset.card_compl S; rw [Fintype.card_fin, hcard] at hc; omega
    simp only [hcard, ↓reduceDIte]
    by_cases hk : k ∈ S
    · have hkC : k ∉ Sᶜ := Finset.notMem_compl.mpr hk
      have hβ : ∀ z : E, (fun b => Function.update v k z (Sᶜ.orderEmbOfFin hcardC b)) =
          fun b => v (Sᶜ.orderEmbOfFin hcardC b) := fun z => funext fun b =>
        Function.update_of_ne (by intro h; exact hkC (h ▸ Sᶜ.orderEmbOfFin_mem hcardC b)) z v
      let a₀ : Fin p := (S.orderIsoOfFin hcard).symm ⟨k, hk⟩
      have ha₀ : S.orderEmbOfFin hcard a₀ = k := congrArg Subtype.val ((S.orderIsoOfFin hcard).apply_symm_apply ⟨k, hk⟩)
      have hupd : ∀ z : E, (fun a => Function.update v k z (S.orderEmbOfFin hcard a)) =
          Function.update (fun a => v (S.orderEmbOfFin hcard a)) a₀ z := fun z => funext fun a => by
        by_cases ha : a = a₀
        · subst ha; simp [ha₀]
        · have hne : S.orderEmbOfFin hcard a ≠ k := fun h => ha ((S.orderEmbOfFin hcard).injective (h.trans ha₀.symm))
          simp [ha, hne]
      rw [hβ (x + y), hβ x, hβ y, hupd (x + y), hupd x, hupd y, α.map_update_add, add_mul]
    · have hkC : k ∈ Sᶜ := Finset.mem_compl.mpr hk
      have hα : ∀ z : E, (fun a => Function.update v k z (S.orderEmbOfFin hcard a)) =
          fun a => v (S.orderEmbOfFin hcard a) := fun z => funext fun a =>
        Function.update_of_ne (by intro h; exact hk (h ▸ S.orderEmbOfFin_mem hcard a)) z v
      let b₀ : Fin q := (Sᶜ.orderIsoOfFin hcardC).symm ⟨k, hkC⟩
      have hb₀ : Sᶜ.orderEmbOfFin hcardC b₀ = k := congrArg Subtype.val ((Sᶜ.orderIsoOfFin hcardC).apply_symm_apply ⟨k, hkC⟩)
      have hupd : ∀ z : E, (fun b => Function.update v k z (Sᶜ.orderEmbOfFin hcardC b)) =
          Function.update (fun b => v (Sᶜ.orderEmbOfFin hcardC b)) b₀ z := fun z => funext fun b => by
        by_cases hb : b = b₀
        · subst hb; simp [hb₀]
        · have hne : Sᶜ.orderEmbOfFin hcardC b ≠ k := fun h => hb ((Sᶜ.orderEmbOfFin hcardC).injective (h.trans hb₀.symm))
          simp [hb, hne]
      rw [hα (x + y), hα x, hα y, hupd (x + y), hupd x, hupd y, β.map_update_add, mul_add]
  map_update_smul' := @fun inst v k c x => by
    cases Subsingleton.elim inst (instDecidableEqFin (p + q))
    rw [smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hcard : S.card = p := (Finset.mem_powersetCard.mp hS).2
    have hcardC : Sᶜ.card = q := by have hc := Finset.card_compl S; rw [Fintype.card_fin, hcard] at hc; omega
    simp only [hcard, ↓reduceDIte]
    by_cases hk : k ∈ S
    · have hkC : k ∉ Sᶜ := Finset.notMem_compl.mpr hk
      have hβ : ∀ z : E, (fun b => Function.update v k z (Sᶜ.orderEmbOfFin hcardC b)) =
          fun b => v (Sᶜ.orderEmbOfFin hcardC b) := fun z => funext fun b =>
        Function.update_of_ne (by intro h; exact hkC (h ▸ Sᶜ.orderEmbOfFin_mem hcardC b)) z v
      let a₀ : Fin p := (S.orderIsoOfFin hcard).symm ⟨k, hk⟩
      have ha₀ : S.orderEmbOfFin hcard a₀ = k := congrArg Subtype.val ((S.orderIsoOfFin hcard).apply_symm_apply ⟨k, hk⟩)
      have hupd : ∀ z : E, (fun a => Function.update v k z (S.orderEmbOfFin hcard a)) =
          Function.update (fun a => v (S.orderEmbOfFin hcard a)) a₀ z := fun z => funext fun a => by
        by_cases ha : a = a₀
        · subst ha; simp [ha₀]
        · have hne : S.orderEmbOfFin hcard a ≠ k := fun h => ha ((S.orderEmbOfFin hcard).injective (h.trans ha₀.symm))
          simp [ha, hne]
      rw [hβ (c • x), hβ x, hupd (c • x), hupd x, α.map_update_smul, smul_eq_mul, RingHom.id_apply]; ring
    · have hkC : k ∈ Sᶜ := Finset.mem_compl.mpr hk
      have hα : ∀ z : E, (fun a => Function.update v k z (S.orderEmbOfFin hcard a)) =
          fun a => v (S.orderEmbOfFin hcard a) := fun z => funext fun a =>
        Function.update_of_ne (by intro h; exact hk (h ▸ S.orderEmbOfFin_mem hcard a)) z v
      let b₀ : Fin q := (Sᶜ.orderIsoOfFin hcardC).symm ⟨k, hkC⟩
      have hb₀ : Sᶜ.orderEmbOfFin hcardC b₀ = k := congrArg Subtype.val ((Sᶜ.orderIsoOfFin hcardC).apply_symm_apply ⟨k, hkC⟩)
      have hupd : ∀ z : E, (fun b => Function.update v k z (Sᶜ.orderEmbOfFin hcardC b)) =
          Function.update (fun b => v (Sᶜ.orderEmbOfFin hcardC b)) b₀ z := fun z => funext fun b => by
        by_cases hb : b = b₀
        · subst hb; simp [hb₀]
        · have hne : Sᶜ.orderEmbOfFin hcardC b ≠ k := fun h => hb ((Sᶜ.orderEmbOfFin hcardC).injective (h.trans hb₀.symm))
          simp [hb, hne]
      rw [hα (c • x), hα x, hupd (c • x), hupd x, β.map_update_smul, smul_eq_mul, RingHom.id_apply]; ring
  map_eq_zero_of_eq' := fun v i j hv hij => by
    have hz2 : ∀ z : ZMod 2, z + z = 0 := by decide
    have hperm : ∀ {m : ℕ} (τ : AltFormOn E m) (w : Fin m → E) (σ : Equiv.Perm (Fin m)),
        τ (w ∘ σ) = τ w := fun τ w σ => by
      rw [τ.map_perm w σ, Units.smul_def]
      have h1 : ∀ z : ℤ, z • τ w = (z : ZMod 2) • τ w := fun z => by rw [Int.cast_smul_eq_zsmul]
      rw [h1]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
      · simp [h]
      · have hm1 : ((-1 : ℤ) : ZMod 2) = 1 := by decide
        simp [h, hm1]
    have hswap : ∀ {m : ℕ} (τ : AltFormOn E m) (S : Finset (Fin (p + q))) (hS : S.card = m),
        let sw := Equiv.swap i j
        let S' := S.map sw.toEmbedding
        τ (fun a => v (S'.orderEmbOfFin (by simp [S', hS]) a)) =
          τ (fun a => v (S.orderEmbOfFin hS a)) := @fun m τ S hS => by
      intro sw S'
      have hv_sw : ∀ x : Fin (p + q), v (sw x) = v x := fun x => by
        by_cases hxi : x = i
        · subst hxi; simp [sw, hv]
        · by_cases hxj : x = j
          · subst hxj; simp [sw, hv]
          · simp [sw, Equiv.swap_apply_of_ne_of_ne hxi hxj]
      have hS' : S'.card = m := by simp [S', hS]
      let e1 : Fin m ≃ S := S.orderIsoOfFin hS
      let e2 : Fin m ≃ S' := S'.orderIsoOfFin hS'
      let eSw : S ≃ S' :=
        { toFun := fun x => ⟨sw x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y => ⟨sw y.1, by
            rcases Finset.mem_map.mp y.2 with ⟨x, hx, hxy⟩
            have : sw y.1 = x := by rw [← hxy]; exact Equiv.swap_apply_self i j x
            rwa [this]⟩
          left_inv := fun x => Subtype.ext (Equiv.swap_apply_self i j x.1)
          right_inv := fun y => Subtype.ext (Equiv.swap_apply_self i j y.1) }
      let σ := (e2.trans eSw.symm).trans e1.symm
      have hfun : (fun a => v (S'.orderEmbOfFin hS' a)) =
          (fun a => v (S.orderEmbOfFin hS a)) ∘ σ := by
        funext a
        dsimp only [Function.comp_apply, σ, Equiv.trans_apply]
        have hval : (S.orderEmbOfFin hS) (e1.symm (eSw.symm (e2 a))) = sw (S'.orderEmbOfFin hS' a) :=
          congrArg Subtype.val (e1.apply_symm_apply _)
        rw [hval, hv_sw]
      rw [hfun, hperm]
    let U := Finset.powersetCard p (Finset.univ : Finset (Fin (p + q)))
    let P_both := U.filter (fun S => (i ∈ S ∧ j ∈ S) ∨ (i ∉ S ∧ j ∉ S))
    let P_ij := U.filter (fun S => i ∈ S ∧ j ∉ S)
    let P_ji := U.filter (fun S => i ∉ S ∧ j ∈ S)
    have hU : U = P_both ∪ (P_ij ∪ P_ji) := by
      ext S; simp only [P_both, P_ij, P_ji, Finset.mem_union, Finset.mem_filter]
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]
    have hd1 : Disjoint P_both (P_ij ∪ P_ji) := Finset.disjoint_left.mpr fun S h1 h2 => by
      simp only [P_both, P_ij, P_ji, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h1.2 with ⟨hi, hj⟩ | ⟨hi, hj⟩ <;> rcases h2 with ⟨_, hA, hB⟩ | ⟨_, hA, hB⟩
      · exact hB hj
      · exact hA hi
      · exact hi hA
      · exact hj hB
    have hd2 : Disjoint P_ij P_ji := Finset.disjoint_left.mpr fun S h1 h2 => by
      simp only [P_ij, P_ji, Finset.mem_filter] at h1 h2; exact h2.2.1 h1.2.1
    let term : Finset (Fin (p + q)) → ZMod 2 := fun S =>
      if h : S.card = p then
        α (fun a => v (S.orderEmbOfFin h a)) *
        β (fun b => v (Sᶜ.orderEmbOfFin (by have hc := Finset.card_compl S; rw [Fintype.card_fin, h] at hc; omega) b))
      else 0
    change ∑ S ∈ U, term S = 0; rw [hU, Finset.sum_union hd1, Finset.sum_union hd2]
    have hboth : ∑ S ∈ P_both, term S = 0 := Finset.sum_eq_zero fun S hS => by
      have hSU : S ∈ U := (Finset.mem_filter.mp hS).1
      have hc : S.card = p := (Finset.mem_powersetCard.mp hSU).2
      have hcC : Sᶜ.card = q := by have hcc := Finset.card_compl S; rw [Fintype.card_fin, hc] at hcc; omega
      simp only [term, hc, ↓reduceDIte]
      rcases (Finset.mem_filter.mp hS).2 with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · let a₁ := (S.orderIsoOfFin hc).symm ⟨i, hi⟩
        let a₂ := (S.orderIsoOfFin hc).symm ⟨j, hj⟩
        have h1 : S.orderEmbOfFin hc a₁ = i := congrArg Subtype.val ((S.orderIsoOfFin hc).apply_symm_apply ⟨i, hi⟩)
        have h2 : S.orderEmbOfFin hc a₂ = j := congrArg Subtype.val ((S.orderIsoOfFin hc).apply_symm_apply ⟨j, hj⟩)
        have hne : a₁ ≠ a₂ := fun heq => hij (by rw [← h1, ← h2, heq])
        rw [α.map_eq_zero_of_eq _ (i := a₁) (j := a₂) (by simp [h1, h2, hv]) hne, zero_mul]
      · have hiC : i ∈ Sᶜ := Finset.mem_compl.mpr hi
        have hjC : j ∈ Sᶜ := Finset.mem_compl.mpr hj
        let b₁ := (Sᶜ.orderIsoOfFin hcC).symm ⟨i, hiC⟩
        let b₂ := (Sᶜ.orderIsoOfFin hcC).symm ⟨j, hjC⟩
        have h1 : Sᶜ.orderEmbOfFin hcC b₁ = i := congrArg Subtype.val ((Sᶜ.orderIsoOfFin hcC).apply_symm_apply ⟨i, hiC⟩)
        have h2 : Sᶜ.orderEmbOfFin hcC b₂ = j := congrArg Subtype.val ((Sᶜ.orderIsoOfFin hcC).apply_symm_apply ⟨j, hjC⟩)
        have hne : b₁ ≠ b₂ := fun heq => hij (by rw [← h1, ← h2, heq])
        rw [β.map_eq_zero_of_eq _ (i := b₁) (j := b₂) (by simp [h1, h2, hv]) hne, mul_zero]
    let sw := Equiv.swap i j
    have hpair : ∑ S ∈ P_ij, term S = ∑ S ∈ P_ji, term S := by
      refine Finset.sum_bij (fun S _ => S.map sw.toEmbedding) ?_ ?_ ?_ ?_
      · intro S hS
        simp only [P_ij, P_ji, U, Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
        refine ⟨⟨Finset.subset_univ _, by simp [hS.1.2]⟩, ?_, ?_⟩
        · intro hm; rcases Finset.mem_map.mp hm with ⟨x, hx, hxi⟩
          have : x = j := sw.injective (hxi.trans (Equiv.swap_apply_right i j).symm)
          exact hS.2.2 (this ▸ hx)
        · exact Finset.mem_map.mpr ⟨i, hS.2.1, Equiv.swap_apply_left i j⟩
      · intro S₁ _ S₂ _ hEq
        ext x; constructor <;> intro hx
        · have hmem : sw x ∈ S₂.map sw.toEmbedding := hEq ▸ Finset.mem_map.mpr ⟨x, hx, rfl⟩
          rcases Finset.mem_map.mp hmem with ⟨y, hy, hyx⟩; exact (sw.injective hyx) ▸ hy
        · have hmem : sw x ∈ S₁.map sw.toEmbedding := hEq.symm ▸ Finset.mem_map.mpr ⟨x, hx, rfl⟩
          rcases Finset.mem_map.mp hmem with ⟨y, hy, hyx⟩; exact (sw.injective hyx) ▸ hy
      · intro T hT
        simp only [P_ij, P_ji, U, Finset.mem_filter, Finset.mem_powersetCard] at hT ⊢
        refine ⟨T.map sw.toEmbedding, ⟨⟨Finset.subset_univ _, by simp [hT.1.2]⟩, ?_, ?_⟩, ?_⟩
        · exact Finset.mem_map.mpr ⟨j, hT.2.2, Equiv.swap_apply_right i j⟩
        · intro hm; rcases Finset.mem_map.mp hm with ⟨x, hx, hxj⟩
          have : x = i := sw.injective (hxj.trans (Equiv.swap_apply_left i j).symm)
          exact hT.2.1 (this ▸ hx)
        · ext x; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
          exact ⟨fun ⟨y, ⟨z, hz, hzy⟩, hyx⟩ => by subst hzy; rw [← hyx, Equiv.swap_apply_self]; exact hz,
            fun hx => ⟨sw x, ⟨x, hx, rfl⟩, Equiv.swap_apply_self i j x⟩⟩
      · intro S hS
        have hc : S.card = p := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
        have hc' : (S.map sw.toEmbedding).card = p := by simp [hc]
        have hcC : Sᶜ.card = q := by have hcc := Finset.card_compl S; rw [Fintype.card_fin, hc] at hcc; omega
        have hcompl_eq : (S.map sw.toEmbedding)ᶜ = Sᶜ.map sw.toEmbedding := by
          ext x; simp only [Finset.mem_compl, Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · intro h; refine ⟨sw x, ?_, Equiv.swap_apply_self i j x⟩
            intro hmem; exact h ⟨sw x, hmem, Equiv.swap_apply_self i j x⟩
          · rintro ⟨y, hy, rfl⟩ ⟨z, hz, hzy⟩
            exact hy ((sw.injective hzy) ▸ hz)
        simp only [term, hc, hc', ↓reduceDIte]
        have h1 := hswap α S hc
        have h2 := hswap β Sᶜ hcC
        dsimp only at h1 h2; rw [← h1, ← h2]; congr 1
        refine congrArg β (funext fun b => ?_)
        congr 1
        have hord : ∀ (A B : Finset (Fin (p + q))) (hAB : A = B) (hA : A.card = q) (hB : B.card = q),
            A.orderEmbOfFin hA b = B.orderEmbOfFin hB b := by
          rintro A _ rfl _ _; rfl
        exact hord _ _ hcompl_eq.symm _ _
    rw [hboth, zero_add, hpair, hz2]


/-! ### Top-Degree Alternating `k`-Form & Good Degree-`≤ 3` Gate Predicate -/

/-- Top-degree alternating `k`-form `dirs ↦ (Δ_dirs f)(0)` attached to any `f ∈ IsDegLe k`. -/
def topFormOn {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (k : ℕ) (f : E → ZMod 2) (hf : IsDegLe k f) : AltFormOn E k := by
  have hz2_add : ∀ a : ZMod 2, a + a = 0 := by decide
  have hz2_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have hcomm : ∀ (a b : E) (g : E → ZMod 2), f2Deriv a (f2Deriv b g) = f2Deriv b (f2Deriv a g) :=
    fun a b g => funext fun x => by
      simp only [f2Deriv]
      have hxy : x + a + b = x + b + a := by rw [add_assoc, add_comm a b, ← add_assoc]
      rw [hxy]; ring
  have hself : ∀ (a : E) (g : E → ZMod 2), f2Deriv a (f2Deriv a g) = 0 := fun a g => funext fun x => by
    simp only [f2Deriv, Pi.zero_apply]
    have haa : a + a = 0 := by
      have := add_smul (1 : ZMod 2) (1 : ZMod 2) a
      have h11 : (1 : ZMod 2) + 1 = 0 := rfl
      rw [h11, zero_smul, one_smul] at this; exact this.symm
    have hxa : x + a + a = x := by rw [add_assoc, haa, add_zero]
    rw [hxa]
    calc g x + g (x + a) + (g (x + a) + g x)
        = (g x + g x) + (g (x + a) + g (x + a)) := by ring
      _ = 0 := by rw [hz2_add, hz2_add, add_zero]
  have hpull : ∀ {n : ℕ} (i : Fin (n + 1)) (dirs : Fin (n + 1) → E) (g : E → ZMod 2),
      f2DerivIter dirs g = f2Deriv (dirs i) (f2DerivIter (dirs ∘ i.succAbove) g) := by
    intro n
    induction n with
    | zero =>
        intro i dirs g
        have hi : i = 0 := Fin.eq_zero i; subst hi; rfl
    | succ n ih =>
        intro i dirs g
        refine Fin.cases rfl (fun j => ?_) i
        change f2Deriv (dirs 0) (f2DerivIter (fun r => dirs r.succ) g) =
          f2Deriv (dirs j.succ) (f2Deriv (dirs (j.succ.succAbove 0))
            (f2DerivIter (fun r => dirs (j.succ.succAbove r.succ)) g))
        have h0 : j.succ.succAbove 0 = 0 := by
          unfold Fin.succAbove; split_ifs with h
          · rfl
          · exfalso; simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_zero, Fin.val_succ] at h; omega
        have hs : ∀ r : Fin n, j.succ.succAbove r.succ = (j.succAbove r).succ := fun r => by
          unfold Fin.succAbove; split_ifs with h1 h2 h2
          · exact Fin.ext rfl
          · exfalso; simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h2; omega
          · exfalso; simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h2; omega
          · exact Fin.ext rfl
        have hfun : (fun r : Fin n => dirs (j.succ.succAbove r.succ)) =
            (fun r : Fin (n + 1) => dirs r.succ) ∘ j.succAbove := funext fun r => congrArg dirs (hs r)
        rw [h0, hfun, hcomm, ← ih j (fun r => dirs r.succ) g]
  have hadd_dir : ∀ (u v : E) (g : E → ZMod 2) (x : E),
      f2Deriv (u + v) g x = f2Deriv u g x + f2Deriv v g x + f2Deriv u (f2Deriv v g) x := fun u v g x => by
    simp only [f2Deriv]
    have h1 : x + (u + v) = x + u + v := (add_assoc x u v).symm; rw [h1]
    calc g (x + u + v) + g x
        = g (x + u + v) + g x + (g (x + u) + g (x + u)) + (g (x + v) + g (x + v)) + (g x + g x) := by
          simp [hz2_add]
      _ = g (x + u) + g x + (g (x + v) + g x) + (g (x + u + v) + g (x + u) + (g (x + v) + g x)) := by ring
  exact
    { toFun := fun dirs => f2DerivIter dirs f 0
      map_update_add' := fun dirs i u v => by
        cases k with
        | zero => exact Fin.elim0 i
        | succ k' =>
            have hsucc : ∀ w : E, Function.update dirs i w ∘ i.succAbove = dirs ∘ i.succAbove :=
              fun w => funext fun r => by simp
            rw [hpull i (Function.update dirs i (u + v)) f,
                hpull i (Function.update dirs i u) f,
                hpull i (Function.update dirs i v) f]
            simp only [Function.update_self, hsucc, hadd_dir]
            have h0 : f2Deriv u (f2Deriv v (f2DerivIter (dirs ∘ i.succAbove) f)) 0 = 0 :=
              hf (Fin.cons u (Fin.cons v (dirs ∘ i.succAbove))) 0
            rw [h0, add_zero]
      map_update_smul' := fun dirs i c u => by
        cases k with
        | zero => exact Fin.elim0 i
        | succ k' =>
            rcases hz2_cases c with rfl | rfl
            · simp only [zero_smul, map_zero]
              rw [hpull i (Function.update dirs i 0) f]
              simp only [Function.update_self, f2Deriv, add_zero, hz2_add]
            · simp only [one_smul, map_one]
      map_eq_zero_of_eq' := fun dirs {i j} heq hne => by
        cases k with
        | zero => exact Fin.elim0 i
        | succ k' =>
            cases k' with
            | zero => exact absurd ((Fin.eq_zero i).trans (Fin.eq_zero j).symm) hne
            | succ k'' =>
                obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hne.symm
                rw [hpull i dirs f, hpull j' (dirs ∘ i.succAbove) f]
                change f2Deriv (dirs i) (f2Deriv (dirs (i.succAbove j')) _) 0 = 0
                rw [hj', ← heq, hself]; rfl }

/-- A gate `g` is a *good degree-`≤ 3` gate* if there exist earlier-wire affine combinations
`L₁, L₂` multiplying to wire `N + g` such that the gate output, `L₁`, and `L₂` all satisfy `IsDegLe 3`. -/
def IsGoodDeg3Gate {N m : ℕ} (P : MCProgram N m) (g : Fin m) : Prop :=
  ∃ L₁ L₂ : MCAffine (N + g.1),
    (∀ x : Fin N → ZMod 2, P.wireZ2 ⟨N + g.1, by omega⟩ x =
      (boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
      (boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∧
    IsDegLe 3 (P.wireZ2 ⟨N + g.1, by omega⟩) ∧
    IsDegLe 3 (fun x => boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) ∧
    IsDegLe 3 (fun x => boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)


/-! ### Cubic × Cubic `Λ³ ∧ Λ³ → Λ⁶` Left Multiplication & Interior Contraction -/

/-- Left exterior multiplication `u ↦ τ ∧ u` from `Λ³(E)` to `Λ⁶(E)`. -/
def wedgeLeftAlt3 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (τ : AltFormOn E 3) : AltFormOn E 3 →ₗ[ZMod 2] AltFormOn E 6 where
  toFun u := wedgeAlt τ u
  map_add' u₁ u₂ := by
    ext v
    simp only [wedgeAlt, AlternatingMap.coe_mk, MultilinearMap.coe_mk, add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs <;> simp [mul_add]
  map_smul' c u := by
    ext v
    simp only [wedgeAlt, AlternatingMap.coe_mk, MultilinearMap.coe_mk, smul_apply, smul_eq_mul,
      RingHom.id_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs
    · ring
    · simp

/-- Interior contraction `ι_v τ : Alt2FormOn E` (`(x, y) ↦ τ(v, x, y)`) of an alternating 3-form `τ`. -/
def contractAlt3 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] (τ : AltFormOn E 3) (v : E) :
    Alt2FormOn E where
  bilin :=
    { toFun := fun x =>
        { toFun := fun y => τ ![v, x, y]
          map_add' := fun y₁ y₂ => by
            have h := τ.map_update_add ![v, x, y₁] 2 y₁ y₂
            have h1 : Function.update ![v, x, y₁] 2 (y₁ + y₂) = ![v, x, y₁ + y₂] := by ext i; fin_cases i <;> rfl
            have h2 : Function.update ![v, x, y₁] 2 y₁ = ![v, x, y₁] := by ext i; fin_cases i <;> rfl
            have h3 : Function.update ![v, x, y₁] 2 y₂ = ![v, x, y₂] := by ext i; fin_cases i <;> rfl
            rw [h1, h2, h3] at h; exact h
          map_smul' := fun c y => by
            have h := τ.map_update_smul ![v, x, y] 2 c y
            have h1 : Function.update ![v, x, y] 2 (c • y) = ![v, x, c • y] := by ext i; fin_cases i <;> rfl
            have h2 : Function.update ![v, x, y] 2 y = ![v, x, y] := by ext i; fin_cases i <;> rfl
            rw [h1, h2] at h; exact h }
      map_add' := fun x₁ x₂ => LinearMap.ext fun y => by
        have h := τ.map_update_add ![v, x₁, y] 1 x₁ x₂
        have h1 : Function.update ![v, x₁, y] 1 (x₁ + x₂) = ![v, x₁ + x₂, y] := by ext i; fin_cases i <;> rfl
        have h2 : Function.update ![v, x₁, y] 1 x₁ = ![v, x₁, y] := by ext i; fin_cases i <;> rfl
        have h3 : Function.update ![v, x₁, y] 1 x₂ = ![v, x₂, y] := by ext i; fin_cases i <;> rfl
        rw [h1, h2, h3] at h; exact h
      map_smul' := fun c x => LinearMap.ext fun y => by
        have h := τ.map_update_smul ![v, x, y] 1 c x
        have h1 : Function.update ![v, x, y] 1 (c • x) = ![v, c • x, y] := by ext i; fin_cases i <;> rfl
        have h2 : Function.update ![v, x, y] 1 x = ![v, x, y] := by ext i; fin_cases i <;> rfl
        rw [h1, h2] at h; exact h }
  alt := fun x => τ.map_eq_zero_of_eq ![v, x, x] (i := (1 : Fin 3)) (j := (2 : Fin 3)) rfl (by decide)


/-- Convert an `𝔽₂`-linear functional `L : E →ₗ[ZMod 2] ZMod 2` into an alternating 1-form. -/
def linToAlt1 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (L : E →ₗ[ZMod 2] ZMod 2) : AltFormOn E 1 where
  toFun v := L (v 0)
  map_update_add' := fun v i x y => by have hi : i = 0 := Fin.eq_zero i; subst hi; simp
  map_update_smul' := fun v i c x => by have hi : i = 0 := Fin.eq_zero i; subst hi; simp
  map_eq_zero_of_eq' := fun _ {i j} _ hne => absurd ((Fin.eq_zero i).trans (Fin.eq_zero j).symm) hne

/-- Multi-form degree-6 exterior multiplication `u ↦ ∑_i τ_i ∧ u_i` from `(Λ³(E))^s` to `Λ⁶(E)`. -/
def multiWedgeAlt3 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] {s : ℕ}
    (τ : Fin s → AltFormOn E 3) : (Fin s → AltFormOn E 3) →ₗ[ZMod 2] AltFormOn E 6 where
  toFun u := ∑ i : Fin s, wedgeAlt (τ i) (u i)
  map_add' u₁ u₂ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (wedgeLeftAlt3 (τ i)).map_add (u₁ i) (u₂ i)
  map_smul' c u := by
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => (wedgeLeftAlt3 (τ i)).map_smul c (u i)

/-! ### Contraction-Rank Threshold Parameters & Degree-6 / Hybrid Program Predicates -/

/-- Uniform contraction-rank parameter `cubicKoszulRankBound s`: `14` for `s ≤ 1`, and
`9 s² + 9 s + 2` for `s ≥ 2`. -/
def cubicKoszulRankBound (s : ℕ) : ℕ :=
  if s ≤ 1 then 14 else 9 * s ^ 2 + 9 * s + 2

/-- Combined contraction-rank parameter `hybridCubicRankBound t₂ t₆` for hybrid `(2, 2)` and
`(3, 3)` programs with parameters `t₂` and `t₆`. -/
def hybridCubicRankBound (t₂ t₆ : ℕ) : ℕ :=
  max (cubicKoszulRankBound t₆) (2 * t₂ + 2 * t₆ + 2) + 2 * (2 * t₂ ^ 2 + t₂ * t₆ + 2 * t₂)

/-- Program whose non-good gates are high-contraction-rank `(3, 3)` cubic products:
every gate `g` not satisfying `IsGoodDeg3Gate P g` has an earlier-wire factorization `c_g · d_g`
with `c_g, d_g ∈ IsDegLe 3`, and every nonzero `𝔽₂`-combination of the chosen left cubic operands
`{c_g : g ∈ G}` has uniform interior contraction rank `≥ cubicKoszulRankBound |G|`. -/
def IsDeg3OrHighRankCubicCubicProgram {N m : ℕ} (P : MCProgram N m) : Prop :=
  ∃ (Lc Ld : ∀ g : Fin m, MCAffine (N + g.1)),
    (∀ g : Fin m, ¬ IsGoodDeg3Gate P g →
      (∀ x : Fin N → ZMod 2, P.wireZ2 ⟨N + g.1, by omega⟩ x =
        (boolToZ2 (Lc g).const + ∑ j : Fin (N + g.1), boolToZ2 ((Lc g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
        (boolToZ2 (Ld g).const + ∑ j : Fin (N + g.1), boolToZ2 ((Ld g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∧
      IsDegLe 3 (fun x => boolToZ2 (Lc g).const + ∑ j : Fin (N + g.1), boolToZ2 ((Lc g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) ∧
      IsDegLe 3 (fun x => boolToZ2 (Ld g).const + ∑ j : Fin (N + g.1), boolToZ2 ((Ld g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∧
    ∀ (G : Finset (Fin m)), (∀ g : Fin m, g ∈ G ↔ ¬ IsGoodDeg3Gate P g) →
      ∀ (hc : ∀ g : G, IsDegLe 3 (fun x => boolToZ2 (Lc g.1).const + ∑ j : Fin (N + g.1.1), boolToZ2 ((Lc g.1).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)),
        ∀ (a : G → ZMod 2), a ≠ 0 → ∀ v : Fin N → ZMod 2, v ≠ 0 →
          cubicKoszulRankBound G.card ≤
            Module.finrank (ZMod 2) (LinearMap.range (contractAlt3
              (∑ g : G, a g • topFormOn 3 _ (hc g)) v).bilin)

/-- Hybrid program with at most `t₂` unstructured `(2, 2)` gates (zero rank cap) and at most `t₆`
high-contraction-rank `(3, 3)` cubic gates (every nonzero combination of the chosen left cubic
operands having uniform contraction rank `≥ hybridCubicRankBound t₂ t₆`), plus arbitrarily many
`IsGoodDeg3Gate` gates. -/
def IsDeg3OrHybridDeg4AndHighRankDeg6Program (t₂ t₆ : ℕ) {N m : ℕ} (P : MCProgram N m) : Prop :=
  ∃ (G₂ G₆ : Finset (Fin m))
    (Lq Lp Lc Ld : ∀ g : Fin m, MCAffine (N + g.1)),
    Disjoint G₂ G₆ ∧
    G₂.card ≤ t₂ ∧ G₆.card ≤ t₆ ∧
    (∀ g : Fin m, ¬ IsGoodDeg3Gate P g → g ∈ G₂ ∨ g ∈ G₆) ∧
    (∀ g ∈ G₂, ¬ IsGoodDeg3Gate P g ∧
      (∀ x : Fin N → ZMod 2, P.wireZ2 ⟨N + g.1, by omega⟩ x =
        (boolToZ2 (Lq g).const + ∑ j : Fin (N + g.1), boolToZ2 ((Lq g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
        (boolToZ2 (Lp g).const + ∑ j : Fin (N + g.1), boolToZ2 ((Lp g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∧
      IsDegLe 2 (fun x => boolToZ2 (Lq g).const + ∑ j : Fin (N + g.1), boolToZ2 ((Lq g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) ∧
      IsDegLe 2 (fun x => boolToZ2 (Lp g).const + ∑ j : Fin (N + g.1), boolToZ2 ((Lp g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∧
    (∀ g ∈ G₆, ¬ IsGoodDeg3Gate P g ∧
      (∀ x : Fin N → ZMod 2, P.wireZ2 ⟨N + g.1, by omega⟩ x =
        (boolToZ2 (Lc g).const + ∑ j : Fin (N + g.1), boolToZ2 ((Lc g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
        (boolToZ2 (Ld g).const + ∑ j : Fin (N + g.1), boolToZ2 ((Ld g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∧
      IsDegLe 3 (fun x => boolToZ2 (Lc g).const + ∑ j : Fin (N + g.1), boolToZ2 ((Lc g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) ∧
      IsDegLe 3 (fun x => boolToZ2 (Ld g).const + ∑ j : Fin (N + g.1), boolToZ2 ((Ld g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∧
    ∀ (hc : ∀ g : G₆, IsDegLe 3 (fun x => boolToZ2 (Lc g.1).const + ∑ j : Fin (N + g.1.1), boolToZ2 ((Lc g.1).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)),
      ∀ (a : G₆ → ZMod 2), a ≠ 0 → ∀ v : Fin N → ZMod 2, v ≠ 0 →
        hybridCubicRankBound t₂ t₆ ≤
          Module.finrank (ZMod 2) (LinearMap.range (contractAlt3
            (∑ g : G₆, a g • topFormOn 3 _ (hc g)) v).bilin)

/-! ## Headline Theorems -/

open Module Submodule

/-! ### Front A: Single-Form `Λ³ ∧ Λ³ → Λ⁶` Rigidity (`14` & Exact `N = 10`) -/

/-- Single-form cubic × cubic Koszul rigidity at uniform contraction rank `≥ 14`:
for every finite-dimensional `𝔽₂`-vector space `E` and every nonzero `τ ∈ Λ³(E)` with
`14 ≤ rank(ι_v τ)` for all `v ≠ 0`, `τ ∧ u = 0` implies `u = 0 ∨ u = τ`, and
`finrank (ker (τ ∧ ·)) = 1`. -/
theorem cubic_wedge_cubic_koszul_rigidity_14 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] (τ : AltFormOn E 3) (hτ : τ ≠ 0)
    (hrk : ∀ v : E, v ≠ 0 → 14 ≤ finrank (ZMod 2) (LinearMap.range (contractAlt3 τ v).bilin)) :
    (∀ u : AltFormOn E 3, wedgeAlt τ u = 0 → u = 0 ∨ u = τ) ∧
    finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt3 τ)) = 1 := by
  sorry

/-- Boolean degree-6 cubic × cubic rigidity at uniform contraction rank `≥ 14`:
if `c₁, c₂ ∈ IsDegLe 3`, `topFormOn 3 c₁ ≠ 0` has uniform nonzero contraction rank `≥ 14`, and
`IsDegLe 5 (c₁ * c₂)`, then `IsDegLe 2 c₂ ∨ IsDegLe 2 (c₁ + c₂)`. -/
theorem cubic_mul_cubic_deg5_koszul_rigidity_14 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {c₁ c₂ : E → ZMod 2} (hc₁ : IsDegLe 3 c₁) (hc₂ : IsDegLe 3 c₂)
    (hτne : topFormOn 3 c₁ hc₁ ≠ 0)
    (hrk : ∀ v : E, v ≠ 0 → 14 ≤ finrank (ZMod 2) (LinearMap.range (contractAlt3 (topFormOn 3 c₁ hc₁) v).bilin))
    (h5 : IsDegLe 5 (fun x => c₁ x * c₂ x)) :
    IsDegLe 2 c₂ ∨ IsDegLe 2 (fun x => c₁ x + c₂ x) := by
  sorry

/-- Infinite single-form rigidity family on `𝔽₂^{3m}` for every `m ≥ 7`:
existence of `τ ∈ Λ³(𝔽₂^{3m})` with exact uniform contraction rank `2m`, `τ ∧ u = 0 → u ∈ {0, τ}`,
and `finrank (ker (τ ∧ ·)) = 1`. -/
theorem galois_det3_koszul_rigidity_all_m_ge_7 (m : ℕ) (hm : 7 ≤ m) :
    ∃ τ : AltFormOn (Fin (3 * m) → ZMod 2) 3,
      (∀ v : Fin (3 * m) → ZMod 2, v ≠ 0 → finrank (ZMod 2) (LinearMap.range (contractAlt3 τ v).bilin) = 2 * m) ∧
      (∀ u : AltFormOn (Fin (3 * m) → ZMod 2) 3, wedgeAlt τ u = 0 → u = 0 ∨ u = τ) ∧
      finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt3 τ)) = 1 := by
  sorry

/-- Existence of a rigid nonzero alternating 3-form `τ ∈ Λ³(𝔽₂^{10})` with
`τ ∧ u = 0 → u = 0 ∨ u = τ` and `finrank (ker (τ ∧ ·)) = 1`. -/
theorem exists_rigid_alt3_f2_10 :
    ∃ τ : AltFormOn (Fin 10 → ZMod 2) 3,
      τ ≠ 0 ∧
      (∀ u : AltFormOn (Fin 10 → ZMod 2) 3, wedgeAlt τ u = 0 → u = 0 ∨ u = τ) ∧
      finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt3 τ)) = 1 := by
  sorry

/-- Exact minimal rigid ambient dimension `N = 10` among `N ≥ 4`: every nonzero 3-form on `𝔽₂^N`
for `4 ≤ N ≤ 9` has `finrank (ker (τ ∧ ·)) ≥ 2`, while `𝔽₂^{10}` has a nonzero 3-form with
`finrank (ker (τ ∧ ·)) = 1`. -/
theorem cubic_wedge_cubic_exact_min_dim_10 :
    (∀ N : ℕ, 4 ≤ N → N ≤ 9 → ∀ τ : AltFormOn (Fin N → ZMod 2) 3, τ ≠ 0 →
      2 ≤ finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt3 τ))) ∧
    (∃ τ : AltFormOn (Fin 10 → ZMod 2) 3, τ ≠ 0 ∧
      finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt3 τ)) = 1) := by
  sorry

/-! ### Front B: Multi-Form `Λ¹ ∧ Λ³`, `Λ² ∧ Λ³`, `Λ³ ∧ Λ³` Rigidity & All-`s` Obstruction -/

/-- Multi-form linear × cubic rigidity (`Λ¹ ∧ Λ³ → Λ⁴`): for `s ≥ 1`, if every nonzero
`𝔽₂`-combination of `τ_0, …, τ_{s-1}` has uniform contraction rank `≥ 2s + 2` and
`∑ i, linToAlt1 (ℓ i) ∧ τ i = 0`, then `∀ i, ℓ i = 0`. -/
theorem multiform_lin_wedge_cubic_rigidity {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {s : ℕ} (hs : 1 ≤ s)
    (τ : Fin s → AltFormOn E 3)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 → ∀ v : E, v ≠ 0 →
      2 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ i, c i • τ i) v).bilin))
    (ℓ : Fin s → E →ₗ[ZMod 2] ZMod 2)
    (hsyz : ∑ i : Fin s, wedgeAlt (linToAlt1 (ℓ i)) (τ i) = 0) :
    ∀ i : Fin s, ℓ i = 0 := by
  sorry

/-- Multi-form quadratic × cubic rigidity (`Λ² ∧ Λ³ → Λ⁵`): for `s ≥ 1`, if every nonzero
`𝔽₂`-combination of `τ_0, …, τ_{s-1}` has uniform contraction rank `≥ 6s + 2` and
`∑ i, alt2ToAltForm (ω i) ∧ τ i = 0` (with no rank assumption on `ω_i`), then `∀ i, (ω i).bilin = 0`. -/
theorem multiform_quad_wedge_cubic_rigidity {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {s : ℕ} (hs : 1 ≤ s)
    (τ : Fin s → AltFormOn E 3)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 → ∀ v : E, v ≠ 0 →
      6 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ i, c i • τ i) v).bilin))
    (ω : Fin s → Alt2FormOn E)
    (hsyz : ∑ i : Fin s, wedgeAlt (alt2ToAltForm (ω i)) (τ i) = 0) :
    ∀ i : Fin s, (ω i).bilin = 0 := by
  sorry

/-- Multi-form cubic × cubic Koszul rigidity (`Λ³ ∧ Λ³ → Λ⁶`): for `s ≥ 1`, nonzero `τ`, and
uniform contraction rank `≥ 9 s² + 9 s + 2` across all nonzero combinations, every degree-6 syzygy
`∑ i, τ i ∧ u i = 0` is given by a symmetric scalar matrix `c i j = c j i` with `u i = ∑ j, c i j • τ j`,
and `finrank (ker (multiWedgeAlt3 τ)) = s(s + 1)/2`. -/
theorem multiform_cubic_wedge_cubic_koszul_rigidity {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {s : ℕ} (hs : 1 ≤ s)
    (τ : Fin s → AltFormOn E 3) (hτ : τ ≠ 0)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 → ∀ v : E, v ≠ 0 →
      9 * s ^ 2 + 9 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ i, c i • τ i) v).bilin)) :
    (∀ u : Fin s → AltFormOn E 3, ∑ i : Fin s, wedgeAlt (τ i) (u i) = 0 →
      ∃ c : Fin s → Fin s → ZMod 2, (∀ i j, c i j = c j i) ∧ ∀ i, u i = ∑ j : Fin s, c i j • τ j) ∧
    finrank (ZMod 2) (LinearMap.ker (multiWedgeAlt3 τ)) = s * (s + 1) / 2 := by
  sorry

/-- Existence of an `s`-tuple of alternating 3-forms on `𝔽₂^{3m}` (`1 ≤ s ≤ m`) whose every nonzero
combination has exact uniform contraction rank `2m`. -/
theorem galois_det3_multiform_contraction_rank_exact (s m : ℕ) (hs : 1 ≤ s) (hsm : s ≤ m) :
    ∃ τ : Fin s → AltFormOn (Fin (3 * m) → ZMod 2) 3,
      ∀ c : Fin s → ZMod 2, c ≠ 0 → ∀ v : Fin (3 * m) → ZMod 2, v ≠ 0 →
        finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ i, c i • τ i) v).bilin) = 2 * m := by
  sorry

/-- Infinite multi-form cubic × cubic rigidity family on `𝔽₂^{3m}` for every `s ≥ 1` and
`9 s² + 9 s + 2 ≤ 2m`. -/
theorem galois_det3_multiform_koszul_rigidity (s m : ℕ) (hs : 1 ≤ s)
    (hm : 9 * s ^ 2 + 9 * s + 2 ≤ 2 * m) :
    ∃ τ : Fin s → AltFormOn (Fin (3 * m) → ZMod 2) 3,
      (∀ c : Fin s → ZMod 2, c ≠ 0 → ∀ v : Fin (3 * m) → ZMod 2, v ≠ 0 →
        finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ i, c i • τ i) v).bilin) = 2 * m) ∧
      (∀ u : Fin s → AltFormOn (Fin (3 * m) → ZMod 2) 3, ∑ i : Fin s, wedgeAlt (τ i) (u i) = 0 →
        ∃ c : Fin s → Fin s → ZMod 2, (∀ i j, c i j = c j i) ∧ ∀ i, u i = ∑ j : Fin s, c i j • τ j) ∧
      finrank (ZMod 2) (LinearMap.ker (multiWedgeAlt3 τ)) = s * (s + 1) / 2 := by
  sorry

/-- Universal all-`s` non-Koszul cubic × cubic obstruction on `𝔽₂^{9s}`: for every `s ≥ 1`,
existence of `τ, u : Fin s → Λ³(𝔽₂^{9s})` such that every nonzero combination of `τ` has exact
uniform contraction rank `6s`, `∑ i, τ i ∧ u i = 0`, and `u` is not a scalar linear combination of `τ`. -/
theorem galois_cubic_obstruction_family_all_s (s : ℕ) (hs : 1 ≤ s) :
    ∃ (τ u : Fin s → AltFormOn (Fin (9 * s) → ZMod 2) 3),
      (∀ c : Fin s → ZMod 2, c ≠ 0 → ∀ v : Fin (9 * s) → ZMod 2, v ≠ 0 →
        finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ i, c i • τ i) v).bilin) = 6 * s) ∧
      (∑ i : Fin s, wedgeAlt (τ i) (u i) = 0) ∧
      ¬ ∃ c : Fin s → Fin s → ZMod 2, ∀ i : Fin s, u i = ∑ j : Fin s, c i j • τ j := by
  sorry

/-- Unified all-`s` multi-form cubic × cubic Koszul rigidity upper bounds (`14` at `s = 1`,
`9 s² + 9 s + 2` for all `s ≥ 1`) paired with the universal `6s` non-Koszul lower-bound family. -/
theorem multiform_cubic_koszul_bounds_all_s :
    (∀ (E : Type) [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
      (τ : AltFormOn E 3), τ ≠ 0 →
      (∀ v : E, v ≠ 0 → 14 ≤ finrank (ZMod 2) (LinearMap.range (contractAlt3 τ v).bilin)) →
      (∀ u : AltFormOn E 3, wedgeAlt τ u = 0 → u = 0 ∨ u = τ) ∧
      finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt3 τ)) = 1) ∧
    (∀ (E : Type) [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
      (s : ℕ), 1 ≤ s → ∀ (τ : Fin s → AltFormOn E 3), τ ≠ 0 →
      (∀ c : Fin s → ZMod 2, c ≠ 0 → ∀ v : E, v ≠ 0 →
        9 * s ^ 2 + 9 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ i, c i • τ i) v).bilin)) →
      (∀ u : Fin s → AltFormOn E 3, ∑ i : Fin s, wedgeAlt (τ i) (u i) = 0 →
        ∃ c : Fin s → Fin s → ZMod 2, (∀ i j, c i j = c j i) ∧ ∀ i, u i = ∑ j : Fin s, c i j • τ j) ∧
      finrank (ZMod 2) (LinearMap.ker (multiWedgeAlt3 τ)) = s * (s + 1) / 2) ∧
    (∀ (s : ℕ), 1 ≤ s →
      ∃ (τ u : Fin s → AltFormOn (Fin (9 * s) → ZMod 2) 3),
        (∀ c : Fin s → ZMod 2, c ≠ 0 → ∀ v : Fin (9 * s) → ZMod 2, v ≠ 0 →
          finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ i, c i • τ i) v).bilin) = 6 * s) ∧
        (∑ i : Fin s, wedgeAlt (τ i) (u i) = 0) ∧
        ¬ ∃ c : Fin s → Fin s → ZMod 2, ∀ i : Fin s, u i = ∑ j : Fin s, c i j • τ j) := by
  sorry

/-! ### Front C: Zero-Cut `(3, 3) → 3` & Hybrid `(2, 2) + (3, 3)` `MM_n` / `f2MatSq` Collapse & Low-Rank Annihilation Barrier -/

/-- Degree-5 Boolean cubic × cubic collapse: under uniform contraction rank `≥ cubicKoszulRankBound s`,
any `IsDegLe 5` sum `∑ c_i * d_i` of degree-`≤ 3` functions has symmetric scalars `C i j = C j i`
and `q_i ∈ IsDegLe 2` with `d_i = ∑_j C i j * c_j + q_i`, `∑ c_i * d_i = ∑ C i i * c_i + ∑ q_i * c_i`,
and `d_i = 0 → (∀ j, C i j = 0) ∧ q_i = 0`. -/
theorem multiform_cubic_mul_cubic_deg5_collapse {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {s : ℕ}
    (c d : Fin s → E → ZMod 2) (hc : ∀ i, IsDegLe 3 (c i)) (hd : ∀ i, IsDegLe 3 (d i))
    (hrk : ∀ a : Fin s → ZMod 2, a ≠ 0 → ∀ v : E, v ≠ 0 →
      cubicKoszulRankBound s ≤
        finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ i, a i • topFormOn 3 (c i) (hc i)) v).bilin))
    (hdeg5 : IsDegLe 5 (fun x => ∑ i : Fin s, c i x * d i x)) :
    ∃ (C : Fin s → Fin s → ZMod 2) (q : Fin s → E → ZMod 2),
      (∀ i j, C i j = C j i) ∧
      (∀ i, IsDegLe 2 (q i)) ∧
      (∀ i x, d i x = (∑ j : Fin s, C i j * c j x) + q i x) ∧
      (∀ x, ∑ i : Fin s, c i x * d i x =
        (∑ i : Fin s, C i i * c i x) + ∑ i : Fin s, q i x * c i x) ∧
      (∀ i, d i = 0 → (∀ j, C i j = 0) ∧ q i = 0) := by
  sorry

/-- Degree-4 Boolean quadratic × cubic collapse: under uniform contraction rank `≥ 6s + 2`,
any `IsDegLe 4` sum `∑ q_i * c_i` (`q_i ∈ IsDegLe 2`, `c_i ∈ IsDegLe 3`) forces `∀ i, IsDegLe 1 (q i)`. -/
theorem multiform_quad_mul_cubic_deg4_collapse {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {s : ℕ}
    (c q : Fin s → E → ZMod 2) (hc : ∀ i, IsDegLe 3 (c i)) (hq : ∀ i, IsDegLe 2 (q i))
    (hrk : ∀ a : Fin s → ZMod 2, a ≠ 0 → ∀ v : E, v ≠ 0 →
      6 * s + 2 ≤
        finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ i, a i • topFormOn 3 (c i) (hc i)) v).bilin))
    (hdeg4 : IsDegLe 4 (fun x => ∑ i : Fin s, q i x * c i x)) :
    ∀ i : Fin s, IsDegLe 1 (q i) := by
  sorry

/-- Degree-3 Boolean affine × cubic collapse: under uniform contraction rank `≥ 2s + 2`,
any `IsDegLe 3` sum `∑ ℓ_i * c_i` (`ℓ_i ∈ IsDegLe 1`, `c_i ∈ IsDegLe 3`) forces each `ℓ_i`
to be constant on `E`. -/
theorem multiform_lin_mul_cubic_deg3_collapse {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {s : ℕ}
    (c ℓ : Fin s → E → ZMod 2) (hc : ∀ i, IsDegLe 3 (c i)) (hℓ : ∀ i, IsDegLe 1 (ℓ i))
    (hrk : ∀ a : Fin s → ZMod 2, a ≠ 0 → ∀ v : E, v ≠ 0 →
      2 * s + 2 ≤
        finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ i, a i • topFormOn 3 (c i) (hc i)) v).bilin))
    (hdeg3 : IsDegLe 3 (fun x => ∑ i : Fin s, ℓ i x * c i x)) :
    ∃ e : Fin s → ZMod 2, (∀ i x, ℓ i x = e i) ∧
      (∀ x, ∑ i : Fin s, ℓ i x * c i x = ∑ i : Fin s, e i * c i x) := by
  sorry

/-- Zero-cut Boolean cubic × cubic collapse to degree `≤ 3`: under uniform contraction rank
`≥ cubicKoszulRankBound s`, any `IsDegLe 3` sum `∑ c_i * d_i` of degree-`≤ 3` functions equals
`∑ coeff_i * c_i` identically on `E` for scalars `coeff_i` with `d_i = 0 → coeff_i = 0`. -/
theorem multiform_cubic_mul_cubic_deg3_zero_cut_collapse {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {s : ℕ}
    (c d : Fin s → E → ZMod 2) (hc : ∀ i, IsDegLe 3 (c i)) (hd : ∀ i, IsDegLe 3 (d i))
    (hrk : ∀ a : Fin s → ZMod 2, a ≠ 0 → ∀ v : E, v ≠ 0 →
      cubicKoszulRankBound s ≤
        finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ i, a i • topFormOn 3 (c i) (hc i)) v).bilin))
    (hdeg3 : IsDegLe 3 (fun x => ∑ i : Fin s, c i x * d i x)) :
    ∃ coeff : Fin s → ZMod 2,
      (∀ x : E, ∑ i : Fin s, c i x * d i x = ∑ i : Fin s, coeff i * c i x) ∧
      (∀ i : Fin s, d i = 0 → coeff i = 0) := by
  sorry

/-- Hybrid `(1, 3) + (2, 2)` degree-4 decoupling: if `min_rank(ω) ≥ 4 s₂ + 2 s₆ + 2`, every nonzero
combination of `τ` has uniform contraction rank `≥ 2 s₂ + 2 s₆ + 2`, and
`∑ i, ω_i ∧ η_i + ∑ a, linToAlt1 (L a) ∧ τ_a = 0`, then `∀ a, L a = 0`. -/
theorem hybrid_lin_cubic_plus_quad_quad_decoupling {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [FiniteDimensional (ZMod 2) W] {s₂ s₆ : ℕ}
    (ω : Fin s₂ → Alt2FormOn W) (η : Fin s₂ → AltFormOn W 2)
    (L : Fin s₆ → W →ₗ[ZMod 2] ZMod 2) (τ : Fin s₆ → AltFormOn W 3)
    (hrk_ω : ∀ b : Fin s₂ → ZMod 2, b ≠ 0 →
      4 * s₂ + 2 * s₆ + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i, b i • (ω i).bilin)))
    (hrk_τ : ∀ a : Fin s₆ → ZMod 2, a ≠ 0 → ∀ v : W, v ≠ 0 →
      2 * s₂ + 2 * s₆ + 2 ≤ finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ r, a r • τ r) v).bilin))
    (hsyz : ∑ i : Fin s₂, wedgeAlt (alt2ToAltForm (ω i)) (η i) +
            ∑ a : Fin s₆, wedgeAlt (linToAlt1 (L a)) (τ a) = 0) :
    ∀ a : Fin s₆, L a = 0 := by
  sorry

/-- Hybrid Boolean degree-6 `(3, 3)` and degree-4 `(2, 2)` simultaneous collapse on `W`:
decouples a degree-`≤ 3` sum `(∑ q_i * p_i) + (∑ c_a * d_a)` into a support-preserving scalar
combination `∑ coeff_a * c_a` and an affine-weighted sum `∑ (L_i + e_i) * q_i`. -/
theorem hybrid_deg6_cubic_and_deg4_quad_collapse {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [FiniteDimensional (ZMod 2) W] {s₂ s₆ : ℕ}
    (q : Fin s₂ → W → ZMod 2) (hq : ∀ i, IsDegLe 2 (q i))
    (ω : Fin s₂ → Alt2FormOn W) (hω : ∀ i x y, (ω i).bilin x y = polarForm (q i) x y)
    (c : Fin s₆ → W → ZMod 2) (hc : ∀ a, IsDegLe 3 (c a))
    (hrk_ω : ∀ b : Fin s₂ → ZMod 2, b ≠ 0 →
      4 * s₂ + 2 * s₆ + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i, b i • (ω i).bilin)))
    (hrk_τ : ∀ a : Fin s₆ → ZMod 2, a ≠ 0 → ∀ v : W, v ≠ 0 →
      max (cubicKoszulRankBound s₆) (2 * s₂ + 2 * s₆ + 2) ≤
        finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ r, a r • topFormOn 3 (c r) (hc r)) v).bilin))
    (p : Fin s₂ → W → ZMod 2) (hp : ∀ i, IsDegLe 2 (p i))
    (d : Fin s₆ → W → ZMod 2) (hd : ∀ a, IsDegLe 3 (d a))
    (hdeg3 : IsDegLe 3 (fun x => (∑ i : Fin s₂, q i x * p i x) + ∑ a : Fin s₆, c a x * d a x)) :
    ∃ (coeff : Fin s₆ → ZMod 2) (L : Fin s₂ → W →ₗ[ZMod 2] ZMod 2) (e : Fin s₂ → ZMod 2),
      (∀ x : W, ∑ a : Fin s₆, c a x * d a x = ∑ a : Fin s₆, coeff a * c a x) ∧
      (∀ a : Fin s₆, d a = 0 → coeff a = 0) ∧
      (∀ x : W, ∑ i : Fin s₂, q i x * p i x = ∑ i : Fin s₂, (L i x + e i) * q i x) := by
  sorry

/-- Zero-cut `(3, 3)` circuit collapse to pure degree-`≤ 3`: every `IsDeg3OrHighRankCubicCubicProgram P`
collapses on all of `𝔽₂^N` to a pure `IsDegLe 3` program `P'` with `degQuotDim P' 2 ≤ degQuotDim P 2`
that re-expresses every globally `IsDegLe 3` affine wire combination of `P`. -/
theorem deg6_cubic_cubic_zero_cut_collapse_to_deg3 {N m : ℕ} (P : MCProgram N m)
    (h33 : IsDeg3OrHighRankCubicCubicProgram P) :
    ∃ P' : MCProgram N m,
      (∀ i : Fin (N + m), IsDegLe 3 (P'.wireZ2 i)) ∧
      (∀ i : Fin (N + m), (∀ x, P'.wireZ2 i x = P.wireZ2 i x) ∨ (∀ x, P'.wireZ2 i x = 0)) ∧
      degQuotDim P' 2 ≤ degQuotDim P 2 ∧
      (∀ (c₀ : ZMod 2) (α : Fin (N + m) → ZMod 2),
        IsDegLe 3 (fun x => c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x) →
        ∃ (c' : ZMod 2) (β : Fin (N + m) → ZMod 2),
          ∀ x, c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x = c' + ∑ j : Fin (N + m), β j * P'.wireZ2 j x) := by
  sorry

/-- Zero-cut degree-6 `(3, 3)` `MM_n` tensor-rank extraction bound. -/
theorem track42_deg6_cubic_cubic_mm {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n)) (hcomp : C.computes (f2MM n))
    (h33 : IsDeg3OrHighRankCubicCubicProgram C.program) :
    f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2)) ≤ 3150 * C.mcSize := by
  sorry

/-- Zero-cut degree-6 `(3, 3)` binary matrix squaring `f2MatSq n` tensor-rank extraction bound. -/
theorem track42_deg6_cubic_cubic_matsq_quarter_nsq {n : ℕ}
    (C : MCCircuit (n * n) (n * n)) (hcomp : C.computes (f2MatSq n))
    (h33 : IsDeg3OrHighRankCubicCubicProgram C.program) :
    f2MMTensorRank (n / 2 - Nat.sqrt (degQuotDim C.program 2)) ≤ 3150 * C.mcSize := by
  sorry

/-- Simultaneous hybrid `(2, 2) + (3, 3)` circuit collapse to pure degree-`≤ 3` on a subspace
`W₂ ≤ 𝔽₂^N` of codimension `≤ 3 t₂² + 2 t₂ t₆ + 2 t₂`, with `degQuotDimOn P' 2 W₂ ≤ degQuotDim P 2`. -/
theorem hybrid_deg6_cubic_and_deg4_collapse_to_deg3 {N m t₂ t₆ : ℕ}
    (P : MCProgram N m) (hhyb : IsDeg3OrHybridDeg4AndHighRankDeg6Program t₂ t₆ P) :
    ∃ (W₂ : Submodule (ZMod 2) (Fin N → ZMod 2)) (P' : MCProgram N m),
      N - finrank (ZMod 2) W₂ ≤ 3 * t₂ ^ 2 + 2 * t₂ * t₆ + 2 * t₂ ∧
      (∀ i : Fin (N + m), IsDegLe 3 (fun x : W₂ => P'.wireZ2 i x.1)) ∧
      (∀ i : Fin (N + m), (∀ x : W₂, P'.wireZ2 i x.1 = P.wireZ2 i x.1) ∨ (∀ x : W₂, P'.wireZ2 i x.1 = 0)) ∧
      degQuotDimOn P' 2 W₂ ≤ degQuotDim P 2 ∧
      (∀ (c₀ : ZMod 2) (α : Fin (N + m) → ZMod 2),
        IsDegLe 3 (fun x : Fin N → ZMod 2 => c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x) →
        ∃ (c' : ZMod 2) (β : Fin (N + m) → ZMod 2),
          ∀ x : W₂, c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1 = c' + ∑ j : Fin (N + m), β j * P'.wireZ2 j x.1) := by
  sorry

/-- Simultaneous hybrid `(2, 2) + (3, 3)` `MM_n` tensor-rank extraction bound. -/
theorem track42_hybrid_deg6_deg4_mm {n t₂ t₆ : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n)) (hcomp : C.computes (f2MM n))
    (hhyb : IsDeg3OrHybridDeg4AndHighRankDeg6Program t₂ t₆ C.program) :
    f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2 + (3 * t₂ ^ 2 + 2 * t₂ * t₆ + 2 * t₂))) ≤
      3150 * C.mcSize := by
  sorry

/-- Simultaneous hybrid `(2, 2) + (3, 3)` binary matrix squaring `f2MatSq n` tensor-rank extraction bound. -/
theorem track42_hybrid_deg6_deg4_matsq_quarter_nsq {n t₂ t₆ : ℕ}
    (C : MCCircuit (n * n) (n * n)) (hcomp : C.computes (f2MatSq n))
    (hhyb : IsDeg3OrHybridDeg4AndHighRankDeg6Program t₂ t₆ C.program) :
    f2MMTensorRank (n / 2 - Nat.sqrt (degQuotDim C.program 2 + (3 * t₂ ^ 2 + 2 * t₂ * t₆ + 2 * t₂))) ≤
      3150 * C.mcSize := by
  sorry

/-- Unbounded annihilation codimension for low-contraction-rank alternating 3-forms:
for every `m ≥ 1`, there exist `τ ∈ Λ³(𝔽₂^{3 + 3m})` and `v₀ ≠ 0` with `rank(ι_{v₀} τ) = 2`
such that `τ` does not vanish on any subspace `W ≤ 𝔽₂^{3 + 3m}` of codimension `< m`. -/
theorem low_contraction_rank_cubic_unbounded_kill_codim (m : ℕ) (hm : 1 ≤ m) :
    ∃ (τ : AltFormOn (Fin (3 + 3 * m) → ZMod 2) 3) (v₀ : Fin (3 + 3 * m) → ZMod 2),
      v₀ ≠ 0 ∧
      finrank (ZMod 2) (LinearMap.range (contractAlt3 τ v₀).bilin) = 2 ∧
      ∀ W : Submodule (ZMod 2) (Fin (3 + 3 * m) → ZMod 2),
        (3 + 3 * m) - finrank (ZMod 2) W < m →
        τ.compLinearMap W.subtype ≠ 0 := by
  sorry

/-! ### Zero-Hypothesis Master Capstone -/

/-- Zero-hypothesis master capstone combining single-form `m ≥ 7` rigidity and the exact
`N = 9 → 10` minimal dimension transition, all-`s` multi-form rigidity (`9 s² + 9 s + 2`) and
non-Koszul `6s` obstruction, zero-cut `(3, 3)` and hybrid `(2, 2) + (3, 3)` `MM_n` / `f2MatSq`
extraction bounds, and unbounded annihilation codimension for rank-`2` contractions. -/
theorem track42_master_capstone :
    (∀ m : ℕ, 7 ≤ m →
      ∃ τ : AltFormOn (Fin (3 * m) → ZMod 2) 3,
        (∀ v : Fin (3 * m) → ZMod 2, v ≠ 0 →
          finrank (ZMod 2) (LinearMap.range (contractAlt3 τ v).bilin) = 2 * m) ∧
        (∀ u : AltFormOn (Fin (3 * m) → ZMod 2) 3, wedgeAlt τ u = 0 → u = 0 ∨ u = τ) ∧
        finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt3 τ)) = 1) ∧
    ((∀ N : ℕ, 4 ≤ N → N ≤ 9 → ∀ τ : AltFormOn (Fin N → ZMod 2) 3, τ ≠ 0 →
        2 ≤ finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt3 τ))) ∧
      ∃ τ : AltFormOn (Fin 10 → ZMod 2) 3,
        τ ≠ 0 ∧
        (∀ u : AltFormOn (Fin 10 → ZMod 2) 3, wedgeAlt τ u = 0 → u = 0 ∨ u = τ) ∧
        finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt3 τ)) = 1) ∧
    (∀ (s : ℕ), 1 ≤ s →
      (∀ m : ℕ, 9 * s ^ 2 + 9 * s + 2 ≤ 2 * m →
        ∃ τ : Fin s → AltFormOn (Fin (3 * m) → ZMod 2) 3,
          (∀ c : Fin s → ZMod 2, c ≠ 0 → ∀ v : Fin (3 * m) → ZMod 2, v ≠ 0 →
            finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ i, c i • τ i) v).bilin) = 2 * m) ∧
          (∀ u : Fin s → AltFormOn (Fin (3 * m) → ZMod 2) 3, ∑ i, wedgeAlt (τ i) (u i) = 0 →
            ∃ c : Fin s → Fin s → ZMod 2, (∀ i j, c i j = c j i) ∧ ∀ i, u i = ∑ j, c i j • τ j) ∧
          finrank (ZMod 2) (LinearMap.ker (multiWedgeAlt3 τ)) = s * (s + 1) / 2) ∧
      (∃ (τ u : Fin s → AltFormOn (Fin (9 * s) → ZMod 2) 3),
        (∀ c : Fin s → ZMod 2, c ≠ 0 → ∀ v : Fin (9 * s) → ZMod 2, v ≠ 0 →
          finrank (ZMod 2) (LinearMap.range (contractAlt3 (∑ i, c i • τ i) v).bilin) = 6 * s) ∧
        ∑ i : Fin s, wedgeAlt (τ i) (u i) = 0 ∧
        ¬ ∃ c : Fin s → Fin s → ZMod 2, ∀ i : Fin s, u i = ∑ j : Fin s, c i j • τ j)) ∧
    (∀ (n : ℕ) (C : MCCircuit (n * n + n * n) (n * n)),
      C.computes (f2MM n) → IsDeg3OrHighRankCubicCubicProgram C.program →
      f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2)) ≤ 3150 * C.mcSize) ∧
    (∀ (n : ℕ) (C : MCCircuit (n * n) (n * n)),
      C.computes (f2MatSq n) → IsDeg3OrHighRankCubicCubicProgram C.program →
      f2MMTensorRank (n / 2 - Nat.sqrt (degQuotDim C.program 2)) ≤ 3150 * C.mcSize) ∧
    (∀ (n t₂ t₆ : ℕ) (C : MCCircuit (n * n + n * n) (n * n)),
      C.computes (f2MM n) → IsDeg3OrHybridDeg4AndHighRankDeg6Program t₂ t₆ C.program →
      f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2 + (3 * t₂ ^ 2 + 2 * t₂ * t₆ + 2 * t₂))) ≤
        3150 * C.mcSize) ∧
    (∀ (n t₂ t₆ : ℕ) (C : MCCircuit (n * n) (n * n)),
      C.computes (f2MatSq n) → IsDeg3OrHybridDeg4AndHighRankDeg6Program t₂ t₆ C.program →
      f2MMTensorRank (n / 2 - Nat.sqrt (degQuotDim C.program 2 + (3 * t₂ ^ 2 + 2 * t₂ * t₆ + 2 * t₂))) ≤
        3150 * C.mcSize) ∧
    (∀ m : ℕ, 1 ≤ m →
      ∃ (τ : AltFormOn (Fin (3 + 3 * m) → ZMod 2) 3) (v₀ : Fin (3 + 3 * m) → ZMod 2),
        v₀ ≠ 0 ∧
        finrank (ZMod 2) (LinearMap.range (contractAlt3 τ v₀).bilin) = 2 ∧
        ∀ W : Submodule (ZMod 2) (Fin (3 + 3 * m) → ZMod 2),
          (3 + 3 * m) - finrank (ZMod 2) W < m →
          τ.compLinearMap W.subtype ≠ 0) := by
  sorry

end MultiformCubicKoszul
