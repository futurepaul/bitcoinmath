module

public import PolarizedMMSharp.Compression

/-!
# Direct Square `𝔽₂` Boolean-Circuit Tensor-Rank Bridge

Section 5 of the standalone `PolarizedMMSharp` formalization:
- Pure-`ℤ` Walsh squaring and alternating rank-`≤ 2` polar-form decomposition for semantic
  degree-`≤ 2` `MCProgram`s (`deg2_product_polarForm_step`, `deg2_program_polarForm_span`).
- Subspace pullback and direct square `𝔽₂` circuit tensor-rank bounds
  (`track19_subspace_deg2_sharp_square_tensor_rank_le`, `track19_subspace_deg2_sharp_linear_scale`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PolarizedMMSharp.Proofs

open scoped BigOperators Matrix
open Module Submodule

/-! ## Section 5: `[HEADLINE CIRCUIT BRIDGE]` `𝔽₂` Subspace-to-Tensor-Rank Bridge Up to `h < n²` -/

section F2CircuitBridge

/-- Over `𝔽₂`, any alternating bilinear form `B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2` whose range
has `finrank ≤ 2` splits as `L₁ x * L₂ y + L₂ x * L₁ y`. -/
lemma alternating_rank_le_two_decomp {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E]
    (B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2)
    (halt : ∀ v : E, B v v = 0)
    (hrk : finrank (ZMod 2) (LinearMap.range B) ≤ 2) :
    ∃ L₁ L₂ : E →ₗ[ZMod 2] ZMod 2,
      ∀ x y : E, B x y = L₁ x * L₂ y + L₂ x * L₁ y := by
  have hsymm : ∀ x y : E, B x y = B y x := by
    intro x y
    have h0 := halt (x + y)
    simp only [map_add, LinearMap.add_apply, halt x, halt y, zero_add, add_zero] at h0
    have h2 : ∀ z : ZMod 2, z + z = 0 := by intro z; fin_cases z <;> rfl
    calc B x y = B x y + (B y x + B y x) := by rw [h2, add_zero]
      _ = (B y x + B x y) + B y x := by ring
      _ = B y x := by rw [h0, zero_add]
  by_cases h0 : ∀ x y : E, B x y = 0
  · exact ⟨0, 0, fun x y => by simp [h0 x y]⟩
  · push Not at h0
    obtain ⟨e₁, e₂, hne⟩ := h0
    have h1 : B e₁ e₂ = 1 := by
      have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z => by
        fin_cases z
        · exact Or.inl rfl
        · exact Or.inr rfl
      exact (hz2 (B e₁ e₂)).resolve_left hne
    have h21 : B e₂ e₁ = 1 := by rw [hsymm, h1]
    let S : Submodule (ZMod 2) (E →ₗ[ZMod 2] ZMod 2) := Submodule.span (ZMod 2) {B e₁, B e₂}
    have hS_le : S ≤ LinearMap.range B := by
      refine Submodule.span_le.mpr ?_
      intro φ hφ
      rcases hφ with rfl | rfl
      · exact ⟨e₁, rfl⟩
      · exact ⟨e₂, rfl⟩
    have hS_dim : finrank (ZMod 2) S = 2 := by
      have hind : LinearIndependent (ZMod 2) (![B e₁, B e₂] : Fin 2 → (E →ₗ[ZMod 2] ZMod 2)) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hge₁ := LinearMap.congr_fun hg e₁
        have hge₂ := LinearMap.congr_fun hg e₂
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply,
          halt e₁, halt e₂, h1, h21, mul_zero, mul_one, zero_add, add_zero] at hge₁ hge₂
        intro i; fin_cases i
        · exact hge₂
        · exact hge₁
      have hsp : Submodule.span (ZMod 2) (Set.range (![B e₁, B e₂] : Fin 2 → (E →ₗ[ZMod 2] ZMod 2))) = S := by
        congr 1; ext φ
        simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      rw [← hsp, finrank_span_eq_card hind, Fintype.card_fin]
    have hS_eq : S = LinearMap.range B :=
      Submodule.eq_of_le_of_finrank_eq hS_le (le_antisymm (Submodule.finrank_mono hS_le) (by omega))
    refine ⟨B e₂, B e₁, fun x y => ?_⟩
    have hmem : B x ∈ S := hS_eq.symm ▸ ⟨x, rfl⟩
    rw [Submodule.mem_span_pair] at hmem
    obtain ⟨a, b, hab⟩ := hmem
    have ha : a = B x e₂ := by
      have h := LinearMap.congr_fun hab e₂
      simp [halt e₂, h1] at h
      exact h
    have hb : b = B x e₁ := by
      have h := LinearMap.congr_fun hab e₁
      simp [halt e₁, h21] at h
      exact h
    have hy := LinearMap.congr_fun hab y
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, ha, hb] at hy
    rw [← hy, hsymm x e₂, hsymm x e₁]

lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> rfl
lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := rfl
lemma boolToZ2_z2ToBool (z : ZMod 2) : boolToZ2 (z2ToBool z) = z := by fin_cases z <;> rfl
lemma z2ToBool_boolToZ2 (b : Bool) : z2ToBool (boolToZ2 b) = b := by cases b <;> rfl
lemma boolToZ2_and (a b : Bool) : boolToZ2 (a && b) = boolToZ2 a * boolToZ2 b := by
  cases a <;> cases b <;> rfl
lemma boolToZ2_xor (a b : Bool) : boolToZ2 (xor a b) = boolToZ2 a + boolToZ2 b := by
  cases a <;> cases b <;> rfl

def z2Sign (x : ZMod 2) : ℤ := if x = 0 then 1 else -1
lemma z2Sign_zero : z2Sign 0 = 1 := rfl
lemma z2Sign_one : z2Sign 1 = -1 := rfl
lemma z2Sign_add (a b : ZMod 2) : z2Sign (a + b) = z2Sign a * z2Sign b := by
  fin_cases a <;> fin_cases b <;> rfl

lemma sum_z2Sign_linear_eq_zero {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (L : E →ₗ[ZMod 2] ZMod 2) (hL : L ≠ 0) :
    ∑ x : E, z2Sign (L x) = 0 := by
  have hex : ∃ v : E, L v = 1 := by
    by_contra h; push Not at h
    apply hL; ext x
    rcases zmod2_eq_zero_or_one (L x) with hx | hx
    · exact hx
    · exact absurd hx (h x)
  obtain ⟨v, hv⟩ := hex
  have hshift : ∑ x : E, z2Sign (L x) = -(∑ x : E, z2Sign (L x)) := by
    calc ∑ x : E, z2Sign (L x)
        = ∑ x : E, z2Sign (L (x + v)) :=
            (Fintype.sum_equiv (Equiv.addRight v) _ _ (fun _ => rfl)).symm
      _ = ∑ x : E, (-1 : ℤ) * z2Sign (L x) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [map_add, hv, z2Sign_add, z2Sign_one]; ring
      _ = -(∑ x : E, z2Sign (L x)) := by rw [← Finset.mul_sum]; ring
  omega

lemma foldl_xor_eq_sum {k : ℕ} (g : Fin k → Bool) :
    ∀ (l : List (Fin k)) (init : Bool),
      boolToZ2 (l.foldl (fun acc r => xor acc (g r)) init) =
        boolToZ2 init + (l.map fun r => boolToZ2 (g r)).sum := by
  intro l; induction l with
  | nil => intro init; simp
  | cons a t ih =>
      intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, boolToZ2_xor, add_assoc]

def packMatRectPair (p k q : ℕ) :
    (Matrix (Fin p) (Fin k) (ZMod 2) × Matrix (Fin k) (Fin q) (ZMod 2)) ≃ₗ[ZMod 2]
      (Fin (p * k + k * q) → ZMod 2) where
  toFun AB idx :=
    if h : idx.1 < p * k then
      matRectFlattenEquivK (ZMod 2) p k AB.1 ⟨idx.1, h⟩
    else
      matRectFlattenEquivK (ZMod 2) k q AB.2 ⟨idx.1 - p * k, by omega⟩
  invFun z :=
    ((matRectFlattenEquivK (ZMod 2) p k).symm (fun i => z (Fin.castAdd (k * q) i)),
     (matRectFlattenEquivK (ZMod 2) k q).symm (fun j => z (Fin.natAdd (p * k) j)))
  map_add' _ _ := by funext idx; by_cases h : idx.1 < p * k <;> simp [h]
  map_smul' _ _ := by funext idx; by_cases h : idx.1 < p * k <;> simp [h]
  left_inv AB := by
    apply Prod.ext
    · ext i j; dsimp only
      rw [matRectFlattenEquivK_symm_apply]
      have hlt : (Fin.castAdd (k * q) (matRectIdx i j)).1 < p * k := (matRectIdx i j).isLt
      simp only [hlt, ↓reduceDIte]
      exact matRectFlattenEquivK_apply AB.1 i j
    · ext i j; dsimp only
      rw [matRectFlattenEquivK_symm_apply]
      have hge : ¬ (p * k + (matRectIdx i j).1 < p * k) := by omega
      simp only [Fin.val_natAdd, hge, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
      exact matRectFlattenEquivK_apply AB.2 i j
  right_inv z := by
    funext idx
    by_cases h : idx.1 < p * k
    · simp only [h, ↓reduceDIte]
      have h1 := congrFun ((matRectFlattenEquivK (ZMod 2) p k).apply_symm_apply
        (fun i => z (Fin.castAdd (k * q) i))) ⟨idx.1, h⟩
      rw [h1]; exact congrArg z (Fin.ext rfl)
    · simp only [h, ↓reduceDIte]
      have h1 := congrFun ((matRectFlattenEquivK (ZMod 2) k q).apply_symm_apply
        (fun j => z (Fin.natAdd (p * k) j))) ⟨idx.1 - p * k, by omega⟩
      rw [h1]; exact congrArg z (Fin.ext (by simp; omega))

def packMatPair (n : ℕ) :
    (Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) ≃ₗ[ZMod 2]
      (Fin (n * n + n * n) → ZMod 2) :=
  packMatRectPair n n n

lemma packMatRectPair_symm_single_left {p k q : ℕ} (a : Fin p) (b : Fin k) :
    (packMatRectPair p k q).symm (Pi.single (Fin.castAdd (k * q) (matRectIdx a b)) 1) =
      (Matrix.single a b 1, 0) := by
  apply Prod.ext
  · ext i j
    change (matRectFlattenEquivK (ZMod 2) p k).symm _ i j = _
    rw [matRectFlattenEquivK_symm_apply]
    simp only [Pi.single_apply, Matrix.single, Matrix.of_apply]
    by_cases h : a = i ∧ b = j
    · rcases h with ⟨rfl, rfl⟩; simp
    · have hne : Fin.castAdd (k * q) (matRectIdx i j) ≠ Fin.castAdd (k * q) (matRectIdx a b) := by
        intro heq
        have h1 : matRectIdx i j = matRectIdx a b := Fin.ext (by simpa using congrArg Fin.val heq)
        have h2 := (matRectIdxEquiv p k).injective h1
        exact h ⟨(congrArg Prod.fst h2).symm, (congrArg Prod.snd h2).symm⟩
      simp [h, hne]
  · ext i j
    change (matRectFlattenEquivK (ZMod 2) k q).symm _ i j = 0
    rw [matRectFlattenEquivK_symm_apply]
    have hne : Fin.natAdd (p * k) (matRectIdx i j) ≠ Fin.castAdd (k * q) (matRectIdx a b) := by
      intro heq
      have h1 := congrArg Fin.val heq
      simp only [Fin.val_natAdd, Fin.val_castAdd] at h1
      have := (matRectIdx a b).isLt
      omega
    simp [hne]

lemma packMatRectPair_symm_single_right {p k q : ℕ} (c : Fin k) (d : Fin q) :
    (packMatRectPair p k q).symm (Pi.single (Fin.natAdd (p * k) (matRectIdx c d)) 1) =
      (0, Matrix.single c d 1) := by
  apply Prod.ext
  · ext i j
    change (matRectFlattenEquivK (ZMod 2) p k).symm _ i j = 0
    rw [matRectFlattenEquivK_symm_apply]
    have hne : Fin.castAdd (k * q) (matRectIdx i j) ≠ Fin.natAdd (p * k) (matRectIdx c d) := by
      intro heq
      have h1 := congrArg Fin.val heq
      simp only [Fin.val_natAdd, Fin.val_castAdd] at h1
      have := (matRectIdx i j).isLt
      omega
    simp [hne]
  · ext i j
    change (matRectFlattenEquivK (ZMod 2) k q).symm _ i j = _
    rw [matRectFlattenEquivK_symm_apply]
    simp only [Pi.single_apply, Matrix.single, Matrix.of_apply]
    by_cases h : c = i ∧ d = j
    · rcases h with ⟨rfl, rfl⟩; simp
    · have hne : Fin.natAdd (p * k) (matRectIdx i j) ≠ Fin.natAdd (p * k) (matRectIdx c d) := by
        intro heq
        have h1 : matRectIdx i j = matRectIdx c d := Fin.ext (by
          have := congrArg Fin.val heq; simp at this; exact this)
        have h2 := (matRectIdxEquiv k q).injective h1
        exact h ⟨(congrArg Prod.fst h2).symm, (congrArg Prod.snd h2).symm⟩
      simp [h, hne]

lemma boolToZ2_f2MM_packMatPair {n : ℕ} (A B : Matrix (Fin n) (Fin n) (ZMod 2)) (i j : Fin n) :
    boolToZ2 (f2MM n (fun k => z2ToBool (packMatPair n (A, B) k)) (matIdx i j)) = (A * B) i j := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  unfold f2MM f2MMRect
  simp only [hn, ↓reduceDIte]
  have hval : (matIdx i j).1 = i.1 * n + j.1 := matRectIdx_val i j
  have hdiv : (matIdx i j).1 / n = i.1 := by
    rw [hval, mul_comm i.1 n, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, add_zero]
  have hmod : (matIdx i j).1 % n = j.1 := by
    rw [hval, mul_comm i.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  rw [foldl_xor_eq_sum]
  have hf0 : boolToZ2 false = 0 := rfl
  rw [hf0, zero_add, ← Fin.sum_univ_def, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [boolToZ2_and, boolToZ2_z2ToBool, boolToZ2_z2ToBool]
  congr 1
  · have hidx : (⟨(matIdx i j).1 / n * n + r.1, by
        rw [hdiv]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.isLt (i.1 * n))
          (Nat.succ_mul i.1 n ▸ Nat.mul_le_mul_right n (Nat.succ_le_of_lt i.isLt))⟩ : Fin (n * n)) =
        matRectIdx i r := Fin.ext (by simp [hdiv, matRectIdx_val])
    have hlt : (Fin.castAdd (n * n) (matRectIdx i r)).1 < n * n := (matRectIdx i r).isLt
    change packMatPair n (A, B) (Fin.castAdd (n * n) _) = A i r
    rw [hidx]
    change (if h : (Fin.castAdd (n * n) (matRectIdx i r)).1 < n * n then
      matRectFlattenEquivK (ZMod 2) n n A ⟨(Fin.castAdd (n * n) (matRectIdx i r)).1, h⟩ else _) = A i r
    simp only [hlt, ↓reduceDIte]
    exact matRectFlattenEquivK_apply A i r
  · have hidx : (⟨r.1 * n + (matIdx i j).1 % n, by
        rw [hmod]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt (r.1 * n))
          (Nat.succ_mul r.1 n ▸ Nat.mul_le_mul_right n (Nat.succ_le_of_lt r.isLt))⟩ : Fin (n * n)) =
        matRectIdx r j := Fin.ext (by simp [hmod, matRectIdx_val])
    have hge : ¬ (n * n + (matRectIdx r j).1 < n * n) := by omega
    change packMatPair n (A, B) (Fin.natAdd (n * n) _) = B r j
    rw [hidx]
    change (if h : (Fin.natAdd (n * n) (matRectIdx r j)).1 < n * n then _ else
      matRectFlattenEquivK (ZMod 2) n n B ⟨(Fin.natAdd (n * n) (matRectIdx r j)).1 - n * n, by omega⟩) = B r j
    simp only [Fin.val_natAdd, hge, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
    exact matRectFlattenEquivK_apply B r j

def IsDegLeProgram {n g : ℕ} (d : ℕ) (P : MCProgram n g) : Prop :=
  ∀ i : Fin (n + g), IsDegLe d (P.wireZ2 i)

def polarForm {E : Type*} [AddCommGroup E] (f : E → ZMod 2) (x y : E) : ZMod 2 :=
  f (x + y) + f x + f y + f 0

lemma f2Deriv_const {E : Type*} [AddCommGroup E] (a : E) (c : ZMod 2) :
    f2Deriv a (fun _ => c) = 0 := by funext x; exact zmod2_add_self c

lemma f2Deriv_add {E : Type*} [AddCommGroup E] (a : E) (f g : E → ZMod 2) :
    f2Deriv a (f + g) = f2Deriv a f + f2Deriv a g := by funext x; simp [f2Deriv]; ring

lemma f2Deriv_smul {E : Type*} [AddCommGroup E] (a : E) (c : ZMod 2) (f : E → ZMod 2) :
    f2Deriv a (fun x => c * f x) = fun x => c * f2Deriv a f x := by funext x; simp [f2Deriv, mul_add]

lemma f2DerivIter_add {E : Type*} [AddCommGroup E] :
    ∀ {k : ℕ} (dirs : Fin k → E) (f g : E → ZMod 2),
      f2DerivIter dirs (f + g) = f2DerivIter dirs f + f2DerivIter dirs g
  | 0, _, _, _ => rfl
  | _ + 1, dirs, f, g => by simp [f2DerivIter, f2DerivIter_add, f2Deriv_add]

lemma f2DerivIter_smul {E : Type*} [AddCommGroup E] :
    ∀ {k : ℕ} (dirs : Fin k → E) (c : ZMod 2) (f : E → ZMod 2),
      f2DerivIter dirs (fun x => c * f x) = fun x => c * f2DerivIter dirs f x
  | 0, _, _, _ => rfl
  | _ + 1, dirs, c, f => by simp [f2DerivIter, f2DerivIter_smul, f2Deriv_smul]

lemma f2DerivIter_comp_linear {E E' : Type*} [AddCommGroup E] [AddCommGroup E']
    [Module (ZMod 2) E] [Module (ZMod 2) E'] (Φ : E →ₗ[ZMod 2] E') :
    ∀ {k : ℕ} (dirs : Fin k → E) (f : E' → ZMod 2) (x : E),
      f2DerivIter dirs (fun z => f (Φ z)) x = f2DerivIter (fun i => Φ (dirs i)) f (Φ x)
  | 0, _, _, _ => rfl
  | _ + 1, dirs, f, x => by
      simp only [f2DerivIter, f2Deriv]
      rw [f2DerivIter_comp_linear Φ, f2DerivIter_comp_linear Φ, map_add]

lemma isDegLe_const {E : Type*} [AddCommGroup E] (d : ℕ) (c : ZMod 2) :
    IsDegLe d (fun _ : E => c) := by
  induction d with
  | zero => intro dirs x; simp [f2DerivIter, f2Deriv, zmod2_add_self]
  | succ d ih =>
      intro dirs x
      have h0 : f2DerivIter (fun i : Fin (d + 1) => dirs i.succ) (fun _ : E => c) = 0 :=
        funext fun y => ih (fun i => dirs i.succ) y
      change f2Deriv (dirs 0) (f2DerivIter (fun i : Fin (d + 1) => dirs i.succ) (fun _ : E => c)) x = 0
      rw [h0]; simp [f2Deriv]

lemma isDegLe_add {E : Type*} [AddCommGroup E] {d : ℕ} {f g : E → ZMod 2}
    (hf : IsDegLe d f) (hg : IsDegLe d g) : IsDegLe d (f + g) := fun dirs x => by
  rw [f2DerivIter_add, Pi.add_apply, hf dirs x, hg dirs x, add_zero]

lemma isDegLe_smul {E : Type*} [AddCommGroup E] {d : ℕ} (c : ZMod 2) {f : E → ZMod 2}
    (hf : IsDegLe d f) : IsDegLe d (fun x => c * f x) := fun dirs x => by
  rw [f2DerivIter_smul]; dsimp only; rw [hf dirs x, mul_zero]

lemma isDegLe_sum {E ι : Type*} [AddCommGroup E] {d : ℕ} (s : Finset ι)
    (F : ι → E → ZMod 2) (hF : ∀ i ∈ s, IsDegLe d (F i)) :
    IsDegLe d (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isDegLe_const d (0 : ZMod 2)
  | @insert a t ha ih =>
      have hfun : (fun x => ∑ i ∈ insert a t, F i x) = F a + (fun x => ∑ i ∈ t, F i x) := by
        funext x; simp [Finset.sum_insert ha]
      rw [hfun]
      exact isDegLe_add (hF a (Finset.mem_insert_self a t))
        (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

lemma isDegLe_comp_linear {E E' : Type*} [AddCommGroup E] [AddCommGroup E']
    [Module (ZMod 2) E] [Module (ZMod 2) E'] {d : ℕ}
    (Φ : E →ₗ[ZMod 2] E') {f : E' → ZMod 2} (hf : IsDegLe d f) :
    IsDegLe d (fun z => f (Φ z)) := fun dirs x => by
  rw [f2DerivIter_comp_linear]; exact hf _ _

lemma isDegLe_linear {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (L : E →ₗ[ZMod 2] ZMod 2) : IsDegLe 2 (fun x => L x) := fun dirs x => by
  have h1 : f2Deriv (dirs 2) (fun z => L z) = fun _ => L (dirs 2) := by
    funext z; simp [f2Deriv, map_add]
    calc L z + L (dirs 2) + L z = (L z + L z) + L (dirs 2) := by ring
      _ = L (dirs 2) := by rw [zmod2_add_self, zero_add]
  change f2Deriv (dirs 0) (f2Deriv (dirs 1) (f2Deriv (dirs 2) (fun z => L z))) x = 0
  rw [h1, f2Deriv_const]; simp [f2Deriv]

lemma polarForm_const {E : Type*} [AddCommGroup E] (c : ZMod 2) (x y : E) :
    polarForm (fun _ => c) x y = 0 := by
  unfold polarForm
  calc c + c + c + c = (c + c) + (c + c) := by ring
    _ = 0 := by rw [zmod2_add_self]

lemma polarForm_linear {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (L : E →ₗ[ZMod 2] ZMod 2) (x y : E) : polarForm (fun z => L z) x y = 0 := by
  unfold polarForm; dsimp only; rw [map_add, map_zero, add_zero]
  calc L x + L y + L x + L y = (L x + L x) + (L y + L y) := by ring
    _ = 0 := by rw [zmod2_add_self, zmod2_add_self, add_zero]

lemma polarForm_add_fn {E : Type*} [AddCommGroup E] (f g : E → ZMod 2) (x y : E) :
    polarForm (f + g) x y = polarForm f x y + polarForm g x y := by
  simp only [polarForm, Pi.add_apply]; ring

lemma polarForm_smul_fn {E : Type*} [AddCommGroup E] (c : ZMod 2) (f : E → ZMod 2) (x y : E) :
    polarForm (fun z => c * f z) x y = c * polarForm f x y := by
  simp only [polarForm]; ring

lemma polarForm_sum_fn {E ι : Type*} [AddCommGroup E] (s : Finset ι)
    (F : ι → E → ZMod 2) (x y : E) :
    polarForm (fun z => ∑ i ∈ s, F i z) x y = ∑ i ∈ s, polarForm (F i) x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polarForm_const (0 : ZMod 2) x y
  | @insert a t ha ih =>
      have hfun : (fun z => ∑ i ∈ insert a t, F i z) = F a + (fun z => ∑ i ∈ t, F i z) := by
        funext z; simp [Finset.sum_insert ha]
      rw [hfun, polarForm_add_fn, ih, Finset.sum_insert ha]

lemma polarForm_self {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : E → ZMod 2) (x : E) : polarForm f x x = 0 := by
  unfold polarForm
  have h2 : x + x = 0 := by
    calc x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by simp
      _ = ((1 : ZMod 2) + 1) • x := (add_smul _ _ _).symm
      _ = 0 := by rw [zmod2_one_add_one, zero_smul]
  rw [h2]
  calc f 0 + f x + f x + f 0 = (f 0 + f 0) + (f x + f x) := by ring
    _ = 0 := by rw [zmod2_add_self, zmod2_add_self, add_zero]

lemma polarForm_symm {E : Type*} [AddCommGroup E] (f : E → ZMod 2) (x y : E) :
    polarForm f x y = polarForm f y x := by
  unfold polarForm; rw [add_comm x y]; ring

lemma polarForm_bilinear {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {f : E → ZMod 2} (hf : IsDegLe 2 f) :
    ∃ B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2, ∀ x y : E, B x y = polarForm f x y := by
  have hadd_left : ∀ x₁ x₂ y : E, polarForm f (x₁ + x₂) y = polarForm f x₁ y + polarForm f x₂ y := by
    intro x₁ x₂ y
    have h0 := hf ![x₁, x₂, y] 0
    change f2Deriv x₁ (f2Deriv x₂ (f2Deriv y f)) 0 = 0 at h0
    simp only [f2Deriv, zero_add] at h0
    have hsum : polarForm f (x₁ + x₂) y + polarForm f x₁ y + polarForm f x₂ y = 0 := by
      unfold polarForm
      have hcomm1 : x₁ + x₂ + y = x₁ + (x₂ + y) := add_assoc _ _ _
      rw [hcomm1]
      have h0' : f (x₁ + x₂ + y) + f (x₁ + x₂) + f (x₁ + y) + f x₁ +
          f (x₂ + y) + f x₂ + f y + f 0 = 0 := by
        simpa [add_assoc, add_comm, add_left_comm] using h0
      rw [hcomm1] at h0'
      calc f (x₁ + (x₂ + y)) + f (x₁ + x₂) + f y + f 0 +
            (f (x₁ + y) + f x₁ + f y + f 0) + (f (x₂ + y) + f x₂ + f y + f 0)
          = (f (x₁ + (x₂ + y)) + f (x₁ + x₂) + f (x₁ + y) + f x₁ +
              f (x₂ + y) + f x₂ + f y + f 0) + (f y + f y) + (f 0 + f 0) := by ring
        _ = 0 := by rw [h0', zmod2_add_self, add_zero, zmod2_add_self, add_zero]
    calc polarForm f (x₁ + x₂) y
        = (polarForm f (x₁ + x₂) y + polarForm f x₁ y + polarForm f x₂ y) +
            (polarForm f x₁ y + polarForm f x₂ y) := by
          calc polarForm f (x₁ + x₂) y
              = polarForm f (x₁ + x₂) y + (polarForm f x₁ y + polarForm f x₁ y) +
                  (polarForm f x₂ y + polarForm f x₂ y) := by
                rw [zmod2_add_self, add_zero, zmod2_add_self, add_zero]
            _ = _ := by ring
      _ = polarForm f x₁ y + polarForm f x₂ y := by rw [hsum, zero_add]
  have hadd_right : ∀ x y₁ y₂ : E, polarForm f x (y₁ + y₂) = polarForm f x y₁ + polarForm f x y₂ := by
    intro x y₁ y₂
    rw [polarForm_symm f x (y₁ + y₂), hadd_left, polarForm_symm f y₁ x, polarForm_symm f y₂ x]
  have hzero_left : ∀ y : E, polarForm f 0 y = 0 := fun y => by
    unfold polarForm; rw [zero_add]
    calc f y + f 0 + f y + f 0 = (f y + f y) + (f 0 + f 0) := by ring
      _ = 0 := by rw [zmod2_add_self, zmod2_add_self, add_zero]
  have hzero_right : ∀ x : E, polarForm f x 0 = 0 := fun x => by
    rw [polarForm_symm]; exact hzero_left x
  refine ⟨{
    toFun := fun x =>
      { toFun := fun y => polarForm f x y
        map_add' := hadd_right x
        map_smul' := fun c y => by
          rcases zmod2_eq_zero_or_one c with rfl | rfl
          · simp [hzero_right]
          · simp }
    map_add' := fun x₁ x₂ => by ext y; exact hadd_left x₁ x₂ y
    map_smul' := fun c x => by
      ext y
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · simp [hzero_left]
      · simp }, fun _ _ => rfl⟩

lemma walsh_sq_le_card_ker {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    {q : E → ZMod 2}
    (B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) (hB : ∀ x y, B x y = polarForm q x y)
    (Sker : Finset E) (hSker : ∀ y : E, y ∈ Sker ↔ B y = 0) :
    (∑ x : E, z2Sign (q x)) ^ 2 ≤ (Fintype.card E : ℤ) * (Sker.card : ℤ) := by
  classical
  have hsq : (∑ x : E, z2Sign (q x)) ^ 2 =
      ∑ y : E, z2Sign (q y + q 0) * ∑ x : E, z2Sign (B y x) := by
    rw [sq, Finset.sum_mul]
    calc ∑ x : E, z2Sign (q x) * ∑ y : E, z2Sign (q y)
        = ∑ x : E, ∑ y : E, z2Sign (q x) * z2Sign (q (x + y)) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            exact (Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)).symm
      _ = ∑ y : E, ∑ x : E, z2Sign (q x) * z2Sign (q (x + y)) := Finset.sum_comm
      _ = ∑ y : E, z2Sign (q y + q 0) * ∑ x : E, z2Sign (B y x) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← z2Sign_add, ← z2Sign_add, hB y x]
            unfold polarForm
            have hcomm : y + x = x + y := add_comm y x
            rw [hcomm]
            have heq : q y + q 0 + (q (x + y) + q y + q x + q 0) = q x + q (x + y) := by
              calc q y + q 0 + (q (x + y) + q y + q x + q 0)
                  = (q y + q y) + (q 0 + q 0) + (q x + q (x + y)) := by ring
                _ = q x + q (x + y) := by rw [zmod2_add_self, zmod2_add_self, add_zero, zero_add]
            rw [heq]
  rw [hsq]
  have hterm : ∀ y : E, z2Sign (q y + q 0) * ∑ x : E, z2Sign (B y x) ≤
      if y ∈ Sker then (Fintype.card E : ℤ) else 0 := by
    intro y
    by_cases hy : y ∈ Sker
    · have hBy : B y = 0 := (hSker y).mp hy
      simp only [hy, ↓reduceIte, hBy, LinearMap.zero_apply, z2Sign_zero, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one]
      have hle1 : z2Sign (q y + q 0) ≤ 1 := by unfold z2Sign; split_ifs <;> omega
      have hnn : (0 : ℤ) ≤ (Fintype.card E : ℤ) := Int.natCast_nonneg _
      nlinarith
    · have hBy : B y ≠ 0 := fun h0 => hy ((hSker y).mpr h0)
      simp only [hy, ↓reduceIte]
      rw [sum_z2Sign_linear_eq_zero (B y) hBy, mul_zero]
  calc ∑ y : E, z2Sign (q y + q 0) * ∑ x : E, z2Sign (B y x)
      ≤ ∑ y : E, if y ∈ Sker then (Fintype.card E : ℤ) else 0 :=
        Finset.sum_le_sum fun y _ => hterm y
    _ = (Sker.card : ℤ) * (Fintype.card E : ℤ) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        have hf : Finset.univ.filter (fun y : E => y ∈ Sker) = Sker := by ext y; simp
        rw [hf]
    _ = (Fintype.card E : ℤ) * (Sker.card : ℤ) := mul_comm _ _

lemma light_deg2_polarForm_rank_le_two {N : ℕ} {q : (Fin N → ZMod 2) → ZMod 2}
    (hq : IsDegLe 2 q)
    (hwt : 4 * (Finset.univ.filter fun x : Fin N → ZMod 2 => q x = 1).card ≤ 2 ^ N) :
    ∃ L₁ L₂ : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2,
      ∀ x y, polarForm q x y = L₁ x * L₂ y + L₂ x * L₁ y := by
  classical
  obtain ⟨B, hB⟩ := polarForm_bilinear hq
  have halt : ∀ x, B x x = 0 := fun x => by rw [hB, polarForm_self]
  have hcardE : Fintype.card (Fin N → ZMod 2) = 2 ^ N := by simp [ZMod.card]
  let wt := (Finset.univ.filter fun x : Fin N → ZMod 2 => q x = 1).card
  have hwalsh : ∑ x : Fin N → ZMod 2, z2Sign (q x) = (2 ^ N : ℤ) - 2 * (wt : ℤ) := by
    have hsplit : ∑ x : Fin N → ZMod 2, z2Sign (q x) =
        ∑ x : Fin N → ZMod 2, (1 - 2 * (if q x = 1 then (1 : ℤ) else 0)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rcases zmod2_eq_zero_or_one (q x) with hx | hx <;> simp [hx, z2Sign]
    rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcardE,
      ← Finset.mul_sum, Finset.sum_boole]
    simp [wt]
  have hge_half : (2 ^ N : ℤ) ≤ 2 * (∑ x : Fin N → ZMod 2, z2Sign (q x)) := by
    rw [hwalsh]
    have hwtZ : 4 * (wt : ℤ) ≤ (2 ^ N : ℤ) := by exact_mod_cast hwt
    linarith
  have hsq_lb : ((2 ^ N : ℤ)) ^ 2 ≤ 4 * (∑ x : Fin N → ZMod 2, z2Sign (q x)) ^ 2 := by
    have hnn : (0 : ℤ) ≤ (2 ^ N : ℤ) := by positivity
    nlinarith
  let Sker : Finset (Fin N → ZMod 2) := Finset.univ.filter fun y => B y = 0
  have hsq_ub := walsh_sq_le_card_ker B hB Sker (fun y => by simp [Sker])
  rw [hcardE] at hsq_ub
  have hcard_ker : Sker.card = 2 ^ finrank (ZMod 2) (LinearMap.ker B) := by
    have h1 : Sker.card = Fintype.card (LinearMap.ker B) := by
      rw [← Fintype.card_subtype]; rfl
    rw [h1]
    simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker B)
  rw [hcard_ker] at hsq_ub
  push_cast at hsq_ub
  have hpow_le : (2 ^ N : ℤ) ^ 2 ≤ 4 * ((2 ^ N : ℤ) * (2 ^ finrank (ZMod 2) (LinearMap.ker B) : ℤ)) :=
    le_trans hsq_lb (by linarith)
  have hpow_nat : 2 ^ N ≤ 2 ^ (2 + finrank (ZMod 2) (LinearMap.ker B)) := by
    have hZ : (2 ^ N : ℤ) * (2 ^ N : ℤ) ≤ (2 ^ N : ℤ) * (2 ^ (2 + finrank (ZMod 2) (LinearMap.ker B)) : ℤ) := by
      rw [pow_add]
      calc (2 ^ N : ℤ) * (2 ^ N : ℤ) = (2 ^ N : ℤ) ^ 2 := (sq _).symm
        _ ≤ 4 * ((2 ^ N : ℤ) * (2 ^ finrank (ZMod 2) (LinearMap.ker B) : ℤ)) := hpow_le
        _ = (2 ^ N : ℤ) * (2 ^ 2 * (2 ^ finrank (ZMod 2) (LinearMap.ker B) : ℤ)) := by ring
    have hpos : (0 : ℤ) < (2 ^ N : ℤ) := by positivity
    have h2 : (2 ^ N : ℤ) ≤ (2 ^ (2 + finrank (ZMod 2) (LinearMap.ker B)) : ℤ) :=
      le_of_mul_le_mul_left hZ hpos
    exact_mod_cast h2
  have hker_ge : N ≤ 2 + finrank (ZMod 2) (LinearMap.ker B) :=
    (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow_nat
  have hrn := LinearMap.finrank_range_add_finrank_ker B
  rw [Module.finrank_fin_fun] at hrn
  have hrk : finrank (ZMod 2) (LinearMap.range B) ≤ 2 := by omega
  obtain ⟨L₁, L₂, hdec⟩ := alternating_rank_le_two_decomp B halt hrk
  exact ⟨L₁, L₂, fun x y => by rw [← hB x y, hdec x y]⟩

theorem deg2_product_polarForm_step {N : ℕ} {u v : (Fin N → ZMod 2) → ZMod 2}
    (hu : IsDegLe 2 u) (hv : IsDegLe 2 v) (hw : IsDegLe 2 (fun x => u x * v x)) :
    ∃ (cu cv : ZMod 2) (L₁ L₂ : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2),
      ∀ x y : Fin N → ZMod 2,
        polarForm (fun z => u z * v z) x y =
          cu * polarForm u x y + cv * polarForm v x y + (L₁ x * L₂ y + L₂ x * L₁ y) := by
  let f11 : (Fin N → ZMod 2) → ZMod 2 := fun x => u x * v x
  let f10 : (Fin N → ZMod 2) → ZMod 2 := fun x => u x * v x + u x
  let f01 : (Fin N → ZMod 2) → ZMod 2 := fun x => u x * v x + v x
  let f00 : (Fin N → ZMod 2) → ZMod 2 := fun x => u x * v x + u x + v x + 1
  let wt : ((Fin N → ZMod 2) → ZMod 2) → ℕ := fun f =>
    (Finset.univ.filter fun x => f x = 1).card
  have hsum_wt : wt f11 + wt f10 + wt f01 + wt f00 = 2 ^ N := by
    have hcard : Fintype.card (Fin N → ZMod 2) = 2 ^ N := by simp [ZMod.card]
    rw [← hcard]
    simp only [wt, Finset.card_filter, ← Finset.sum_add_distrib]
    trans (∑ _x : Fin N → ZMod 2, 1)
    · refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [f11, f10, f01, f00]
      rcases zmod2_eq_zero_or_one (u x) with hu' | hu' <;>
      rcases zmod2_eq_zero_or_one (v x) with hv' | hv'
      · simp [hu', hv']
      · simp [hu', hv']
      · simp [hu', hv']
      · simp [hu', hv']; decide
    · simp
  have hfour : 4 * wt f11 ≤ 2 ^ N ∨ 4 * wt f10 ≤ 2 ^ N ∨ 4 * wt f01 ≤ 2 ^ N ∨ 4 * wt f00 ≤ 2 ^ N := by
    omega
  rcases hfour with h11 | h10 | h01 | h00
  · obtain ⟨L₁, L₂, hpf⟩ := light_deg2_polarForm_rank_le_two hw h11
    exact ⟨0, 0, L₁, L₂, fun x y => by simpa [f11] using hpf x y⟩
  · obtain ⟨L₁, L₂, hpf⟩ := light_deg2_polarForm_rank_le_two (isDegLe_add hw hu) h10
    refine ⟨1, 0, L₁, L₂, fun x y => ?_⟩
    have h := hpf x y
    rw [polarForm_add_fn (fun z => u z * v z) u x y] at h
    calc polarForm (fun z => u z * v z) x y
        = polarForm u x y + (polarForm (fun z => u z * v z) x y + polarForm u x y) := by
            calc polarForm (fun z => u z * v z) x y
                = polarForm (fun z => u z * v z) x y + (polarForm u x y + polarForm u x y) := by
                    rw [zmod2_add_self, add_zero]
              _ = _ := by ring
      _ = 1 * polarForm u x y + 0 * polarForm v x y + (L₁ x * L₂ y + L₂ x * L₁ y) := by rw [h]; ring
  · obtain ⟨L₁, L₂, hpf⟩ := light_deg2_polarForm_rank_le_two (isDegLe_add hw hv) h01
    refine ⟨0, 1, L₁, L₂, fun x y => ?_⟩
    have h := hpf x y
    rw [polarForm_add_fn (fun z => u z * v z) v x y] at h
    calc polarForm (fun z => u z * v z) x y
        = polarForm v x y + (polarForm (fun z => u z * v z) x y + polarForm v x y) := by
            calc polarForm (fun z => u z * v z) x y
                = polarForm (fun z => u z * v z) x y + (polarForm v x y + polarForm v x y) := by
                    rw [zmod2_add_self, add_zero]
              _ = _ := by ring
      _ = 0 * polarForm u x y + 1 * polarForm v x y + (L₁ x * L₂ y + L₂ x * L₁ y) := by rw [h]; ring
  · obtain ⟨L₁, L₂, hpf⟩ := light_deg2_polarForm_rank_le_two
        (isDegLe_add (isDegLe_add (isDegLe_add hw hu) hv) (isDegLe_const 2 1)) h00
    refine ⟨1, 1, L₁, L₂, fun x y => ?_⟩
    have h := hpf x y
    change polarForm f00 x y = L₁ x * L₂ y + L₂ x * L₁ y at h
    have hadd : polarForm f00 x y =
        polarForm (fun z => u z * v z) x y + polarForm u x y + polarForm v x y := by
      have hf00 : f00 = ((fun z => u z * v z) + u + v) + (fun _ => 1) := rfl
      rw [hf00, polarForm_add_fn, polarForm_const, add_zero, polarForm_add_fn, polarForm_add_fn]
    rw [hadd] at h
    calc polarForm (fun z => u z * v z) x y
        = polarForm u x y + polarForm v x y +
            (polarForm (fun z => u z * v z) x y + polarForm u x y + polarForm v x y) := by
            calc polarForm (fun z => u z * v z) x y
                = polarForm (fun z => u z * v z) x y +
                  (polarForm u x y + polarForm u x y) + (polarForm v x y + polarForm v x y) := by
                    rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
              _ = _ := by ring
      _ = 1 * polarForm u x y + 1 * polarForm v x y + (L₁ x * L₂ y + L₂ x * L₁ y) := by rw [h]; ring

def coordLin {N : ℕ} (i : Fin N) : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem deg2_program_polarForm_span {d : ℕ} :
    ∀ {m : ℕ} (P : MCProgram d m), IsDegLeProgram 2 P →
      ∃ (L₁ L₂ : Fin m → ((Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2)),
        ∀ w : Fin (d + m), ∃ c : Fin m → ZMod 2,
          ∀ x y : Fin d → ZMod 2,
            polarForm (P.wireZ2 w) x y =
              ∑ k : Fin m, c k * (L₁ k x * L₂ k y + L₂ k x * L₁ k y) := by
  intro m P
  induction P with
  | empty =>
      intro _
      refine ⟨Fin.elim0, Fin.elim0, fun w => ⟨Fin.elim0, fun x y => ?_⟩⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      have hw : MCProgram.empty.wireZ2 w = coordLin w := by
        funext z; simp [MCProgram.wireZ2, MCProgram.allWires, boolToZ2_z2ToBool, coordLin]
      rw [hw]; exact polarForm_linear (coordLin w) x y
  | @gate g prev line ih =>
      intro hdeg
      have hprev_eq : ∀ i : Fin (d + g),
          (MCProgram.gate prev line).wireZ2 i.castSucc = prev.wireZ2 i := fun i => by
        funext x; simp [MCProgram.wireZ2, MCProgram.allWires]
      have hdeg_prev : IsDegLeProgram 2 prev := fun i => by
        rw [← hprev_eq i]; exact hdeg i.castSucc
      obtain ⟨L₁, L₂, hspan⟩ := ih hdeg_prev
      let u : (Fin d → ZMod 2) → ZMod 2 :=
        fun z => line.lhs.evalZ2 (prev.allWires (fun j => z2ToBool (z j)))
      let v : (Fin d → ZMod 2) → ZMod 2 :=
        fun z => line.rhs.evalZ2 (prev.allWires (fun j => z2ToBool (z j)))
      have hlast_eq : (MCProgram.gate prev line).wireZ2 (Fin.last (d + g)) = fun z => u z * v z := by
        funext z; unfold MCProgram.wireZ2
        change boolToZ2 (Fin.snoc (α := fun _ => Bool)
          (prev.allWires (fun j => z2ToBool (z j)))
          (line.lhs.eval (prev.allWires (fun j => z2ToBool (z j))) &&
            line.rhs.eval (prev.allWires (fun j => z2ToBool (z j)))) (Fin.last (d + g))) = _
        rw [Fin.snoc_last, boolToZ2_and]; simp only [MCAffine.eval, boolToZ2_z2ToBool, u, v]
      have hu_deg : IsDegLe 2 u :=
        isDegLe_add (isDegLe_const 2 _) (isDegLe_sum Finset.univ _ fun i _ => isDegLe_smul _ (hdeg_prev i))
      have hv_deg : IsDegLe 2 v :=
        isDegLe_add (isDegLe_const 2 _) (isDegLe_sum Finset.univ _ fun i _ => isDegLe_smul _ (hdeg_prev i))
      have hw_deg : IsDegLe 2 (fun z => u z * v z) := by rw [← hlast_eq]; exact hdeg (Fin.last (d + g))
      have aff_in_span : ∀ A : MCAffine (d + g),
          ∃ c : Fin g → ZMod 2, ∀ x y : Fin d → ZMod 2,
            polarForm (fun z => A.evalZ2 (prev.allWires (fun j => z2ToBool (z j)))) x y =
              ∑ k : Fin g, c k * (L₁ k x * L₂ k y + L₂ k x * L₁ k y) := by
        intro A
        choose coeff hcoeff using hspan
        refine ⟨fun k => ∑ i : Fin (d + g), boolToZ2 (A.mask i) * coeff i k, fun x y => ?_⟩
        have hA : (fun z : Fin d → ZMod 2 => A.evalZ2 (prev.allWires (fun j => z2ToBool (z j)))) =
            (fun _ => boolToZ2 A.const) +
            (fun z => ∑ i : Fin (d + g), boolToZ2 (A.mask i) * prev.wireZ2 i z) := rfl
        rw [hA, polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
        have hterm : ∀ i : Fin (d + g),
            polarForm (fun z => boolToZ2 (A.mask i) * prev.wireZ2 i z) x y =
            ∑ k : Fin g, (boolToZ2 (A.mask i) * coeff i k) * (L₁ k x * L₂ k y + L₂ k x * L₁ k y) := by
          intro i; rw [polarForm_smul_fn, hcoeff i x y, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        simp_rw [hterm]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
      obtain ⟨cu_vec, hcu⟩ := aff_in_span line.lhs
      obtain ⟨cv_vec, hcv⟩ := aff_in_span line.rhs
      obtain ⟨cu, cv, L₁new, L₂new, hstep⟩ := deg2_product_polarForm_step hu_deg hv_deg hw_deg
      refine ⟨Fin.snoc L₁ L₁new, Fin.snoc L₂ L₂new, fun w => ?_⟩
      refine Fin.lastCases ?_ ?_ w
      · refine ⟨Fin.snoc (fun k => cu * cu_vec k + cv * cv_vec k) 1, fun x y => ?_⟩
        change polarForm ((MCProgram.gate prev line).wireZ2 (Fin.last (d + g))) x y = _
        rw [hlast_eq, hstep x y, hcu x y, hcv x y, Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, one_mul]
        congr 1; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      · intro i; obtain ⟨ci, hci⟩ := hspan i
        refine ⟨Fin.snoc ci 0, fun x y => ?_⟩
        rw [hprev_eq i, hci x y, Fin.sum_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last]

theorem deg2_mc_polarized_f2mmRect_tensor_rank_le {p k q : ℕ}
    (C : MCCircuit (p * k + k * q) (p * q))
    (hdeg : IsDegLeProgram 2 C.program)
    (hpol : ∀ (i : Fin p) (j : Fin q) (a : Fin p) (b : Fin k) (c : Fin k) (d : Fin q),
      polarForm (fun z : Fin (p * k + k * q) → ZMod 2 =>
          boolToZ2 (C.eval (fun r => z2ToBool (z r)) (matRectIdx i j)))
        (Pi.single (Fin.castAdd (k * q) (matRectIdx a b)) 1)
        (Pi.single (Fin.natAdd (p * k) (matRectIdx c d)) 1) =
      if i = a ∧ b = c ∧ d = j then 1 else 0) :
    f2MMRectTensorRank p k q ≤ 2 * C.mcSize := by
  obtain ⟨L₁, L₂, hspan⟩ := deg2_program_polarForm_span C.program hdeg
  choose wireCoeff hwireCoeff using hspan
  let cOut : Fin p → Fin q → Fin C.mcSize → ZMod 2 := fun i j t =>
    ∑ w : Fin (p * k + k * q + C.mcSize),
      boolToZ2 ((C.outputs (matRectIdx i j)).mask w) * wireCoeff w t
  have hout_pf : ∀ (i : Fin p) (j : Fin q) (x y : Fin (p * k + k * q) → ZMod 2),
      polarForm (fun z => boolToZ2 (C.eval (fun r => z2ToBool (z r)) (matRectIdx i j))) x y =
        ∑ t : Fin C.mcSize, cOut i j t * (L₁ t x * L₂ t y + L₂ t x * L₁ t y) := by
    intro i j x y
    let A := C.outputs (matRectIdx i j)
    have hfn : (fun z : Fin (p * k + k * q) → ZMod 2 =>
        boolToZ2 (C.eval (fun r => z2ToBool (z r)) (matRectIdx i j))) =
        (fun _ => boolToZ2 A.const) +
        (fun z => ∑ w : Fin (p * k + k * q + C.mcSize), boolToZ2 (A.mask w) * C.program.wireZ2 w z) := by
      funext z; simp [MCCircuit.eval, MCAffine.eval, boolToZ2_z2ToBool, MCAffine.evalZ2, A, MCProgram.wireZ2]
    rw [hfn, polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
    have hterm : ∀ w : Fin (p * k + k * q + C.mcSize),
        polarForm (fun z => boolToZ2 (A.mask w) * C.program.wireZ2 w z) x y =
        ∑ t : Fin C.mcSize, (boolToZ2 (A.mask w) * wireCoeff w t) * (L₁ t x * L₂ t y + L₂ t x * L₁ t y) := by
      intro w; rw [polarForm_smul_fn, hwireCoeff w x y, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by ring
    simp_rw [hterm]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => by rw [Finset.sum_mul]
  let eA : Fin p → Fin k → (Fin (p * k + k * q) → ZMod 2) := fun a b =>
    Pi.single (Fin.castAdd (k * q) (matRectIdx a b)) 1
  let eB : Fin k → Fin q → (Fin (p * k + k * q) → ZMod 2) := fun c d =>
    Pi.single (Fin.natAdd (p * k) (matRectIdx c d)) 1
  let e2 : Fin (2 * C.mcSize) ≃ Fin 2 × Fin C.mcSize := finProdFinEquiv.symm
  exact mmRectTensorRank_le_of_decomp
    { U := fun s a b => if (e2 s).1 = 0 then L₁ (e2 s).2 (eA a b) else L₂ (e2 s).2 (eA a b)
      V := fun s c d => if (e2 s).1 = 0 then L₂ (e2 s).2 (eB c d) else L₁ (e2 s).2 (eB c d)
      W := fun s i j => cOut i j (e2 s).2
      spec := fun i j a b c d => by
        rw [← Equiv.sum_comp e2.symm, Fintype.sum_prod_type, Fin.sum_univ_two]
        simp only [Equiv.apply_symm_apply, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
        rw [← Finset.sum_add_distrib, ← hpol i j a b c d, hout_pf i j (eA a b) (eB c d)]
        refine Finset.sum_congr rfl fun t _ => by ring }

def mcAffinePullback {N N' g : ℕ}
    (Φ : (Fin N' → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2)) (a : MCAffine (N + g)) :
    MCAffine (N' + g) where
  const := a.const
  mask := fun idx =>
    if h : idx.1 < N' then
      z2ToBool (∑ r : Fin N, boolToZ2 (a.mask (Fin.castAdd g r)) * Φ (Pi.single ⟨idx.1, h⟩ 1) r)
    else
      a.mask (Fin.natAdd N ⟨idx.1 - N', by omega⟩)

def mcProgramPullback {N N' : ℕ}
    (Φ : (Fin N' → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2)) :
    ∀ {m : ℕ}, MCProgram N m → MCProgram N' m
  | 0, .empty => .empty
  | _ + 1, .gate prev line =>
      .gate (mcProgramPullback Φ prev) ⟨mcAffinePullback Φ line.lhs, mcAffinePullback Φ line.rhs⟩

lemma mcAffine_pullback_evalZ2 {N N' g : ℕ}
    (Φ : (Fin N' → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2))
    (a : MCAffine (N + g)) (z : Fin N' → ZMod 2)
    (wOld : Fin (N + g) → Bool) (wNew : Fin (N' + g) → Bool)
    (hInOld : ∀ r : Fin N, boolToZ2 (wOld (Fin.castAdd g r)) = Φ z r)
    (hInNew : ∀ s : Fin N', boolToZ2 (wNew (Fin.castAdd g s)) = z s)
    (hGate : ∀ j : Fin g, wNew (Fin.natAdd N' j) = wOld (Fin.natAdd N j)) :
    (mcAffinePullback Φ a).evalZ2 wNew = a.evalZ2 wOld := by
  unfold MCAffine.evalZ2
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  have hconst : (mcAffinePullback Φ a).const = a.const := rfl
  rw [hconst]
  congr 1; congr 1
  · have hleft : ∑ s : Fin N', boolToZ2 ((mcAffinePullback Φ a).mask (Fin.castAdd g s)) *
        boolToZ2 (wNew (Fin.castAdd g s)) =
        ∑ r : Fin N, boolToZ2 (a.mask (Fin.castAdd g r)) * Φ z r := by
      have hs : ∀ s : Fin N', boolToZ2 ((mcAffinePullback Φ a).mask (Fin.castAdd g s)) *
          boolToZ2 (wNew (Fin.castAdd g s)) =
          ∑ r : Fin N, boolToZ2 (a.mask (Fin.castAdd g r)) * (z s * Φ (Pi.single s 1) r) := by
        intro s
        simp only [mcAffinePullback, Fin.val_castAdd, s.isLt, ↓reduceDIte, boolToZ2_z2ToBool,
          hInNew s, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by ring
      simp_rw [hs]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.mul_sum]; congr 1
      have hdecomp : z = ∑ s : Fin N', z s • Pi.single s (1 : ZMod 2) := by
        ext t; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hdecomp, map_sum]
      simp [Finset.sum_apply]
    rw [hleft]; refine Finset.sum_congr rfl fun r _ => by rw [hInOld r]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hge : ¬ (N' + j.1 < N') := by omega
    simp only [mcAffinePullback, Fin.val_natAdd, hge, ↓reduceDIte, Nat.add_sub_cancel_left,
      Fin.eta, hGate j]

lemma mcProgram_input_wire_eq {N : ℕ} :
    ∀ {m : ℕ} (P : MCProgram N m) (r : Fin N) (x : Fin N → ZMod 2),
      boolToZ2 (P.allWires (fun j => z2ToBool (x j)) (Fin.castAdd m r)) = x r
  | 0, .empty, r, x => by simp [MCProgram.allWires, boolToZ2_z2ToBool]
  | g + 1, .gate prev line, r, x => by
      change boolToZ2 (Fin.snoc (α := fun _ => Bool) (prev.allWires (fun j => z2ToBool (x j)))
        _ (Fin.castAdd (g + 1) r)) = x r
      have hcast : Fin.castAdd (g + 1) r = (Fin.castAdd g r).castSucc := Fin.ext rfl
      rw [hcast, Fin.snoc_castSucc]
      exact mcProgram_input_wire_eq prev r x

lemma mcProgram_pullback_wires {N N' : ℕ}
    (Φ : (Fin N' → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2)) :
    ∀ {m : ℕ} (P : MCProgram N m) (z : Fin N' → ZMod 2),
      (∀ s : Fin N', boolToZ2 ((mcProgramPullback Φ P).allWires (fun r => z2ToBool (z r)) (Fin.castAdd m s)) = z s) ∧
      (∀ j : Fin m, (mcProgramPullback Φ P).wireZ2 (Fin.natAdd N' j) z = P.wireZ2 (Fin.natAdd N j) (Φ z))
  | 0, .empty, z => ⟨fun s => by simp [mcProgramPullback, MCProgram.allWires, boolToZ2_z2ToBool],
      fun j => Fin.elim0 j⟩
  | g + 1, .gate prev line, z => by
      obtain ⟨hIn, hGate⟩ := mcProgram_pullback_wires Φ prev z
      refine ⟨fun s => mcProgram_input_wire_eq (mcProgramPullback Φ (MCProgram.gate prev line)) s z, fun j => ?_⟩
      refine Fin.lastCases ?_ ?_ j
      · have hOldIn := fun r => mcProgram_input_wire_eq prev r (Φ z)
        have hGateB : ∀ j' : Fin g,
            (mcProgramPullback Φ prev).allWires (fun r => z2ToBool (z r)) (Fin.natAdd N' j') =
            prev.allWires (fun r => z2ToBool (Φ z r)) (Fin.natAdd N j') := fun j' => by
          have hj := hGate j'; unfold MCProgram.wireZ2 at hj
          simpa [z2ToBool_boolToZ2] using congrArg z2ToBool hj
        have hL := mcAffine_pullback_evalZ2 Φ line.lhs z _ _ hOldIn hIn hGateB
        have hR := mcAffine_pullback_evalZ2 Φ line.rhs z _ _ hOldIn hIn hGateB
        have hlast1 : Fin.natAdd N' (Fin.last g) = Fin.last (N' + g) := Fin.ext rfl
        have hlast2 : Fin.natAdd N (Fin.last g) = Fin.last (N + g) := Fin.ext rfl
        unfold MCProgram.wireZ2
        rw [hlast1, hlast2]
        change boolToZ2 (Fin.snoc (α := fun _ => Bool) _ _ (Fin.last (N' + g))) =
          boolToZ2 (Fin.snoc (α := fun _ => Bool) _ _ (Fin.last (N + g)))
        rw [Fin.snoc_last, Fin.snoc_last, boolToZ2_and, boolToZ2_and]
        simp only [MCAffine.eval, boolToZ2_z2ToBool, hL, hR]
      · intro j'
        have hc1 : Fin.natAdd N' j'.castSucc = (Fin.natAdd N' j').castSucc := Fin.ext rfl
        have hc2 : Fin.natAdd N j'.castSucc = (Fin.natAdd N j').castSucc := Fin.ext rfl
        unfold MCProgram.wireZ2
        rw [hc1, hc2]
        change boolToZ2 (Fin.snoc (α := fun _ => Bool) _ _ (Fin.natAdd N' j').castSucc) =
          boolToZ2 (Fin.snoc (α := fun _ => Bool) _ _ (Fin.natAdd N j').castSucc)
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hGate j'

/-- **General Rectangular Polarized Subspace-to-MM Tensor-Rank Reduction:**
If all wires of an `m`-AND circuit `C` computing `f2MM n` drop to semantic Boolean degree `≤ 2`
on a subspace `V ≤ 𝔽₂^{2n²}`, and `V` admits a polarized rectangular extraction
`(ΦA, ΦB, Λ, Pmat, Qmat)` of `MM_{p, k, q}`, then unconditionally:
`f2MMRectTensorRank p k q ≤ 2 * C.mcSize` AND `f2MMTensorRank (p * k * q) ≤ (2 * C.mcSize) ^ 3`! -/
theorem track19_subspace_deg2_of_polarized_rect {n p k q : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (hdeg2 : ∀ i : Fin (n * n + n * n + C.mcSize), IsDegLe 2 (fun x : V => C.program.wireZ2 i x.1))
    (ΦA : Matrix (Fin p) (Fin k) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
    (ΦB : Matrix (Fin k) (Fin q) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
    (Λ : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
    (Pmat : Matrix (Fin p) (Fin n) (ZMod 2))
    (Qmat : Matrix (Fin n) (Fin q) (ZMod 2))
    (hMem : ∀ X Y, packMatPair n (ΦA X + Λ (ΦB Y), ΦB Y) ∈ V)
    (hExact : ∀ X Y, Pmat * (ΦA X * ΦB Y) * Qmat = X * Y) :
    f2MMRectTensorRank p k q ≤ 2 * C.mcSize ∧
    f2MMTensorRank (p * k * q) ≤ (2 * C.mcSize) ^ 3 := by
  let Φpair : (Matrix (Fin p) (Fin k) (ZMod 2) × Matrix (Fin k) (Fin q) (ZMod 2)) →ₗ[ZMod 2]
      (Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) :=
    { toFun := fun xy => (ΦA xy.1 + Λ (ΦB xy.2), ΦB xy.2)
      map_add' := fun _ _ => by
        apply Prod.ext
        · simp [map_add]; abel
        · simp [map_add]
      map_smul' := fun _ _ => by apply Prod.ext <;> simp [map_smul, smul_add] }
  let Φ : (Fin (p * k + k * q) → ZMod 2) →ₗ[ZMod 2] (Fin (n * n + n * n) → ZMod 2) :=
    (packMatPair n).toLinearMap.comp (Φpair.comp (packMatRectPair p k q).symm.toLinearMap)
  have hΦ_mem : ∀ z : Fin (p * k + k * q) → ZMod 2, Φ z ∈ V := fun z => by
    let xy := (packMatRectPair p k q).symm z
    exact hMem xy.1 xy.2
  let P' : MCProgram (p * k + k * q) C.mcSize := mcProgramPullback Φ C.program
  let outPulled : Fin n → Fin n → MCAffine (p * k + k * q + C.mcSize) :=
    fun a b => mcAffinePullback Φ (C.outputs (matIdx a b))
  let outProj : Fin (p * q) → MCAffine (p * k + k * q + C.mcSize) := fun idx =>
    let ij := (matRectIdxEquiv p q).symm idx
    { const := z2ToBool (∑ a : Fin n, ∑ b : Fin n,
        Pmat ij.1 a * Qmat b ij.2 * boolToZ2 (outPulled a b).const)
      mask := fun w => z2ToBool (∑ a : Fin n, ∑ b : Fin n,
        Pmat ij.1 a * Qmat b ij.2 * boolToZ2 ((outPulled a b).mask w)) }
  let C' : MCCircuit (p * k + k * q) (p * q) := { mcSize := C.mcSize, program := P', outputs := outProj }
  have hC'_deg2 : IsDegLeProgram 2 C'.program := by
    intro i
    by_cases hi : i.1 < p * k + k * q
    · have heq : C'.program.wireZ2 i = coordLin ⟨i.1, hi⟩ := by
        funext z
        have h := (mcProgram_pullback_wires Φ C.program z).1 ⟨i.1, hi⟩
        have hidx : Fin.castAdd C.mcSize ⟨i.1, hi⟩ = i := Fin.ext rfl
        rwa [hidx] at h
      rw [heq]; exact isDegLe_linear (coordLin ⟨i.1, hi⟩)
    · have hi_lt : i.1 < p * k + k * q + C.mcSize := i.isLt
      let j : Fin C.mcSize := ⟨i.1 - (p * k + k * q), by omega⟩
      let ΦV : (Fin (p * k + k * q) → ZMod 2) →ₗ[ZMod 2] V :=
        { toFun := fun z => ⟨Φ z, hΦ_mem z⟩
          map_add' := fun _ _ => Subtype.ext (map_add Φ _ _)
          map_smul' := fun _ _ => Subtype.ext (map_smul Φ _ _) }
      have heq : C'.program.wireZ2 i =
          fun z => (fun x : V => C.program.wireZ2 (Fin.natAdd (n * n + n * n) j) x.1) (ΦV z) := by
        funext z
        have h := (mcProgram_pullback_wires Φ C.program z).2 j
        have hidx : Fin.natAdd (p * k + k * q) j = i := Fin.ext (by simp [j]; omega)
        rw [← hidx]; exact h
      rw [heq]
      exact isDegLe_comp_linear ΦV (hdeg2 (Fin.natAdd (n * n + n * n) j))
  have hC'_eval : ∀ (z : Fin (p * k + k * q) → ZMod 2) (i : Fin p) (j : Fin q),
      boolToZ2 (C'.eval (fun r => z2ToBool (z r)) (matRectIdx i j)) =
        let XY := (packMatRectPair p k q).symm z
        (XY.1 * XY.2) i j + (Pmat * (Λ (ΦB XY.2) * ΦB XY.2) * Qmat) i j := by
    intro z i j
    let zBool : Fin (p * k + k * q) → Bool := fun r => z2ToBool (z r)
    let XY := (packMatRectPair p k q).symm z
    have hΦz_pack : Φ z = packMatPair n (ΦA XY.1 + Λ (ΦB XY.2), ΦB XY.2) := rfl
    have hInOld : ∀ r : Fin (n * n + n * n),
        boolToZ2 (C.program.allWires (fun r' => z2ToBool (Φ z r')) (Fin.castAdd C.mcSize r)) = Φ z r :=
      fun r => mcProgram_input_wire_eq C.program r (Φ z)
    have hInNew : ∀ s : Fin (p * k + k * q),
        boolToZ2 (P'.allWires zBool (Fin.castAdd C.mcSize s)) = z s :=
      (mcProgram_pullback_wires Φ C.program z).1
    have hGate : ∀ j' : Fin C.mcSize,
        P'.allWires zBool (Fin.natAdd (p * k + k * q) j') =
        C.program.allWires (fun r' => z2ToBool (Φ z r')) (Fin.natAdd (n * n + n * n) j') := by
      intro j'
      have hj := (mcProgram_pullback_wires Φ C.program z).2 j'
      unfold MCProgram.wireZ2 at hj
      simpa [z2ToBool_boolToZ2, zBool] using congrArg z2ToBool hj
    have hout_eval : ∀ a b : Fin n,
        (outPulled a b).evalZ2 (P'.allWires zBool) =
          ((ΦA XY.1 + Λ (ΦB XY.2)) * ΦB XY.2) a b := by
      intro a b
      rw [mcAffine_pullback_evalZ2 Φ (C.outputs (matIdx a b)) z _ _ hInOld hInNew hGate]
      have hc := congrFun (hcomp (fun r' => z2ToBool (Φ z r'))) (matIdx a b)
      have hc2 : (C.outputs (matIdx a b)).evalZ2 (C.program.allWires (fun r' => z2ToBool (Φ z r'))) =
          boolToZ2 (f2MM n (fun r' => z2ToBool (Φ z r')) (matIdx a b)) := by
        rw [← hc]; simp [MCCircuit.eval, MCAffine.eval, boolToZ2_z2ToBool]
      rw [hc2, hΦz_pack, boolToZ2_f2MM_packMatPair]
    have hLHS : boolToZ2 (C'.eval zBool (matRectIdx i j)) =
        (Pmat * ((ΦA XY.1 + Λ (ΦB XY.2)) * ΦB XY.2) * Qmat) i j := by
      change boolToZ2 ((outProj (matRectIdx i j)).eval (P'.allWires zBool)) = _
      have hij : (matRectIdxEquiv p q).symm (matRectIdx i j) = (i, j) := by simp [matRectIdx]
      simp only [MCAffine.eval, boolToZ2_z2ToBool, MCAffine.evalZ2, outProj, hij]
      have hswap :
          (∑ w : Fin (p * k + k * q + C.mcSize),
            (∑ a : Fin n, ∑ b : Fin n, Pmat i a * Qmat b j * boolToZ2 ((outPulled a b).mask w)) *
              boolToZ2 (P'.allWires zBool w)) =
          ∑ a : Fin n, ∑ b : Fin n, Pmat i a * Qmat b j *
            (∑ w : Fin (p * k + k * q + C.mcSize),
              boolToZ2 ((outPulled a b).mask w) * boolToZ2 (P'.allWires zBool w)) := by
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => by rw [mul_assoc]
      rw [hswap, ← Finset.sum_add_distrib]
      have hsum_eq :
          (∑ a : Fin n,
            ((∑ b : Fin n, Pmat i a * Qmat b j * boolToZ2 (outPulled a b).const) +
             (∑ b : Fin n, Pmat i a * Qmat b j *
               ∑ w, boolToZ2 ((outPulled a b).mask w) * boolToZ2 (P'.allWires zBool w)))) =
          ∑ a : Fin n, ∑ b : Fin n, Pmat i a * Qmat b j * ((ΦA XY.1 + Λ (ΦB XY.2)) * ΦB XY.2) a b := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← hout_eval a b]; unfold MCAffine.evalZ2; ring
      rw [hsum_eq]
      have hPQ : ∀ M : Matrix (Fin n) (Fin n) (ZMod 2),
          (Pmat * M * Qmat) i j = ∑ a : Fin n, ∑ b : Fin n, Pmat i a * Qmat b j * M a b := fun M => by
        rw [Matrix.mul_apply]; simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hPQ]
    rw [hLHS, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, hExact XY.1 XY.2]
  have hrect : f2MMRectTensorRank p k q ≤ 2 * C.mcSize := by
    refine deg2_mc_polarized_f2mmRect_tensor_rank_le C' hC'_deg2 fun i j a b c d => ?_
    unfold polarForm; dsimp only
    rw [hC'_eval, hC'_eval, hC'_eval, hC'_eval]
    have h0 : (packMatRectPair p k q).symm 0 = (0, 0) := map_zero _
    have hA := packMatRectPair_symm_single_left (p := p) (k := k) (q := q) a b
    have hB := packMatRectPair_symm_single_right (p := p) (k := k) (q := q) c d
    have hAB : (packMatRectPair p k q).symm
        (Pi.single (Fin.castAdd (k * q) (matRectIdx a b)) 1 +
         Pi.single (Fin.natAdd (p * k) (matRectIdx c d)) 1) =
        (Matrix.single a b (1 : ZMod 2), Matrix.single c d (1 : ZMod 2)) := by
      rw [map_add, hA, hB]; ext <;> simp
    simp only [h0, hA, hB, hAB, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_apply, map_zero, zero_add]
    set gY := (Pmat * (Λ (ΦB (Matrix.single c d 1)) * ΦB (Matrix.single c d 1)) * Qmat) i j
    have hcancel : ((Matrix.single a b (1 : ZMod 2) * Matrix.single c d (1 : ZMod 2)) i j + gY) +
        0 + gY + 0 = (Matrix.single a b (1 : ZMod 2) * Matrix.single c d (1 : ZMod 2)) i j := by
      calc _ = (Matrix.single a b (1 : ZMod 2) * Matrix.single c d (1 : ZMod 2)) i j + (gY + gY) := by ring
        _ = _ := by rw [zmod2_add_self, add_zero]
    rw [hcancel, Matrix.mul_apply]
    by_cases h : i = a ∧ b = c ∧ d = j
    · rcases h with ⟨rfl, rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      rw [Finset.sum_eq_single b]
      · simp [Matrix.single]
      · intro r _ hrb; simp [Matrix.single, hrb.symm]
      · intro hm; exact absurd (Finset.mem_univ b) hm
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ => ?_
      simp only [Matrix.single, Matrix.of_apply]
      by_cases h1 : a = i ∧ b = r
      · by_cases h2 : c = r ∧ d = j
        · exact absurd ⟨h1.1.symm, h1.2.trans h2.1.symm, h2.2⟩ h
        · simp [h2]
      · simp [h1]
  exact ⟨hrect, le_trans (mmTensorRank_cube_le_rect (ZMod 2) p k q) (Nat.pow_le_pow_left hrect 3)⟩

/-- **`[HEADLINE — SUBSPACE-TO-TENSOR-RANK BRIDGE ALL THE WAY TO h < n² (CUBIC-WIRE liminf t/n² ≥ 1/2!)]`:**
For EVERY rational threshold `num / den < 1` (`0 < den`, `num < den`), every `n` with
`8 * den ≤ (den - num) * n`, and EVERY Boolean circuit `C` computing `f2MM n` whose wires drop
to `IsDegLe 2` on a subspace `V ≤ 𝔽₂^{2n²}` of codimension `≤ h` with `den * h ≤ num * n²`:
unconditionally over `𝔽₂`, there exist `p, k, q ≥ ((den - num) * n) / (8 * den)` (`= Ω(n)`) with:
$$R_{\mathbb{F}_2}\!\big(\mathrm{MM}_{p, k, q}\big) \;\le\; 2 \cdot C.\mathrm{mcSize}
  \quad\text{and}\quad
  R_{\mathbb{F}_2}\!\big(\mathrm{MM}_{p \cdot k \cdot q}\big) \;\le\; (2 \cdot C.\mathrm{mcSize})^3.$$
Combined mathematically with Track 12's `stepA_deg3_program_erasure` (`h = 2 * cubicSpanDim`,
plus Track 12's separate affine-stepped argument at `Track12.lean:6035–6154`; note Track 12 and
Track 19 define separate circuit types not yet linked in Lean) and external `R_{𝔽₂}(MM_N) ≥ N^{9/4}`
(Nov 2026 preprint / tensor powering from `ω_{𝔽₂} = 9/4`), this lifts the conditional cubic-wire
lower bound for `m = o(n^{9/4})` to **`liminf t / n² ≥ 1/2`** (sharp for this codimension-only
erasure strategy). See `track19_subspace_deg2_sharp_square_tensor_rank_le` below for the strictly
stronger direct square bound `f2MMTensorRank (n - Nat.sqrt h) ≤ 2 * C.mcSize` (no cubing!). -/
theorem track19_subspace_deg2_to_nsq_tensor_rank_le {num den n h : ℕ}
    (hden : 0 < den) (hnd : num < den)
    (hn_large : 8 * den ≤ (den - num) * n)
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (hcodim : (n * n + n * n) - finrank (ZMod 2) V ≤ h)
    (hfrac : den * h ≤ num * (n * n))
    (hdeg2 : ∀ i : Fin (n * n + n * n + C.mcSize), IsDegLe 2 (fun x : V => C.program.wireZ2 i x.1)) :
    let c := ((den - num) * n) / (8 * den)
    ∃ p k q : ℕ, c ≤ p ∧ c ≤ k ∧ c ≤ q ∧
      f2MMRectTensorRank p k q ≤ 2 * C.mcSize ∧
      f2MMTensorRank (p * k * q) ≤ (2 * C.mcSize) ^ 3 := by
  intro c
  let Vmat : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) :=
    V.map (packMatPair n).symm.toLinearMap
  have hVmat_codim : (n * n + n * n) - finrank (ZMod 2) Vmat ≤ h := by
    rwa [LinearEquiv.finrank_map_eq]
  obtain ⟨p, k, q, ΦA, ΦB, Λ, Pmat, Qmat, hp, hk, hq, hMem, hEx⟩ :=
    polarized_cascaded_extraction_to_nsq hden hnd hn_large Vmat hVmat_codim hfrac
  have hMemV : ∀ X Y, packMatPair n (ΦA X + Λ (ΦB Y), ΦB Y) ∈ V := by
    intro X Y
    rcases hMem X Y with ⟨v, hv, hveq⟩
    have heq : packMatPair n (ΦA X + Λ (ΦB Y), ΦB Y) = v := by
      rw [← hveq]; exact (packMatPair n).apply_symm_apply v
    rwa [heq]
  obtain ⟨hR1, hR3⟩ :=
    track19_subspace_deg2_of_polarized_rect C hcomp V hdeg2 ΦA ΦB Λ Pmat Qmat hMemV hEx
  exact ⟨p, k, q, hp, hk, hq, hR1, hR3⟩

/-- **Concrete `9/10` Milestone (`h ≤ (9/10) n²`, ALL `n ≥ 80`!):**
Yields `p, k, q ≥ n / 80` and `f2MMRectTensorRank p k q ≤ 2 * C.mcSize`,
`f2MMTensorRank (p * k * q) ≤ (2 * C.mcSize) ^ 3` (giving conditional `liminf t / n² ≥ 9/20 = 0.45`
for `m = o(n^{9/4})` under external `ω_{𝔽₂} = 9/4`)! -/
theorem track19_subspace_deg2_nine_tenths_tensor_rank_le {n h : ℕ}
    (hn : 80 ≤ n)
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (hcodim : (n * n + n * n) - finrank (ZMod 2) V ≤ h)
    (hfrac : 10 * h ≤ 9 * (n * n))
    (hdeg2 : ∀ i : Fin (n * n + n * n + C.mcSize), IsDegLe 2 (fun x : V => C.program.wireZ2 i x.1)) :
    ∃ p k q : ℕ, n / 80 ≤ p ∧ n / 80 ≤ k ∧ n / 80 ≤ q ∧
      f2MMRectTensorRank p k q ≤ 2 * C.mcSize ∧
      f2MMTensorRank (p * k * q) ≤ (2 * C.mcSize) ^ 3 := by
  have h1 := track19_subspace_deg2_to_nsq_tensor_rank_le (num := 9) (den := 10)
    (by omega) (by omega) (by omega) C hcomp V hcodim hfrac hdeg2
  dsimp only at h1
  simpa using h1

/-- **`[FLAGSHIP — DIRECT SQUARE 𝔽₂ CIRCUIT TENSOR-RANK BOUND: f2MMTensorRank (n - ⌊√h⌋) ≤ 2m]`:**
Unconditionally for EVERY `n, h : ℕ` (ZERO `n ≥ N₀` threshold, ZERO cubing, ZERO `ε`-loss!):
any Boolean circuit `C` computing `f2MM n` whose wires drop to `IsDegLe 2` on a subspace
`V ≤ 𝔽₂^{2n²}` of codimension `≤ h` directly satisfies:
$$\mathrm{f2MMTensorRank}\bigl(n - \lfloor\sqrt{h}\rfloor\bigr) \;\le\; 2 \cdot C.\mathrm{mcSize}!$$
Strictly upgrades Track 12's `n - ⌈√(2h)⌉` by the exact factor `√2` inside the square root,
extending all the way to `h = n² - 1` (`c = 1`) and matching `polarized_sharp_square_obstruction`! -/
theorem track19_subspace_deg2_sharp_square_tensor_rank_le {n h : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (hcodim : (n * n + n * n) - finrank (ZMod 2) V ≤ h)
    (hdeg2 : ∀ i : Fin (n * n + n * n + C.mcSize), IsDegLe 2 (fun x : V => C.program.wireZ2 i x.1)) :
    f2MMTensorRank (n - Nat.sqrt h) ≤ 2 * C.mcSize := by
  let Vmat : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) :=
    V.map (packMatPair n).symm.toLinearMap
  have hVmat_codim : (n * n + n * n) - finrank (ZMod 2) Vmat ≤ h := by
    rwa [LinearEquiv.finrank_map_eq]
  obtain ⟨ΦA, ΦB, Λ, Pmat, Qmat, hMem, hEx⟩ :=
    polarized_sharp_square_extraction Vmat hVmat_codim
  have hMemV : ∀ X Y, packMatPair n (ΦA X + Λ (ΦB Y), ΦB Y) ∈ V := by
    intro X Y
    rcases hMem X Y with ⟨v, hv, hveq⟩
    have heq : packMatPair n (ΦA X + Λ (ΦB Y), ΦB Y) = v := by
      rw [← hveq]; exact (packMatPair n).apply_symm_apply v
    rwa [heq]
  exact (track19_subspace_deg2_of_polarized_rect C hcomp V hdeg2 ΦA ΦB Λ Pmat Qmat hMemV hEx).1

/-- **Direct Linear-Scale Square Corollary (Every Fixed Fractional Gap `num < den`, ALL `n : ℕ`):**
For every `0 < den`, `num < den`, and every `V ≤ 𝔽₂^{2n²}` of codim `≤ h` with `den * h ≤ num * n²`:
unconditionally for ALL `n : ℕ` (ZERO `n ≥ N₀` and ZERO cubing!),
`((den - num) * n) / (2 * den) ≤ n - Nat.sqrt h` AND `f2MMTensorRank (n - Nat.sqrt h) ≤ 2 * C.mcSize`! -/
theorem track19_subspace_deg2_sharp_linear_scale {num den n h : ℕ}
    (hden : 0 < den) (hnd : num < den)
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (hcodim : (n * n + n * n) - finrank (ZMod 2) V ≤ h)
    (hfrac : den * h ≤ num * (n * n))
    (hdeg2 : ∀ i : Fin (n * n + n * n + C.mcSize), IsDegLe 2 (fun x : V => C.program.wireZ2 i x.1)) :
    ((den - num) * n) / (2 * den) ≤ n - Nat.sqrt h ∧
    f2MMTensorRank (n - Nat.sqrt h) ≤ 2 * C.mcSize :=
  ⟨sub_sqrt_ge_half_gap hden hnd hfrac,
    track19_subspace_deg2_sharp_square_tensor_rank_le C hcomp V hcodim hdeg2⟩

end F2CircuitBridge

end PolarizedMMSharp.Proofs
