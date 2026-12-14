module

public import RhoFloor.Frontier.Track38.BeyondDegreeCore
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Track 45. Unrestricted Walsh bounds
The circuit types, full-basis compiler and gated field product are those of
Track 38. The last-gate character identity proves the divisibility criterion
directly. A nonzero mask kills the final r−1 gates simultaneously.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset Module RhoFloor.Frontier.Track38
namespace RhoFloor.Frontier.Track45
noncomputable section
variable {n m k : ℕ}

abbrev F := ZMod 2
abbrev V (d : ℕ) := Fin d → F
abbrev Bits (d : ℕ) := Fin d → Bool
abbrev Form (d : ℕ) := V d →ₗ[F] F

def encode (n : ℕ) : V n ≃ Bits n where
  toFun x i := z2ToBool (x i)
  invFun x i := boolToZ2 (x i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

def splitVec (n m : ℕ) : V (n + m) ≃ₗ[F] V n × V m where
  toFun x := (fun i => x (i.castAdd m), fun i => x (i.natAdd n))
  invFun p := Fin.append p.1 p.2
  left_inv x := by
    funext i
    cases i using Fin.addCases <;> simp
  right_inv p := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def vc {n m : ℕ} (h : n = m) : V n ≃ₗ[F] V m := h ▸ LinearEquiv.refl F _

def blocks (k : ℕ) : V (3*k) ≃ₗ[F] V k × V k × V k :=
  (vc (show 3*k = k+(k+k) by omega)).trans
    ((splitVec k (k+k)).trans ((LinearEquiv.refl F _).prodCongr (splitVec k k)))

abbrev GF (k : ℕ) := GaloisField 2 k

def fieldVec (hk : 1 ≤ k) : V k ≃ₗ[F] GF k := (gf2Basis k hk).equivFun.symm

def trProd (hk : 1 ≤ k) (x y z : V k) : F :=
  Algebra.trace F (GF k) (fieldVec hk x * fieldVec hk y * fieldVec hk z)

def trGF2kTripleMul (k : ℕ) (hk : 1 ≤ k) (x : Bits (3*k)) : Fin 1 → Bool :=
  let p := blocks k ((encode _).symm x)
  fun _ => z2ToBool (trProd hk p.1 p.2.1 p.2.2)

def dot (c : V m) : Form m where
  toFun y := ∑ i, c i * y i
  map_add' _ _ := by simp [mul_add, sum_add_distrib]
  map_smul' t y := by simp [mul_left_comm, mul_sum]

lemma dot_apply (c y : V m) : dot c y = ∑ i, c i * y i := rfl

lemma dot_ne {c : V m} (hc : c ≠ 0) : dot c ≠ 0 := by
  intro h
  apply hc
  funext i
  simpa [dot_apply, Pi.single_apply] using DFunLike.congr_fun h (Pi.single i 1)

def wires (P : MCProgram n m) (x : V n) : V (n+m) :=
  (encode _).symm (P.evalWires (encode _ x))

def lin (L : MCAffine m) : Form m := dot ((encode _).symm L.mask)
def aff (L : MCAffine m) (x : V m) : F := boolToZ2 L.const + lin L x

lemma aff_eval (L : MCAffine m) (x : Bits m) :
    boolToZ2 (L.eval x) = aff L ((encode _).symm x) := mcAffine_eval_z2 _ _

lemma wire_old (P : MCProgram n m) (g : MCGate (n+m)) (x : V n) (i : Fin (n+m)) :
    wires (.snoc P g) x i.castSucc = wires P x i := by
  simp [wires, encode, MCProgram.evalWires]

lemma wire_last (P : MCProgram n m) (g : MCGate (n+m)) (x : V n) :
    wires (.snoc P g) x (Fin.last (n+m)) = aff g.left (wires P x) * aff g.right (wires P x) := by
  change boolToZ2 ((P.snoc g).evalWires (encode _ x) _) = _
  simp only [MCProgram.evalWires]
  rw [Fin.snoc_last (α := fun _ => Bool) (n := n+m), boolToZ2_and, aff_eval, aff_eval]
  rfl

def sign (t : F) : ℤ := if t = 0 then 1 else -1

def bias (f : V n → F) : ℤ := ∑ x, sign (f x)
def walshSum (f : Bits n → Bool) (a : Bits n) : ℤ :=
  bias fun x => boolToZ2 (f (encode n x)) + dot ((encode n).symm a) x

lemma sign_flip (t : F) : sign (t+1) = -sign t := by
  rcases z2_eq_zero_or_one t with rfl | rfl <;> decide

lemma bias_linear (l : Form n) (c : F) (hl : l ≠ 0) :
    bias (fun x => c + l x) = 0 := by
  obtain ⟨u, hu⟩ : ∃ u, l u = 1 := by
    by_contra! h
    exact hl (LinearMap.ext fun x => (z2_eq_zero_or_one _).resolve_right (h x))
  have he := Equiv.sum_comp (Equiv.addRight u) (fun x => sign (c + l x))
  simp only [Equiv.coe_addRight, map_add, hu, ← add_assoc, sign_flip, sum_neg_distrib] at he
  simp only [bias]
  omega

/-- Fourier expansion of a single AND, with the denominator cleared. -/
lemma sign_and (t u v : F) :
    2 * sign (t + u * v) = sign t + sign (t + u) + sign (t + v) - sign (t + u + v) := by
  rcases z2_eq_zero_or_one t with rfl | rfl <;>
    rcases z2_eq_zero_or_one u with rfl | rfl <;>
    rcases z2_eq_zero_or_one v with rfl | rfl <;> decide

lemma div_step {a : ℕ} (t u v : V n → F)
    (h : ∀ f ∈ [t, t+u, t+v, t+u+v], (2 : ℤ)^(a+1) ∣ bias f) :
    (2 : ℤ)^a ∣ bias (fun x => t x + u x * v x) := by
  have hd := dvd_sub (dvd_add (dvd_add (h t (by simp)) (h (t+u) (by simp)))
    (h (t+v) (by simp))) (h (t+u+v) (by simp))
  apply Int.dvd_of_mul_dvd_mul_left (show (2 : ℤ) ≠ 0 by decide)
  rw [← pow_succ', bias, Finset.mul_sum]
  simp only [sign_and, sum_add_distrib, sum_sub_distrib]
  exact hd

/-- Arbitrary affine readout of the prefix, including its primary wires. -/
lemma wires_div (P : MCProgram n m) (l : Form (n+m)) (c : F) :
    (2 : ℤ)^(n-m) ∣ bias (fun x => c + l (wires P x)) := by
  induction P generalizing c with
  | nil =>
    have h : ∀ x : V n, wires .nil x = x := fun x => (encode n).symm_apply_apply x
    simp only [h, Nat.sub_zero]
    by_cases hl : l = 0
    · simp [hl, bias, V, F, ZMod.card]
    · rw [bias_linear (n := n) l c hl]; exact dvd_zero _
  | @snoc m P g ih =>
    by_cases hm : n ≤ m
    · simp [Nat.sub_eq_zero_of_le (show n ≤ m+1 by omega)]
    let incl : V (n+m) →ₗ[F] V (n+m+1) := LinearMap.pi
      (Fin.lastCases 0 (fun i => LinearMap.proj i))
    let e : V (n+m+1) := Pi.single (Fin.last _) 1
    let a := l e
    have hw (x : V n) : wires (P.snoc g) x = incl (wires P x) +
        (aff g.left (wires P x) * aff g.right (wires P x)) • e := by
      funext i
      cases i using Fin.lastCases <;>
        simp [incl, e, wire_old, wire_last, Fin.castSucc_ne_last]
    simp_rw [hw, map_add, map_smul, smul_eq_mul, ← add_assoc,
      show ∀ u v : F, u*v*l e = a*u*v from fun _ _ => by unfold a; ring]
    apply div_step (fun x => c + (l.comp incl) (wires P x))
      (fun x => a * aff g.left (wires P x)) (fun x => aff g.right (wires P x))
    intro f hf
    rw [show n-(m+1)+1 = n-m by omega]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ih _ _
    · convert ih (l.comp incl + a • lin g.left) (c + a * boolToZ2 g.left.const) using 2
      funext x; simp [aff]; ring
    · convert ih (l.comp incl + lin g.right) (c + boolToZ2 g.right.const) using 2
      funext x; simp [aff]; ring
    · convert ih (l.comp incl + a • lin g.left + lin g.right)
        (c + a * boolToZ2 g.left.const + boolToZ2 g.right.const) using 2
      funext x; simp [aff]; ring

theorem walsh_two_adic_divisibility_mc (C : MCCircuit n 1) (a : Bits n) :
    (2 : ℤ)^(n-C.mcSize) ∣ walshSum (fun x => C.eval x 0) a := by
  let first : V (n+C.mcSize) →ₗ[F] V n := (LinearMap.fst _ _ _).comp (splitVec _ _).toLinearMap
  have hf (x : V n) : first (wires C.prog x) = x := by
    funext i
    change boolToZ2 (C.prog.evalWires (encode _ x) (i.castAdd C.mcSize)) = _
    rw [mcProgram_input_wire]
    exact boolToZ2_z2ToBool _
  unfold walshSum
  convert wires_div C.prog (lin (C.outputs 0) + (dot ((encode n).symm a)).comp first)
    (boolToZ2 (C.outputs 0).const) using 2
  funext x
  simp only [MCCircuit.eval, aff_eval, aff, LinearMap.add_apply, LinearMap.comp_apply,
    hf, add_assoc]
  rfl

lemma dimV (n : ℕ) : finrank F (V n) = n := by simp [V]

lemma small_kernel {X Y : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y] (L : X →ₗ[F] Y)
    (h : finrank F Y < finrank F X) : ∃ x, L x = 0 ∧ x ≠ 0 := by
  by_contra! hn
  have hin := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr hn)
  exact h.not_ge ((LinearMap.finrank_range_of_inj hin).symm.le.trans L.range.finrank_le)

/-- A nonzero combination which ignores the last m-1 gates.
This generalizes the prefix construction in Track 38 to arbitrary sizes. -/
lemma prefix_mask (C : MCCircuit n m) (hm : 1 ≤ m) (ht : m-1 ≤ C.mcSize) :
    ∃ (c : V m) (B : MCCircuit n 1), c ≠ 0 ∧ B.mcSize = C.mcSize - (m-1) ∧
    ∀ x, boolToZ2 (B.eval x 0) = dot c ((encode _).symm (C.eval x)) := by
  let t := C.mcSize - (m-1)
  let Φ : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin (m - 1) → ZMod 2) :=
    { toFun := fun c u => ∑ j : Fin m, c j * boolToZ2 ((C.outputs j).mask ⟨n + (t + u.1), by omega⟩)
      map_add' := fun c₁ c₂ => by
        funext u; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      map_smul' := fun r c => by
        funext u; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring }
  obtain ⟨c, hc_ker, hc_ne⟩ := small_kernel Φ (by change finrank F (V (m-1)) < finrank F (V m); rw [dimV, dimV]; omega)
  have hc_orth : ∀ u : Fin (m - 1),
      ∑ j : Fin m, c j * boolToZ2 ((C.outputs j).mask ⟨n + (t + u.1), by omega⟩) = 0 :=
    fun u => congrFun hc_ker u
  have ht_le : t ≤ C.mcSize := by omega
  let outAff : MCAffine (n + t) :=
    { const := z2ToBool (∑ j : Fin m, c j * boolToZ2 (C.outputs j).const)
      mask := fun i => z2ToBool (∑ j : Fin m, c j * boolToZ2 ((C.outputs j).mask ⟨i.1, by omega⟩)) }
  let C' : MCCircuit n 1 :=
    { mcSize := t
      prog := mcProgramPrefix C.prog t ht_le
      outputs := fun _ => outAff }
  refine ⟨c, C', hc_ne, rfl, fun x => ?_⟩
  change boolToZ2 (outAff.eval ((mcProgramPrefix C.prog t ht_le).evalWires x)) =
    ∑ j : Fin m, c j * boolToZ2 ((C.outputs j).eval (C.prog.evalWires x))
  rw [mcAffine_eval_z2]
  simp_rw [mcAffine_eval_z2, mul_add, Finset.sum_add_distrib]
  simp only [outAff, boolToZ2_z2ToBool]
  congr 1
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (n + C.mcSize) => i.1 < n + t)]
  have hhi0 : ∑ i ∈ Finset.univ.filter (fun i : Fin (n + C.mcSize) => ¬ i.1 < n + t),
      ∑ j : Fin m, c j * boolToZ2 ((C.outputs j).mask i) * boolToZ2 (C.prog.evalWires x i) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hge : n + t ≤ i.1 := by simp at hi; omega
    have hfac : ∑ j : Fin m, c j * boolToZ2 ((C.outputs j).mask i) * boolToZ2 (C.prog.evalWires x i) =
        (∑ j : Fin m, c j * boolToZ2 ((C.outputs j).mask i)) * boolToZ2 (C.prog.evalWires x i) := by
      rw [Finset.sum_mul]
    rw [hfac]
    have hfin : i = ⟨n + (t + (i.1 - (n + t))), by omega⟩ := by ext; simp; omega
    have hu_lt : i.1 - (n + t) < m - 1 := by omega
    have horth := hc_orth ⟨i.1 - (n + t), hu_lt⟩
    rw [hfin, horth, zero_mul]
  rw [hhi0, add_zero]
  refine Finset.sum_bij (fun i _ => (⟨i.1, by omega⟩ : Fin (n + C.mcSize))) (fun i _ => by simp [i.isLt])
    (fun i₁ _ i₂ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
    (fun i hi => ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun i _ => ?_)
  rw [Finset.sum_mul, mcProgramPrefix_evalWires C.prog t ht_le x i]

lemma zero_mask (C : MCCircuit n 1) :
    (2 : ℤ)^(n-C.mcSize) ∣ bias (fun x => boolToZ2 (C.eval (encode _ x) 0)) := by
  simpa [walshSum, dot_apply, encode] using walsh_two_adic_divisibility_mc C (fun _ => false)

lemma field_separates (hk : 1 ≤ k) {l : GF k →ₗ[F] F} (hl : l ≠ 0)
    {u : GF k} (hu : u ≠ 0) : ∃ z, l (u * fieldVec hk z) ≠ 0 := by
  by_contra! h
  apply hl
  refine LinearMap.ext fun v => ?_
  simpa [mul_inv_cancel_left₀ hu] using h ((fieldVec hk).symm (u⁻¹*v))

open scoped Classical

lemma field_bias (hk : 1 ≤ k) {l : GF k →ₗ[F] F} (hl : l ≠ 0) (u : GF k) :
    (∑ z, sign (l (u * fieldVec hk z))) = if u = 0 then (2 : ℤ)^k else 0 := by
  classical
  by_cases hu : u = 0
  · simp [hu, sign, V, F, ZMod.card]
  rw [ite_eq_right hu]
  let a : Form k := (l.comp (LinearMap.mulLeft F u)).comp (fieldVec hk).toLinearMap
  obtain ⟨z, hz⟩ := field_separates hk hl hu
  have ha : a ≠ 0 := fun h => hz (DFunLike.congr_fun h z)
  simpa only [zero_add, bias] using! bias_linear a 0 ha

lemma dim_card (n : ℕ) : Fintype.card (V n) = 2^n := by simp [V, F, ZMod.card]

lemma tr_bias (hk : 1 ≤ k) :
    bias (fun x => boolToZ2 (trGF2kTripleMul k hk (encode _ x) 0)) =
    (2 : ℤ)^k * (2^(k+1)-1) := by
  classical
  let f := fun p : V k × V k × V k => sign (trProd hk p.1 p.2.1 p.2.2)
  simp only [bias, trGF2kTripleMul, Equiv.symm_apply_apply, boolToZ2_z2ToBool]
  change (∑ x, f ((blocks k).toEquiv x)) = _
  rw [Equiv.sum_comp (blocks k).toEquiv f, Fintype.sum_prod_type]
  have h (x : V k) : (∑ y, ∑ z, sign (trProd hk x y z)) =
      (2:ℤ)^k + if x = 0 then (2^k-1)*2^k else 0 := by
    simp_rw [trProd, field_bias hk (Algebra.trace_ne_zero F (GF k))]
    by_cases hx : x = 0
    · simp [hx]; ring
    · simp [mul_eq_zero, hx]
  simp only [f, Fintype.sum_prod_type, h, sum_add_distrib, Fintype.sum_ite_eq',
    sum_const, card_univ, dim_card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring


def split3 (p r : ℕ) : V (p+(r+r)) ≃ₗ[F] V p × V r × V r :=
  (splitVec p (r+r)).trans ((LinearEquiv.refl F _).prodCongr (splitVec r r))

lemma fold_eq (p : V n) (s : List (Fin n)) (b : Bool) :
    (s.foldl (fun a i => a && z2ToBool (p i)) b) = true ↔
      b = true ∧ ∀ i ∈ s, p i = 1 := by
  induction s generalizing b with
  | nil => simp
  | cons i s ih => rw [List.foldl_cons, ih]; simp [z2ToBool, and_assoc]

def fieldMul (hk : 1 ≤ k) (x y : V k) : V k :=
  (fieldVec hk).symm (fieldVec hk x * fieldVec hk y)

lemma beyond_eval (D : ℕ) (hk : 1 ≤ k) (x : V ((D-2)+(k+k))) :
    (encode k).symm (beyondSharpTarget D k hk (encode _ x)) =
    let p := split3 (D-2) k x
    if p.1 = fun _ => 1 then fieldMul hk p.2.1 p.2.2 else 0 := by
  let p := split3 (D-2) k x
  let b := (List.finRange (D-2)).foldl (fun a i => a && z2ToBool (p.1 i)) true
  have hb : b = true ↔ p.1 = fun _ => 1 := by simp [b, fold_eq, funext_iff]
  have hy (j : Fin k) : x ⟨D-2+k+j.val, by omega⟩ = p.2.2 j :=
    congrArg x (Fin.ext (Nat.add_assoc _ _ _))
  funext i
  simp only [encode, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, beyondSharpTarget, boolToZ2_z2ToBool, hy]
  change boolToZ2 (b && z2ToBool (fieldMul hk p.2.1 p.2.2 i)) =
    (if p.1 = fun _ => 1 then fieldMul hk p.2.1 p.2.2 else 0) i
  cases h : b <;> simp [h] at hb ⊢ <;> simp [hb]

lemma masked_field (hk : 1 ≤ k) {c : V k} (hc : c ≠ 0) :
    (dot c).comp (fieldVec hk).symm.toLinearMap ≠ 0 := by
  intro h
  exact dot_ne hc (LinearMap.ext fun x => by simpa using DFunLike.congr_fun h (fieldVec hk x))

lemma beyond_bias (D : ℕ) (hk : 1 ≤ k) {c : V k} (hc : c ≠ 0) :
    bias (fun x => dot c ((encode _).symm (beyondSharpTarget D k hk (encode _ x)))) =
    (2:ℤ)^k * ((2^(D-2)-1)*2^k + 1) := by
  let f := fun p : V (D-2) × V k × V k =>
    sign (dot c (if p.1 = fun _ => 1 then fieldMul hk p.2.1 p.2.2 else 0))
  simp only [bias, beyond_eval]
  change ∑ x, f ((split3 (D-2) k).toEquiv x) = _
  rw [Equiv.sum_comp, Fintype.sum_prod_type]
  have h (p : V (D-2)) : (∑ v, f (p,v)) =
      (2:ℤ)^k * 2^k + if p = fun _ => 1 then 2^k - 2^k*2^k else 0 := by
    rw [Fintype.sum_prod_type]
    by_cases hp : p = fun _ => 1
    · simp only [f, hp, ↓reduceIte, add_sub_cancel]
      have h' (x : V k) : (∑ y, sign (dot c (fieldMul hk x y))) =
          if x = 0 then (2:ℤ)^k else 0 := by
        simpa only [map_eq_zero_iff _ (fieldVec hk).injective] using!
          field_bias hk (masked_field hk hc) (fieldVec hk x)
      simp [h']
    · simp [f, hp, sign]
  simp only [h, sum_add_distrib, Fintype.sum_ite_eq', sum_const, card_univ,
    dim_card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

lemma valuation_floor {s r : ℕ} {a : ℤ} (h : (2:ℤ) ^ s ∣ 2^r * a)
    (ha : ¬ (2:ℤ) ∣ a) : s ≤ r := by
  by_contra! hn
  have hd := (pow_dvd_pow (2:ℤ) hn).trans h
  rw [pow_succ] at hd
  exact ha (Int.dvd_of_mul_dvd_mul_left (by positivity) hd)

theorem beyondSharpTarget_unrestricted_mc_ge_D_add_2r_sub_3 (D r : ℕ) (hD : 2 ≤ D) (hr : 2 ≤ r)
    (C : MCCircuit ((D-2)+(r+r)) r) (hC : C.computes (beyondSharpTarget D r (by omega))) :
    D + 2*r - 3 ≤ C.mcSize := by
  have h0 := (beyondSharpTarget_mc_ge_add_sub_one D r hD hr).2.1 C hC
  obtain ⟨c, B, hc, hB, he⟩ := prefix_mask C (by omega) (by omega)
  unfold MCCircuit.computes at hC
  have hd := zero_mask B
  simp_rw [he, hC, beyond_bias D (by omega : 1 ≤ r) hc] at hd
  have h2 : (2:ℤ) ∣ 2^r := dvd_pow_self _ (by omega)
  have := valuation_floor hd (fun h => by
    have hh := dvd_sub h (dvd_mul_of_dvd_right h2 ((2:ℤ)^(D-2)-1))
    norm_num at hh)
  omega

theorem beyondSharpTarget_unrestricted_b2_ge_D_add_2r_sub_3 (D r : ℕ) (hD : 2 ≤ D) (hr : 2 ≤ r)
    (B : B2Circuit ((D-2)+(r+r)) r) (hB : B.computes (beyondSharpTarget D r (by omega))) :
    D + 2*r - 3 ≤ B.nonlinearGateCount := by
  rw [← b2Circuit_to_mcCircuit_mcSize]
  exact beyondSharpTarget_unrestricted_mc_ge_D_add_2r_sub_3 D r hD hr _
    (fun x => (b2Circuit_to_mcCircuit_eval B x).trans (hB x))

theorem trGF2kTripleMul_unrestricted_mc_ge_two_k (hk : 1 ≤ k) (C : MCCircuit (3*k) 1)
    (hC : C.computes (trGF2kTripleMul k hk)) : 2*k ≤ C.mcSize := by
  unfold MCCircuit.computes at hC
  have hd := zero_mask C
  simp_rw [hC, tr_bias] at hd
  have := valuation_floor hd (fun h => by rw [pow_succ] at h; omega)
  omega

theorem trGF2kTripleMul_unrestricted_b2_ge_two_k (hk : 1 ≤ k) (B : B2Circuit (3*k) 1)
    (hB : B.computes (trGF2kTripleMul k hk)) : 2*k ≤ B.nonlinearGateCount := by
  rw [← b2Circuit_to_mcCircuit_mcSize]
  exact trGF2kTripleMul_unrestricted_mc_ge_two_k hk _
    (fun x => (b2Circuit_to_mcCircuit_eval B x).trans (hB x))

end
end RhoFloor.Frontier.Track45
