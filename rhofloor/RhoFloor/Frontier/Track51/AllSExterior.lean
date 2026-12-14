module

public import RhoFloor.Frontier.Track38.BeyondDegreeCore
public import RhoFloor.Frontier.Track43.MixedDiffEngine
public import RhoFloor.Frontier.Track43.SpareGateDichotomy
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Restriction of Boolean circuits and the all-s exterior obstruction -/

@[expose] public section

namespace RhoFloor.Frontier.Track51

open Module Submodule
open RhoFloor.Frontier.Track38 RhoFloor.Frontier.Track43

local notation "𝔽" => ZMod 2
local notation "V" n:max => (Fin n → 𝔽)
local notation "X" n:max => (Fin n → Bool)
variable {n N m k t d D : ℕ}

def bits (x : X n) : V n := fun i => boolToZ2 (x i)
def asBool (v : V n) : X n := fun i => z2ToBool (v i)
def pull (E : V n →ₗ[𝔽] V N) (x : X n) : X N := asBool (E (bits x))

@[simp] lemma bits_asBool (v : V n) : bits (asBool v) = v := by
  funext i; simp [bits, asBool]

@[simp] lemma asBool_bits (x : X n) : asBool (bits x) = x := by
  funext i; simp [bits, asBool]

@[simp] lemma bits_pull (E : V n →ₗ[𝔽] V N) (x : X n) : bits (pull E x) = E (bits x) :=
  bits_asBool _

lemma bits_xor (x y : X n) : bits (fun i => xor (x i) (y i)) = bits x + bits y :=
  funext fun _ => boolToZ2_xor _ _

lemma pull_diff (E : V n →ₗ[𝔽] V N) (f : F2Fun N) (u : X n) :
    boolDiff u (f ∘ pull E) = boolDiff (pull E u) f ∘ pull E := by
  funext x
  have he : pull E (fun i => xor (x i) (u i)) = fun i => xor (pull E x i) (pull E u i) := by
    apply Function.LeftInverse.injective (show Function.LeftInverse asBool (@bits N) from asBool_bits)
    rw [bits_xor, bits_pull, bits_pull, bits_pull, bits_xor, map_add]
  simp only [boolDiff, Function.comp_apply, he]

lemma dual_eval (φ : Dual 𝔽 (V n)) (x : X n) :
    evalLin ((dotProductEquiv 𝔽 (Fin n)).symm φ) x = φ (bits x) :=
  DFunLike.congr_fun ((dotProductEquiv 𝔽 (Fin n)).apply_symm_apply φ) _

lemma poly_pull (E : V n →ₗ[𝔽] V N) {f : F2Fun N} (hf : f ∈ PolyLe N d) :
    f ∘ pull E ∈ PolyLe n d := by
  have hcoord (i : Fin N) : (fun x => boolToZ2 (pull E x i)) ∈ PolyLe n 1 := by
    let φ : Dual 𝔽 (V n) := (LinearMap.proj i).comp E
    have he : (fun x => boolToZ2 (pull E x i)) = evalLin ((dotProductEquiv 𝔽 _).symm φ) := by
      funext x
      rw [dual_eval]
      exact congrFun (bits_pull E x) i
    rw [he]; exact evalLin_mem_polyLe _
  have hmon (s : Finset (Fin N)) : monom s ∘ pull E ∈ PolyLe n s.card := by
    induction s using Finset.induction_on with
    | empty => simpa [Function.comp_def, monom] using
        (const_mem_polyLe (N := n) (d := 0) 1)
    | @insert i s hi ih =>
      rw [Finset.card_insert_of_notMem hi]
      convert polyLe_mul ih (hcoord i) using 1
      funext x; simp [monom, hi, mul_comm]
  refine Submodule.span_induction (p := fun g _ => g ∘ pull E ∈ PolyLe n d)
    ?_ (Submodule.zero_mem _) (fun _ _ _ _ => Submodule.add_mem _) (fun c _ _ => Submodule.smul_mem _ c) hf
  rintro _ ⟨s,hs,rfl⟩
  exact polyLe_mono hs (hmon s)

private lemma affine_comp (L : MCAffine N) (A : Fin N → MCAffine n) :
    ∃ M : MCAffine n, ∀ x, M.eval x = L.eval (fun i => (A i).eval x) := by
  refine ⟨⟨z2ToBool (boolToZ2 L.const + ∑ i, boolToZ2 (L.mask i) * boolToZ2 (A i).const),
    fun j => z2ToBool (∑ i, boolToZ2 (L.mask i) * boolToZ2 ((A i).mask j))⟩, fun x => ?_⟩
  apply boolToZ2_injective
  simp only [mcAffine_eval_z2, boolToZ2_z2ToBool, mul_add, Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_mul, mul_assoc, add_assoc]
  rw [Finset.sum_comm]

private lemma affine_extend (L : MCAffine n) :
    ∃ M : MCAffine (n+1), ∀ x b, M.eval (Fin.snoc (α := fun _ => Bool) x b) = L.eval x := by
  refine ⟨mcAffCastSucc L, fun x b => ?_⟩
  apply boolToZ2_injective
  simp [mcAffine_eval_z2, mcAffCastSucc, Fin.sum_univ_castSucc]

private lemma affine_var (i : Fin n) (x : X n) : (mcAffVar i).eval x = x i := by
  apply boolToZ2_injective
  rw [mcAffine_eval_z2, Finset.sum_eq_single i]
  · simp [mcAffVar, boolToZ2]
  · intro j _ hj; simp [mcAffVar,beq_false_of_ne hj]
  · simp

private lemma compile_program (P : MCProgram N k) (A : Fin N → MCAffine n) :
    ∃ (R : MCProgram n k) (T : Fin (N+k) → MCAffine (n+k)),
      ∀ x i, (T i).eval (R.evalWires x) = P.evalWires (fun j => (A j).eval x) i := by
  induction P with
  | nil => exact ⟨.nil,A,fun _ _ => rfl⟩
  | @snoc k P G ih =>
    obtain ⟨R,T,h⟩ := ih
    obtain ⟨L,hL⟩ := affine_comp G.left T
    obtain ⟨M,hM⟩ := affine_comp G.right T
    choose U hU using fun i => affine_extend (T i)
    refine ⟨.snoc R ⟨L,M⟩, Fin.snoc (α := fun _ => MCAffine (n+k+1)) U
      (mcAffVar (Fin.last _)), fun x i => ?_⟩
    cases i using Fin.lastCases with
    | last => simp only [MCProgram.evalWires, Fin.snoc_last, affine_var, hL, hM, h]; exact Fin.snoc_last ..
    | cast j => simp only [MCProgram.evalWires, Fin.snoc_castSucc, hU, h]

lemma compile_affine (C : MCCircuit N 1) (A : Fin N → MCAffine n) :
    ∃ R : MCCircuit n 1, R.mcSize = C.mcSize ∧
      ∀ x, R.eval x 0 = C.eval (fun j => (A j).eval x) 0 := by
  obtain ⟨P,T,h⟩ := compile_program C.prog A
  obtain ⟨L,hL⟩ := affine_comp (C.outputs 0) T
  exact ⟨⟨C.mcSize,P,fun _ => L⟩,rfl,fun x => by simp [MCCircuit.eval,hL,h]⟩

lemma peel_circuit (P : MCProgram N (k+1)) (out : MCAffine (N+(k+1))) :
    ∃ (G : MCGate N) (C : MCCircuit (N+1) 1), C.mcSize = k ∧
      ∀ x, out.eval (P.evalWires x) =
        C.eval (Fin.snoc (α := fun _ => Bool) x (G.left.eval x && G.right.eval x)) 0 := by
  refine ⟨(peelFirstGate P).1, ⟨k,(peelFirstGate P).2,fun _ => out.castLen (by omega)⟩,
    rfl, fun x => ?_⟩
  exact (mcAffine_castLen_eval_eq (by omega : N+(k+1) = N+1+k) out _ _
    (fun i => peelFirstGate_evalWires P x i)).symm

private lemma affine_linear (E : V n →ₗ[𝔽] V N) (i : Fin N) :
    ∃ L : MCAffine n, ∀ x, L.eval x = pull E x i := by
  let φ : Dual 𝔽 (V n) := (LinearMap.proj i).comp E
  let a := (dotProductEquiv 𝔽 _).symm φ
  refine ⟨⟨false,asBool a⟩, fun x => boolToZ2_injective ?_⟩
  rw [mcAffine_eval_z2, show boolToZ2 false = 0 from rfl, zero_add]
  simp only [asBool, boolToZ2_z2ToBool]
  exact (dual_eval φ x).trans (congrFun (bits_pull E x) i).symm

lemma ker_chart (a : V (n+1)) (ha : a ≠ 0) :
    ∃ E : V n →ₗ[𝔽] V (n+1), Function.Injective E ∧ ∀ x, dotProduct a (E x) = 0 := by
  let φ := dotProductEquiv 𝔽 _ a
  have hφ : φ ≠ 0 := (map_ne_zero_iff _ (dotProductEquiv 𝔽 _).injective).mpr ha
  have hd : finrank 𝔽 (LinearMap.ker φ) = n := by
    have := Dual.finrank_ker_add_one_of_ne_zero hφ
    rw [finrank_fin_fun] at this
    omega
  let e : V n ≃ₗ[𝔽] LinearMap.ker φ := LinearEquiv.ofFinrankEq _ _ (by rw [finrank_fin_fun,hd])
  exact ⟨(LinearMap.ker φ).subtype.comp e.toLinearMap,
    Subtype.val_injective.comp e.injective, fun x => (e x).2⟩

private lemma gate_chart (G : MCGate (n+1)) :
    ∃ (E : V n →ₗ[𝔽] V (n+1)) (L : MCAffine n), Function.Injective E ∧
      ∀ x, L.eval x = (G.left.eval (pull E x) && G.right.eval (pull E x)) := by
  let a := bits G.left.mask
  obtain ⟨E,he,ha⟩ : ∃ E : V n →ₗ[𝔽] V (n+1), Function.Injective E ∧
      ∀ x, dotProduct a (E x) = 0 := by
    by_cases hz : a = 0
    · have h : (Pi.single (Fin.last n) 1 : V (n+1)) ≠ 0 :=
        fun h => (one_ne_zero (α := 𝔽)) (by simpa using congrFun h (Fin.last n))
      obtain ⟨E,he,_⟩ := ker_chart _ h
      exact ⟨E,he,by simp [hz]⟩
    exact ker_chart a hz
  choose A hA using affine_linear E
  obtain ⟨L,hL⟩ := affine_comp G.right A
  have hl (x : X n) : G.left.eval (pull E x) = G.left.const := by
    apply boolToZ2_injective
    rw [mcAffine_eval_z2]
    change _ + dotProduct a (bits (pull E x)) = _
    rw [bits_pull,ha,add_zero]
  refine ⟨E, if G.left.const then L else mcAffConst false, he, fun x => ?_⟩
  rw [hl]
  cases G.left.const
  · apply boolToZ2_injective
    simp [mcAffConst, mcAffine_eval_z2]
  · simpa [hA] using hL x

/-- Eliminate one gate per hyperplane, leaving the exact codimension visible. -/
theorem restrict_spare_gates (C : MCCircuit N 1) (h : C.mcSize ≤ D + t) (hn : n + t = N) :
    ∃ (E : V n →ₗ[𝔽] V N) (R : MCCircuit n 1), Function.Injective E ∧ R.mcSize ≤ D ∧
      ∀ x, R.eval x 0 = C.eval (pull E x) 0 := by
  induction t generalizing N with
  | zero =>
    simp only [Nat.add_zero] at hn h
    subst N
    exact ⟨LinearMap.id,C,Function.injective_id,h,fun x => by simp [pull]⟩
  | succ t ih =>
    obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
    obtain ⟨E,R,he,hr,hs⟩ : ∃ (E : V p →ₗ[𝔽] V (p+1)) (R : MCCircuit p 1),
        Function.Injective E ∧ R.mcSize ≤ D+t ∧ ∀ x, R.eval x 0 = C.eval (pull E x) 0 := by
      rcases C with ⟨k,P,O⟩
      cases k with
      | zero =>
        obtain ⟨E,he,_⟩ := ker_chart (Pi.single (Fin.last p) 1)
          (fun hz => (one_ne_zero (α := 𝔽)) (by simpa using congrFun hz (Fin.last p)))
        choose A hA using affine_linear E
        obtain ⟨R,hr,hs⟩ := compile_affine (N := p+1) ⟨0,P,O⟩ A
        exact ⟨E,R,he,hr.le.trans (Nat.zero_le _),fun x => by simpa [hA] using hs x⟩
      | succ k =>
        obtain ⟨G,C,hC,hg⟩ := peel_circuit P (O 0)
        obtain ⟨E,L,he,hl⟩ := gate_chart G
        choose A hA using affine_linear E
        obtain ⟨R,hr,hs⟩ := compile_affine C (Fin.snoc (α := fun _ => MCAffine p) A L)
        refine ⟨E,R,he,by dsimp only at h; omega,fun x => ?_⟩
        change _ = (O 0).eval (P.evalWires _)
        rw [hs,hg]
        congr 2
        funext i
        cases i using Fin.lastCases <;> simp [hl,hA]
    obtain ⟨F,T,hf,ht,hu⟩ := ih R hr (by omega)
    refine ⟨E.comp F,T,he.comp hf,ht,fun x => ?_⟩
    rw [hu,hs]
    simp [pull]

private lemma chart_forms (E : V n →ₗ[𝔽] V N) (he : Function.Injective E) (hn : n + t = N) :
    ∃ a : Fin t → V N, LinearIndependent 𝔽 a ∧
      (∀ x, (∀ i, dotProduct (a i) x = 0) ↔ x ∈ LinearMap.range E) ∧
      ∀ l ∈ span 𝔽 (Set.range a), ∀ x, dotProduct l (E x) = 0 := by
  let U := LinearMap.range E
  have hd : finrank 𝔽 ((V N) ⧸ U) = t := by
    have hh := Submodule.finrank_quotient_add_finrank U
    unfold U at *
    rw [LinearMap.finrank_range_of_inj he, finrank_fin_fun, finrank_fin_fun] at hh
    omega
  let e : ((V N) ⧸ U) ≃ₗ[𝔽] V t := LinearEquiv.ofFinrankEq _ _ (by rw [hd,finrank_fin_fun])
  let p := e.toLinearMap.comp U.mkQ
  have hp : Function.Surjective p := e.surjective.comp U.mkQ_surjective
  have hz (x : V N) : p x = 0 ↔ x ∈ U := by
    change e (U.mkQ x) = 0 ↔ _
    rw [map_eq_zero_iff _ e.injective, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  let a := fun i : Fin t => (dotProductEquiv 𝔽 _).symm ((LinearMap.proj i).comp p)
  have ha (i : Fin t) (x : V N) : dotProduct (a i) x = p x i :=
    DFunLike.congr_fun ((dotProductEquiv 𝔽 (Fin N)).apply_symm_apply
      ((LinearMap.proj i).comp p)) x
  refine ⟨a,?_,fun x => ?_,?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    obtain ⟨x,hx⟩ := hp (Pi.single i 1)
    have hh := congrArg (fun l : V N => dotProduct l x) hc
    simp only [sum_dotProduct, smul_dotProduct, ha, hx, zero_dotProduct] at hh
    simpa [Pi.single_apply] using hh
  · rw [← show (p x = 0 ↔ x ∈ LinearMap.range E) from hz x, funext_iff]
    simp only [ha,Pi.zero_apply]
  · intro l hl x
    change (dotProductEquiv 𝔽 _ l) (E x) = 0
    induction hl using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i,rfl⟩ := hv
      exact (ha i _).trans (congrFun ((hz _).mpr ⟨x,rfl⟩) i)
    | zero => simp
    | add v w _ _ hv hw => simp [hv,hw]
    | smul c v _ hv => simp [hv]

private lemma shift_mask (a : Fin t → V N) (s : Finset (Fin t)) :
    (∏ i ∈ s, (evalLin (a i) + 1)) - linProdOn a s ∈ PolyLt N s.card := by
  induction s using Finset.induction_on with
  | empty => simp [show linProdOn a ∅ = 1 by funext x; simp [linProdOn]]
  | @insert i s hi ih =>
    have hp := polyLe_mul_polyLt (evalLin_mem_polyLe (a i)) ih
    rw [Nat.add_comm] at hp
    have hh : (∏ j ∈ s, (evalLin (a j) + 1)) ∈ PolyLe N s.card := by
      have h := Submodule.add_mem (PolyLe N s.card)
        (polyLt_mono (Nat.le_succ _) ih) (linProdOn_mem_polyLe a s)
      rwa [sub_add_cancel] at h
    have he : linProdOn a (insert i s) = evalLin (a i) * linProdOn a s := by
      funext x; simp [linProdOn,hi]
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, he, add_mul,one_mul,
      add_sub_right_comm, ← mul_sub]
    exact Submodule.add_mem _ hp hh

/-- A drop by one on the common kernel transfers to the blade product. -/
lemma lift_drop (E : V n →ₗ[𝔽] V N) (he : Function.Injective E)
    (a : Fin t → V N) (ha : ∀ x, (∀ i, dotProduct (a i) x = 0) ↔ x ∈ LinearMap.range E)
    {f : F2Fun N} (hf : f ∈ PolyLe N (d+1)) (h : f ∘ pull E ∈ PolyLe n d) :
    linProd a * f ∈ PolyLe N (t+d) := by
  obtain ⟨P,hP⟩ := E.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr he)
  let g := (f ∘ pull E) ∘ pull P
  have hg : g ∈ PolyLe N d := poly_pull P h
  let A := ∏ i, (evalLin (a i) + 1)
  have hA : A * f = A * g := by
    funext x
    by_cases hx : ∀ i, dotProduct (a i) (bits x) = 0
    · obtain ⟨v,hv⟩ := (ha _).mp hx
      have hi : P (E v) = v := DFunLike.congr_fun hP v
      have hfix : pull E (pull P x) = x := by
        unfold pull
        rw [bits_asBool, ← hv, hi, hv, asBool_bits]
      simp [g, hfix]
    · push Not at hx
      obtain ⟨i,hi⟩ := hx
      have hone : evalLin (a i) x = 1 := (z2_eq_zero_or_one _).resolve_left hi
      have hz : A x = 0 := by
        rw [show A x = ∏ j, (evalLin (a j) x + 1) by simp [A,Finset.prod_apply]]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hone,z2_add_self])
      simp [hz]
  have hmask : A - linProd a ∈ PolyLt N t := by
    simpa only [A,linProdOn_univ,Finset.card_univ,Fintype.card_fin] using shift_mask a Finset.univ
  have hAt : A ∈ PolyLe N t := by
    have ht := Submodule.add_mem (PolyLe N t)
      (polyLt_mono (Nat.le_succ _) hmask) (linProd_mem_polyLe a)
    rwa [sub_add_cancel] at ht
  have h1 := polyLt_mul_polyLe hmask hf
  rw [← Nat.add_assoc] at h1
  have h2 := Submodule.sub_mem (PolyLe N (t+d)) (polyLe_mul hAt hg) h1
  rwa [← hA,sub_mul,sub_sub_cancel] at h2

theorem mcCircuit_all_s_exterior_dichotomy {N D s : ℕ}
    (hs : 1 ≤ s) (hN : s ≤ N) (hD : 2 ≤ D)
    (C : MCCircuit N 1) (hsz : C.mcSize ≤ D + s - 1)
    (hdeg : (fun x => boolToZ2 (C.eval x 0)) ∈ PolyLe N D) :
    ∃ ℓ : Fin (s - 1) → Fin N → ZMod 2,
      LinearIndependent (ZMod 2) ℓ ∧
      let B : F2Fun N := fun x => ∏ i : Fin (s - 1), evalLin (ℓ i) x
      let H : F2Fun N := fun x => boolToZ2 (C.eval x 0)
      (∃ ℓs : Fin N → ZMod 2, ℓs ∉ Submodule.span (ZMod 2) (Set.range ℓ) ∧
        evalLin ℓs * (B * H) ∈ PolyLe N (D + s - 1)) ∨
      (∃ W : Submodule (ZMod 2) (Fin N → ZMod 2),
        (∀ i : Fin (s - 1), ∀ u ∈ W, dotProduct (ℓ i) u = 0) ∧
        N ≤ Module.finrank (ZMod 2) W + (D + s + 1) ∧
        ∀ u : Fin N → Bool, (fun i => boolToZ2 (u i)) ∈ W →
          boolDiff u (B * H) ∈ PolyLe N (D + s - 3)) := by
  let n := N - (s-1)
  let H : F2Fun N := fun x => boolToZ2 (C.eval x 0)
  have hn : n + (s-1) = N := by omega
  obtain ⟨E,R,he,hr,hrx⟩ := restrict_spare_gates (D := D) C (by omega) hn
  obtain ⟨a,ha,hker,hspan⟩ := chart_forms E he hn
  refine ⟨a,ha,?_⟩
  have heval : (fun x => boolToZ2 (R.eval x 0)) = H ∘ pull E := by
    funext x; simp [hrx,H]
  have hres := mcCircuit_s1_exterior_dichotomy (by omega : 1 ≤ n) hD R hr
    (by rw [heval]; exact poly_pull E hdeg)
  dsimp only at hres
  rw [heval] at hres
  rcases hres with ⟨l,hl,hd⟩ | ⟨W,hw,hd⟩
  · obtain ⟨φ,hφ⟩ := LinearMap.dualMap_surjective_of_injective he (dotProductEquiv 𝔽 _ l)
    let u := (dotProductEquiv 𝔽 _).symm φ
    have hp (v : V n) : dotProduct u (E v) = dotProduct l v :=
      (DFunLike.congr_fun ((dotProductEquiv 𝔽 _).apply_symm_apply φ) (E v)).trans
        (DFunLike.congr_fun hφ v)
    refine Or.inl ⟨u,fun hu => hl ?_,?_⟩
    · apply (dotProductEquiv 𝔽 _).injective
      rw [map_zero]
      exact LinearMap.ext fun v => (hp v).symm.trans (hspan u hu v)
    · have hpull : (evalLin u * H) ∘ pull E = evalLin l * (H ∘ pull E) := by
        funext x
        change dotProduct u (bits (pull E x)) * _ = dotProduct l (bits x) * _
        rw [bits_pull,hp]; rfl
      change evalLin u * (linProd a * H) ∈ _
      rw [mul_left_comm,show D+s-1 = s-1+D by omega]
      apply lift_drop E he a hker
      · rw [Nat.add_comm]; exact polyLe_mul (evalLin_mem_polyLe u) hdeg
      · rwa [hpull]
  · refine Or.inr ⟨W.map E,?_,?_,?_⟩
    · rintro i _ ⟨v,_,rfl⟩
      exact (hker (E v)).mpr ⟨v,rfl⟩ i
    · rw [← (Submodule.equivMapOfInjective E he W).finrank_eq]; omega
    · intro u hu
      obtain ⟨v,hv,hev⟩ := hu
      have hu' : pull E (asBool v) = u := by
        unfold pull; rw [bits_asBool,hev]; exact asBool_bits u
      have hdiff := hd (asBool v) (by change bits _ ∈ W; rwa [bits_asBool])
      rw [pull_diff, hu'] at hdiff
      have hann : boolDiff u (linProd a) = 0 :=
        boolDiff_linProdOn_of_ann a _ u fun i _ => (hker _).mpr ⟨v,hev⟩ i
      change boolDiff u (linProd a * H) ∈ _
      rw [boolDiff_mul,hann,zero_mul,zero_add,zero_mul,add_zero,
        show D+s-3 = (s-1)+(D-2) by omega]
      exact lift_drop E he a hker (boolDiff_mem_polyLe u
        (polyLe_mono (by omega : D ≤ D-2+1+1) hdeg)) hdiff

/-- Prefix extraction with an arbitrary integral gate cutoff. -/
theorem prefix_lower_bound (hm : 1 ≤ m) (func : X N → Fin m → Bool)
    (hobs : ∀ c : Fin m → 𝔽, c ≠ 0 → ∀ R : MCCircuit N 1, R.mcSize ≤ D →
      (fun x => boolToZ2 (R.eval x 0)) ≠ fun x => ∑ j, c j * boolToZ2 (func x j)) :
    (∀ C : MCCircuit N m, C.computes func → D+m ≤ C.mcSize) ∧
    (∀ B : B2Circuit N m, B.computes func → D+m ≤ B.nonlinearGateCount) := by
  suffices h : ∀ C : MCCircuit N m, C.computes func → D+m ≤ C.mcSize by
    refine ⟨h, fun B hB => ?_⟩
    rw [← b2Circuit_to_mcCircuit_mcSize B]
    exact h _ (fun x => by rw [b2Circuit_to_mcCircuit_eval,hB x])
  intro C hC
  by_contra hlt; push Not at hlt
  have hex : ∃ (c : Fin m → ZMod 2) (C' : MCCircuit N 1),
      c ≠ 0 ∧ C'.mcSize ≤ D ∧
      (fun x => boolToZ2 (C'.eval x 0)) = (fun x => ∑ j : Fin m, c j * boolToZ2 (func x j)) := by
    by_cases hleD : C.mcSize ≤ D
    · let j0 : Fin m := ⟨0, hm⟩
      let c : Fin m → ZMod 2 := Pi.single j0 (1 : ZMod 2)
      let C' : MCCircuit N 1 := ⟨C.mcSize, C.prog, fun _ => C.outputs j0⟩
      refine ⟨c, C', fun h0 => (one_ne_zero (α := ZMod 2)) (by simpa [c] using congrFun h0 j0), hleD, ?_⟩
      funext x
      rw [Finset.sum_eq_single j0]
      · simp only [c, Pi.single_eq_same, one_mul, C', MCCircuit.eval]
        exact congrArg boolToZ2 (congrFun (hC x) j0)
      · intro j _ hj; simp [c, Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ j0) h
    · push Not at hleD
      let rem := C.mcSize - D
      have hrem_lt : rem < m := by omega
      let Φ : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin rem → ZMod 2) :=
        { toFun := fun c u => ∑ j : Fin m, c j * boolToZ2 ((C.outputs j).mask ⟨N + (D + u.1), by omega⟩)
          map_add' := fun c₁ c₂ => by
            funext u; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
          map_smul' := fun r c => by
            funext u; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring }
      have hker_pos : 0 < Module.finrank (ZMod 2) (LinearMap.ker Φ) := by
        have hrn := LinearMap.finrank_range_add_finrank_ker Φ
        have hdom : Module.finrank (ZMod 2) (Fin m → ZMod 2) = m := by rw [Module.finrank_pi]; simp
        have hcod : Module.finrank (ZMod 2) (LinearMap.range Φ) ≤ rem := by
          have h := Submodule.finrank_le (LinearMap.range Φ); rw [Module.finrank_pi] at h; simpa using h
        omega
      have hker_ne : LinearMap.ker Φ ≠ ⊥ := fun hbot => by rw [hbot, finrank_bot] at hker_pos; omega
      obtain ⟨c, hc_ker, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      have hc_orth : ∀ u : Fin rem,
          ∑ j : Fin m, c j * boolToZ2 ((C.outputs j).mask ⟨N + (D + u.1), by omega⟩) = 0 :=
        fun u => congrFun (LinearMap.mem_ker.mp hc_ker) u
      have hD_le : D ≤ C.mcSize := by omega
      let outAff : MCAffine (N + D) :=
        { const := z2ToBool (∑ j : Fin m, c j * boolToZ2 (C.outputs j).const)
          mask := fun i => z2ToBool (∑ j : Fin m, c j * boolToZ2 ((C.outputs j).mask ⟨i.1, by omega⟩)) }
      let C' : MCCircuit N 1 := ⟨D, mcProgramPrefix C.prog D hD_le, fun _ => outAff⟩
      refine ⟨c, C', hc_ne, le_refl D, ?_⟩
      funext x
      have hCeval : ∀ j : Fin m, boolToZ2 (func x j) = boolToZ2 (C.eval x j) := fun j => by
        rw [← hC x]
      simp_rw [hCeval]
      change boolToZ2 (outAff.eval ((mcProgramPrefix C.prog D hD_le).evalWires x)) =
        ∑ j : Fin m, c j * boolToZ2 ((C.outputs j).eval (C.prog.evalWires x))
      rw [mcAffine_eval_z2]
      simp_rw [mcAffine_eval_z2, mul_add, Finset.sum_add_distrib]
      simp only [outAff, boolToZ2_z2ToBool]
      congr 1
      simp_rw [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (N + C.mcSize) => i.1 < N + D)]
      have hhi0 : ∑ i ∈ Finset.univ.filter (fun i : Fin (N + C.mcSize) => ¬ i.1 < N + D),
          ∑ j : Fin m, c j * boolToZ2 ((C.outputs j).mask i) * boolToZ2 (C.prog.evalWires x i) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hge : N + D ≤ i.1 := by simp at hi; omega
        rw [← Finset.sum_mul]
        have hfin : i = ⟨N + (D + (i.1 - (N + D))), by omega⟩ := by ext; simp; omega
        have hu_lt : i.1 - (N + D) < rem := by omega
        rw [hfin, hc_orth ⟨i.1 - (N + D), hu_lt⟩, zero_mul]
      rw [hhi0, add_zero]
      refine Finset.sum_bij (fun i _ => (⟨i.1, by omega⟩ : Fin (N + C.mcSize))) (fun i _ => by simp [i.isLt])
        (fun _ _ _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
        (fun i hi => ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun i _ => ?_)
      rw [Finset.sum_mul, mcProgramPrefix_evalWires C.prog D hD_le x i]
  obtain ⟨c, C', hc_ne, hC'_sz, hC'_eq⟩ := hex
  exact hobs c hc_ne C' hC'_sz hC'_eq

lemma output_degree (func : X N → Fin m → Bool)
    (hdeg : ∀ j, (fun x => boolToZ2 (func x j)) ∈ PolyLe N D) (c : Fin m → 𝔽) :
    (fun x => ∑ j, c j * boolToZ2 (func x j)) ∈ PolyLe N D := by
  have he : (fun x => ∑ j, c j * boolToZ2 (func x j)) =
      ∑ j, c j • (fun x => boolToZ2 (func x j)) := by funext x; simp [Finset.sum_apply]
  rw [he]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hdeg j)

theorem mc_and_b2_nl_ge_add_s_of_exterior_obstruction {N m D s : ℕ}
    (hs : 1 ≤ s) (hN : s ≤ N) (hD : 2 ≤ D) (hm : 1 ≤ m)
    (func : (Fin N → Bool) → Fin m → Bool)
    (hdeg : ∀ j : Fin m, (fun x => boolToZ2 (func x j)) ∈ PolyLe N D)
    (hObstruct : ∀ c : Fin m → ZMod 2, c ≠ 0 →
      ∀ ℓ : Fin (s - 1) → Fin N → ZMod 2, LinearIndependent (ZMod 2) ℓ →
        let B : F2Fun N := fun x => ∏ i : Fin (s - 1), evalLin (ℓ i) x
        let Hc : F2Fun N := fun x => ∑ j : Fin m, c j * boolToZ2 (func x j)
        (∀ ℓs : Fin N → ZMod 2, ℓs ∉ Submodule.span (ZMod 2) (Set.range ℓ) →
          evalLin ℓs * (B * Hc) ∉ PolyLe N (D + s - 1)) ∧
        (∀ W : Submodule (ZMod 2) (Fin N → ZMod 2),
          (∀ i : Fin (s - 1), ∀ u ∈ W, dotProduct (ℓ i) u = 0) →
          N ≤ Module.finrank (ZMod 2) W + (D + s + 1) →
          ∃ u : Fin N → Bool, (fun i => boolToZ2 (u i)) ∈ W ∧
            boolDiff u (B * Hc) ∉ PolyLe N (D + s - 3))) :
    (∀ C : MCCircuit N m, C.computes func → D + m + s - 1 ≤ C.mcSize) ∧
    (∀ B : B2Circuit N m, B.computes func → D + m + s - 1 ≤ B.nonlinearGateCount) := by
  rw [show D + m + s - 1 = D + s - 1 + m by omega]
  apply prefix_lower_bound hm
  intro c hc R hr he
  have hy := mcCircuit_all_s_exterior_dichotomy hs hN hD R hr
    (by rw [he]; exact output_degree func hdeg c)
  obtain ⟨a,ha,h⟩ := hy
  dsimp only at h
  rw [he] at h
  rcases h with ⟨l,hl,h⟩ | ⟨W,hw,hd,h⟩
  · exact (hObstruct c hc a ha).1 l hl h
  · obtain ⟨u,hu,hn⟩ := (hObstruct c hc a ha).2 W hw hd
    exact hn (h u hu)

/-- The zero subspace already satisfies the essential-kernel branch
unless the single-output bound leaves at least two unused dimensions. -/
theorem rimWall51C {s : ℕ} (hs : 1 ≤ s) (a : Fin (s-1) → V N) (H : F2Fun N)
    (h : ∀ W : Submodule 𝔽 (V N), (∀ i, ∀ u ∈ W, dotProduct (a i) u = 0) →
      N ≤ finrank 𝔽 W + (D+s+1) →
      ∃ u : X N, bits u ∈ W ∧ boolDiff u (linProd a * H) ∉ PolyLe N (D+s-3)) :
    D+s ≤ N-2 ∧ 2 ≤ N-(D+s) ∧ N-1-(D+(s-1)) = N-(D+s) := by
  suffices D+s+1 < N by omega
  by_contra! hn
  obtain ⟨u,hu,hbad⟩ := h ⊥ (by simp) (by simpa using hn)
  have hz : u = fun _ => false := by
    funext i
    exact boolToZ2_injective (congrFun ((Submodule.mem_bot 𝔽).mp hu) i)
  apply hbad
  rw [hz,show boolDiff (fun _ => false) (linProd a * H) = 0 by
    funext x; simp [boolDiff, z2_add_self]]
  exact Submodule.zero_mem _


/-! ## Two peeled gates -/

noncomputable section

def blade2 (H : F2Fun N) (D : ℕ) : Prop :=
  ∃ a b : V N, LinearIndependent 𝔽 ![a,b] ∧ evalLin a * evalLin b * H ∈ PolyLe N (D+1)

def smallEss (H : F2Fun N) (D : ℕ) : Prop :=
  ∃ W : Submodule 𝔽 (V N), N ≤ finrank 𝔽 W + (D+4) ∧
    ∀ u : X N, bits u ∈ W → boolDiff u H ∈ PolyLe N (D-2)

lemma pair_li {a b : V N} (ha : a ≠ 0) (hb : b ≠ 0) (hne : a ≠ b) :
    LinearIndependent 𝔽 ![a,b] := by
  rw [linearIndependent_fin2]
  refine ⟨hb,fun c => ?_⟩
  change c • b ≠ a
  rcases z2_eq_zero_or_one c with h | h
  · rw [h,zero_smul]; exact Ne.symm ha
  rw [h,one_smul]; exact Ne.symm hne

lemma extend_pair (hN : 2 ≤ N) {a : V N} (ha : a ≠ 0) :
    ∃ b : V N, LinearIndependent 𝔽 ![a,b] := by
  obtain ⟨b,hb⟩ := (Submodule.span 𝔽 {a}).exists_of_finrank_lt (by
    rw [finrank_span_singleton ha,finrank_fin_fun]; exact hN)
  have hh := hb 1 one_ne_zero
  rw [one_smul] at hh
  exact ⟨b,pair_li ha (fun h => hh (h.symm ▸ zero_mem _)) (fun h => hh (h ▸ subset_span (by simp)))⟩

private lemma s1_to_s2 (hN : 2 ≤ N) (hD : 2 ≤ D) (C : MCCircuit N 1) (hs : C.mcSize ≤ D)
    {H : F2Fun N} (he : (fun x => boolToZ2 (C.eval x 0)) = H) (hd : H ∈ PolyLe N D) :
    blade2 H D ∨ smallEss H D := by
  have hh := mcCircuit_s1_exterior_dichotomy (by omega) hD C hs (by rwa [he])
  dsimp only at hh
  rw [he] at hh
  rcases hh with ⟨a,ha,h⟩ | ⟨W,hw,h⟩
  · obtain ⟨b,hb⟩ := extend_pair hN ha
    refine .inl ⟨a,b,hb,?_⟩
    rw [mul_right_comm]
    exact polyLe_mul h (evalLin_mem_polyLe b)
  exact .inr ⟨W,by omega,h⟩

private def ind (a : V N) (c : 𝔽) : F2Fun N := fun x => evalLin a x + (1+c)

private lemma ind_mem (a : V N) (c : 𝔽) : ind a c ∈ PolyLe N 1 :=
  Submodule.add_mem _ (evalLin_mem_polyLe a) (const_mem_polyLe _)

private lemma on_slice {H F : F2Fun N} (hd : H ∈ PolyLe N D) (hn : ¬ blade2 H D)
    (hD : 2 ≤ D) {a b : V N} (hi : LinearIndependent 𝔽 ![a,b]) (c e : 𝔽)
    (he : ∀ x, evalLin a x = c → evalLin b x = e → H x = F x) :
    F ∉ PolyLe N (D-1) := by
  intro hf
  apply hn
  refine ⟨a,b,hi,?_⟩
  have heq : ind a c * ind b e * H = ind a c * ind b e * F := by
    funext x
    by_cases h : evalLin a x = c
    · by_cases h' : evalLin b x = e
      · simp only [Pi.mul_apply,he x h h']
      have h0 : ind b e x = 0 := by
        unfold ind
        revert h'
        generalize evalLin b x = t
        fin_cases t <;> fin_cases e <;> intro h <;> first | exact (h rfl).elim | rfl
      simp [h0]
    have h0 : ind a c x = 0 := by
      unfold ind
      revert h
      generalize evalLin a x = t
      fin_cases t <;> fin_cases c <;> intro h <;> first | exact (h rfl).elim | rfl
    simp [h0]
  have hm : ind a c * ind b e * H ∈ PolyLe N (D+1) := by
    rw [heq,show D+1 = 1+1+(D-1) by omega]
    exact polyLe_mul (polyLe_mul (ind_mem a c) (ind_mem b e)) hf
  have hcorr : ind a c * ind b e - evalLin a * evalLin b ∈ PolyLe N 1 := by
    have he : ind a c * ind b e - evalLin a * evalLin b =
        (1+e) • evalLin a + (1+c) • ind b e := by
      funext x; simp only [Pi.sub_apply,Pi.mul_apply,Pi.add_apply,Pi.smul_apply,ind,smul_eq_mul]; ring
    rw [he]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (evalLin_mem_polyLe _))
      (Submodule.smul_mem _ _ (ind_mem b e))
  have h := polyLe_mul hcorr hd
  rw [Nat.add_comm,sub_mul] at h
  simpa only [sub_sub_cancel] using Submodule.sub_mem _ hm h

private lemma offset_product (f : Fin D → F2Fun N) (hf : ∀ i, f i ∈ PolyLe N 1)
    (c : V D) (s : Finset (Fin D)) :
    (∏ i ∈ s, (f i + fun _ => c i)) - ∏ i ∈ s, f i ∈ PolyLt N s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have ht : ∏ j ∈ s, f j ∈ PolyLe N s.card := by
      clear ih
      induction s using Finset.induction_on with
      | empty => rw [Finset.prod_empty,Finset.card_empty]; exact const_mem_polyLe 1
      | @insert j s hj ih =>
        rw [Finset.prod_insert hj,Finset.card_insert_of_notMem hj,mul_comm]
        exact polyLe_mul (ih fun h => hi (Finset.mem_insert_of_mem h)) (hf j)
    have hp := polyLe_mul_polyLt (Submodule.add_mem _ (hf i) (const_mem_polyLe (c i))) ih
    rw [Nat.add_comm] at hp
    rw [Finset.card_insert_of_notMem hi,Finset.prod_insert hi,Finset.prod_insert hi]
    convert Submodule.add_mem _ hp (Submodule.smul_mem (PolyLe N s.card) (c i) ht) using 1
    funext x
    simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring

private lemma slice_surj {F : F2Fun N} (hD : 2 ≤ D) (L : Fin D → F2Fun N)
    (hl : ∀ i, L i ∈ PolyLe N 1) (ht : F + ∏ i, L i ∈ PolyLe N (D-1))
    {a b : V N} (c e : 𝔽)
    (hs : ∀ g : F2Fun N, (∀ x, evalLin a x = c → evalLin b x = e → F x = g x) →
      g ∉ PolyLe N (D-1)) (t : V D) :
    ∃ x, evalLin a x = c ∧ evalLin b x = e ∧ ∀ i, L i x = t i := by
  by_contra! h
  let f := fun i => L i + fun _ => (1+t i)
  have hf : F + ∏ i, f i ∈ PolyLe N (D-1) := by
    have ho := offset_product L hl (fun i => 1+t i) Finset.univ
    rw [Finset.card_univ,Fintype.card_fin] at ho
    have ho := polyLt_mono (by omega : D ≤ D-1+1) ho
    have h' : (∏ i, f i) - ∏ i, L i ∈ PolyLe N (D-1) := ho
    have hh := Submodule.add_mem _ ht h'
    rwa [add_assoc,add_comm (∏ i, L i),sub_add_cancel] at hh
  refine hs _ ?_ hf
  intro x ha hb
  obtain ⟨i,hi⟩ := h x ha hb
  have hz : f i x = 0 := by
    change L i x + (1+t i) = 0
    revert hi
    generalize L i x = u
    generalize t i = v
    fin_cases u <;> fin_cases v <;> intro h <;> first | exact (h rfl).elim | rfl
  rw [Pi.add_apply,Finset.prod_apply,Finset.prod_eq_zero (Finset.mem_univ i) hz,add_zero]


private lemma slice_circuit {H : F2Fun N} (hd : H ∈ PolyLe N D) (hn : ¬ blade2 H D)
    (hN : 2 ≤ N) (hD : 2 ≤ D) {a : V N} (ha : a ≠ 0) (c : 𝔽)
    (C : MCCircuit N 1) (hs : C.mcSize ≤ D-1)
    (he : ∀ x, evalLin a x = c → H x = boolToZ2 (C.eval x 0)) : False := by
  obtain ⟨b,hb⟩ := extend_pair hN ha
  have hc := on_slice hd hn hD hb c 0 (fun x hx _ => he x hx)
  obtain ⟨L,_,ht,_⟩ := mcCircuit_mixed_diff_bivector (by omega) C hs hc
  let i : Fin D := ⟨0,by omega⟩
  have ht' : (fun x => boolToZ2 (C.eval x 0)) + ∏ j, evalLin (L j) ∈ PolyLe N (D-1) := by
    rwa [show (∏ j, evalLin (L j)) = linProd L by funext x; simp [linProd,evalLin,Finset.prod_apply]]
  have hsur (v : V N) (hi : LinearIndependent 𝔽 ![a,v]) (r : 𝔽) :
      ∃ x, evalLin a x = c ∧ evalLin v x = 0 ∧ evalLin (L i) x = r := by
    obtain ⟨x,hx,hv,hh⟩ := slice_surj hD _ (fun j => evalLin_mem_polyLe (L j)) ht' c 0
      (fun g hg => on_slice hd hn hD hi c 0 fun x hx hv => (he x hx).trans (hg x hx hv))
      (fun _ => r)
    exact ⟨x,hx,hv,hh i⟩
  by_cases hz : L i = 0
  · obtain ⟨x,_,_,hx⟩ := hsur b hb 1
    simp [hz,evalLin] at hx
  by_cases h : a = L i
  · obtain ⟨x,hx,_,hh⟩ := hsur b hb (c+1)
    rw [← h,hx] at hh
    exact one_ne_zero (add_left_cancel (show c+1 = c+0 by rw [← hh,add_zero]))
  obtain ⟨x,_,hx,hh⟩ := hsur (L i) (pair_li ha hz h) 1
  exact zero_ne_one (hx.symm.trans hh)

private abbrev Pair := 𝔽 × 𝔽
private abbrev Quad := Pair × Pair
private abbrev Model (D : ℕ) := V D × Quad

private def gates (a b p q : V N) : V N →ₗ[𝔽] Quad :=
  let e := dotProductEquiv 𝔽 (Fin N)
  ((e a).prod (e b)).prod ((e p).prod (e q))

private def combine (a b : V N) (r : Pair) := r.1 • a + r.2 • b

private def test (r s : Pair) := r.1*s.1 + r.2*s.2

private lemma combined (a b : V N) (r : Pair) (x : X N) :
    evalLin (combine a b r) x = test r (evalLin a x, evalLin b x) := by
  simp [combine,test,evalLin_add_eq,evalLin_smul_eq]

private def times (s : Pair) := s.1*s.2

private lemma zero_line (r : Pair) (hr : r ≠ 0) (c : Pair) :
    ∃ k, ∀ s, test r s = k → times (s+c) = 0 := by
  refine ⟨test r c + r.1*r.2,?_⟩
  rintro ⟨x,y⟩ h
  rcases r with ⟨a,b⟩
  simp only [test,times,Prod.fst_add,Prod.snd_add] at h ⊢
  rcases z2_eq_zero_or_one a with rfl|rfl <;>
    rcases z2_eq_zero_or_one b with rfl|rfl
  · exact (hr rfl).elim
  · simp only [zero_mul,one_mul,zero_add,add_zero] at h
    rw [h,z2_add_self,mul_zero]
  · simp only [zero_mul,one_mul,add_zero] at h
    rw [h,z2_add_self,zero_mul]
  · have : ∀ a b c d : 𝔽, a+b=c+d+1 → (a+c)*(b+d)=0 := by
      intro a b c d
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> intro he <;>
        first | rfl | exact (zero_ne_one (by exact he)).elim | exact (one_ne_zero (by exact he)).elim
    exact this _ _ _ _ (by simpa using h)


private lemma line_affine (a b : V N) (c r : Pair) (hr : r ≠ 0) (k : 𝔽) :
    ∃ A : MCAffine N, ∀ x, evalLin (combine a b r) x = k →
      boolToZ2 (A.eval x) = times ((evalLin a x,evalLin b x)+c) := by
  have lin (v : V N) (h t : 𝔽) :
      ∃ A : MCAffine N, ∀ x, boolToZ2 (A.eval x) = t * (evalLin v x + h) := by
    refine ⟨⟨z2ToBool (t*h),asBool (t • v)⟩,fun x => ?_⟩
    rw [mcAffine_eval_z2,boolToZ2_z2ToBool]
    change _ + evalLin (bits (asBool (t • v))) x = _
    rw [bits_asBool,evalLin_smul_eq,Pi.smul_apply,smul_eq_mul]; ring
  rcases r with ⟨u,v⟩
  rcases z2_eq_zero_or_one u with rfl|rfl
  · have hv : v = 1 := (z2_eq_zero_or_one v).resolve_left (fun h => hr (by rw [h];rfl))
    obtain ⟨A,hA⟩ := lin a c.1 (k+c.2)
    refine ⟨A,fun x hx => ?_⟩
    rw [combined] at hx
    simp [test,hv] at hx
    simp [times,hA,hx,mul_comm]
  obtain ⟨A,hA⟩ := lin b c.2 (k+c.1+v*c.2+v)
  refine ⟨A,fun x hx => ?_⟩
  rw [combined] at hx
  simp only [test,one_mul] at hx
  rw [hA,← hx]
  change _ = (evalLin a x+c.1)*(evalLin b x+c.2)
  have hy := z2_mul_self (evalLin b x)
  have hz := z2_mul_self c.2
  grind

private def pushBit (x : X N) (b : Bool) : X (N+1) := Fin.snoc (α := fun _ => Bool) x b

private lemma compile_push (C : MCCircuit (N+1) 1) (A : MCAffine N) :
    ∃ R : MCCircuit N 1, R.mcSize = C.mcSize ∧ ∀ x, R.eval x 0 = C.eval (pushBit x (A.eval x)) 0 := by
  obtain ⟨R,hr,h⟩ := compile_affine C (Fin.snoc (α := fun _ => MCAffine N) mcAffVar A)
  refine ⟨R,hr,fun x => ?_⟩
  rw [h]
  congr 2
  funext i
  cases i using Fin.lastCases with
  | last => simp [pushBit]
  | cast j => simp [pushBit,affine_var]

private def addTail : V N →ₗ[𝔽] V (N+1) where
  toFun x := Fin.snoc (α := fun _ => 𝔽) x 0
  map_add' x y := by ext i; cases i using Fin.lastCases <;> simp
  map_smul' c x := by ext i; cases i using Fin.lastCases <;> simp

private def tailVec (N : ℕ) : V (N+1) := Pi.single (Fin.last N) 1

private lemma push_formula (x : X N) (b : Bool) :
    bits (pushBit x b) = addTail (bits x) + boolToZ2 b • tailVec N := by
  funext i
  cases i using Fin.lastCases with
  | cast j => simp [bits,pushBit,addTail,tailVec,Fin.castSucc_ne_last]
  | last => simp [bits,pushBit,addTail,tailVec]

private def incl : V N →ₗ[𝔽] V (N+2) := addTail.comp addTail
private def zDir (N : ℕ) : V (N+2) := addTail (tailVec N)
private def wDir (N : ℕ) : V (N+2) := tailVec (N+1)

private lemma push_two (x : X N) (z w : Bool) :
    pushBit (pushBit x z) w =
      asBool (incl (bits x) + boolToZ2 z • zDir N + boolToZ2 w • wDir N) := by
  rw [← asBool_bits (pushBit (pushBit x z) w),push_formula,push_formula,map_add,map_smul]
  rfl

private def viewGate (d : Quad) (r : Pair) : Pair :=
  let z := times d.1
  (z,times (d.2 + z • r))

private def feed (a b p q : V N) (c : Quad) (r : Pair) (x : V N) : V (N+2) :=
  let t := viewGate (gates a b p q x+c) r
  incl x + t.1 • zDir N + t.2 • wDir N

private def output (C : MCCircuit N 1) : F2Fun N := fun x => boolToZ2 (C.eval x 0)

private lemma gate_model (A : MCGate N) (B : MCGate (N+1)) :
    ∃ (a b p q : V N) (c : Quad) (r : Pair),
    (∀ x, boolToZ2 (A.left.eval x && A.right.eval x) =
      times ((evalLin a x,evalLin b x)+c.1)) ∧
    ∀ x, let y := pushBit x (A.left.eval x && A.right.eval x)
         pushBit y (B.left.eval y && B.right.eval y) = asBool (feed a b p q c r (bits x)) := by
  let a := bits A.left.mask
  let b := bits A.right.mask
  let p := fun i : Fin N => boolToZ2 (B.left.mask i.castSucc)
  let q := fun i : Fin N => boolToZ2 (B.right.mask i.castSucc)
  let c : Quad := ((boolToZ2 A.left.const,boolToZ2 A.right.const),
    (boolToZ2 B.left.const,boolToZ2 B.right.const))
  let r := (boolToZ2 (B.left.mask (Fin.last N)),boolToZ2 (B.right.mask (Fin.last N)))
  have hz (x : X N) : boolToZ2 (A.left.eval x && A.right.eval x) =
      times ((evalLin a x,evalLin b x)+c.1) := by
    simp [boolToZ2_and,mcAffine_eval_z2,a,b,c,times,bits,evalLin,add_comm]
  refine ⟨a,b,p,q,c,r,hz,fun x => ?_⟩
  dsimp only
  let z := A.left.eval x && A.right.eval x
  have hw : boolToZ2 (B.left.eval (pushBit x z) && B.right.eval (pushBit x z)) =
      times ((evalLin p x,evalLin q x)+c.2+boolToZ2 z • r) := by
    simp only [boolToZ2_and,mcAffine_eval_z2,Fin.sum_univ_castSucc,pushBit,
      Fin.snoc_castSucc,Fin.snoc_last,c,r,times,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
      Prod.smul_snd,smul_eq_mul,p,q,evalLin]
    ring
  rw [push_two,hw]
  unfold z
  rw [hz]
  rfl

private def rows (L : Fin D → V (N+2)) : V N →ₗ[𝔽] V D :=
  LinearMap.pi fun i => (dotProductEquiv 𝔽 _ (L i)).comp incl

private lemma row_eval (L : Fin D → V (N+2)) (x : X N) (i : Fin D) :
    evalLin (L i) (pull incl x) = rows L (bits x) i := by
  change dotProduct (L i) (bits (pull incl x)) = _
  rw [bits_pull]; rfl


private def firstRegular (a b : V N) := ∀ r : Pair, r ≠ 0 → combine a b r ≠ 0

private def crossRegular (a b p q : V N) :=
  ∀ r : Pair, r ≠ 0 → ∀ s : Pair, s ≠ 0 → LinearIndependent 𝔽 ![combine a b r, combine p q s]

private lemma feed_zero {a b p q : V N} {c : Quad} {r : Pair} {x : X N}
    (hz : times ((evalLin a x,evalLin b x)+c.1) = 0) :
    feed a b p q c r (bits x) =
      incl (bits x) + times ((evalLin p x,evalLin q x)+c.2) • wDir N := by
  change incl (bits x) + times ((evalLin a x,evalLin b x)+c.1) • zDir N +
    times ((evalLin p x,evalLin q x)+c.2+times ((evalLin a x,evalLin b x)+c.1) • r) • wDir N = _
  rw [hz,zero_smul,zero_smul,add_zero,add_zero]

private lemma cross_regular {a b p q : V N} {c : Quad} {r : Pair}
    (ha : firstRegular a b) (hN : 2 ≤ N) (hD : 2 ≤ D)
    {H : F2Fun N} (hd : H ∈ PolyLe N D) (hn : ¬ blade2 H D)
    (C : MCCircuit (N+2) 1) (hs : C.mcSize ≤ D-1)
    (he : ∀ x, H x = output C (asBool (feed a b p q c r (bits x)))) :
    crossRegular a b p q := by
  intro u hu v hv
  obtain ⟨k,hk⟩ := zero_line u hu c.1
  suffices h : ∀ t, (∀ x, evalLin (combine a b u) x = k → evalLin (combine p q v) x = t) → False by
    refine pair_li (ha _ hu) (fun h0 => h 0 ?_) (fun h1 => h k ?_)
    · intro x _; simp [h0,evalLin]
    · intro x; rw [h1]; exact id
  intro t ht
  obtain ⟨A,hA⟩ := line_affine p q c.2 v hv t
  obtain ⟨F,hF,hf⟩ := compile_push C (mcAffCastSucc A)
  obtain ⟨R,hR,hr⟩ := compile_push F (mcAffConst false)
  apply slice_circuit hd hn hN hD (ha _ hu) k R (by omega)
  intro x hx
  have hc : (mcAffConst false : MCAffine N).eval x = false := by
    apply boolToZ2_injective; simp [mcAffConst,mcAffine_eval_z2]
  have hl : (mcAffCastSucc A).eval (pushBit x false) = A.eval x := by
    apply boolToZ2_injective
    simp [mcAffine_eval_z2,mcAffCastSucc,pushBit,Fin.sum_univ_castSucc]
  have hz := hk _ (by rw [← combined]; exact hx)
  rw [he,hr,hc,hf,hl,push_two,hA _ (ht x hx),boolToZ2_false,zero_smul,add_zero,
    feed_zero (p := p) (q := q) (c := c) hz]
  rfl

private lemma kill_pair {a b p q : V N} {c : Quad} {r : Pair} {H : F2Fun N} {F : F2Fun (N+2)}
    (he : ∀ x, H x = F (asBool (feed a b p q c r (bits x))))
    (u : Pair) (hu : u ≠ 0) (v : Pair) (hv : v ≠ 0) :
    ∃ j k, ∀ x, evalLin (combine a b u) x = j → evalLin (combine p q v) x = k →
      H x = (F ∘ pull incl) x := by
  obtain ⟨j,hj⟩ := zero_line u hu c.1
  obtain ⟨k,hk⟩ := zero_line v hv c.2
  refine ⟨j,k,fun x hx hy => ?_⟩
  rw [combined] at hx hy
  rw [he,feed_zero (c := c) (p := p) (q := q) (hj _ hx),hk _ hy,zero_smul,add_zero]
  rfl

private lemma separated {a b p q : V N} (h : crossRegular a b p q)
    (f g : Pair →ₗ[𝔽] 𝔽) (he : ∀ x : V N, f (gates a b p q x).1 + g (gates a b p q x).2 = 0) :
    f = 0 ∧ g = 0 := by
  let u := (f (1,0),f (0,1))
  let v := (g (1,0),g (0,1))
  have htest (L : Pair →ₗ[𝔽] 𝔽) (s : Pair) :
      L s = test (L (1,0),L (0,1)) s := by
    conv_lhs => arg 2; rw [show s = s.1 • ((1,0) : Pair) + s.2 • ((0,1) : Pair)
      by ext <;> simp]
    rw [map_add,map_smul,map_smul]; simp [test,mul_comm]
  have hs : combine a b u = combine p q v := by
    apply (dotProductEquiv 𝔽 _).injective
    apply LinearMap.ext
    intro x
    have hh := he x
    rw [htest f,htest g] at hh
    have H : evalLin (combine a b u) (asBool x) = evalLin (combine p q v) (asBool x) := by
      rw [combined,combined]
      have H (l : V N) : evalLin l (asBool x) = dotProduct l x := by
        change dotProduct l (bits _) = _
        rw [bits_asBool]
      simp only [H]
      exact (eq_neg_of_add_eq_zero_left hh).trans (neg_eq_of_add_eq_zero_left (z2_add_self _))
    change dotProduct _ (bits (asBool x)) = dotProduct _ (bits (asBool x)) at H
    rwa [bits_asBool] at H
  let t : Pair := (1,0)
  have ht : t ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
  have h0 : u = 0 := by
    by_contra hu
    by_cases hv : v = 0
    · have hn : combine a b u ≠ 0 := (h u hu t ht).ne_zero 0
      exact hn (hs.trans (by simp [hv,combine]))
    exact (h u hu v hv).injective.ne (by decide : (0 : Fin 2) ≠ 1) hs
  have hv : v = 0 := by
    by_contra hv
    have hn : combine p q v ≠ 0 := (h t ht v hv).ne_zero 1
    exact hn (hs.symm.trans (by simp [h0,combine]))
  constructor
  · apply LinearMap.ext
    intro s
    rw [htest]
    change test u s = 0
    simp [h0,test]
  · apply LinearMap.ext
    intro s
    rw [htest]
    change test v s = 0
    simp [hv,test]

private lemma joint_surj {a b p q : V N} {c : Quad} {r : Pair}
    (h : crossRegular a b p q) (hD : 2 ≤ D) {H : F2Fun N} (hd : H ∈ PolyLe N D)
    (hn : ¬ blade2 H D) {F : F2Fun (N+2)}
    (he : ∀ x, H x = F (asBool (feed a b p q c r (bits x))))
    (L : Fin D → V (N+2)) (ht : F + linProd L ∈ PolyLe (N+2) (D-1)) :
    Function.Surjective ((rows L).prod (gates a b p q)) := by
  rw [← LinearMap.range_eq_top,← Submodule.dualAnnihilator_eq_bot_iff,Submodule.eq_bot_iff]
  intro φ hφ
  let m : V D →ₗ[𝔽] 𝔽 := φ.comp (LinearMap.inl ..)
  let f : Pair →ₗ[𝔽] 𝔽 := φ.comp ((LinearMap.inr ..).comp (LinearMap.inl ..))
  let g : Pair →ₗ[𝔽] 𝔽 := φ.comp ((LinearMap.inr ..).comp (LinearMap.inr ..))
  have splitφ (x : Model D) : φ x = m x.1 + (f x.2.1 + g x.2.2) := by
    change _ = φ (x.1,0) + (φ (0,x.2.1,0) + φ (0,0,x.2.2))
    rw [← map_add,← map_add]; congr 1; ext <;> simp
  have hh (x : V N) : m (rows L x) + (f (gates a b p q x).1 + g (gates a b p q x).2) = 0 :=
    (splitφ _).symm.trans ((Submodule.mem_dualAnnihilator _).mp hφ _ ⟨x,rfl⟩)
  have select (f : Pair →ₗ[𝔽] 𝔽) :
      ∃ u : Pair, u ≠ 0 ∧ ∀ x y, test u x = test u y → f x = f y := by
    let u := (f (1,0),f (0,1))
    have hf (s : Pair) : f s = test u s := by
      conv_lhs => arg 2; rw [show s = s.1 • ((1,0) : Pair) + s.2 • ((0,1) : Pair)
        by ext <;> simp]
      rw [map_add,map_smul,map_smul]; simp [test,u,mul_comm]
    by_cases hu : u = 0
    · exact ⟨(1,0),fun h => one_ne_zero (congrArg Prod.fst h),fun x y _ => by
        rw [hf,hf y]; simp [hu,test]⟩
    exact ⟨u,hu,fun x y h => by rw [hf,hf y,h]⟩
  obtain ⟨u,hu,hf⟩ := select f
  obtain ⟨v,hv,hg⟩ := select g
  obtain ⟨j,k,hk⟩ := kill_pair he u hu v hv
  have ht' := poly_pull incl ht
  have ht'' : (F ∘ pull incl) + ∏ i, (evalLin (L i) ∘ pull incl) ∈ PolyLe N (D-1) := by
    convert ht' using 1
    funext x; simp [linProd,evalLin,Finset.prod_apply]
  have hit (t : V D) : ∃ x : V N, rows L x = t ∧ test u (gates a b p q x).1 = j ∧
      test v (gates a b p q x).2 = k := by
    obtain ⟨x,hx,hy,hz⟩ := slice_surj hD _ (fun i => poly_pull incl (evalLin_mem_polyLe (L i)))
      ht'' j k (fun G hG => on_slice hd hn hD (h u hu v hv) j k
        fun x hx hy => (hk x hx hy).trans (hG x hx hy)) t
    rw [combined] at hx hy
    exact ⟨bits x,funext fun i => (row_eval L x i).symm.trans (hz i),hx,hy⟩
  obtain ⟨x,hx,hu',hv'⟩ := hit 0
  have hm (t : V D) : m t = 0 := by
    obtain ⟨y,hy,he,he'⟩ := hit t
    have h0 := hh x
    have h1 := hh y
    rw [hx,map_zero,zero_add] at h0
    rw [hy,hf _ _ (he.trans hu'.symm),hg _ _ (he'.trans hv'.symm),h0,add_zero] at h1
    exact h1
  obtain ⟨hf0,hg0⟩ := separated h f g fun x => by simpa only [hm,zero_add] using hh x
  apply (Submodule.mem_bot 𝔽).mpr
  apply LinearMap.ext
  intro t
  rw [splitφ,hm,hf0,hg0]; simp


private def secAt (E : V n →ₗ[𝔽] V N) (p : V N) (F : F2Fun N) : F2Fun n :=
  fun x => F (asBool (E (bits x)+p))

private def delta (p : V N) (F : F2Fun N) := boolDiff (asBool p) F

private lemma delta_val (v x : V N) (F : F2Fun N) :
    delta v F (asBool x) = F (asBool (x+v)) + F (asBool x) := by
  have he : (fun i => xor (asBool x i) (asBool v i)) = asBool (x+v) := by
    rw [← asBool_bits (fun i => xor (asBool x i) (asBool v i)),bits_xor,bits_asBool,bits_asBool]
  simp only [delta,boolDiff,he]

private lemma delta_lt (v : V N) {F : F2Fun N} (hf : F ∈ PolyLt N d) :
    delta v F ∈ PolyLt N (d-1) := by
  cases d with
  | zero =>
    rw [mem_polyLt_zero_iff] at hf
    rw [hf,delta,boolDiff_zero_fun]; exact Submodule.zero_mem _
  | succ d => exact boolDiff_polyLt_mem_polyLt _ hf

private lemma pull_lt (E : V n →ₗ[𝔽] V N) {F : F2Fun N} (hf : F ∈ PolyLt N d) :
    F ∘ pull E ∈ PolyLt n d := by
  cases d with
  | zero => simp_all
  | succ d => exact poly_pull E hf

private lemma sec_formula (E : V n →ₗ[𝔽] V N) (p : V N) (F : F2Fun N) :
    secAt E p F = delta p F ∘ pull E + F ∘ pull E := by
  funext x
  simp only [secAt,Pi.add_apply,Function.comp_apply,pull,delta_val,add_assoc,z2_add_self,add_zero]

private lemma sec_lt (E : V n →ₗ[𝔽] V N) (p : V N) {F : F2Fun N} (hf : F ∈ PolyLt N d) :
    secAt E p F ∈ PolyLt n d := by
  rw [sec_formula]
  exact Submodule.add_mem _ (pull_lt _ (polyLt_mono (Nat.sub_le ..) (delta_lt _ hf))) (pull_lt _ hf)

private lemma sec_unshift (E : V n →ₗ[𝔽] V N) (p : V N) {F : F2Fun N}
    (hf : F ∈ PolyLt N (d+1)) (h : secAt E p F ∈ PolyLt n d) :
    F ∘ pull E ∈ PolyLt n d := by
  rw [sec_formula] at h
  exact (Submodule.add_mem_iff_right _ (pull_lt _ (delta_lt p hf))).mp h

private lemma strict_face {s : Finset (Fin n)} {F : F2Fun n} (hf : F ∈ PolyLt n s.card) :
    faceSum (zeroFace s) F = 0 := by
  cases h : s.card with
  | zero =>
    rw [h,mem_polyLt_zero_iff] at hf
    simp [hf,faceSum]
  | succ k =>
    rw [h,mem_polyLt_succ_iff] at hf
    exact faceSum_eq_zero_of_mem_polyLe _ hf (by simp [CoordFace.dim,zeroFace,h])

private lemma eval_bits (a v : V N) : evalLin a (asBool v) = dotProduct a v := by
  change dotProduct a (bits (asBool v)) = _
  rw [bits_asBool]

private lemma detect_column (L : Fin D → V N) (E : V D →ₗ[𝔽] V N)
    (hE : ∀ x i, dotProduct (L i) (E x) = x i)
    {F : F2Fun N} (ht : F + linProd L ∈ PolyLt N D)
    {v : V N} (hd : delta v F ∘ pull E ∈ PolyLt D (D-1)) :
    Annihilates L (asBool v) := by
  have hP : delta v (linProd L) ∘ pull E ∈ PolyLt D (D-1) := by
    have hh := pull_lt E (delta_lt v ht)
    rw [delta,boolDiff_add] at hh
    exact (Submodule.add_mem_iff_right _ hd).mp hh
  intro i
  rw [eval_bits]
  by_contra hn
  have hone := (z2_eq_zero_or_one _).resolve_left hn
  let s := Finset.univ.erase i
  have hc : s.card = D-1 := by simp [s]
  rw [← hc] at hP
  let t : V D := fun j => 1 + dotProduct (L j) v
  have hmem : asBool t ∈ facePoints (zeroFace s) := by
    rw [mem_facePoints_iff]
    intro j hj
    have : j=i := by simpa [s,zeroFace] using hj
    subst j
    simp [asBool,t,hone,zeroFace,z2_add_self]; rfl
  have he (x) (hx : x ∈ facePoints (zeroFace s)) :
      (delta v (linProd L) ∘ pull E) x = ∏ j, (bits x j + dotProduct (L j) v) := by
    have hi : x i = false := (mem_facePoints_iff.mp hx) i (by simp [zeroFace,s])
    rw [Function.comp_apply,pull,delta_val]
    change (∏ j, evalLin (L j) (asBool (E (bits x)+v))) +
      (∏ j, evalLin (L j) (asBool (E (bits x)))) = _
    simp only [eval_bits,dotProduct_add,hE]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (show bits x i = 0 by simp [bits,hi]),add_zero]
  have hh := strict_face hP
  unfold faceSum at hh
  rw [Finset.sum_eq_single_of_mem _ hmem,he _ hmem,bits_asBool] at hh
  · simp [t,add_assoc,z2_add_self] at hh
  intro x hx hne
  rw [he _ hx]
  by_contra h
  apply hne
  rw [← asBool_bits x]
  congr 1
  funext j
  have hj : bits x j + dotProduct (L j) v ≠ 0 :=
    fun he => h (Finset.prod_eq_zero (Finset.mem_univ j) he)
  exact add_right_cancel (show bits x j + dotProduct (L j) v = t j + dotProduct (L j) v by
    rw [(z2_eq_zero_or_one _).resolve_left hj]; simp [t,add_assoc,z2_add_self])

private lemma detect_bivector (L : Fin D → V N) (E : V D →ₗ[𝔽] V N)
    (hE : ∀ x i, dotProduct (L i) (E x) = x i)
    (β : Biv D) (h : contractBiv2 L β ∘ pull E ∈ PolyLt D (D-2)) :
    ∀ p ∈ upperPairs D, β p.1 p.2 = 0 := by
  let s := fun p : Fin D × Fin D => (Finset.univ.erase p.1).erase p.2
  have he : contractBiv2 L β ∘ pull E = ∑ p ∈ upperPairs D, β p.1 p.2 • monom (s p) := by
    funext x
    simp only [Function.comp_apply,contractBiv2,Finset.sum_apply,Pi.smul_apply,linProdOn,
      pull,eval_bits,hE,s,monom,bits]
  rw [he] at h
  intro p hp
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  have hc : (s p).card = D-2 := card_erase2 hlt.ne
  rw [← hc] at h
  have hh := strict_face h
  rw [faceSum_sum,Finset.sum_eq_single_of_mem _ hp] at hh
  · simpa [faceSum_smul,faceSum_zeroFace_monom_eq_ite] using hh
  intro q hq hne
  have hlt' : q.1 < q.2 := (Finset.mem_filter.mp hq).2
  have hs : s q ≠ s p := by
    intro h
    have h₁ : q.1 ∉ s p := by rw [← h]; simp [s]
    have h₂ : q.2 ∉ s p := by rw [← h]; simp [s]
    simp only [s,Finset.mem_erase,Finset.mem_univ,and_true] at h₁ h₂
    exact hne (Prod.ext (by omega) (by omega))
  simp [faceSum_smul,faceSum_zeroFace_monom_eq_ite,hs]


private lemma lt_add_self {F G : F2Fun N} (h : F + G ∈ PolyLt N d) (hg : G ∈ PolyLt N d) :
    F ∈ PolyLt N d := (Submodule.add_mem_iff_left _ hg).mp h

private lemma circuit_bound {F : F2Fun N} (L : Fin D → V N)
    (ht : F + linProd L ∈ PolyLt N D) : F ∈ PolyLt N (D+1) :=
  lt_add_self (polyLt_mono (Nat.le_succ _) ht) (linProd_mem_polyLe _)

private def cap (E : V D →ₗ[𝔽] V N) (H : F2Fun N) (F : F2Fun (N+2))
    (v u w : V N) :=
  secAt E v (delta u (delta w H)) + secAt (incl.comp E) (incl v)
    (delta (incl u) (delta (incl w) F))

private lemma cap_low {H : F2Fun N} {F : F2Fun (N+2)}
    (hd : H ∈ PolyLe N D) (hf : F ∈ PolyLt (N+2) (D+1)) (E : V D →ₗ[𝔽] V N) (v u w : V N) :
    cap E H F v u w ∈ PolyLt D (D-1) :=
  Submodule.add_mem _ (sec_lt _ _ (delta_lt _ (boolDiff_mem_polyLt _ hd)))
    (sec_lt _ _ (delta_lt _ (boolDiff_mem_polyLt _ (mem_polyLt_succ_iff.mp hf))))

private lemma sec_diff (E : V D →ₗ[𝔽] V N) (p q : V N) (F : F2Fun N) :
    secAt E p F + secAt E q F = secAt E q (delta (p-q) F) := by
  funext x
  simp only [Pi.add_apply,secAt,delta_val,add_assoc,add_sub_cancel]

private lemma cap_diff {H : F2Fun N} {F : F2Fun (N+2)}
    (hd : H ∈ PolyLe N D) (hf : F ∈ PolyLt (N+2) (D+1))
    (E : V D →ₗ[𝔽] V N) (v v' u w : V N) :
    cap E H F v u w + cap E H F v' u w ∈ PolyLt D (D-2) := by
  unfold cap
  rw [add_add_add_comm,sec_diff,sec_diff,show D-2=D-1-1 by omega]
  exact Submodule.add_mem _ (sec_lt _ _ (delta_lt _ (delta_lt _ (boolDiff_mem_polyLt _ hd))))
    (sec_lt _ _ (delta_lt _ (delta_lt _ (boolDiff_mem_polyLt _ (mem_polyLt_succ_iff.mp hf)))))

private def wire (N : ℕ) (s : Pair) := s.1 • zDir N + s.2 • wDir N

private lemma cap_eval {a b p q : V N} {c : Quad} {r : Pair}
    {H : F2Fun N} {F : F2Fun (N+2)}
    (he : ∀ x, H x = F (asBool (feed a b p q c r (bits x))))
    (E : V D →ₗ[𝔽] V N) (hE : ∀ x, gates a b p q (E x) = 0)
    (v u w : V N) {t : Quad} {s : Pair} (hv : gates a b p q v + c = t)
    (h : viewGate t r = s)
    (hu : viewGate (t+gates a b p q u) r = 0)
    (hw : viewGate (t+gates a b p q w) r = 0)
    (huw : viewGate (t+gates a b p q u+gates a b p q w) r = 0) :
    cap E H F v u w = secAt (incl.comp E) (incl v) (delta (wire N s) F) := by
  funext x
  have hh (y : V N) : H (asBool (E (bits x)+v+y)) =
      F (asBool (incl (E (bits x)+v+y) + wire N (viewGate (t+gates a b p q y) r))) := by
    rw [he,bits_asBool]
    have eq : gates a b p q (E (bits x)+v+y)+c = t+gates a b p q y := by
      rw [map_add,map_add,hE,zero_add,← hv]; abel
    simp only [feed,eq,wire]; rw [add_assoc]
  have h0 := hh 0
  rw [map_zero,add_zero,add_zero,h] at h0
  have h1 := hh u
  have h2 := hh w
  have h3 := hh (u+w)
  rw [hu] at h1
  rw [hw] at h2
  rw [map_add (gates a b p q),← add_assoc t,huw,← add_assoc _ u w] at h3
  have zero : wire N 0 = 0 := by simp [wire]
  simp only [cap,Pi.add_apply,secAt,delta_val,LinearMap.comp_apply,h0,h1,h2,h3,zero,add_zero]
  simp only [map_add]
  grind

private def axis1 : Quad := ((1,0),0)
private def axis2 : Quad := ((0,1),0)
private def axis3 : Quad := (0,(1,0))
private def axis4 : Quad := (0,(0,1))

private lemma view_w (r : Pair) (s : Quad) (hs : s = axis3+axis4) :
    viewGate s r = (0,1) ∧ viewGate (s+axis3) r = 0 ∧ viewGate (s+axis4) r = 0 ∧
    viewGate (s+axis3+axis4) r = 0 := by
  subst s
  simp [viewGate,times,axis3,axis4,Prod.ext_iff,z2_add_self]

private lemma view_z (r v : Pair) (hv : times v = 0) :
    let t : Quad := ((1,1),v)
    viewGate t r = (1,times (v+r)) ∧ viewGate (t+axis1) r = 0 ∧
      viewGate (t+axis2) r = 0 ∧ viewGate (t+axis1+axis2) r = 0 := by
  simp [viewGate,times,axis1,axis2,Prod.ext_iff,z2_add_self,show v.1*v.2=0 from hv]

private lemma times_corners (r : Pair) :
    (∃ v, times v = 0 ∧ times (v+r) = 0) ∧
    (r ≠ 0 → ∃ v, times v = 0 ∧ times (v+r) = 1) := by
  refine ⟨⟨(r.1,0),by simp [times],by simp [times,z2_add_self]⟩,fun hr => ?_⟩
  rcases r with ⟨x,y⟩
  rcases z2_eq_zero_or_one x with rfl | rfl <;> rcases z2_eq_zero_or_one y with rfl | rfl
  · exact (hr rfl).elim
  · exact ⟨(1,0),rfl,rfl⟩
  · exact ⟨(0,1),rfl,rfl⟩
  exact ⟨(0,0),rfl,rfl⟩


private structure Mixed (F : F2Fun n) (L : Fin D → V n) (β : X n → Biv D) : Prop where
  top : F + linProd L ∈ PolyLt n D
  first : ∀ u, Annihilates L (asBool u) →
    delta u F + contractBiv2 L (β (asBool u)) ∈ PolyLt n (D-2)
  second : ∀ u v, Annihilates L (asBool u) → Annihilates L (asBool v) →
    delta u (delta v F) + contractBiv4 L (β (asBool u)) (β (asBool v)) ∈ PolyLt n (D-4)

section
variable {F : F2Fun n} {L : Fin D → V n} {β : X n → Biv D}

private lemma Mixed.one (m : Mixed F L β) {u : V n} (hu : Annihilates L (asBool u)) :
    delta u F ∈ PolyLt n (D-1) :=
  lt_add_self (polyLt_mono (by omega) (m.first u hu)) (contractBiv2_mem_polyLt ..)

private lemma Mixed.two (m : Mixed F L β) {u v : V n}
    (hu : Annihilates L (asBool u)) (hv : Annihilates L (asBool v)) :
    delta u (delta v F) ∈ PolyLt n (D-3) :=
  lt_add_self (polyLt_mono (by omega) (m.second u v hu hv)) (contractBiv4_mem_polyLt ..)

private lemma Mixed.three (m : Mixed F L β) {w u v : V n}
    (hw : Annihilates L (asBool w)) (hu : Annihilates L (asBool u))
    (hv : Annihilates L (asBool v)) :
    delta w (delta u (delta v F)) ∈ PolyLt n (D-5) := by
  have hh : delta w (contractBiv4 L (β (asBool u)) (β (asBool v))) = 0 := by
    funext x
    have he (s : Finset (Fin D)) :
        linProdOn L s (fun i => xor (x i) (asBool w i)) = linProdOn L s x := by
      unfold linProdOn
      exact Finset.prod_congr rfl fun i _ => by rw [evalLin_xor,hw i,add_zero]
    have hi (z : Biv D) (t : Biv D) :
        contractBiv4 L z t (fun i => xor (x i) (asBool w i)) = contractBiv4 L z t x := by
      simp only [contractBiv4,Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split <;> simp [he]
    simp only [delta,boolDiff,hi,z2_add_self,Pi.zero_apply]
  have hl := delta_lt w (m.second u v hu hv)
  rw [delta,boolDiff_add,show boolDiff (asBool w) _ = _ from hh,add_zero,
    show D-4-1=D-5 by omega] at hl
  exact hl

private lemma Mixed.two_strong (m : Mixed F L β) {u v : V n}
    (hu : Annihilates L (asBool u)) (hv : Annihilates L (asBool v))
    (hz : ∀ p ∈ upperPairs D, β (asBool u) p.1 p.2 = 0) :
    delta u (delta v F) ∈ PolyLt n (D-4) := by
  have hh : contractBiv4 L (β (asBool u)) (β (asBool v)) = 0 := by
    exact Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q _ => by simp [hz p hp]
  have h := m.second u v hu hv
  rwa [hh,add_zero] at h
end

private lemma columns {a b p q : V N} {c : Quad} {r : Pair}
    {H : F2Fun N} {F : F2Fun (N+2)} {L : Fin D → V (N+2)} {β : X (N+2) → Biv D}
    (hD : 2 ≤ D) (hd : H ∈ PolyLe N D)
    (he : ∀ x, H x = F (asBool (feed a b p q c r (bits x))))
    (m : Mixed F L β) (hs : Function.Surjective ((rows L).prod (gates a b p q))) :
    Annihilates L (asBool (zDir N)) ∧ Annihilates L (asBool (wDir N)) ∧
    (r ≠ 0 → ∀ p ∈ upperPairs D, β (asBool (wDir N)) p.1 p.2 = 0) := by
  obtain ⟨R,hR⟩ := LinearMap.exists_rightInverse_of_surjective _ (LinearMap.range_eq_top.mpr hs)
  let E := R.comp (LinearMap.inl 𝔽 (V D) Quad)
  let I := incl.comp E
  have hE (x : V D) : gates a b p q (E x) = 0 := congrArg Prod.snd (DFunLike.congr_fun hR (x,0))
  have hI (x : V D) (i) : dotProduct (L i) (I x) = x i :=
    congrFun (congrArg Prod.fst (DFunLike.congr_fun hR (x,0))) i
  let Vc := fun t : Quad => R (0,t-c)
  have hg (t : Quad) : gates a b p q (Vc t)+c=t := by
    have hh : gates a b p q (Vc t) = t-c := congrArg Prod.snd (DFunLike.congr_fun hR (0,t-c))
    rw [hh,sub_add_cancel]
  have hm (t : Quad) : rows L (Vc t) = 0 := congrArg Prod.fst (DFunLike.congr_fun hR (0,t-c))
  let U := fun t : Quad => R (0,t)
  have hu (t : Quad) : gates a b p q (U t) = t := congrArg Prod.snd (DFunLike.congr_fun hR (0,t))
  have hf := circuit_bound L m.top
  have column (x y v : V N) (u : V (N+2))
      (h : cap E H F v x y = secAt I (incl v) (delta u F)) : Annihilates L (asBool u) := by
    have hl := cap_low hd hf E v x y
    rw [h] at hl
    apply detect_column L I hI m.top
    apply sec_unshift I (incl v) _ hl
    exact polyLt_mono (by omega) (delta_lt u hf)
  have hw : Annihilates L (asBool (wDir N)) := by
    let t := axis3+axis4
    obtain ⟨h,hx,hy,hxy⟩ := view_w r t rfl
    have heq := cap_eval he E hE (Vc t) (U axis3) (U axis4) (hg t) h
      (by rw [hu]; exact hx) (by rw [hu]; exact hy) (by rw [hu,hu]; exact hxy)
    apply column (U axis3) (U axis4) (Vc t)
    simpa only [wire,zero_smul,one_smul,zero_add] using heq
  let P := fun v : Pair => Vc ((1,1),v)
  have hc (v : Pair) (hv : times v = 0) :
      cap E H F (P v) (U axis1) (U axis2) =
        secAt I (incl (P v)) (delta (zDir N + times (v+r) • wDir N) F) := by
    obtain ⟨h,hx,hy,hxy⟩ := view_z r v hv
    have heq := cap_eval he E hE (P v) (U axis1) (U axis2) (hg ((1,1),v)) h
      (by rw [hu]; exact hx) (by rw [hu]; exact hy) (by rw [hu,hu]; exact hxy)
    simpa only [wire,one_smul] using heq
  obtain ⟨v,hv,hv0⟩ := (times_corners r).1
  have h0 := hc v hv
  rw [hv0,zero_smul,add_zero] at h0
  have hz := column _ _ _ _ h0
  refine ⟨hz,hw,fun hr => ?_⟩
  obtain ⟨w,hw',hw1⟩ := (times_corners r).2 hr
  have h1 := hc w hw'
  rw [hw1,one_smul] at h1
  have hdir : Annihilates L (asBool (incl (P w)-incl (P v))) := by
    intro i
    rw [eval_bits,dotProduct_sub]
    change rows L (P w) i - rows L (P v) i = 0
    unfold P
    rw [hm,hm,sub_self]
  have hdif := cap_diff hd hf E (P w) (P v) (U axis1) (U axis2)
  rw [h1,h0] at hdif
  have hzlow : secAt I (incl (P w)) (delta (zDir N) F) +
      secAt I (incl (P v)) (delta (zDir N) F) ∈ PolyLt D (D-2) := by
    rw [sec_diff]
    exact sec_lt _ _ (polyLt_mono (by omega) (m.two hdir hz))
  have hlow : secAt I (incl (P w)+zDir N) (delta (wDir N) F) ∈ PolyLt D (D-2) := by
    convert Submodule.add_mem _ hdif hzlow using 1
    funext x
    simp only [Pi.add_apply,secAt,delta_val,add_assoc]
    grind
  have hb := sec_unshift _ _ (polyLt_mono (by omega : D-1 ≤ D-2+1) (m.one hw)) hlow
  have hm' := pull_lt I (m.first _ hw)
  apply detect_bivector L I hI
  exact (Submodule.add_mem_iff_right _ hb).mp hm'


private lemma controlled_mul {f g : F2Fun N} (hf : f ∈ PolyLe N k) (hg : g ∈ PolyLt N (d-k)) :
    f*g ∈ PolyLt N d := by
  by_cases h : k ≤ d
  · exact polyLt_mono (by omega) (polyLe_mul_polyLt hf hg)
  rw [Nat.sub_eq_zero_of_le (by omega : d ≤ k),mem_polyLt_zero_iff] at hg
  rw [hg,mul_zero]; exact Submodule.zero_mem _

private def gatePair (a b : V N) (c : Pair) : F2Fun N :=
  fun x => times ((evalLin a x,evalLin b x)+c)

private lemma gatePair_deg (a b : V N) (c : Pair) : gatePair a b c ∈ PolyLe N 2 :=
  polyLe_mul (Submodule.add_mem _ (evalLin_mem_polyLe a) (const_mem_polyLe c.1))
    (Submodule.add_mem _ (evalLin_mem_polyLe b) (const_mem_polyLe c.2))

private lemma second_id (p q z a b : 𝔽) : (p+z*a)*(q+z*b) = p*q+z*(a*q+b*p+a*b) := by
  have := z2_mul_self z
  grind

private lemma second_bound {J Z A W : F2Fun N} (hj : J ∈ PolyLe N 2) (hz : Z ∈ PolyLe N 2)
    (ha : A ∈ PolyLe N 1) (he : W = J + Z*A) : W ∈ PolyLe N 3 ∧ Z*W ∈ PolyLe N 4 := by
  have hzz : Z*Z = Z := funext fun x => z2_mul_self (Z x)
  have hZA := polyLe_mul hz ha
  have hZJ := polyLe_mul hz hj
  rw [show 2+1=3 by decide] at hZA
  rw [show 2+2=4 by decide] at hZJ
  subst W
  constructor
  · exact Submodule.add_mem (PolyLe N 3) (polyLe_mono (by decide : 2 ≤ 3) hj) hZA
  rw [mul_add,← mul_assoc,hzz]
  exact Submodule.add_mem (PolyLe N 4) hZJ (polyLe_mono (by decide : 3 ≤ 4) hZA)

private lemma second_degree (p q : V N) (c : Quad) (r : Pair) (Z : F2Fun N)
    (hz : Z ∈ PolyLe N 2) :
    let W : F2Fun N := fun x =>
      (evalLin p x + c.2.1 + Z x*r.1)*(evalLin q x + c.2.2 + Z x*r.2)
    Z ∈ PolyLe N 2 ∧ W ∈ PolyLe N 3 ∧ (r = 0 → W ∈ PolyLe N 2) ∧
      Z*W ∈ PolyLe N 4 := by
  intro W
  let J := gatePair p q c.2
  have hj : J ∈ PolyLe N 2 := gatePair_deg p q c.2
  let A := r.1 • (evalLin q + fun _ => c.2.2) + r.2 • (evalLin p + fun _ => c.2.1) +
    fun _ => r.1*r.2
  have hp := Submodule.add_mem (PolyLe N 1) (evalLin_mem_polyLe p) (const_mem_polyLe c.2.1)
  have hq := Submodule.add_mem (PolyLe N 1) (evalLin_mem_polyLe q) (const_mem_polyLe c.2.2)
  have ha : A ∈ PolyLe N 1 := Submodule.add_mem (PolyLe N 1)
    (Submodule.add_mem _ (Submodule.smul_mem _ r.1 hq) (Submodule.smul_mem _ r.2 hp))
    (const_mem_polyLe (r.1*r.2))
  have he : W = J + Z*A := by
    funext x
    change (evalLin p x + c.2.1 + Z x*r.1)*(evalLin q x + c.2.2 + Z x*r.2) =
      (evalLin p x + c.2.1)*(evalLin q x + c.2.2) + Z x*A x
    simp only [A,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact second_id _ _ _ _ _
  obtain ⟨h₁,h₂⟩ := second_bound hj hz ha he
  refine ⟨hz,h₁,fun hr => ?_,h₂⟩
  have h0 : W = J := by
    funext x
    simp only [W,hr,Prod.fst_zero,Prod.snd_zero,mul_zero,add_zero]
    rfl
  exact h0.symm ▸ hj

private lemma gates_degree (a b p q : V N) (c : Quad) (r : Pair) :
    let Z : F2Fun N := fun x => (viewGate (gates a b p q (bits x)+c) r).1
    let W : F2Fun N := fun x => (viewGate (gates a b p q (bits x)+c) r).2
    Z ∈ PolyLe N 2 ∧ W ∈ PolyLe N 3 ∧ (r = 0 → W ∈ PolyLe N 2) ∧
      Z*W ∈ PolyLe N 4 := by
  exact second_degree p q c r (gatePair a b c.1) (gatePair_deg a b c.1)

private lemma delta_expand (G : F2Fun (N+2)) (x : V N) (z w : 𝔽) :
    G (asBool (incl x + z • zDir N + w • wDir N)) =
      G (asBool (incl x)) + z * delta (zDir N) G (asBool (incl x)) +
        w * delta (wDir N) G (asBool (incl x)) +
        z*w * delta (zDir N) (delta (wDir N) G) (asBool (incl x)) := by
  rcases z2_eq_zero_or_one z with rfl | rfl <;> rcases z2_eq_zero_or_one w with rfl | rfl <;>
    simp only [zero_smul,one_smul,add_zero,zero_mul,one_mul,mul_zero,delta_val] <;> grind

private lemma small_of_columns {a b p q : V N} {c : Quad} {r : Pair}
    {H : F2Fun N} {F : F2Fun (N+2)} {L : Fin D → V (N+2)} {β : X (N+2) → Biv D}
    (hD : 2 ≤ D) (he : ∀ x, H x = F (asBool (feed a b p q c r (bits x))))
    (m : Mixed F L β) (hz : Annihilates L (asBool (zDir N)))
    (hw : Annihilates L (asBool (wDir N)))
    (hb : r ≠ 0 → ∀ p ∈ upperPairs D, β (asBool (wDir N)) p.1 p.2 = 0) :
    smallEss H D := by
  let T := (rows L).prod (gates a b p q)
  refine ⟨LinearMap.ker T,?_,fun u hu => ?_⟩
  · have h := T.finrank_range_add_finrank_ker
    have hh := (LinearMap.range T).finrank_le
    rw [finrank_fin_fun] at h
    simp only [finrank_prod,finrank_fin_fun,finrank_self] at hh
    omega
  let U := incl (bits u)
  have hu' : Annihilates L (asBool U) := by
    intro i
    rw [eval_bits]
    exact congrFun (congrArg Prod.fst (LinearMap.mem_ker.mp hu)) i
  have h0 : gates a b p q (bits u) = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp hu)
  let G := delta U F
  let Z : F2Fun N := fun x => (viewGate (gates a b p q (bits x)+c) r).1
  let W : F2Fun N := fun x => (viewGate (gates a b p q (bits x)+c) r).2
  have eq : boolDiff u H = G ∘ pull incl + Z * (delta (zDir N) G ∘ pull incl) +
      W * (delta (wDir N) G ∘ pull incl) +
      Z*W * (delta (zDir N) (delta (wDir N) G) ∘ pull incl) := by
    funext x
    have hf : feed a b p q c r (bits (fun i => xor (x i) (u i))) = feed a b p q c r (bits x)+U := by
      simp only [feed,bits_xor,map_add,h0,add_zero,U]
      abel
    simp only [boolDiff,he,hf,Pi.add_apply,Pi.mul_apply,Function.comp_apply]
    rw [← delta_val]
    exact delta_expand G (bits x) (Z x) (W x)
  obtain ⟨hZ,hW,hW',hZW⟩ := gates_degree a b p q c r
  rw [eq]
  suffices h : G ∘ pull incl + Z * (delta (zDir N) G ∘ pull incl) +
      W * (delta (wDir N) G ∘ pull incl) +
      Z*W * (delta (zDir N) (delta (wDir N) G) ∘ pull incl) ∈ PolyLt N (D-1) from
    polyLt_mono (by omega : D-1 ≤ D-2+1) h
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (pull_lt _ (m.one hu')) (controlled_mul hZ (pull_lt _ ?_))) ?_) (controlled_mul hZW (pull_lt _ ?_))
  · exact polyLt_mono (by omega) (m.two hz hu')
  · by_cases hr : r = 0
    · exact controlled_mul (hW' hr) (pull_lt _ (polyLt_mono (by omega) (m.two hw hu')))
    exact controlled_mul hW (pull_lt _ (polyLt_mono (by omega) (m.two_strong hw hu' (hb hr))))
  exact polyLt_mono (by omega) (m.three hz hw hu')


private lemma hard_pair {a b p q : V N} {c : Quad} {r : Pair}
    (ha : firstRegular a b) (hN : 2 ≤ N) (hD : 2 ≤ D)
    {H : F2Fun N} (hd : H ∈ PolyLe N D) (hn : ¬ blade2 H D)
    (C : MCCircuit (N+2) 1) (hs : C.mcSize ≤ D-1)
    (he : ∀ x, H x = output C (asBool (feed a b p q c r (bits x)))) :
    smallEss H D := by
  have hreg := cross_regular ha hN hD hd hn C hs he
  let t : Pair := (1,0)
  have ht : t ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
  obtain ⟨j,k,hk⟩ := kill_pair he t ht t ht
  have hg : output C ∉ PolyLe (N+2) (D-1) := fun h =>
    on_slice hd hn hD (hreg t ht t ht) j k hk (poly_pull incl h)
  obtain ⟨L,β,h1,h2,h3,_⟩ := mcCircuit_mixed_diff_bivector (by omega) C hs hg
  have hm : Mixed (output C) L β := ⟨polyLt_mono (by omega : D-1+1 ≤ D) (polyLe_le_polyLt_succ h1),
    fun _ => h2 _,fun _ _ => h3 _ _⟩
  have hs := joint_surj hreg hD hd hn he L h1
  obtain ⟨hz,hw,hb⟩ := columns hD hd he hm hs
  exact small_of_columns hD he hm hz hw hb

private lemma peel_size {C : MCCircuit N 1} (hs : C.mcSize = k+1) :
    ∃ (G : MCGate N) (F : MCCircuit (N+1) 1), F.mcSize = k ∧
      ∀ x, C.eval x 0 = F.eval (pushBit x (G.left.eval x && G.right.eval x)) 0 := by
  obtain ⟨n,P,O⟩ := C
  change n = k+1 at hs
  subst n
  exact peel_circuit P (O 0)

/-- Two peeled gates. In the absence of a blade, their input masks and the
top product of the residual circuit are jointly surjective. -/
theorem mcCircuit_s2_exterior_dichotomy {N D : ℕ} (hN : 2 ≤ N) (hD : 2 ≤ D)
    (C : MCCircuit N 1) (hsz : C.mcSize ≤ D + 1)
    (hdeg : (fun x => boolToZ2 (C.eval x 0)) ∈ PolyLe N D) :
    let H : F2Fun N := fun x => boolToZ2 (C.eval x 0)
    (∃ ℓ₁ ℓ₂ : Fin N → ZMod 2, LinearIndependent (ZMod 2) ![ℓ₁, ℓ₂] ∧
      evalLin ℓ₁ * evalLin ℓ₂ * H ∈ PolyLe N (D + 1)) ∨
    (∃ W : Submodule (ZMod 2) (Fin N → ZMod 2),
      N ≤ Module.finrank (ZMod 2) W + (D + 4) ∧
      ∀ u : Fin N → Bool, (fun i => boolToZ2 (u i)) ∈ W →
        boolDiff u H ∈ PolyLe N (D - 2)) := by
  change blade2 (output C) D ∨ smallEss (output C) D
  by_cases hc : C.mcSize ≤ D
  · exact s1_to_s2 hN hD C hc rfl hdeg
  obtain ⟨A,F,hF,he⟩ := peel_size (show C.mcSize = D+1 by omega)
  obtain ⟨B,G,hG,he'⟩ := peel_size (show F.mcSize = D-1+1 by omega)
  obtain ⟨a,b,p,q,c,r,hz,h⟩ := gate_model A B
  by_cases ha : firstRegular a b
  · refine or_iff_not_imp_left.mpr fun hn => hard_pair (p := p) (q := q) (c := c) (r := r)
      ha hN hD hdeg hn G hG.le ?_
    intro x
    unfold output
    rw [he,he',h]
  unfold firstRegular at ha
  push Not at ha
  obtain ⟨u,hu,h0⟩ := ha
  obtain ⟨L,hL⟩ := line_affine a b c.1 u hu 0
  obtain ⟨R,hr,hR⟩ := compile_push F L
  apply s1_to_s2 hN hD R (by omega) _ hdeg
  funext x
  have hx : L.eval x = (A.left.eval x && A.right.eval x) := by
    apply boolToZ2_injective
    rw [hz,hL x (by simp [h0,evalLin])]
  rw [he,hR,hx]

theorem mc_and_b2_nl_ge_add_one_of_s2_obstruction (hN : 2 ≤ N) (hD : 2 ≤ D) (hm : 1 ≤ m)
    (f : X N → X m) (hd : ∀ j, (fun x => boolToZ2 (f x j)) ∈ PolyLe N D)
    (ho : ∀ c : V m, c ≠ 0 →
      let H : F2Fun N := fun x => ∑ j, c j * boolToZ2 (f x j)
      ¬ blade2 H D ∧ ¬ smallEss H D) :
    (∀ C : MCCircuit N m, C.computes f → D+m+1 ≤ C.mcSize) ∧
    (∀ B : B2Circuit N m, B.computes f → D+m+1 ≤ B.nonlinearGateCount) := by
  rw [show D+m+1 = D+1+m by omega]
  apply prefix_lower_bound hm
  intro c hc R hr he
  have hh := mcCircuit_s2_exterior_dichotomy hN hD R hr (by rw [he]; exact output_degree f hd c)
  dsimp only at hh
  rw [he] at hh
  exact hh.elim (ho c hc).1 (ho c hc).2

end
end RhoFloor.Frontier.Track51
