module

public import RhoFloor.Frontier.Track49SimplicialCeiling
public import RhoFloor.Frontier.Track49DistinctnessMC
public import RhoFloor.Frontier.Track49SymmetricJetsWall

/-! All three packages. Each conjunct is the complete type of a component. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.Frontier.Track49

open Finset Track38 Track45 RhoFloor.BitTensorGauge RhoFloor.Cat0TrivalentTransfers

theorem track49_master_capstone :
    -- Two-dimensional fillings
    (∀ {N m : ℕ} {Z : Type} (_hN : 0 < N)
      (z : Fin N → Fin N → Fin N → Z) (fill : Fin N → Fin N → Fin N → Fin m → ℕ)
      (w : Fin m → ℝ) (_hw : ∀ e, 0 ≤ w e) (A : Z → ℝ)
      (_ha : ∀ o u v, A (z o u v) ≤ ∑ e, (fill o u v e : ℝ) * w e)
      (κ : ℝ) (_hc : ∀ e, (triUsage fill e : ℝ) ≤ κ * (N : ℝ)^2)
      (H : ℝ) (_hs : ∀ o u, H ≤ ∑ v, A (z o u v)),
      H ≤ κ * ∑ e, w e) ∧
    (∀ {N m : ℕ} (walk : Routing N m) (e : Fin m),
      triUsage (coneRaw walk) e = 3 * N * edgeUsage walk e) ∧
    (∀ {N m : ℕ} (walk : Routing N m) (κ : ℝ)
      (_hc : ∀ e, (edgeUsage walk e : ℝ) ≤ κ * N) (e : Fin m),
      (triUsage (coneF2 walk) e : ℝ) ≤ triUsage (coneRaw walk) e ∧
      (triUsage (coneRaw walk) e : ℝ) ≤ 3 * κ * (N : ℝ)^2) ∧
    (∀ {N m : ℕ} {Z : Type} (_hN : 0 < N) (walk : Routing N m) (κ : ℝ)
      (_hc : ∀ e, (edgeUsage walk e : ℝ) ≤ κ * N)
      (z : Fin N → Fin N → Fin N → Z) (w : Fin m → ℝ) (_hw : ∀ e, 0 ≤ w e)
      (A : Z → ℝ) (_ha : ∀ o u v, A (z o u v) ≤ ∑ e, (coneRaw walk o u v e : ℝ) * w e)
      (H : ℝ) (_hs : ∀ o u, H ≤ ∑ v, A (z o u v)),
      H ≤ 3 * κ * ∑ e, w e) ∧
    (∀ {N m : ℕ} {Z : Type} (_hN : 0 < N) (walk : Routing N m) (κ : ℝ)
      (_hc : ∀ e, (edgeUsage walk e : ℝ) ≤ κ * N)
      (z : Fin N → Fin N → Fin N → Z) (w : Fin m → ℝ) (_hw : ∀ e, 0 ≤ w e)
      (A : Z → ℝ) (_ha : ∀ o u v, A (z o u v) ≤ ∑ e, (coneF2 walk o u v e : ℝ) * w e)
      (H : ℝ) (_hs : ∀ o u, H ≤ ∑ v, A (z o u v)),
      H ≤ 3 * κ * ∑ e, w e) ∧
    (∀ (N : ℕ),
      triUsage (fun (_ _ _ : Fin N) (e : Fin (N+1)) => if e = 0 then 1 else 0) 0 = N^3) ∧
    (∀ {m : ℕ} {V : Type} [DecidableEq V] (E : Fin m → V × V)
      (c : Fin m → ZMod 2) (s : V → ZMod 2)
      (_h : ∀ x, s x + ∑ e, c e * ((if (E e).1 = x then 1 else 0) +
        (if (E e).2 = x then 1 else 0)) = 0),
      coneBoundary E c = (c,s)) ∧
    (∀ {N m : ℕ} {V : Type} [DecidableEq V] (E : Fin m → V × V)
      (term : Fin N → V) (walk : Routing N m) (_hw : ∀ i j, IsWalk E (term i) (term j) (walk i j))
      (o u v : Fin N),
      coneBoundary E (fun e => (coneF2 walk o u v e : ZMod 2)) =
        ((fun e => (coneRaw walk o u v e : ZMod 2)), 0)) ∧
    ((∀ s t, IsWalk mobius16Edges s t (mobius16Walk s t)) ∧
      (∀ e, triUsage (coneRaw mobius16Walk) e ≤ 1536) ∧
      triUsage (coneRaw mobius16Walk) 0 = 1536 ∧
      (∀ e, triUsage (coneF2 mobius16Walk) e ≤ 936) ∧
      triUsage (coneF2 mobius16Walk) 0 = 936 ∧
      (1536 : ℚ) / 16^2 = 6 ∧ (936 : ℚ) / 16^2 = 117/32) ∧
    (∀ (f : Fin 6 → Fin 6 → ZMod 2)
      (_hs : ∀ i j, f i j = f j i)
      (_h : ∀ i j k, f i j + f j k + f k i = 0),
      ∃ g : Fin 6 → ZMod 2, ∀ i j, f i j = g i + g j) ∧
    ((∀ x : Fin 6, ∑ e, triangleChain (0,1,3) e * (if x ∈ e then 1 else 0) = 0) ∧
      triangleChain (0,1,3) ∉ Submodule.span (ZMod 2) (triangleChain '' (rpFaces : Set _))) ∧
    -- Element distinctness
    (∀ (M w : ℕ) (x : Bits (M*w)),
      boolToZ2 (listDistinctBool M w x) =
        ∑ A ∈ simpleMatchings M, ∏ e ∈ A, eqWord (words M w x) e.1 e.2) ∧
    (∀ (M w : ℕ),
      (fun x => boolToZ2 (listDistinctBool M w x)) ∈ PolyLe (M*w) (M / 2 * w) ∧
      M / 2 * w ≤ M*w / 2) ∧
    (∀ (M w : ℕ),
      #{x | listDistinctBool M w x = true} = (2^w).descFactorial M) ∧
    (∀ (k w : ℕ) (_hk : k+1 ≤ 2^w),
      multiplicity 2 ((2^w).descFactorial (k+1)) = w + (k - (Nat.digits 2 k).sum)) ∧
    (∀ {M w : ℕ} (_hM : 2 ≤ M) (_h : M ≤ 2^w)
      (C : MCCircuit (M*w) 1) (_hc : C.computes (fun x _ => listDistinctBool M w x)),
      (M-1)*(w-1) + (Nat.digits 2 (M-1)).sum - 1 ≤ C.mcSize) ∧
    (∀ {M w : ℕ} (_hM : 2 ≤ M) (_h : M ≤ 2^w)
      (B : B2Circuit (M*w) 1) (_hb : B.computes (fun x _ => listDistinctBool M w x)),
      (M-1)*(w-1) + (Nat.digits 2 (M-1)).sum - 1 ≤ B.nonlinearGateCount) ∧
    (ExactMC (listDistinctBool 2 2) 1) ∧
    (ExactMC (listDistinctBool 2 3) 2) ∧
    (ExactMC (listDistinctBool 3 2) 2) ∧
    (ExactMC (listDistinctBool 4 2) 4) ∧
    -- Symmetric functions, quartic classes and Walsh tests
    (∀ {n : ℕ} (f : Bits n → Bool)
      (_hs : ∀ (σ : Equiv.Perm (Fin n)) (x : Bits n), f (x ∘ σ) = f x)
      (i j : Fin n) (x : Bits n),
      (xor true (xor (x i) (x j)) && xor (coordDeriv f i x) (coordDeriv f j x)) = false) ∧
    (∀ {n : ℕ} (k : ℕ) (x : Bits n),
      elementaryF n k x = (Nat.choose (weight x) k : F)) ∧
    (∀ {n : ℕ} (_hn : 4 ≤ n),
      LinearIndependent F (fun i => (PolyLe n (n-4)).mkQ (partialF (elementary n (n-2)) i))) ∧
    (∀ {n : ℕ} (_hn : 4 ≤ n),
      Module.finrank F (Submodule.span F (Set.range fun i =>
        (PolyLe n (n-4)).mkQ (partialF (elementary n (n-2)) i))) = n) ∧
    (∀ {n : ℕ} (_hn : 4 ≤ n) (C : MCCircuit n 1)
      (_hc : C.computes (fun x _ => elementary n (n-2) x)),
      n-2 ≤ C.mcSize) ∧
    (∀ {n : ℕ} (_hn : 4 ≤ n) (B : B2Circuit n 1)
      (_hb : B.computes (fun x _ => elementary n (n-2) x)),
      n-2 ≤ B.nonlinearGateCount) ∧
    (∀ (n k : ℕ) (_hk : k ≤ n),
      ∃ C : MCCircuit n 1, C.mcSize = n - (Nat.digits 2 n).sum + ((Nat.digits 2 k).sum - 1) ∧
        C.computes (fun x _ => elementary n k x)) ∧
    (∀ {n : ℕ} (_hn : 6 ≤ n) (_hr : n%4 = 2 ∨ n%4 = 3),
      ExactMC (elementary n (n-2)) (n-2)) ∧
    (∀ (f : F2Fun 6) (_hf : f ∈ PolyLe 6 4),
      ∃ g h : F2Fun 6, g ∈ PolyLe 6 2 ∧ h ∈ PolyLe 6 2 ∧ (f - g*h) ∈ PolyLe 6 3 ∧
      ∃ C : MCCircuit 6 1, C.mcSize = 4 ∧ C.computes (fun x _ => z2ToBool ((g*h) x))) ∧
    (∀ {n : ℕ} (f : V n → F),
      IsGreatest {r : ℝ | ∃ ν, feasible ν ∧ |correlation ν f| = r} (walshL1 f) ∧
      Real.logb 2 (walshL1 f) ≤ (n:ℝ) / 2) ∧
    (∀ {n : ℕ} (ν : V n → ℝ) (t u v : V n → F) (M : ℝ)
      (_h : ∀ f ∈ [t,t+u,t+v,t+u+v], |correlation ν f| ≤ M),
      |correlation ν (t+u*v)| ≤ 2*M) ∧
    (∀ {n : ℕ} (C : MCCircuit n 1),
      Real.logb 2 (walshL1 (outputPhase C ∘ encode n)) ≤ (C.mcSize : ℝ)) ∧
    (∀ {n k d : ℕ} (C : MCCircuit n 1) (X Y : V d → Bits n)
      (_hx : AffineInputs X) (_hy : AffineInputs Y) (_hd : d+k = 2*n)
      (_hk : k ≤ matchesOn X Y C.prog),
      let t := outputPhase C ∘ X + outputPhase C ∘ Y
      walshL1 t ≤ 2^(2*C.mcSize-k) ∧
      (Real.logb 2 (walshL1 t) + k) / 2 ≤ (C.mcSize:ℝ) ∧
      (Real.logb 2 (walshL1 t) + k) / 2 ≤ ((n:ℝ) + k/2) / 2) ∧
    (∀ {n : ℕ} (f : V n → F),
      IsGreatest {r : ℝ | ∃ ν : V n → ℝ, ν ≠ 0 ∧ |∑ x, ν x| / probeMax f ν = r}
        (walshL1 f)) :=
  ⟨@universal_2d_filling_congestion_ceiling,
   @cone_raw_usage,
   @cone_lift_2d_congestion_le_three_mul_1d,
   @cone_price_ceiling,
   @cone_f2_price_ceiling,
   @concentrated_usage,
   @cone_cycle_filled,
   @cone_fills_walk_cycle,
   @cone_mobius16_exact_2d_congestion_cert,
   @complete_skeleton_cocycle_cut,
   @rp2_unfillable_cycle,
   @distinctness_matching_identity_f2,
   @distinctness_degree_le,
   @distinctness_weight,
   @distinctness_weight_valuation,
   @distinctness_unrestricted_mc_floor,
   @distinctness_unrestricted_b2_nl_floor,
   @exact_mc_D22_eq_1,
   @exact_mc_D23_eq_2,
   @exact_mc_D32_eq_2,
   @exact_mc_D42_eq_4,
   @symm_jacobian_syzygy_all_n,
   @elementary_choose,
   @deriv_span_e_nm2_eq_n,
   @derivative_quotient_finrank,
   @elementary_nm2_mc_floor,
   @elementary_nm2_b2_nl_floor,
   @legendre_hamming_adder_mc_le,
   @exact_mc_e_nm2_mod4,
   @lambda4_f2_6_mc_le_4,
   @signed_measure_l1_mc_ceiling,
   @signed_gate_step,
   @single_copy_l1_floor,
   @two_copy_l1_mc_ceiling,
   @signed_measure_ratio_exact⟩

end RhoFloor.Frontier.Track49
