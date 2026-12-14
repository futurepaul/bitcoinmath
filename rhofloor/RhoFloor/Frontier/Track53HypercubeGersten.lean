module

public import RhoFloor.Frontier.Track49SimplicialCeiling

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.Frontier.Track53
open Finset RhoFloor.BitTensorGauge RhoFloor.Cat0TrivalentTransfers

local notation "F" => ZMod 2
abbrev Vertex (d : ℕ) := Fin d → Bool
abbrev Cell (d : ℕ) := Fin d → Option Bool
variable {d k n : ℕ}

def cellDim : (d : ℕ) → Cell d → ℕ
  | 0, _ => 0
  | d+1, σ => cellDim d (Fin.tail σ) + if σ 0 = none then 1 else 0

def dropBit (v : Fin n → Vertex (d+1)) : Fin n → Vertex d := fun i j => v i j.succ

def skip {α : Type} (v : Fin (n+1) → α) (i : Fin (n+1)) : Fin n → α :=
  fun j => v (i.succAbove j)

def test (x y : Bool) : F := if x = y then 1 else 0
def flipBit (x y : Bool) : F := if x = y then 0 else 1

/-- Read vertices in reverse chronological order. Each free coordinate
consumes the first vertex, after checking the adjacent change of bit. -/
def hypercubeFillK : (d k : ℕ) → (Fin (k+1) → Vertex d) → Cell d → F
  | 0, k, _, _ => if k = 0 then 1 else 0
  | d+1, k, v, σ =>
    match σ 0 with
    | some b => test (v 0 0) b * hypercubeFillK d k (dropBit v) (Fin.tail σ)
    | none =>
      match k, v with
      | 0, _ => 0
      | k+1, v => flipBit (v 0 0) (v 1 0) *
          hypercubeFillK d k (dropBit (Fin.tail v)) (Fin.tail σ)

/-- At a fixed bit, count the coface obtained by freeing it. Recurse on
the other coordinates to count every remaining coface exactly once. -/
def cubicalBoundary : (d : ℕ) → (Cell d → F) → Cell d → F
  | 0, _, _ => 0
  | d+1, f, σ =>
    (if σ 0 = none then 0 else f (Fin.cons none (Fin.tail σ))) +
      cubicalBoundary d (fun τ => f (Fin.cons (σ 0) τ)) (Fin.tail σ)

private theorem boundary_mul (a : F) (f : Cell d → F) (σ : Cell d) :
    cubicalBoundary d (fun x => a * f x) σ = a * cubicalBoundary d f σ := by
  induction d with
  | zero => simp [cubicalBoundary]
  | succ d ih =>
    rw [cubicalBoundary,cubicalBoundary,ih,mul_add]
    split <;> simp

private theorem boundary_vertex (v : Fin 1 → Vertex d) (σ : Cell d) :
    cubicalBoundary d (hypercubeFillK d 0 v) σ = 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [cubicalBoundary]
    cases σ 0 <;> simp [hypercubeFillK,boundary_mul,ih]
    simpa using boundary_mul (0:F) (fun _ : Cell d => 0) (Fin.tail σ)

private theorem test_add (a b c : Bool) : flipBit a b + test a c = test b c := by
  revert a b c; decide

private theorem flip_add (a b c : Bool) : flipBit b c + flipBit a c = flipBit a b := by
  revert a b c; decide

private theorem fix_step (v : Fin (k+2) → Vertex (d+1)) (σ : Cell (d+1)) (b : Bool)
    (h : σ 0 = some b)
    (ih : cubicalBoundary d (hypercubeFillK d (k+1) (dropBit v)) (Fin.tail σ) =
      ∑ i, hypercubeFillK d k (skip (dropBit v) i) (Fin.tail σ)) :
    cubicalBoundary (d+1) (hypercubeFillK (d+1) (k+1) v) σ =
      ∑ i, hypercubeFillK (d+1) k (skip v i) σ := by
  rw [cubicalBoundary]
  simp only [h,reduceCtorEq,↓reduceIte,hypercubeFillK,Fin.cons_zero,Fin.tail_cons,
    boundary_mul,ih]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ (f := fun i =>
    test (skip v i 0 0) b * hypercubeFillK d k (dropBit (skip v i)) (Fin.tail σ)),mul_add,mul_sum]
  simp only [skip,Fin.zero_succAbove,Fin.succ_succAbove_zero]
  rw [show skip (dropBit v) 0 = dropBit (Fin.tail v) from rfl,← add_assoc,← add_mul,test_add]
  rfl

private theorem free_step (v : Fin (k+3) → Vertex (d+1)) (σ : Cell (d+1))
    (h : σ 0 = none)
    (ih : cubicalBoundary d (hypercubeFillK d (k+1) (dropBit (Fin.tail v))) (Fin.tail σ) =
      ∑ i, hypercubeFillK d k (skip (dropBit (Fin.tail v)) i) (Fin.tail σ)) :
    cubicalBoundary (d+1) (hypercubeFillK (d+1) (k+2) v) σ =
      ∑ i, hypercubeFillK (d+1) (k+1) (skip v i) σ := by
  rw [cubicalBoundary,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [h,↓reduceIte,zero_add,hypercubeFillK,Fin.cons_zero,Fin.tail_cons,boundary_mul,ih]
  rw [Fin.sum_univ_succ,mul_add,mul_sum]
  have ht (i : Fin (k+2)) : dropBit (Fin.tail (skip v i.succ)) =
      skip (dropBit (Fin.tail v)) i := by
    funext j l
    simp [skip,dropBit,Fin.tail]
  simp only [ht,skip,Fin.zero_succAbove,Fin.succ_succAbove_zero,
    show (1 : Fin (k+2)) = (0 : Fin (k+1)).succ from rfl,Fin.succ_succAbove_succ]
  rw [show dropBit (Fin.tail (skip v 0)) = skip (dropBit (Fin.tail v)) 0 from rfl,
    ← add_assoc,← add_mul,flip_add]
  rfl

theorem hypercubeFillK_boundary_eq_alt (v : Fin (k+2) → Vertex d) (σ : Cell d) :
    cubicalBoundary d (hypercubeFillK d (k+1) v) σ =
      ∑ i, hypercubeFillK d k (skip v i) σ := by
  induction d generalizing k with
  | zero =>
    cases k
    · simp [cubicalBoundary,hypercubeFillK]; decide
    · simp [cubicalBoundary,hypercubeFillK]
  | succ d ih =>
    cases h : σ 0 with
    | some b => exact fix_step v σ b h (ih _ _)
    | none =>
      cases k with
      | zero =>
        rw [cubicalBoundary]
        simp [h,hypercubeFillK,boundary_mul,boundary_vertex]
      | succ k => exact free_step v σ h (ih _ _)

theorem hypercubeFillK_support (v : Fin (k+1) → Vertex d) (σ : Cell d)
    (h : hypercubeFillK d k v σ ≠ 0) : cellDim d σ = k := by
  induction d generalizing k with
  | zero => simp [hypercubeFillK] at h; exact h.symm
  | succ d ih =>
    cases he : σ 0 with
    | some b =>
      simp only [hypercubeFillK,he,ne_eq,mul_eq_zero,not_or] at h
      simp [cellDim,he,ih _ _ h.2]
    | none =>
      cases k with
      | zero => simp [hypercubeFillK,he] at h
      | succ k =>
        simp only [hypercubeFillK,he,ne_eq,mul_eq_zero,not_or] at h
        simp [cellDim,he,ih _ _ h.2]

theorem hypercubeFillK_vertex (v : Fin 1 → Vertex d) (σ : Cell d) :
    hypercubeFillK d 0 v σ = if σ = (fun j => some (v 0 j)) then 1 else 0 := by
  induction d with
  | zero => simp [hypercubeFillK,Subsingleton.elim σ (fun j => some (v 0 j))]
  | succ d ih =>
    have he : σ = (fun j => some (v 0 j)) ↔ σ 0 = some (v 0 0) ∧
        Fin.tail σ = (fun j => some (dropBit v 0 j)) := by
      constructor
      · rintro rfl; exact ⟨rfl,rfl⟩
      · rintro ⟨h0,ht⟩
        funext i
        cases i using Fin.cases with
        | zero => exact h0
        | succ i => exact congrFun ht i
    simp only [hypercubeFillK,he]
    cases σ 0 with
    | none => simp
    | some b => simp [ih,test,eq_comm,ite_and]; split_ifs <;> rfl

def cubeUsage (d k : ℕ) (σ : Cell d) :=
  ∑ v : Fin (k+1) → Vertex d, (hypercubeFillK d k v σ).val

private theorem splitVertex {α β : Type} [Fintype α] [AddCommMonoid β]
    (f : (Fin (n+1) → α) → β) :
    ∑ v, f v = ∑ x : α, ∑ w : Fin n → α, f (Fin.cons x w) := by
  rw [← Fintype.sum_prod_type' (fun x w => f (Fin.cons x w))]
  exact Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => α)).symm _ _
    (fun v => congrArg f (Fin.cons_self_tail v).symm)

private def splitBits (n d : ℕ) :
    (Fin n → Vertex (d+1)) ≃ (Fin n → Bool) × (Fin n → Vertex d) where
  toFun v := (fun i => v i 0,dropBit v)
  invFun x := fun i => Fin.cons (x.1 i) (x.2 i)
  left_inv v := by funext i; exact Fin.cons_self_tail (v i)
  right_inv x := by ext <;> simp [dropBit]

private theorem countFixed (b : Bool) (f : F) :
    ∑ w : Fin (k+1) → Bool, (test (w 0) b * f).val = 2^k * f.val := by
  rw [splitVertex,Fintype.sum_bool]
  cases b <;> simp [test]

private theorem countBits {n : ℕ} (f : (Fin n → Vertex d) → ℕ) :
    ∑ v : Fin n → Vertex (d+1), f (dropBit v) = 2^n * ∑ w, f w := by
  calc
    _ = ∑ p : (Fin n → Bool) × (Fin n → Vertex d), f p.2 :=
      Fintype.sum_equiv (splitBits n d) _ _ fun _ => rfl
    _ = _ := by simp [Fintype.sum_prod_type]

private theorem countFree (f : (Fin (k+1) → Vertex d) → F) :
    (∑ v : Fin (k+2) → Vertex (d+1),
      (flipBit (v 0 0) (v 1 0) * f (dropBit (Fin.tail v))).val) =
      2^(k+1) * (2^d * ∑ w, (f w).val) := by
  rw [splitVertex,sum_comm]
  have he (w : Fin (k+1) → Vertex (d+1)) :
      ∑ x : Vertex (d+1),
        (flipBit (x 0) (w 0 0) * f (dropBit w)).val = 2^d * (f (dropBit w)).val := by
    rw [splitVertex,Fintype.sum_bool]
    change (∑ _ : Vertex d, (flipBit true (w 0 0) * f (dropBit w)).val) +
      (∑ _ : Vertex d, (flipBit false (w 0 0) * f (dropBit w)).val) = _
    cases w 0 0 <;> simp [flipBit,Vertex]
  change (∑ w : Fin (k+1) → Vertex (d+1), ∑ x : Vertex (d+1),
    (flipBit (x 0) (w 0 0) * f (dropBit w)).val) = _
  simp_rw [he]
  rw [countBits (fun w => 2^d * (f w).val),← mul_sum]

theorem hypercubeFillK_exact_usage_pow (σ : Cell d) (h : cellDim d σ = k) :
    cubeUsage d k σ = (2 ^ d) ^ k := by
  induction d generalizing k with
  | zero =>
    change 0 = k at h
    subst k
    simp [cubeUsage,hypercubeFillK,Vertex]; decide
  | succ d ih =>
    cases he : σ 0 with
    | none =>
      cases k with
      | zero => simp [cellDim,he] at h
      | succ k =>
        simp [cellDim,he] at h
        unfold cubeUsage
        simp only [hypercubeFillK,he]
        rw [countFree (fun w => hypercubeFillK d k w (Fin.tail σ)),← cubeUsage,ih _ h]
        rw [pow_succ 2 d,mul_pow,pow_succ (2^d) k]; ring
    | some b =>
      simp [cellDim,he] at h
      unfold cubeUsage
      simp only [hypercubeFillK,he]
      calc
        _ = ∑ p : (Fin (k+1) → Bool) × (Fin (k+1) → Vertex d),
              (test (p.1 0) b * hypercubeFillK d k p.2 (Fin.tail σ)).val :=
          Fintype.sum_equiv (splitBits (k+1) d) _ _ fun _ => rfl
        _ = _ := by
          rw [Fintype.sum_prod_type,sum_comm]
          simp only [countFixed,← mul_sum,pow_succ 2 d,mul_pow]
          rw [← cubeUsage,ih _ h]
          exact Nat.mul_comm _ _

noncomputable section
/-- Exact load on each cell and the associated averaging inequality. -/
theorem hypercube_k_skeleton_congestion_eq_one (d k : ℕ) (_hk : 1 ≤ k) (hkd : k ≤ d)
    (A : (Fin (k+1) → Vertex d) → ℝ) (w : {σ : Cell d // cellDim d σ = k} → ℝ)
    (H : ℝ) (hs : ∀ v : Fin k → Vertex d, H ≤ ∑ x : Vertex d, A (Fin.cons x v))
    (ha : ∀ v, A v ≤ ∑ σ, ((hypercubeFillK d k v σ.val).val : ℝ) * w σ) :
    (∃ σ : Cell d, cellDim d σ = k) ∧
    (∀ σ : Cell d, cellDim d σ = k → (cubeUsage d k σ : ℝ) / ((2:ℝ)^d)^k = 1) ∧
    H ≤ ∑ σ, w σ := by
  have ex (d k : ℕ) (h : k ≤ d) : ∃ σ : Cell d, cellDim d σ = k := by
    induction d generalizing k with
    | zero => exact ⟨fun i => Fin.elim0 i,by simp [cellDim,show k = 0 by omega]⟩
    | succ d ih =>
      cases k with
      | zero =>
        obtain ⟨σ,hσ⟩ := ih 0 (by omega)
        exact ⟨Fin.cons (some false) σ,by simp [cellDim,hσ]⟩
      | succ k =>
        obtain ⟨σ,hσ⟩ := ih k (by omega)
        exact ⟨Fin.cons none σ,by simp [cellDim,hσ]⟩
  have he (σ : Cell d) (h : cellDim d σ = k) : (cubeUsage d k σ : ℝ) = ((2:ℝ)^d)^k := by
    rw [hypercubeFillK_exact_usage_pow σ h]; push_cast; rfl
  refine ⟨ex d k hkd,fun σ h => by rw [he σ h]; exact div_self (by positivity),?_⟩
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < ((2:ℝ)^d)^k by positivity)
  calc
    _ = ∑ _ : Fin k → Vertex d, H := by simp [Vertex]
    _ ≤ ∑ v, A v := by rw [splitVertex,sum_comm]; exact sum_le_sum fun v _ => hs v
    _ ≤ ∑ v, ∑ σ, ((hypercubeFillK d k v σ.val).val : ℝ) * w σ := sum_le_sum fun v _ => ha v
    _ = _ := by
      rw [sum_comm,mul_sum]
      refine sum_congr rfl fun σ _ => ?_
      rw [← sum_mul,← he σ.val σ.property,cubeUsage,Nat.cast_sum]

theorem superleg_usage_ceiling {V X : Type} [PseudoMetricSpace X]
    {M S k : ℕ} (hk : 0 < k) (hM : 0 < M)
    (E : Fin S → V × V) (rep : Fin M → V) (q : V → X)
    (walk : Track49.Routing M S) (hw : ∀ i j, IsWalk E (rep i) (rep j) (walk i j))
    (U H : ℝ) (hc : ∀ e, (edgeUsage walk e : ℝ) ≤ U)
    (hs : ∀ o : X, H ≤ (k:ℝ) * ∑ j, dist o (q (rep j))) :
    H ≤ ((k:ℝ) * U / M) * ∑ e, dist (q (E e).1) (q (E e).2) := by
  have hk' : (0:ℝ) < k := by positivity
  have h := universal_expander_congestion_ceiling hM E rep q walk hw (U / M)
    (fun e => by rw [div_mul_cancel₀ _ (by positivity)]; exact hc e)
    (H / k) (fun o => (div_le_iff₀ hk').mpr (by rw [mul_comm]; exact hs o))
  rw [div_le_iff₀ hk'] at h
  convert h using 1; ring

theorem superleg_block_cancellation_ceiling {V X : Type} [PseudoMetricSpace X]
    {N M S k : ℕ} (hk : 0 < k) (hM : 0 < M) (hS : 0 < S) (hN : k*M = N)
    (E : Fin S → V × V) (rep : Fin M → V) (q : V → X)
    (walk : Track49.Routing M S) (hw : ∀ i j, IsWalk E (rep i) (rep j) (walk i j))
    (D H : ℝ) (hc : ∀ e, (edgeUsage walk e : ℝ) * S ≤ (M:ℝ)^2 * D)
    (hs : ∀ o : X, H ≤ (k:ℝ) * ∑ j, dist o (q (rep j))) :
    H ≤ ((N:ℝ) * D / S) * ∑ e, dist (q (E e).1) (q (E e).2) := by
  have h := superleg_usage_ceiling hk hM E rep q walk hw (M^2 * D / S) H
    (fun e => (le_div_iff₀ (by positivity)).mpr (hc e)) hs
  rw [← hN,Nat.cast_mul]
  convert h using 1
  field_simp

def blockWalk (k M : ℕ) : Track49.Routing M 24 :=
  fun i j => mobius16Walk (Fin.ofNat 16 (k*i.val)) (Fin.ofNat 16 (k*j.val))

def LadderCert (k M : ℕ) : Prop :=
  k*M = 16 ∧ (∀ e, k * edgeUsage (blockWalk k M) e ≤ 2*M) ∧
    k * edgeUsage (blockWalk k M) 0 = 2*M

private theorem ladderOne : LadderCert 1 16 := by
  have he : blockWalk 1 16 = mobius16Walk := by
    funext i j
    simp [blockWalk,Fin.ofNat_eq_cast]
  obtain ⟨_,h,h0⟩ := mobius16_all_to_all_congestion_le_two
  exact ⟨rfl,fun e => by rw [he,one_mul]; exact h e,by rw [he,one_mul]; exact h0⟩

/-- A coset of a coordinate subcube has its own active edges. An active
edge belongs to exactly one coset, and unused axes have load zero. -/
def shiftLoad (k d : ℕ) (edge : Option (Fin k × Cell d)) : ℕ :=
  ∑ s : Fin k, match edge with
    | none => 0
    | some (t,σ) => if s = t then cubeUsage d 1 σ else 0

def CubeCert (k d : ℕ) : Prop :=
  k*2^d = 16 ∧ shiftLoad k d none = 0 ∧
    ∀ s : Fin k, ∀ σ : Cell d, cellDim d σ = 1 → shiftLoad k d (some (s,σ)) = 2^d

private theorem shiftCert (h : k*2^d = 16) : CubeCert k d := by
  refine ⟨h,by simp [shiftLoad],fun s σ hσ => ?_⟩
  simp [shiftLoad,hypercubeFillK_exact_usage_pow σ hσ]

theorem superleg_exact_certificates :
    LadderCert 1 16 ∧ LadderCert 2 8 ∧ LadderCert 4 4 ∧
    CubeCert 1 4 ∧ CubeCert 2 3 ∧ CubeCert 4 2 := by
  refine ⟨ladderOne,⟨rfl,?_,?_⟩,⟨rfl,?_,?_⟩,shiftCert rfl,shiftCert rfl,shiftCert rfl⟩
  · intro e; fin_cases e <;> decide +kernel
  · decide +kernel
  · intro e; fin_cases e <;> decide +kernel
  · decide +kernel
end

/- Integer chains in the Heisenberg Cayley complex. An inverse run is
integrated in forward order from its other endpoint, with negative sign. -/
abbrev Point := ℤ × ℤ × ℤ
abbrev Cochain := Fin 3 → Point → ℤ
abbrev Run := Fin 3 × Bool × ℕ

def translate (p : Point) (a : Fin 3) (t : ℤ) : Point :=
  if a = 0 then (p.1 + t,p.2.1,p.2.2)
  else if a = 1 then (p.1,p.2.1+t,p.2.2+p.1*t)
  else (p.1,p.2.1,p.2.2+t)

def finishRun (p : Point) (r : Run) : Point :=
  translate p r.1 (if r.2.1 then -(r.2.2 : ℤ) else (r.2.2 : ℤ))

def integrateRun (f : Cochain) (p : Point) (r : Run) : ℤ :=
  let start := if r.2.1 then finishRun p r else p
  (if r.2.1 then -1 else 1) * ∑ t ∈ range r.2.2, f r.1 (translate start r.1 t)

def pathEnd : Point → List Run → Point
  | p, [] => p
  | p, r::rs => pathEnd (finishRun p r) rs

def integral (f : Cochain) : Point → List Run → ℤ
  | _, [] => 0
  | p, r::rs => integrateRun f p r + integral f (finishRun p r) rs

def beta : Cochain := fun a p => if a = 0 then p.2.2 - p.1*p.2.1 else 0

def relator (a : Fin 3) : List Run :=
  if a = 0 then [(0,false,1),(1,false,1),(0,true,1),(1,true,1),(2,true,1)]
  else if a = 1 then [(0,false,1),(2,false,1),(0,true,1),(2,true,1)]
  else [(1,false,1),(2,false,1),(1,true,1),(2,true,1)]

def loopWord (r : ℕ) : List Run :=
  [(0,false,r),(1,false,r),(0,true,r),(1,true,r),(0,false,r),
    (1,false,r),(0,false,r),(1,true,r),(0,true,r),(0,true,r)]

theorem heisenberg_coboundary (x y z : ℤ) :
    integral beta (x,y,z) (relator 0) = -1 ∧
    integral beta (x,y,z) (relator 1) = -1 ∧
    integral beta (x,y,z) (relator 2) = 0 ∧
    ∀ a, pathEnd (x,y,z) (relator a) = (x,y,z) := by
  refine ⟨?_,?_,?_,?_⟩
  · norm_num [integral,relator,integrateRun,finishRun,translate,beta]; ring
  · norm_num [integral,relator,integrateRun,finishRun,translate,beta]
  · norm_num [integral,relator,integrateRun,finishRun,translate,beta]
  · intro a; fin_cases a <;> norm_num [relator,pathEnd,finishRun,translate] <;> ring

theorem heisenberg_loop (r : ℕ) :
    ((loopWord r).map (fun t => t.2.2)).sum = 10*r ∧
    pathEnd (0,0,0) (loopWord r) = (0,0,0) ∧
    integral beta (0,0,0) (loopWord r) = (r:ℤ)^3 := by
  refine ⟨by simp [loopWord]; omega,?_,?_⟩
  · simp [loopWord,pathEnd,finishRun,translate]; ring
  · simp [loopWord,integral,integrateRun,finishRun,translate,beta]
    ring_nf
    rw [sum_add_distrib]
    simp [mul_comm]
    ring

abbrev Face := Point × Fin 3

def L1Area (c : Face →₀ ℤ) : ℕ := ∑ s ∈ c.support, (c s).natAbs

/-- Equality of edge chains tested against every integer cochain. -/
def Fills (c : Face →₀ ℤ) (r : ℕ) : Prop :=
  ∀ f : Cochain, (∑ s ∈ c.support, c s * integral f s.1 (relator s.2)) =
    integral f (0,0,0) (loopWord r)

theorem heisenberg_gersten_cochain_cubic_area (r : ℕ) (c : Face →₀ ℤ) (h : Fills c r) :
    r^3 ≤ L1Area c := by
  have he := h beta
  rw [(heisenberg_loop r).2.2] at he
  calc
    _ = ((r:ℤ)^3).natAbs := by simp
    _ = _ := congrArg Int.natAbs he.symm
    _ ≤ _ := Int.natAbs_sum_le _ _
    _ ≤ _ := by
      apply sum_le_sum
      rintro ⟨⟨x,y,z⟩,a⟩ _
      obtain ⟨h0,h1,h2,_⟩ := heisenberg_coboundary x y z
      fin_cases a <;> simp [h0,h1,h2]

end RhoFloor.Frontier.Track53
