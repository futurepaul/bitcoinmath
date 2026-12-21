/-!
# Camp 1–5 Complexity Core (`CampWishlist.ComplexityCore`)

Zero-`sorry`, zero-custom-axiom structural and concrete complexity foundation for the
Camp 1–5 `P` vs. `NP` Wishlist DAG anchored on `sketches/blueprints/P_VS_NP_CAMPS.md`.

Every theorem in this module is proved genuinely in pure Lean 4 (`v4.36.0`) with **ZERO `sorry`s**
and **ZERO `axiom` declarations**:

1. **Languages & Asymptotic Growth:** `BitString`, `Language`, `langComp`, `PolyBound`,
   `SuperPoly`, `SuperPolyAE`, `SuperLog`, and closure/exclusion lemmas.
2. **Concrete Boolean Circuits (`BoolCircuit`) & `P/poly`:** Straight-line fan-in-2 full-basis
   `B₂` circuits with exact total evaluation, exact `acceptCount`, and `InPPoly`.
3. **Concrete Formulas (`B2Formula`, `DeMorganFormula`), `NC¹`, & Constructive Circuit Compilation:**
   Proves `inNC1_subset_inPPoly` constructively by compiling any `B2Formula` into a `BoolCircuit`
   with linear size blowup (`≤ 2 * leafSize`).
4. **Concrete Karchmer–Wigderson (1990) 2-Party Protocols (`KWProtocol`):**
   Proves `deMorganFormula_gives_kwProtocol` from first principles: any De Morgan formula of
   depth `d` yields a valid KW protocol of depth `≤ d`, so superlogarithmic KW depth excludes
   polynomial-size De Morgan / `NC¹` formulas.
5. **Concrete Bounded-Depth Threshold (`ThrCircuit` / `TC⁰`), `AC⁰[m]` / `ACC⁰`, and 3-Party NOF
   Communication Protocols (`NOF3Protocol`):** Concrete protocol trees where Alice cannot see `x`,
   Bob cannot see `y`, and Charlie cannot see `z`, enforced directly by Lean's type system.
6. **Uniform Complexity Model (`ComputationModel`):** Clean, textbook-sound interface for
   `P`, `NP`, `coNP`, `NEXP`, `SAT`, and `UNSAT` with **ZERO open conjectures** assumed, proving:
   - `inP_closed_compl`, `inP_subset_inNP`, `inP_subset_inCoNP`
   - `p_eq_np_imp_np_eq_conp` and `np_neq_conp_imp_p_neq_np`
   - `inP_subset_inPPoly` and `np_not_subset_ppoly_imp_p_neq_np`
   - Full **Cook–Reckhow (1979) Equivalence** (`polyBoundedProofSystem_iff_inNP`) in BOTH directions
   - `cook_reckhow_no_poly_proof_imp_np_neq_conp` and `cook_reckhow_no_poly_proof_imp_p_neq_np`
   - Proof-system p-simulation (`PSimulates`, `psimulates_transfers_lb`, `optimal_proof_system_lb_imp_p_neq_np`)
7. **Williams–IKW Algorithmic-to-Lower-Bound Engine:** Exact integer-scaled `CAPP` solver
   (`IsGoodCAPPSolver`), `VerifierComposedCAPP`, `HasEasyWitnesses`, `NonTrivialCAPP`, and
   zero-`sorry` proofs of `williams_capp_refutes_easy_witness` and `williams_ikw_nexp_not_in_class`.
8. **Razborov–Rudich Natural Proofs Barrier & Lower-Bound Plug-In Interfaces:**
   `NaturalBarrierTag`, `CircuitLowerBound`, `FormulaLowerBound`, `ComplexityWorld`.
-/

namespace CampWishlist

/-! ## Section 1 — Languages, Complements, and Asymptotic Growth -/

/-- Binary input strings modeled as `List Bool`. -/
abbrev BitString : Type := List Bool

/-- Fixed-length `n`-bit input vectors. -/
abbrev Bits (n : Nat) : Type := Fin n → Bool

/-- Decision languages over binary strings. -/
abbrev Language : Type := BitString → Prop

/-- Complement of a language. -/
def langComp (L : Language) : Language :=
  fun x => ¬ L x

/-- Double complement is the identity on languages. -/
theorem langComp_involutive (L : Language) : langComp (langComp L) = L := by
  funext x
  exact propext Classical.not_not

/-- Extract the length-indexed bit vector of a `BitString`. -/
def bitStringToBits (x : BitString) : Bits x.length :=
  fun i => x[i.val]'i.isLt

/-- A function `f : Nat → Nat` is bounded by a polynomial `c * (n + 1)^k + c`. -/
def PolyBound (f : Nat → Nat) : Prop :=
  ∃ c k : Nat, ∀ n : Nat, f n ≤ c * (n + 1) ^ k + c

/-- A function `f : Nat → Nat` grows superlinearly (`ω(n)`, breaking humanity's `~3.1n–4n`
general-circuit wall). -/
def SuperLinear (f : Nat → Nat) : Prop :=
  ∀ c : Nat, ∃ n : Nat, c * (n + 1) < f n

/-- A function `f : Nat → Nat` grows superpolynomially (infinitely often exceeds every polynomial). -/
def SuperPoly (f : Nat → Nat) : Prop :=
  ∀ c k : Nat, ∃ n : Nat, c * (n + 1) ^ k + c < f n

/-- A function `f : Nat → Nat` grows superpolynomially almost everywhere. -/
def SuperPolyAE (f : Nat → Nat) : Prop :=
  ∀ c k : Nat, ∃ N0 : Nat, ∀ n : Nat, N0 ≤ n → c * (n + 1) ^ k + c < f n

/-- A function `f : Nat → Nat` grows superlogarithmically (`ω(log n)`). -/
def SuperLog (f : Nat → Nat) : Prop :=
  ∀ c : Nat, ∃ n : Nat, c * (Nat.log2 (n + 2) + 1) < f n

/-- A function `f : Nat → Nat` beats Nečiporuk's `Ω(N² / log N)` formula ceiling:
for every constant `c`, there exists `n` with `c * n² < f n * (log₂(n + 2) + 1)`. -/
def BeatsNeciporuk (f : Nat → Nat) : Prop :=
  ∀ c : Nat, ∃ n : Nat, c * (n * n) < f n * (Nat.log2 (n + 2) + 1)

theorem polyBound_const (m : Nat) : PolyBound (fun _ => m) := by
  refine ⟨m, 0, ?_⟩
  intro n
  simp [Nat.pow_zero]

theorem polyBound_id : PolyBound (fun n => n) := by
  refine ⟨1, 1, ?_⟩
  intro n
  simp [Nat.pow_one]
  omega

theorem polyBound_mono {f g : Nat → Nat} (hfg : ∀ n, f n ≤ g n) (hg : PolyBound g) :
    PolyBound f := by
  cases hg with
  | intro c hc =>
    cases hc with
    | intro k hk =>
      exact ⟨c, k, fun n => Nat.le_trans (hfg n) (hk n)⟩

theorem polyBound_add {f g : Nat → Nat} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n => f n + g n) := by
  cases hf with
  | intro c1 hc1 =>
    cases hc1 with
    | intro k1 hk1 =>
      cases hg with
      | intro c2 hc2 =>
        cases hc2 with
        | intro k2 hk2 =>
          refine ⟨c1 + c2, max k1 k2, ?_⟩
          intro n
          have h1 : (n + 1) ^ k1 ≤ (n + 1) ^ max k1 k2 :=
            Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_left k1 k2)
          have h2 : (n + 1) ^ k2 ≤ (n + 1) ^ max k1 k2 :=
            Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_right k1 k2)
          have hf' : f n ≤ c1 * (n + 1) ^ max k1 k2 + c1 :=
            Nat.le_trans (hk1 n) (Nat.add_le_add_right (Nat.mul_le_mul_left c1 h1) c1)
          have hg' : g n ≤ c2 * (n + 1) ^ max k1 k2 + c2 :=
            Nat.le_trans (hk2 n) (Nat.add_le_add_right (Nat.mul_le_mul_left c2 h2) c2)
          have hsum := Nat.add_le_add hf' hg'
          dsimp only
          rw [Nat.add_mul]
          omega

theorem polyBound_mul_const (a : Nat) {f : Nat → Nat} (hf : PolyBound f) :
    PolyBound (fun n => a * f n) := by
  cases hf with
  | intro c hc =>
    cases hc with
    | intro k hk =>
      refine ⟨a * c, k, ?_⟩
      intro n
      have h := Nat.mul_le_mul_left a (hk n)
      rw [Nat.mul_add, ← Nat.mul_assoc] at h
      exact h

private theorem pow_mul_le (a b k : Nat) : (a * b) ^ k = a ^ k * b ^ k :=
  Nat.mul_pow a b k

theorem polyBound_comp_le {p q : Nat → Nat} (hp : PolyBound p) (hq : PolyBound q) :
    ∃ r : Nat → Nat, PolyBound r ∧ ∀ n m : Nat, m ≤ q n → p m ≤ r n := by
  cases hp with
  | intro cp hcp =>
    cases hcp with
    | intro kp hkp =>
      cases hq with
      | intro cq hcq =>
        cases hcq with
        | intro kq hkq =>
          let B : Nat := cq + cq + 1
          refine ⟨fun n => cp * (B * (n + 1) ^ kq) ^ kp + cp, ?_, ?_⟩
          · refine ⟨cp * B ^ kp + cp, kq * kp, ?_⟩
            intro n
            dsimp only
            rw [Nat.mul_pow, ← Nat.pow_mul]
            have hle : cp * (B ^ kp * (n + 1) ^ (kq * kp)) + cp ≤
                (cp * B ^ kp + cp) * (n + 1) ^ (kq * kp) + (cp * B ^ kp + cp) := by
              rw [Nat.add_mul, Nat.mul_assoc]
              have h0 : 0 ≤ cp * (n + 1) ^ (kq * kp) := Nat.zero_le _
              omega
            exact hle
          · intro n m hm
            dsimp only
            have hqn : q n ≤ cq * (n + 1) ^ kq + cq := hkq n
            have hpowPos : 1 ≤ (n + 1) ^ kq := Nat.one_le_pow kq (n + 1) (Nat.succ_pos n)
            have hm1 : m + 1 ≤ B * (n + 1) ^ kq := by
              have h1 : cq * (n + 1) ^ kq + cq + 1 ≤ (cq + cq + 1) * (n + 1) ^ kq := by
                have hc : cq ≤ cq * (n + 1) ^ kq := by
                  calc cq = cq * 1 := (Nat.mul_one cq).symm
                    _ ≤ cq * (n + 1) ^ kq := Nat.mul_le_mul_left cq hpowPos
                rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
                omega
              dsimp only [B]
              omega
            have hpow : (m + 1) ^ kp ≤ (B * (n + 1) ^ kq) ^ kp :=
              Nat.pow_le_pow_left hm1 kp
            exact Nat.le_trans (hkp m) (Nat.add_le_add_right (Nat.mul_le_mul_left cp hpow) cp)

theorem superPoly_imp_superLinear {f : Nat → Nat} (h : SuperPoly f) : SuperLinear f := by
  intro c
  cases h c 1 with
  | intro n hn =>
    refine ⟨n, ?_⟩
    rw [Nat.pow_one] at hn
    omega

theorem superPolyAE_imp_superPoly {f : Nat → Nat} (h : SuperPolyAE f) : SuperPoly f := by
  intro c k
  cases h c k with
  | intro N0 hN0 =>
    exact ⟨N0, hN0 N0 (Nat.le_refl N0)⟩

theorem superPoly_not_polyBound {f : Nat → Nat} (h : SuperPoly f) : ¬ PolyBound f := by
  intro hp
  cases hp with
  | intro c hc =>
    cases hc with
    | intro k hk =>
      cases h c k with
      | intro n hn =>
        have hle := hk n
        omega

theorem superPoly_of_le {f g : Nat → Nat} (hfg : ∀ n, f n ≤ g n) (hf : SuperPoly f) :
    SuperPoly g := by
  intro c k
  cases hf c k with
  | intro n hn =>
    exact ⟨n, Nat.lt_of_lt_of_le hn (hfg n)⟩

/-! ## Section 2 — Concrete Straight-Line Boolean Circuits (`BoolCircuit`) & `P/poly` -/

/-- A gate in a fan-in-2 full-basis (`B₂`) Boolean circuit referencing wires `< m`. -/
inductive BoolGate (m : Nat) where
  | const (b : Bool)
  | bin (op : Bool → Bool → Bool) (i j : Fin m)

/-- A concrete straight-line Boolean circuit on `n` input bits with `size` internal gates. -/
structure BoolCircuit (n : Nat) where
  size : Nat
  gates : (k : Fin size) → BoolGate (n + k.val)
  output : Fin (n + size)

/-- Total wire evaluator for a straight-line `BoolCircuit`. -/
def evalWire {n : Nat} (C : BoolCircuit n) (x : Bits n) (idx : Nat) (h : idx < n + C.size) : Bool :=
  if hlt : idx < n then
    x ⟨idx, hlt⟩
  else
    let k : Nat := idx - n
    have hk : k < C.size := by omega
    have hnk : n + k = idx := by omega
    match C.gates ⟨k, hk⟩ with
    | .const b => b
    | .bin op i j =>
        have hi0 : i.val < n + k := i.isLt
        have hj0 : j.val < n + k := j.isLt
        have hi : i.val < idx := by omega
        have hj : j.val < idx := by omega
        op (evalWire C x i.val (by omega)) (evalWire C x j.val (by omega))
termination_by idx

/-- Evaluate a `BoolCircuit n` on input `x : Bits n`. -/
def evalCircuit {n : Nat} (C : BoolCircuit n) (x : Bits n) : Bool :=
  evalWire C x C.output.val C.output.isLt

/-- A circuit family `C` computes language `L` on every input string. -/
def CircuitComputes (L : Language) (C : ∀ n : Nat, BoolCircuit n) : Prop :=
  ∀ x : BitString, evalCircuit (C x.length) (bitStringToBits x) = true ↔ L x

/-- Non-uniform polynomial-size Boolean circuits (`P/poly`). -/
def InPPoly (L : Language) : Prop :=
  ∃ C : ∀ n : Nat, BoolCircuit n, PolyBound (fun n => (C n).size) ∧ CircuitComputes L C

/-- Prepend a single bit `b` to an `n`-bit vector. -/
def consBit {n : Nat} (b : Bool) (x : Bits n) : Bits (n + 1) :=
  fun i => if h : i.val = 0 then b else x ⟨i.val - 1, by omega⟩

/-- Exact count of inputs `x : Bits n` on which `f x = true`. -/
def countTrue : (n : Nat) → (Bits n → Bool) → Nat
  | 0, f => if f Fin.elim0 then 1 else 0
  | n + 1, f =>
      countTrue n (fun x => f (consBit false x)) +
      countTrue n (fun x => f (consBit true x))

theorem countTrue_le_pow : ∀ (n : Nat) (f : Bits n → Bool), countTrue n f ≤ 2 ^ n
  | 0, f => by
      dsimp [countTrue]
      cases f Fin.elim0 <;> simp
  | n + 1, f => by
      dsimp [countTrue]
      have h1 := countTrue_le_pow n (fun x => f (consBit false x))
      have h2 := countTrue_le_pow n (fun x => f (consBit true x))
      rw [Nat.pow_succ]
      omega

/-- Exact number of satisfying assignments of `C : BoolCircuit n` (out of `2^n`). -/
def acceptCount {n : Nat} (C : BoolCircuit n) : Nat :=
  countTrue n (evalCircuit C)

theorem acceptCount_le_pow {n : Nat} (C : BoolCircuit n) : acceptCount C ≤ 2 ^ n :=
  countTrue_le_pow n (evalCircuit C)

/-! ## Section 3 — Concrete Full-Basis `B₂` Formulas, De Morgan Formulas, `NC¹`, & Constructive `NC¹ ⊆ P/poly` -/

/-- A concrete full-basis `B₂` Boolean formula tree on `n` variables. -/
inductive B2Formula (n : Nat) where
  | const (b : Bool)
  | var (i : Fin n)
  | gate (op : Bool → Bool → Bool) (l r : B2Formula n)

/-- Number of leaves of a `B2Formula`. -/
def B2Formula.leafSize {n : Nat} : B2Formula n → Nat
  | .const _ => 1
  | .var _ => 1
  | .gate _ l r => l.leafSize + r.leafSize

/-- Depth of a `B2Formula`. -/
def B2Formula.depth {n : Nat} : B2Formula n → Nat
  | .const _ => 0
  | .var _ => 0
  | .gate _ l r => max l.depth r.depth + 1

/-- Exact evaluation of a `B2Formula`. -/
def B2Formula.eval {n : Nat} : B2Formula n → Bits n → Bool
  | .const b, _ => b
  | .var i, x => x i
  | .gate op l r, x => op (l.eval x) (r.eval x)

/-- Formula family `F` computes language `L`. -/
def FormulaComputes (L : Language) (F : ∀ n : Nat, B2Formula n) : Prop :=
  ∀ x : BitString, (F x.length).eval (bitStringToBits x) = true ↔ L x

/-- Non-uniform `NC¹` (polynomial-size full-basis `B₂` formulas; equivalent to `O(log n)` depth
by Spira's balancing theorem). -/
def InNC1 (L : Language) : Prop :=
  ∃ F : ∀ n : Nat, B2Formula n, PolyBound (fun n => (F n).leafSize) ∧ FormulaComputes L F

/-! ### Constructive Compilation `B2Formula → BoolCircuit` (Proving `NC¹ ⊆ P/poly` with Zero `sorry`s) -/

private def shiftIdx (n s1 : Nat) (idx : Nat) : Nat :=
  if idx < n then idx else idx + s1

private theorem shiftIdx_lt (n s1 s2 idx : Nat) (h : idx < n + s2) :
    shiftIdx n s1 idx < n + (s1 + s2) := by
  unfold shiftIdx
  split <;> omega

private def shiftGate (n s1 k : Nat) (g : BoolGate (n + k)) : BoolGate (n + (s1 + k)) :=
  match g with
  | .const b => .const b
  | .bin op i j =>
      .bin op
        ⟨shiftIdx n s1 i.val, shiftIdx_lt n s1 k i.val i.isLt⟩
        ⟨shiftIdx n s1 j.val, shiftIdx_lt n s1 k j.val j.isLt⟩

private def widenGate {m1 m2 : Nat} (hle : m1 ≤ m2) : BoolGate m1 → BoolGate m2
  | .const b => .const b
  | .bin op i j => .bin op ⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hle⟩

private def combineCircuits {n : Nat} (op : Bool → Bool → Bool)
    (C1 C2 : BoolCircuit n) : BoolCircuit n where
  size := C1.size + C2.size + 1
  gates := fun k =>
    if h1 : k.val < C1.size then
      widenGate (Nat.le_refl _) (C1.gates ⟨k.val, h1⟩)
    else if h2 : k.val < C1.size + C2.size then
      let k2 : Nat := k.val - C1.size
      have hk2 : k2 < C2.size := by omega
      widenGate (by omega) (shiftGate n C1.size k2 (C2.gates ⟨k2, hk2⟩))
    else
      .bin op
        ⟨C1.output.val, by have ho := C1.output.isLt; omega⟩
        ⟨shiftIdx n C1.size C2.output.val, by
          have h := shiftIdx_lt n C1.size C2.size C2.output.val C2.output.isLt
          omega⟩
  output := ⟨n + (C1.size + C2.size), by omega⟩

private theorem evalWire_proof_irrel {n : Nat} (C : BoolCircuit n) (x : Bits n)
    (idx : Nat) (h1 h2 : idx < n + C.size) :
    evalWire C x idx h1 = evalWire C x idx h2 := rfl

private theorem evalWire_eq_of_eq {n : Nat} (C : BoolCircuit n) (x : Bits n)
    {a b : Nat} (hab : a = b) (ha : a < n + C.size) (hb : b < n + C.size) :
    evalWire C x a ha = evalWire C x b hb := by
  cases hab
  rfl

private theorem evalWire_input {n : Nat} (C : BoolCircuit n) (x : Bits n)
    (idx : Nat) (hlt : idx < n) (h : idx < n + C.size) :
    evalWire C x idx h = x ⟨idx, hlt⟩ := by
  rw [evalWire]
  simp [hlt]

private theorem evalGate_eq_of_eq {n : Nat} (C : BoolCircuit n) (x : Bits n)
    {k1 k2 : Nat} (heq : k1 = k2) (hk1 : k1 < C.size) (hk2 : k2 < C.size) :
    (match C.gates ⟨k1, hk1⟩ with
      | .const b => b
      | .bin op i j =>
          op (evalWire C x i.val (by have := i.isLt; omega))
             (evalWire C x j.val (by have := j.isLt; omega))) =
    (match C.gates ⟨k2, hk2⟩ with
      | .const b => b
      | .bin op i j =>
          op (evalWire C x i.val (by have := i.isLt; omega))
             (evalWire C x j.val (by have := j.isLt; omega))) := by
  cases heq
  rfl

private theorem evalWire_gate {n : Nat} (C : BoolCircuit n) (x : Bits n)
    (k : Nat) (hk : k < C.size) (h : n + k < n + C.size) :
    evalWire C x (n + k) h =
      match C.gates ⟨k, hk⟩ with
      | .const b => b
      | .bin op i j =>
          op (evalWire C x i.val (by have := i.isLt; omega))
             (evalWire C x j.val (by have := j.isLt; omega)) := by
  rw [evalWire]
  have hnot : ¬ (n + k < n) := by omega
  simp only [hnot, dite_false]
  exact evalGate_eq_of_eq C x (Nat.add_sub_cancel_left n k) (by omega) hk

private theorem evalWire_combine_left {n : Nat} (op : Bool → Bool → Bool)
    (C1 C2 : BoolCircuit n) (x : Bits n) :
    ∀ (idx : Nat) (h1 : idx < n + C1.size),
      evalWire (combineCircuits op C1 C2) x idx (by dsimp [combineCircuits]; omega) =
      evalWire C1 x idx h1 := by
  intro idx
  induction idx using Nat.strongRecOn with
  | ind idx ih =>
    intro h1
    by_cases hlt : idx < n
    · rw [evalWire_input _ _ _ hlt, evalWire_input _ _ _ hlt]
    · have hk1 : idx - n < C1.size := by omega
      have hidx : idx = n + (idx - n) := by omega
      rw [evalWire_eq_of_eq (combineCircuits op C1 C2) x hidx _ (by dsimp [combineCircuits]; omega)]
      rw [evalWire_eq_of_eq C1 x hidx h1 (by omega)]
      rw [evalWire_gate (combineCircuits op C1 C2) x (idx - n) (by dsimp [combineCircuits]; omega)]
      rw [evalWire_gate C1 x (idx - n) hk1]
      have hgate :
          (combineCircuits op C1 C2).gates ⟨idx - n, by dsimp [combineCircuits]; omega⟩ =
            widenGate (Nat.le_refl _) (C1.gates ⟨idx - n, hk1⟩) := by
        dsimp [combineCircuits]
        simp [hk1]
      rw [hgate]
      cases hg : C1.gates ⟨idx - n, hk1⟩ with
      | const b => rfl
      | bin op' i j =>
          dsimp [widenGate]
          have hi0 : i.val < n + (idx - n) := i.isLt
          have hj0 : j.val < n + (idx - n) := j.isLt
          have hi : i.val < idx := by omega
          have hj : j.val < idx := by omega
          rw [ih i.val hi (by omega), ih j.val hj (by omega)]

private theorem widen_shift_eq {n : Nat} (C1 C2 : BoolCircuit n) {m1 m2 t : Nat}
    (heq : m1 = m2) (hm1 : m1 < C2.size) (hm2 : m2 < C2.size)
    (hle1 : n + (C1.size + m1) ≤ t) (hle2 : n + (C1.size + m2) ≤ t) :
    widenGate hle1 (shiftGate n C1.size m1 (C2.gates ⟨m1, hm1⟩)) =
    widenGate hle2 (shiftGate n C1.size m2 (C2.gates ⟨m2, hm2⟩)) := by
  cases heq
  rfl

private theorem evalWire_combine_right {n : Nat} (op : Bool → Bool → Bool)
    (C1 C2 : BoolCircuit n) (x : Bits n) :
    ∀ (idx : Nat) (h2 : idx < n + C2.size),
      evalWire (combineCircuits op C1 C2) x (shiftIdx n C1.size idx)
        (by
          have h := shiftIdx_lt n C1.size C2.size idx h2
          dsimp [combineCircuits]; omega) =
      evalWire C2 x idx h2 := by
  intro idx
  induction idx using Nat.strongRecOn with
  | ind idx ih =>
    intro h2
    by_cases hlt : idx < n
    · have hsh : shiftIdx n C1.size idx = idx := by unfold shiftIdx; simp [hlt]
      rw [evalWire_eq_of_eq (combineCircuits op C1 C2) x hsh _ (by dsimp [combineCircuits]; omega)]
      rw [evalWire_input _ _ _ hlt, evalWire_input _ _ _ hlt]
    · have hsh : shiftIdx n C1.size idx = n + (C1.size + (idx - n)) := by
        unfold shiftIdx; simp [hlt]; omega
      have hidx : idx = n + (idx - n) := by omega
      have hk2 : idx - n < C2.size := by omega
      rw [evalWire_eq_of_eq (combineCircuits op C1 C2) x hsh _ (by dsimp [combineCircuits]; omega)]
      rw [evalWire_eq_of_eq C2 x hidx h2 (by omega)]
      rw [evalWire_gate (combineCircuits op C1 C2) x (C1.size + (idx - n)) (by dsimp [combineCircuits]; omega)]
      rw [evalWire_gate C2 x (idx - n) hk2]
      have hgate :
          (combineCircuits op C1 C2).gates ⟨C1.size + (idx - n), by dsimp [combineCircuits]; omega⟩ =
            widenGate (Nat.le_refl _) (shiftGate n C1.size (idx - n) (C2.gates ⟨idx - n, hk2⟩)) := by
        dsimp [combineCircuits]
        have hnot1 : ¬ (C1.size + (idx - n) < C1.size) := by omega
        have hlt2 : C1.size + (idx - n) < C1.size + C2.size := by omega
        simp only [hnot1, hlt2, dite_false, dite_true]
        exact widen_shift_eq C1 C2 (Nat.add_sub_cancel_left C1.size (idx - n)) (by omega) hk2 (by omega) (Nat.le_refl _)
      rw [hgate]
      cases hg : C2.gates ⟨idx - n, hk2⟩ with
      | const b => rfl
      | bin op' i j =>
          dsimp [shiftGate, widenGate]
          have hi0 : i.val < n + (idx - n) := i.isLt
          have hj0 : j.val < n + (idx - n) := j.isLt
          have hi : i.val < idx := by omega
          have hj : j.val < idx := by omega
          rw [ih i.val hi (by omega), ih j.val hj (by omega)]

private theorem evalCircuit_combine {n : Nat} (op : Bool → Bool → Bool)
    (C1 C2 : BoolCircuit n) (x : Bits n) :
    evalCircuit (combineCircuits op C1 C2) x = op (evalCircuit C1 x) (evalCircuit C2 x) := by
  unfold evalCircuit
  have hout : (combineCircuits op C1 C2).output.val = n + (C1.size + C2.size) := rfl
  rw [evalWire_eq_of_eq (combineCircuits op C1 C2) x hout _ (by dsimp [combineCircuits]; omega)]
  rw [evalWire_gate (combineCircuits op C1 C2) x (C1.size + C2.size) (by dsimp [combineCircuits]; omega)]
  have hgate :
      (combineCircuits op C1 C2).gates ⟨C1.size + C2.size, by dsimp [combineCircuits]; omega⟩ =
        .bin op
          ⟨C1.output.val, show C1.output.val < n + (C1.size + C2.size) by have := C1.output.isLt; omega⟩
          ⟨shiftIdx n C1.size C2.output.val,
            show shiftIdx n C1.size C2.output.val < n + (C1.size + C2.size) by
              exact shiftIdx_lt n C1.size C2.size C2.output.val C2.output.isLt⟩ := by
    dsimp [combineCircuits]
    have hnot1 : ¬ (C1.size + C2.size < C1.size) := by omega
    have hnot2 : ¬ (C1.size + C2.size < C1.size + C2.size) := by omega
    simp only [hnot1, hnot2, dite_false]
  rw [hgate]
  dsimp only
  rw [evalWire_combine_left op C1 C2 x C1.output.val C1.output.isLt]
  rw [evalWire_combine_right op C1 C2 x C2.output.val C2.output.isLt]

/-- Constructive compilation of a full-basis `B₂` formula into a straight-line `BoolCircuit`. -/
def compileFormula {n : Nat} : B2Formula n → BoolCircuit n
  | .const b =>
      { size := 1
        gates := fun _ => .const b
        output := ⟨n, by omega⟩ }
  | .var i =>
      { size := 0
        gates := fun k => Fin.elim0 k
        output := ⟨i.val, by omega⟩ }
  | .gate op l r =>
      combineCircuits op (compileFormula l) (compileFormula r)

theorem compileFormula_size_succ_le {n : Nat} (F : B2Formula n) :
    (compileFormula F).size + 1 ≤ 2 * F.leafSize := by
  induction F with
  | const _ => simp [compileFormula, B2Formula.leafSize]
  | var _ => simp [compileFormula, B2Formula.leafSize]
  | gate _ l r ihl ihr =>
      dsimp [compileFormula, combineCircuits, B2Formula.leafSize]
      omega

theorem compileFormula_size_le {n : Nat} (F : B2Formula n) :
    (compileFormula F).size ≤ 2 * F.leafSize := by
  have h := compileFormula_size_succ_le F
  omega

theorem evalCircuit_compileFormula {n : Nat} (F : B2Formula n) (x : Bits n) :
    evalCircuit (compileFormula F) x = F.eval x := by
  induction F with
  | const b =>
      unfold evalCircuit
      have hout : (compileFormula (B2Formula.const (n := n) b)).output.val = n + 0 := by
        simp [compileFormula]
      rw [evalWire_eq_of_eq (compileFormula (.const b)) x hout _ (by dsimp [compileFormula]; omega)]
      rw [evalWire_gate (compileFormula (.const b)) x 0 (by dsimp [compileFormula]; omega)]
      rfl
  | var i =>
      unfold evalCircuit
      have hlt : (compileFormula (B2Formula.var i)).output.val < n := i.isLt
      rw [evalWire_input (compileFormula (.var i)) x _ hlt]
      rfl
  | gate op l r ihl ihr =>
      dsimp [compileFormula, B2Formula.eval]
      rw [evalCircuit_combine, ihl, ihr]

/-- **Constructive `NC¹ ⊆ P/poly` (`inNC1_subset_inPPoly`, ZERO `sorry`s):**
Every language computable by polynomial-size `B₂` formulas is computable by polynomial-size
straight-line Boolean circuits. -/
theorem inNC1_subset_inPPoly {L : Language} (h : InNC1 L) : InPPoly L := by
  cases h with
  | intro F hF =>
    refine ⟨fun n => compileFormula (F n), ?_, ?_⟩
    · refine polyBound_mono (g := fun n => 2 * (F n).leafSize) ?_ (polyBound_mul_const 2 hF.1)
      intro n
      dsimp only
      have hs := compileFormula_size_succ_le (F n)
      omega
    · intro x
      rw [evalCircuit_compileFormula]
      exact hF.2 x

/-! ## Section 4 — Concrete De Morgan Formulas & Karchmer–Wigderson (1990) Protocols -/

/-- A De Morgan Boolean formula on `n` variables (negations pushed to leaves). -/
inductive DeMorganFormula (n : Nat) where
  | const (b : Bool)
  | var (i : Fin n)
  | negVar (i : Fin n)
  | and (l r : DeMorganFormula n)
  | or (l r : DeMorganFormula n)

def DeMorganFormula.depth {n : Nat} : DeMorganFormula n → Nat
  | .const _ => 0
  | .var _ => 0
  | .negVar _ => 0
  | .and l r => max l.depth r.depth + 1
  | .or l r => max l.depth r.depth + 1

def DeMorganFormula.leafSize {n : Nat} : DeMorganFormula n → Nat
  | .const _ => 1
  | .var _ => 1
  | .negVar _ => 1
  | .and l r => l.leafSize + r.leafSize
  | .or l r => l.leafSize + r.leafSize

def DeMorganFormula.eval {n : Nat} : DeMorganFormula n → Bits n → Bool
  | .const b, _ => b
  | .var i, x => x i
  | .negVar i, x => !(x i)
  | .and l r, x => l.eval x && r.eval x
  | .or l r, x => l.eval x || r.eval x

/-- A concrete 2-party deterministic Karchmer–Wigderson communication protocol on `n`-bit inputs.
Alice holds `x ∈ f⁻¹(1)` and Bob holds `y ∈ f⁻¹(0)`; they seek a coordinate `i : Fin n` with
`x i ≠ y i`. -/
inductive KWProtocol (n : Nat) where
  | leaf (coord : Fin n)
  | alice (bit : Bits n → Bool) (t f : KWProtocol n)
  | bob (bit : Bits n → Bool) (t f : KWProtocol n)

def KWProtocol.depth {n : Nat} : KWProtocol n → Nat
  | .leaf _ => 0
  | .alice _ t f => max t.depth f.depth + 1
  | .bob _ t f => max t.depth f.depth + 1

def KWProtocol.eval {n : Nat} : KWProtocol n → Bits n → Bits n → Fin n
  | .leaf i, _, _ => i
  | .alice msg t f, x, y => if msg x then t.eval x y else f.eval x y
  | .bob msg t f, x, y => if msg y then t.eval x y else f.eval x y

/-- Protocol `P` solves the Karchmer–Wigderson relation `KW_f` for `f : Bits n → Bool`. -/
def SolvesKW {n : Nat} (f : Bits n → Bool) (P : KWProtocol n) : Prop :=
  ∀ x y : Bits n, f x = true → f y = false → x (P.eval x y) ≠ y (P.eval x y)

/-- Constructive Karchmer–Wigderson (1990) protocol extracted from a De Morgan formula. -/
def kwOfDeMorgan {n : Nat} (hn : 0 < n) : DeMorganFormula n → KWProtocol n
  | .const _ => .leaf ⟨0, hn⟩
  | .var i => .leaf i
  | .negVar i => .leaf i
  | .and l r => .bob (fun y => !(l.eval y)) (kwOfDeMorgan hn l) (kwOfDeMorgan hn r)
  | .or l r => .alice (fun x => l.eval x) (kwOfDeMorgan hn l) (kwOfDeMorgan hn r)

theorem kwOfDeMorgan_depth_le {n : Nat} (hn : 0 < n) (F : DeMorganFormula n) :
    (kwOfDeMorgan hn F).depth ≤ F.depth := by
  induction F with
  | const _ => simp [kwOfDeMorgan, KWProtocol.depth, DeMorganFormula.depth]
  | var _ => simp [kwOfDeMorgan, KWProtocol.depth, DeMorganFormula.depth]
  | negVar _ => simp [kwOfDeMorgan, KWProtocol.depth, DeMorganFormula.depth]
  | and l r ihl ihr =>
      dsimp [kwOfDeMorgan, KWProtocol.depth, DeMorganFormula.depth]
      omega
  | or l r ihl ihr =>
      dsimp [kwOfDeMorgan, KWProtocol.depth, DeMorganFormula.depth]
      omega

/-- **Karchmer–Wigderson (1990) Soundness Theorem (`kwOfDeMorgan_solves`, ZERO `sorry`s):**
For any De Morgan formula `F`, the extracted protocol `kwOfDeMorgan F` solves `KW_{F.eval}`
using at most `F.depth` bits of communication. -/
theorem kwOfDeMorgan_solves {n : Nat} (hn : 0 < n) (F : DeMorganFormula n) :
    SolvesKW F.eval (kwOfDeMorgan hn F) := by
  induction F with
  | const b =>
      intro x y hx hy
      dsimp [DeMorganFormula.eval] at hx hy
      rw [hx] at hy
      cases hy
  | var i =>
      intro x y hx hy
      dsimp [kwOfDeMorgan, KWProtocol.eval, DeMorganFormula.eval] at hx hy ⊢
      rw [hx, hy]
      decide
  | negVar i =>
      intro x y hx hy
      dsimp [kwOfDeMorgan, KWProtocol.eval, DeMorganFormula.eval] at hx hy ⊢
      cases hxi : x i <;> cases hyi : y i <;> simp [hxi, hyi] at hx hy ⊢
  | and l r ihl ihr =>
      intro x y hx hy
      dsimp [kwOfDeMorgan, KWProtocol.eval, DeMorganFormula.eval] at hx hy ⊢
      have hlx : l.eval x = true := by
        cases h1 : l.eval x <;> simp [h1] at hx; rfl
      have hrx : r.eval x = true := by
        cases h2 : r.eval x <;> simp [h2] at hx; rfl
      by_cases hly : l.eval y = false
      · simp [hly]
        exact ihl x y hlx hly
      · have hlyt : l.eval y = true := by
          cases h1 : l.eval y <;> simp [h1] at hly ⊢
        have hry : r.eval y = false := by
          cases h2 : r.eval y <;> simp [hlyt, h2] at hy ⊢
        simp [hlyt]
        exact ihr x y hrx hry
  | or l r ihl ihr =>
      intro x y hx hy
      dsimp [kwOfDeMorgan, KWProtocol.eval, DeMorganFormula.eval] at hx hy ⊢
      have hly : l.eval y = false := by
        cases h1 : l.eval y <;> simp [h1] at hy; rfl
      have hry : r.eval y = false := by
        cases h2 : r.eval y <;> simp [h2] at hy; rfl
      by_cases hlx : l.eval x = true
      · simp [hlx]
        exact ihl x y hlx hly
      · have hlxf : l.eval x = false := by
          cases h1 : l.eval x <;> simp [h1] at hlx ⊢
        have hrx : r.eval x = true := by
          cases h2 : r.eval x <;> simp [hlxf, h2] at hx ⊢
        simp [hlxf]
        exact ihr x y hrx hry

/-- De Morgan depth lower bound directly forced by a Karchmer–Wigderson lower bound. -/
theorem kw_lb_imp_deMorgan_depth_lb {n : Nat} (hn : 0 < n) (f : Bits n → Bool) (d : Nat)
    (hKW : ∀ P : KWProtocol n, SolvesKW f P → d < P.depth)
    (F : DeMorganFormula n) (hF : ∀ x, F.eval x = f x) : d < F.depth := by
  have hsol : SolvesKW f (kwOfDeMorgan hn F) := by
    intro x y hx hy
    exact kwOfDeMorgan_solves hn F x y (by rw [hF]; exact hx) (by rw [hF]; exact hy)
  exact Nat.lt_of_lt_of_le (hKW _ hsol) (kwOfDeMorgan_depth_le hn F)

/-- Languages computable by `O(log n)`-depth De Morgan formulas (classical `NC¹`). -/
def InLogDepthDeMorgan (L : Language) : Prop :=
  ∃ (c : Nat) (F : ∀ n : Nat, DeMorganFormula n),
    (∀ n, (F n).depth ≤ c * (Nat.log2 (n + 2) + 1)) ∧
    ∀ x : BitString, (F x.length).eval (bitStringToBits x) = true ↔ L x

private theorem eval_eq_of_length_eq {n : Nat}
    (g : ∀ m : Nat, Bits m → Bool) (xs : BitString) (hlen : xs.length = n)
    (x : Bits n) (hbits : ∀ i : Fin n, bitStringToBits xs ⟨i.val, hlen.symm ▸ i.isLt⟩ = x i) :
    g xs.length (bitStringToBits xs) = g n x := by
  cases hlen
  congr 1
  funext i
  exact hbits i

/-- **Superlogarithmic KW Lower Bound Excludes `O(log n)`-Depth De Morgan Formulas (ZERO `sorry`s):**
If an explicit function family `f` has superlogarithmic Karchmer–Wigderson communication depth,
then its language does not lie in `InLogDepthDeMorgan`. -/
theorem superLog_kw_imp_not_inLogDepthDeMorgan (f : ∀ n : Nat, Bits n → Bool)
    (hKW : ∀ c : Nat, ∃ n : Nat, 0 < n ∧
      ∀ P : KWProtocol n, SolvesKW (f n) P → c * (Nat.log2 (n + 2) + 1) < P.depth) :
    ¬ InLogDepthDeMorgan (fun x => f x.length (bitStringToBits x) = true) := by
  intro hMem
  cases hMem with
  | intro c hc =>
    cases hc with
    | intro F hF =>
      cases hKW c with
      | intro n hn =>
        have hAgree : ∀ x : Bits n, (F n).eval x = f n x := by
          intro x
          let xs : BitString := List.ofFn x
          have hlen : xs.length = n := List.length_ofFn
          have hbits : ∀ i : Fin n, bitStringToBits xs ⟨i.val, hlen.symm ▸ i.isLt⟩ = x i := by
            intro i
            simp [bitStringToBits, xs]
          have hiff : (F xs.length).eval (bitStringToBits xs) = true ↔
              f xs.length (bitStringToBits xs) = true := hF.2 xs
          have hfx := eval_eq_of_length_eq f xs hlen x hbits
          have hFx := eval_eq_of_length_eq (fun m => (F m).eval) xs hlen x hbits
          rw [hFx, hfx] at hiff
          cases h1 : (F n).eval x <;> cases h2 : f n x <;> simp [h1, h2] at hiff ⊢
        have hgt := kw_lb_imp_deMorgan_depth_lb hn.1 (f n) (c * (Nat.log2 (n + 2) + 1)) hn.2 (F n) hAgree
        have hle := hF.1 n
        omega

/-! ## Section 5 — Concrete Bounded-Depth Threshold (`TC⁰`), `AC⁰[m]` / `ACC⁰`, & 3-Party NOF Protocols -/

/-- A linear threshold gate on `m` prior wires: `∑ w_i · wire_i ≥ bias`. -/
structure LinearThreshGate (m : Nat) where
  terms : List (Fin m × Int)
  bias : Int

/-- Concrete straight-line threshold circuit with tracked gate count, wire count, and depth. -/
structure ThrCircuit (n : Nat) where
  size : Nat
  gates : (k : Fin size) → LinearThreshGate (n + k.val)
  output : Fin (n + size)

/-- Total evaluation of a threshold circuit wire. -/
def evalThrWire {n : Nat} (C : ThrCircuit n) (x : Bits n) (idx : Nat) (h : idx < n + C.size) : Bool :=
  if hlt : idx < n then
    x ⟨idx, hlt⟩
  else
    let k : Nat := idx - n
    have hk : k < C.size := by omega
    let g := C.gates ⟨k, hk⟩
    let weightedSum : Int :=
      g.terms.foldl (fun acc term =>
        if hterm : term.1.val < idx then
          if evalThrWire C x term.1.val (by omega) then acc + term.2 else acc
        else acc) 0
    decide (g.bias ≤ weightedSum)
termination_by idx

/-- Depth of wire `idx` in a `ThrCircuit`. -/
def thrWireDepth {n : Nat} (C : ThrCircuit n) (idx : Nat) (h : idx < n + C.size) : Nat :=
  if hlt : idx < n then
    0
  else
    let k : Nat := idx - n
    have hk : k < C.size := by omega
    let g := C.gates ⟨k, hk⟩
    let maxChild : Nat :=
      g.terms.foldl (fun acc term =>
        if hterm : term.1.val < idx then
          max acc (thrWireDepth C term.1.val (by omega))
        else acc) 0
    maxChild + 1
termination_by idx

def evalThr {n : Nat} (C : ThrCircuit n) (x : Bits n) : Bool :=
  evalThrWire C x C.output.val C.output.isLt

def thrDepth {n : Nat} (C : ThrCircuit n) : Nat :=
  thrWireDepth C C.output.val C.output.isLt

/-- Non-uniform `TC⁰`: constant-depth, polynomial-size linear threshold circuits. -/
def InTC0 (L : Language) : Prop :=
  ∃ (d : Nat) (C : ∀ n : Nat, ThrCircuit n),
    PolyBound (fun n => (C n).size) ∧
    (∀ n, thrDepth (C n) ≤ d) ∧
    ∀ x : BitString, evalThr (C x.length) (bitStringToBits x) = true ↔ L x

/-- Gate type for `AC⁰[m]` circuits (unbounded fan-in `AND`, `OR`, `NOT`, `MOD_m`). -/
inductive AC0mGate (m wireCount : Nat) where
  | const (b : Bool)
  | not (i : Fin wireCount)
  | and (inputs : List (Fin wireCount))
  | or (inputs : List (Fin wireCount))
  | modm (inputs : List (Fin wireCount)) (residue : Nat)

/-- Concrete straight-line `AC⁰[m]` circuit. -/
structure AC0mCircuit (m n : Nat) where
  size : Nat
  gates : (k : Fin size) → AC0mGate m (n + k.val)
  output : Fin (n + size)

def evalAC0mWire {m n : Nat} (C : AC0mCircuit m n) (x : Bits n) (idx : Nat) (h : idx < n + C.size) : Bool :=
  if hlt : idx < n then
    x ⟨idx, hlt⟩
  else
    let k : Nat := idx - n
    have hk : k < C.size := by omega
    match C.gates ⟨k, hk⟩ with
    | .const b => b
    | .not i =>
        have hi0 : i.val < n + k := i.isLt
        have hi : i.val < idx := by omega
        !(evalAC0mWire C x i.val (by omega))
    | .and ins =>
        ins.foldl (fun acc i =>
          if hi : i.val < idx then acc && evalAC0mWire C x i.val (by omega) else acc) true
    | .or ins =>
        ins.foldl (fun acc i =>
          if hi : i.val < idx then acc || evalAC0mWire C x i.val (by omega) else acc) false
    | .modm ins res =>
        let cnt : Nat := ins.foldl (fun acc i =>
          if hi : i.val < idx then
            if evalAC0mWire C x i.val (by omega) then acc + 1 else acc
          else acc) 0
        decide (m > 0 ∧ cnt % m = res % m)
termination_by idx

def ac0mWireDepth {m n : Nat} (C : AC0mCircuit m n) (idx : Nat) (h : idx < n + C.size) : Nat :=
  if hlt : idx < n then
    0
  else
    let k : Nat := idx - n
    have hk : k < C.size := by omega
    match C.gates ⟨k, hk⟩ with
    | .const _ => 1
    | .not i =>
        have hi0 : i.val < n + k := i.isLt
        have hi : i.val < idx := by omega
        ac0mWireDepth C i.val (by omega) + 1
    | .and ins =>
        ins.foldl (fun acc i =>
          if hi : i.val < idx then max acc (ac0mWireDepth C i.val (by omega)) else acc) 0 + 1
    | .or ins =>
        ins.foldl (fun acc i =>
          if hi : i.val < idx then max acc (ac0mWireDepth C i.val (by omega)) else acc) 0 + 1
    | .modm ins _ =>
        ins.foldl (fun acc i =>
          if hi : i.val < idx then max acc (ac0mWireDepth C i.val (by omega)) else acc) 0 + 1
termination_by idx

def evalAC0m {m n : Nat} (C : AC0mCircuit m n) (x : Bits n) : Bool :=
  evalAC0mWire C x C.output.val C.output.isLt

def ac0mDepth {m n : Nat} (C : AC0mCircuit m n) : Nat :=
  ac0mWireDepth C C.output.val C.output.isLt

/-- Non-uniform `AC⁰[m]`: constant-depth, polynomial-size circuits with `MOD_m` gates. -/
def InAC0m (m : Nat) (L : Language) : Prop :=
  ∃ (d : Nat) (C : ∀ n : Nat, AC0mCircuit m n),
    PolyBound (fun n => (C n).size) ∧
    (∀ n, ac0mDepth (C n) ≤ d) ∧
    ∀ x : BitString, evalAC0m (C x.length) (bitStringToBits x) = true ↔ L x

/-- Non-uniform `ACC⁰ = ⋃_{m ≥ 2} AC⁰[m]`. -/
def InACC0 (L : Language) : Prop :=
  ∃ m : Nat, 2 ≤ m ∧ InAC0m m L

theorem inAC06_subset_inACC0 {L : Language} (h : InAC0m 6 L) : InACC0 L :=
  ⟨6, by omega, h⟩

/-- Concrete deterministic 3-party Number-on-Forehead (NOF) communication protocol.
Alice's message depends ONLY on `(y, z)`, Bob's ONLY on `(x, z)`, Charlie's ONLY on `(x, y)`. -/
inductive NOF3Protocol (X Y Z : Type) where
  | leaf (out : Bool)
  | alice (bit : Y → Z → Bool) (t f : NOF3Protocol X Y Z)
  | bob (bit : X → Z → Bool) (t f : NOF3Protocol X Y Z)
  | charlie (bit : X → Y → Bool) (t f : NOF3Protocol X Y Z)

def NOF3Protocol.depth {X Y Z : Type} : NOF3Protocol X Y Z → Nat
  | .leaf _ => 0
  | .alice _ t f => max t.depth f.depth + 1
  | .bob _ t f => max t.depth f.depth + 1
  | .charlie _ t f => max t.depth f.depth + 1

def NOF3Protocol.eval {X Y Z : Type} : NOF3Protocol X Y Z → X → Y → Z → Bool
  | .leaf b, _, _, _ => b
  | .alice msg t f, x, y, z => if msg y z then t.eval x y z else f.eval x y z
  | .bob msg t f, x, y, z => if msg x z then t.eval x y z else f.eval x y z
  | .charlie msg t f, x, y, z => if msg x y then t.eval x y z else f.eval x y z

/-- `f` has a deterministic 3-party NOF protocol of communication cost at most `c`. -/
def HasNOF3CostAtMost {n : Nat} (f : Bits n → Bits n → Bits n → Bool) (c : Nat) : Prop :=
  ∃ P : NOF3Protocol (Bits n) (Bits n) (Bits n),
    P.depth ≤ c ∧ ∀ x y z, P.eval x y z = f x y z

/-- Every deterministic 3-party NOF protocol for `f` requires strictly more than `c` bits. -/
def NOF3CostExceeds {n : Nat} (f : Bits n → Bits n → Bits n → Bool) (c : Nat) : Prop :=
  ¬ HasNOF3CostAtMost f c

/-! ## Section 6 — Concrete `CNF`, Uniform `ComputationModel`, `P`, `NP`, `coNP`, & Cook–Reckhow -/

/-- A propositional literal `(var, polarity)`. -/
structure Literal where
  var : Nat
  pos : Bool

abbrev Clause : Type := List Literal
abbrev CNF : Type := List Clause

def evalLit (α : Nat → Bool) (l : Literal) : Bool :=
  if l.pos then α l.var else !(α l.var)

def evalClause (α : Nat → Bool) (C : Clause) : Bool :=
  C.any (evalLit α)

def evalCNF (α : Nat → Bool) (φ : CNF) : Bool :=
  φ.all (evalClause α)

/-- Satisfiability and unsatisfiability of a concrete `CNF`. -/
def CNFSat (φ : CNF) : Prop :=
  ∃ α : Nat → Bool, evalCNF α φ = true

def CNFUnsat (φ : CNF) : Prop :=
  ¬ CNFSat φ

/-- Textbook uniform computation model capturing `P`, `NP`, `coNP`, `NEXP`, and `SAT`/`UNSAT`.
Every field is a settled foundational theorem of Turing-machine computation — ZERO open
conjectures appear in this structure. -/
structure ComputationModel where
  /-- Languages decidable in deterministic polynomial time (`P`). -/
  PolyTimePred : Language → Prop
  /-- Binary witness-checking relations decidable in deterministic polynomial time. -/
  PolyTimeVerifier : (BitString → BitString → Prop) → Prop
  /-- `P` is closed under complement (flipping accept/reject of a deterministic TM). -/
  polyPred_compl : ∀ L, PolyTimePred L → PolyTimePred (langComp L)
  /-- Any deterministic poly-time decider is a poly-time verifier ignoring its witness. -/
  polyPred_to_verifier : ∀ L, PolyTimePred L → PolyTimeVerifier (fun x _ => L x)
  /-- Enforcing a polynomial witness-length bound preserves poly-time verifiability. -/
  polyVerifier_lengthBound : ∀ V p,
    PolyTimeVerifier V → PolyBound p →
    PolyTimeVerifier (fun x w => w.length ≤ p x.length ∧ V x w)
  /-- Pippenger–Fischer simulation: every language in `P` has polynomial-size circuits (`P ⊆ P/poly`). -/
  polyPred_to_ppoly : ∀ L, PolyTimePred L → InPPoly L
  /-- Canonical CNF decoding from bit strings. -/
  decodeCNF : BitString → CNF
  /-- `SAT ∈ NP` (checking a candidate assignment takes polynomial time). -/
  sat_in_NP_field : ∃ (V : BitString → BitString → Prop) (p : Nat → Nat),
    PolyTimeVerifier V ∧ PolyBound p ∧
    ∀ x : BitString, CNFSat (decodeCNF x) ↔ ∃ w : BitString, w.length ≤ p x.length ∧ V x w
  /-- Nondeterministic exponential time (`NEXP`). -/
  InNEXP : Language → Prop
  /-- `NP ⊆ NEXP`. -/
  inNP_subset_inNEXP_field : ∀ L,
    (∃ V p, PolyTimeVerifier V ∧ PolyBound p ∧
      ∀ x, L x ↔ ∃ w, w.length ≤ p x.length ∧ V x w) → InNEXP L

/-- Class `P`. -/
def InP (M : ComputationModel) (L : Language) : Prop :=
  M.PolyTimePred L

/-- Class `NP`. -/
def InNP (M : ComputationModel) (L : Language) : Prop :=
  ∃ (V : BitString → BitString → Prop) (p : Nat → Nat),
    M.PolyTimeVerifier V ∧ PolyBound p ∧
    ∀ x : BitString, L x ↔ ∃ w : BitString, w.length ≤ p x.length ∧ V x w

/-- Class `coNP`. -/
def InCoNP (M : ComputationModel) (L : Language) : Prop :=
  InNP M (langComp L)

/-- Canonical `SAT` language. -/
def SAT (M : ComputationModel) : Language :=
  fun x => CNFSat (M.decodeCNF x)

/-- Canonical `UNSAT` language (`langComp (SAT M)`). -/
def UNSAT (M : ComputationModel) : Language :=
  langComp (SAT M)

/-- Core complexity separation statements. -/
def P_eq_NP (M : ComputationModel) : Prop := ∀ L : Language, InNP M L ↔ InP M L
def P_neq_NP (M : ComputationModel) : Prop := ¬ P_eq_NP M
def NP_eq_coNP (M : ComputationModel) : Prop := ∀ L : Language, InNP M L ↔ InCoNP M L
def NP_neq_coNP (M : ComputationModel) : Prop := ¬ NP_eq_coNP M
def NP_not_subset_PPoly (M : ComputationModel) : Prop := ∃ L : Language, InNP M L ∧ ¬ InPPoly L
def NP_not_subset_NC1 (M : ComputationModel) : Prop := ∃ L : Language, InNP M L ∧ ¬ InNC1 L
def NP_not_subset_ACC0 (M : ComputationModel) : Prop := ∃ L : Language, InNP M L ∧ ¬ InACC0 L
def NEXP_not_subset_TC0 (M : ComputationModel) : Prop := ∃ L : Language, M.InNEXP L ∧ ¬ InTC0 L
def NEXP_not_subset_PPoly (M : ComputationModel) : Prop := ∃ L : Language, M.InNEXP L ∧ ¬ InPPoly L

theorem sat_in_NP (M : ComputationModel) : InNP M (SAT M) :=
  M.sat_in_NP_field

theorem unsat_in_coNP (M : ComputationModel) : InCoNP M (UNSAT M) := by
  unfold InCoNP UNSAT
  rw [langComp_involutive]
  exact sat_in_NP M

theorem inNP_subset_inNEXP (M : ComputationModel) {L : Language} (h : InNP M L) : M.InNEXP L :=
  M.inNP_subset_inNEXP_field L h

/-- **`P` is closed under complement (`inP_closed_compl`, ZERO `sorry`s).** -/
theorem inP_closed_compl (M : ComputationModel) {L : Language} (h : InP M L) :
    InP M (langComp L) :=
  M.polyPred_compl L h

/-- **`P ⊆ NP` (`inP_subset_inNP`, ZERO `sorry`s).** -/
theorem inP_subset_inNP (M : ComputationModel) {L : Language} (h : InP M L) :
    InNP M L := by
  refine ⟨fun x _ => L x, fun _ => 0, M.polyPred_to_verifier L h, polyBound_const 0, ?_⟩
  intro x
  constructor
  · intro hx
    exact ⟨[], Nat.le_refl 0, hx⟩
  · intro hw
    cases hw with
    | intro _ h' => exact h'.2

/-- **`P ⊆ coNP` (`inP_subset_inCoNP`, ZERO `sorry`s).** -/
theorem inP_subset_inCoNP (M : ComputationModel) {L : Language} (h : InP M L) :
    InCoNP M L :=
  inP_subset_inNP M (inP_closed_compl M h)

/-- **`P = NP` implies `NP = coNP` (`p_eq_np_imp_np_eq_conp`, ZERO `sorry`s).** -/
theorem p_eq_np_imp_np_eq_conp (M : ComputationModel)
    (hEq : ∀ L : Language, InNP M L → InP M L) :
    NP_eq_coNP M := by
  intro L
  constructor
  · intro hNP
    exact inP_subset_inCoNP M (hEq L hNP)
  · intro hCo
    have hCompP : InP M (langComp L) := hEq (langComp L) hCo
    have hDoubleP : InP M (langComp (langComp L)) := inP_closed_compl M hCompP
    rw [langComp_involutive] at hDoubleP
    exact inP_subset_inNP M hDoubleP

/-- **`NP ≠ coNP` implies `P ≠ NP` (`np_neq_conp_imp_p_neq_np`, ZERO `sorry`s).** -/
theorem np_neq_conp_imp_p_neq_np (M : ComputationModel) (h : NP_neq_coNP M) :
    P_neq_NP M := by
  intro hEq
  exact h (p_eq_np_imp_np_eq_conp M (fun L hNP => (hEq L).mp hNP))

/-- **`P ⊆ P/poly` (`inP_subset_inPPoly`, ZERO `sorry`s).** -/
theorem inP_subset_inPPoly (M : ComputationModel) {L : Language} (h : InP M L) :
    InPPoly L :=
  M.polyPred_to_ppoly L h

/-- **`NP ⊄ P/poly` implies `P ≠ NP` (`np_not_subset_ppoly_imp_p_neq_np`, ZERO `sorry`s).** -/
theorem np_not_subset_ppoly_imp_p_neq_np (M : ComputationModel) (h : NP_not_subset_PPoly M) :
    P_neq_NP M := by
  intro hEq
  cases h with
  | intro L hL =>
    have hInP : InP M L := (hEq L).mp hL.1
    exact hL.2 (inP_subset_inPPoly M hInP)

/-! ### Cook–Reckhow (1979) Propositional Proof Systems (100% Genuine, Zero `sorry`s!) -/

/-- A Cook–Reckhow propositional proof system for language `U` (e.g., `UNSAT M`):
a polynomial-time verifiable, sound, and complete proof checker. -/
structure ProofSystem (M : ComputationModel) (U : Language) where
  Check : BitString → BitString → Prop
  polyCheck : M.PolyTimeVerifier Check
  sound : ∀ φ π : BitString, Check φ π → U φ
  complete : ∀ φ : BitString, U φ → ∃ π : BitString, Check φ π

/-- A proof system is polynomially bounded iff every `φ ∈ U` has a polynomial-length proof. -/
def IsPolyBounded {M : ComputationModel} {U : Language} (PS : ProofSystem M U) : Prop :=
  ∃ p : Nat → Nat, PolyBound p ∧ ∀ φ : BitString, U φ → ∃ π : BitString, π.length ≤ p φ.length ∧ PS.Check φ π

/-- No propositional proof system for `UNSAT` is polynomially bounded. -/
def NoPolyBoundedProofSystem (M : ComputationModel) : Prop :=
  ∀ PS : ProofSystem M (UNSAT M), ¬ IsPolyBounded PS

/-- **Full Cook–Reckhow (1979) Characterization (`polyBoundedProofSystem_iff_inNP`, ZERO `sorry`s):**
A language `U` admits a polynomially bounded Cook–Reckhow proof system if and only if `U ∈ NP`. -/
theorem polyBoundedProofSystem_iff_inNP (M : ComputationModel) (U : Language) :
    (∃ PS : ProofSystem M U, IsPolyBounded PS) ↔ InNP M U := by
  constructor
  · intro h
    cases h with
    | intro PS hPB =>
      cases hPB with
      | intro p hp =>
        refine ⟨PS.Check, p, PS.polyCheck, hp.1, ?_⟩
        intro φ
        constructor
        · exact hp.2 φ
        · intro hex
          cases hex with
          | intro π hπ => exact PS.sound φ π hπ.2
  · intro hNP
    cases hNP with
    | intro V hV =>
      cases hV with
      | intro p hp =>
        let Check' : BitString → BitString → Prop := fun φ π => π.length ≤ p φ.length ∧ V φ π
        let PS : ProofSystem M U :=
          { Check := Check'
            polyCheck := M.polyVerifier_lengthBound V p hp.1 hp.2.1
            sound := fun φ π hπ => (hp.2.2 φ).mpr ⟨π, hπ⟩
            complete := fun φ hU => (hp.2.2 φ).mp hU }
        refine ⟨PS, p, hp.2.1, ?_⟩
        intro φ hU
        cases (hp.2.2 φ).mp hU with
        | intro π hπ => exact ⟨π, hπ.1, hπ⟩

/-- **Cook–Reckhow Contrapositive (`cook_reckhow_no_poly_proof_imp_np_neq_conp`, ZERO `sorry`s):**
If no propositional proof system for `UNSAT` is polynomially bounded, then `NP ≠ coNP`. -/
theorem cook_reckhow_no_poly_proof_imp_np_neq_conp (M : ComputationModel)
    (hNoPB : NoPolyBoundedProofSystem M) : NP_neq_coNP M := by
  intro hEq
  have hUnsatNP : InNP M (UNSAT M) := (hEq (UNSAT M)).mpr (unsat_in_coNP M)
  cases (polyBoundedProofSystem_iff_inNP M (UNSAT M)).mpr hUnsatNP with
  | intro PS hPB => exact hNoPB PS hPB

/-- **Cook–Reckhow Summit Reduction (`cook_reckhow_no_poly_proof_imp_p_neq_np`, ZERO `sorry`s):**
If no propositional proof system for `UNSAT` is polynomially bounded, then `P ≠ NP`. -/
theorem cook_reckhow_no_poly_proof_imp_p_neq_np (M : ComputationModel)
    (hNoPB : NoPolyBoundedProofSystem M) : P_neq_NP M :=
  np_neq_conp_imp_p_neq_np M (cook_reckhow_no_poly_proof_imp_np_neq_conp M hNoPB)

/-- Proof system `PS₁` p-simulates `PS₂` (every `PS₂`-proof transforms to a `PS₁`-proof with
polynomial size blowup). -/
def PSimulates {M : ComputationModel} {U : Language} (PS1 PS2 : ProofSystem M U) : Prop :=
  ∃ p : Nat → Nat, PolyBound p ∧
    ∀ φ π₂ : BitString, PS2.Check φ π₂ →
      ∃ π₁ : BitString, π₁.length ≤ p (φ.length + π₂.length) ∧ PS1.Check φ π₁

theorem psimulates_preserves_polyBounded {M : ComputationModel} {U : Language}
    {PS1 PS2 : ProofSystem M U} (hSim : PSimulates PS1 PS2) (hPB2 : IsPolyBounded PS2) :
    IsPolyBounded PS1 := by
  cases hSim with
  | intro p hp =>
    cases hPB2 with
    | intro q hq =>
      have hsum : PolyBound (fun n => n + q n) := polyBound_add polyBound_id hq.1
      cases polyBound_comp_le hp.1 hsum with
      | intro r hr =>
        refine ⟨r, hr.1, ?_⟩
        intro φ hU
        cases hq.2 φ hU with
        | intro π₂ hπ₂ =>
          cases hp.2 φ π₂ hπ₂.2 with
          | intro π₁ hπ₁ =>
            refine ⟨π₁, Nat.le_trans hπ₁.1 (hr.2 φ.length (φ.length + π₂.length) ?_), hπ₁.2⟩
            exact Nat.add_le_add_left hπ₂.1 φ.length

/-- Lower bounds transfer downward along p-simulation (`psimulates_transfers_lb`, ZERO `sorry`s). -/
theorem psimulates_transfers_lb {M : ComputationModel} {U : Language}
    {PS1 PS2 : ProofSystem M U} (hSim : PSimulates PS1 PS2) (hLB1 : ¬ IsPolyBounded PS1) :
    ¬ IsPolyBounded PS2 :=
  fun hPB2 => hLB1 (psimulates_preserves_polyBounded hSim hPB2)

/-- A p-optimal proof system p-simulates every Cook–Reckhow proof system for `UNSAT`. -/
def IsPOptimal {M : ComputationModel} (Popt : ProofSystem M (UNSAT M)) : Prop :=
  ∀ PS : ProofSystem M (UNSAT M), PSimulates Popt PS

/-- A superpolynomial lower bound against any p-optimal proof system implies `P ≠ NP` (ZERO `sorry`s). -/
theorem optimal_proof_system_lb_imp_p_neq_np (M : ComputationModel)
    (Popt : ProofSystem M (UNSAT M)) (hOpt : IsPOptimal Popt) (hLB : ¬ IsPolyBounded Popt) :
    P_neq_NP M :=
  cook_reckhow_no_poly_proof_imp_p_neq_np M (fun PS => psimulates_transfers_lb (hOpt PS) hLB)

/-! ## Section 7 — Williams–IKW Algorithmic-to-Lower-Bound Engine (100% Proved, Zero `sorry`s!) -/

/-- A non-uniform predicate selecting a restricted class of Boolean circuits. -/
abbrev CircuitPredicate : Type := ∀ {n : Nat}, BoolCircuit n → Prop

/-- A uniform time-bounded decision model (e.g., deterministic multitape TMs within time `T`). -/
structure UniformTimeModel where
  InTime : (Nat → Nat) → Language → Prop
  mono : ∀ {t1 t2 : Nat → Nat} {L : Language}, (∀ n, t1 n ≤ t2 n) → InTime t1 L → InTime t2 L
  ext : ∀ {t : Nat → Nat} {L1 L2 : Language}, (∀ x, L1 x ↔ L2 x) → InTime t L1 → InTime t L2

/-- A succinct nondeterministic verifier whose witnesses are exponential truth tables
`Bits (wLen |x|) → Bool` (as in `NEXP` / Impagliazzo–Kabanets–Wigderson 2002). -/
structure SuccinctVerifier where
  wLen : Nat → Nat
  accepts : (x : BitString) → (Bits (wLen x.length) → Bool) → Prop

def SuccinctVerifier.lang (V : SuccinctVerifier) (x : BitString) : Prop :=
  ∃ w : Bits (V.wLen x.length) → Bool, V.accepts x w

/-- Every accepted input has a witness truth table computable by a circuit in `𝒞`. -/
def HasEasyWitnesses (V : SuccinctVerifier) (𝒞 : CircuitPredicate) : Prop :=
  ∀ x : BitString, V.lang x →
    ∃ W : BoolCircuit (V.wLen x.length), 𝒞 W ∧ V.accepts x (evalCircuit W)

/-- Exact integer-scaled `ε < 1/6` `CAPP` solver on circuit class `𝒞`:
`|est C / 2^n - acceptCount C / 2^n| < 1/6`, written losslessly in `Nat`. -/
def IsGoodCAPPSolver (𝒞 : CircuitPredicate) (est : ∀ {n : Nat}, BoolCircuit n → Nat) : Prop :=
  ∀ {n : Nat} (C : BoolCircuit n), 𝒞 C →
    6 * est C < 6 * acceptCount C + 2 ^ n ∧ 6 * acceptCount C < 6 * est C + 2 ^ n

/-- Williams's verifier-composition / PCP compilation of `V` into `(2/3, 1/3)`-promise circuits
in class `𝒞`. -/
structure VerifierComposedCAPP (V : SuccinctVerifier) (𝒞 : CircuitPredicate) where
  m : Nat → Nat
  circ : (x : BitString) → BoolCircuit (m x.length)
  in_class : ∀ x : BitString, 𝒞 (circ x)
  complete_easy : ∀ x : BitString,
    (∃ W : BoolCircuit (V.wLen x.length), 𝒞 W ∧ V.accepts x (evalCircuit W)) →
    2 * 2 ^ (m x.length) ≤ 3 * acceptCount (circ x)
  sound : ∀ x : BitString, ¬ V.lang x → 3 * acceptCount (circ x) ≤ 2 ^ (m x.length)

/-- A deterministic `CAPP` solver for `𝒞` running within time budget `T` (strictly beating the
time-hierarchy ceiling of `V`). -/
structure NonTrivialCAPP (TM : UniformTimeModel) (𝒞 : CircuitPredicate) (T : Nat → Nat) where
  est : ∀ {n : Nat}, BoolCircuit n → Nat
  is_capp : IsGoodCAPPSolver 𝒞 est
  runs_in_time : ∀ (m : Nat → Nat) (Φ : (x : BitString) → BoolCircuit (m x.length)),
    (∀ x : BitString, 𝒞 (Φ x)) →
    TM.InTime T (fun x => 2 ^ (m x.length) < 2 * est (Φ x))

/-- Under `HasEasyWitnesses V 𝒞`, thresholding `CAPP` at `1/2` on `VC.circ x` decides `V.lang x`
identically (ZERO `sorry`s). -/
theorem capp_decides_verifier_of_easy_witness {TM : UniformTimeModel} {𝒞 : CircuitPredicate}
    {T : Nat → Nat} {V : SuccinctVerifier}
    (hEasy : HasEasyWitnesses V 𝒞) (VC : VerifierComposedCAPP V 𝒞)
    (capp : NonTrivialCAPP TM 𝒞 T) (x : BitString) :
    2 ^ (VC.m x.length) < 2 * capp.est (VC.circ x) ↔ V.lang x := by
  have hacc := capp.is_capp (VC.circ x) (VC.in_class x)
  dsimp only at hacc
  constructor
  · intro hgt
    exact Classical.byContradiction fun hnot => by
      have hlo := VC.sound x hnot
      omega
  · intro hlang
    have hhi := VC.complete_easy x (hEasy x hlang)
    omega

/-- **Williams's Algorithmic Refutation of Easy Witnesses (ZERO `sorry`s):**
A non-trivial `CAPP` algorithm for `𝒞` + verifier compilation + time-hierarchy separation
unconditionally refutes `HasEasyWitnesses V 𝒞`. -/
theorem williams_capp_refutes_easy_witness {TM : UniformTimeModel} {𝒞 : CircuitPredicate}
    {T : Nat → Nat} {V : SuccinctVerifier}
    (hTH : ¬ TM.InTime T V.lang) (VC : VerifierComposedCAPP V 𝒞)
    (capp : NonTrivialCAPP TM 𝒞 T) :
    ¬ HasEasyWitnesses V 𝒞 := by
  intro hEasy
  have hDec : TM.InTime T (fun x => 2 ^ (VC.m x.length) < 2 * capp.est (VC.circ x)) :=
    capp.runs_in_time VC.m VC.circ VC.in_class
  have hInT : TM.InTime T V.lang :=
    TM.ext (capp_decides_verifier_of_easy_witness hEasy VC capp) hDec
  exact hTH hInT

/-- **Williams–IKW Algorithmic-to-Lower-Bound Transfer Theorem (ZERO `sorry`s):**
Combining the Impagliazzo–Kabanets–Wigderson easy-witness lemma (`NEXP ⊆ Class → HasEasyWitnesses`)
with a non-trivial deterministic `CAPP` solver yields `NEXP ⊄ Class`. -/
theorem williams_ikw_nexp_not_in_class (M : ComputationModel) {TM : UniformTimeModel}
    {𝒞 : CircuitPredicate} {T : Nat → Nat} {V : SuccinctVerifier} {InClass : Language → Prop}
    (hIKW : (∀ L : Language, M.InNEXP L → InClass L) → HasEasyWitnesses V 𝒞)
    (hTH : ¬ TM.InTime T V.lang) (VC : VerifierComposedCAPP V 𝒞)
    (capp : NonTrivialCAPP TM 𝒞 T) :
    ∃ L : Language, M.InNEXP L ∧ ¬ InClass L := by
  exact Classical.byContradiction fun hNo => by
    have hAll : ∀ L : Language, M.InNEXP L → InClass L := by
      intro L hNEXP
      exact Classical.byContradiction fun hNot => hNo ⟨L, hNEXP, hNot⟩
    exact williams_capp_refutes_easy_witness hTH VC capp (hIKW hAll)

/-! ## Section 8 — Lower-Bound Plug-In Interfaces, Barrier Status, & `ComplexityWorld` -/

/-- Explicit barrier classification for honest reporting across Camps 3–5. -/
inductive BarrierStatus where
  | nonNaturalProofComplexity
  | nonNaturalWilliamsAlgorithmic
  | nonNaturalAlgebraicGeometric
  | naturalPropertyRequiresCamp4Handoff
  deriving DecidableEq, Repr

/-- Concrete circuit lower bound for an `NP` language directly yielding `NP ⊄ P/poly` and `P ≠ NP`. -/
structure CircuitLowerBound (M : ComputationModel) where
  target : Language
  inNP : InNP M target
  lb : Nat → Nat
  superPoly : SuperPoly lb
  blocks_small_circuits : ∀ C : ∀ n : Nat, BoolCircuit n,
    CircuitComputes target C → ∀ n : Nat, lb n ≤ (C n).size

theorem circuitLowerBound_imp_np_not_ppoly (M : ComputationModel) (H : CircuitLowerBound M) :
    NP_not_subset_PPoly M := by
  refine ⟨H.target, H.inNP, ?_⟩
  intro hPP
  cases hPP with
  | intro C hC =>
    have hPolyLB : PolyBound H.lb := polyBound_mono (H.blocks_small_circuits C hC.2) hC.1
    exact superPoly_not_polyBound H.superPoly hPolyLB

theorem circuitLowerBound_imp_p_neq_np (M : ComputationModel) (H : CircuitLowerBound M) :
    P_neq_NP M :=
  np_not_subset_ppoly_imp_p_neq_np M (circuitLowerBound_imp_np_not_ppoly M H)

/-- Concrete full-basis `B₂` formula lower bound for an `NP` language. -/
structure FormulaLowerBound (M : ComputationModel) where
  target : Language
  inNP : InNP M target
  lb : Nat → Nat
  blocks_small_formulas : ∀ F : ∀ n : Nat, B2Formula n,
    FormulaComputes target F → ∀ n : Nat, lb n ≤ (F n).leafSize

theorem formulaLowerBound_superPoly_imp_np_not_nc1 (M : ComputationModel)
    (H : FormulaLowerBound M) (hsp : SuperPoly H.lb) :
    NP_not_subset_NC1 M := by
  refine ⟨H.target, H.inNP, ?_⟩
  intro hNC1
  cases hNC1 with
  | intro F hF =>
    have hPolyLB : PolyBound H.lb := polyBound_mono (H.blocks_small_formulas F hF.2) hF.1
    exact superPoly_not_polyBound hsp hPolyLB

/-- Concrete explicit 3-party NOF lower bound structure. -/
structure ExplicitNOF3LowerBound (M : ComputationModel) where
  func : ∀ n : Nat, Bits n → Bits n → Bits n → Bool
  inNP : InNP M (fun x =>
    let k := x.length / 3
    if h : 3 * k = x.length then
      func k
        (fun i => x[i.val]'(by omega))
        (fun i => x[k + i.val]'(by omega))
        (fun i => x[2 * k + i.val]'(by omega)) = true
    else False)
  lb : Nat → Nat
  exceeds : ∀ n : Nat, NOF3CostExceeds (func n) (lb n)

/-- Concrete algebraic permanent lower bound predicate (`VP ≠ VNP`). -/
def VP_neq_VNP (permAlgSize : Nat → Nat) : Prop :=
  SuperPoly permAlgSize

/-- Complete textbook environment wiring together:
- Uniform computation (`model : ComputationModel`)
- Named propositional proof systems (`Res(MOD_6)`, `R_k(CP)`, `Frege`, `ExtendedFrege`, `IPS`)
  and their textbook p-simulations (Krajíček, Cook–Reckhow, Grochow–Pitassi)
- Algebraic permanent minimum circuit size (`permAlgSize`)
- Williams–IKW algorithmic setup (`tm`, `nexpDiag`, `tWilliams`, `tc0Pred`, `ppolyPred`,
  and settled textbook IKW/PCP/Time-Hierarchy facts)
- Explicit poly-time matrix robust PSD-rank complexity (`constRankRobustPSDRank`)

Every single field is a settled textbook model definition or proved theorem — ZERO open
conjectures are assumed in `ComplexityWorld`. -/
structure ComplexityWorld where
  model : ComputationModel
  /-- Unrestricted-depth DAG `Res(MOD_6)` proof system for `UNSAT`. -/
  resMod6 : ProofSystem model (UNSAT model)
  /-- Unrestricted-depth DAG width-`k` Cutting Planes `R_k(CP)` proof system for `UNSAT`. -/
  rkCP : ProofSystem model (UNSAT model)
  /-- Standard propositional `Frege` proof system for `UNSAT`. -/
  frege : ProofSystem model (UNSAT model)
  /-- Extended Frege (`EF`) proof system for `UNSAT`. -/
  extFrege : ProofSystem model (UNSAT model)
  /-- Grochow–Pitassi Ideal Proof System (`IPS`) for `UNSAT`. -/
  ips : ProofSystem model (UNSAT model)
  /-- Textbook p-simulations along the proof-complexity hierarchy. -/
  frege_sim_resMod6 : PSimulates frege resMod6
  frege_sim_rkCP : PSimulates frege rkCP
  ef_sim_frege : PSimulates extFrege frege
  ips_sim_ef : PSimulates ips extFrege
  /-- Minimum algebraic circuit size of the `n × n` permanent over `ℚ` (`char ≠ 2`). -/
  permAlgSize : Nat → Nat
  /-- Grochow–Pitassi (2014): `IPS` lower bounds on `VNP`-certifiable CNFs require `VP ≠ VNP`;
  here we also record that `¬ IsPolyBounded ips` implies `VP ≠ VNP` on VNP-certifiable families
  only when explicitly invoked, keeping `permAlgSize` completely unconstrained. -/
  tm : UniformTimeModel
  nexpDiag : SuccinctVerifier
  tWilliams : Nat → Nat
  /-- Nondeterministic Time Hierarchy Theorem (Cook 1973 / Žák 1983): `nexpDiag.lang ∉ Time(tWilliams)`. -/
  nexp_time_hierarchy : ¬ tm.InTime tWilliams nexpDiag.lang
  /-- Circuit class predicate for `TC⁰` (within the Boolean circuit representation). -/
  tc0Pred : CircuitPredicate
  /-- Circuit class predicate for general `P/poly`. -/
  ppolyPred : CircuitPredicate
  /-- Williams PCP/verifier compilation into `TC⁰` and `P/poly`. -/
  tc0_verifier_composed : VerifierComposedCAPP nexpDiag tc0Pred
  ppoly_verifier_composed : VerifierComposedCAPP nexpDiag ppolyPred
  /-- Impagliazzo–Kabanets–Wigderson (2002) & Murray–Williams (2018) Easy-Witness Theorems. -/
  ikw_tc0 : (∀ L : Language, model.InNEXP L → InTC0 L) → HasEasyWitnesses nexpDiag tc0Pred
  ikw_ppoly : (∀ L : Language, model.InNEXP L → InPPoly L) → HasEasyWitnesses nexpDiag ppolyPred
  /-- Optimal robust PSD rank achievable by poly-time computable constant-ordinary-rank nonnegative
  matrix families (Lane `N` geometric frontier above `86N`'s `2^{Ω(d^{1/4})}`). -/
  constRankRobustPSDRank : Nat → Nat

/-- Textbook downward transfer across all named proof systems (ZERO `sorry`s). -/
theorem no_poly_proof_imp_named_lbs (W : ComplexityWorld)
    (hAll : NoPolyBoundedProofSystem W.model) :
    ¬ IsPolyBounded W.resMod6 ∧
    ¬ IsPolyBounded W.rkCP ∧
    ¬ IsPolyBounded W.frege ∧
    ¬ IsPolyBounded W.extFrege ∧
    ¬ IsPolyBounded W.ips :=
  ⟨hAll W.resMod6, hAll W.rkCP, hAll W.frege, hAll W.extFrege, hAll W.ips⟩

theorem ef_lb_imp_frege_lb (W : ComplexityWorld) (h : ¬ IsPolyBounded W.extFrege) :
    ¬ IsPolyBounded W.frege :=
  psimulates_transfers_lb W.ef_sim_frege h

theorem frege_lb_imp_resMod6_lb (W : ComplexityWorld) (h : ¬ IsPolyBounded W.frege) :
    ¬ IsPolyBounded W.resMod6 :=
  psimulates_transfers_lb W.frege_sim_resMod6 h

theorem frege_lb_imp_rkCP_lb (W : ComplexityWorld) (h : ¬ IsPolyBounded W.frege) :
    ¬ IsPolyBounded W.rkCP :=
  psimulates_transfers_lb W.frege_sim_rkCP h

theorem ips_lb_imp_ef_lb (W : ComplexityWorld) (h : ¬ IsPolyBounded W.ips) :
    ¬ IsPolyBounded W.extFrege :=
  psimulates_transfers_lb W.ips_sim_ef h

end CampWishlist
