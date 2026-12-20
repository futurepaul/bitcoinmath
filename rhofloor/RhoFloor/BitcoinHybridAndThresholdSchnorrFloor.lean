module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Wave 44A (Sketch 73): Bitcoin Core `#3338` Migration Protocol Formalization — Dual-Signature Hybrid AND-Combiner, Quantum-Safe Commit-Reveal (`BIP-360`/`#3338`), `BIP-340`/`MuSig2`/`FROST` Threshold Schnorr Algebra, Nonce-Reuse Extraction, & Block-Weight Estimates

This 100% self-contained, 0-`sorry`, 0-`native_decide`, 0-warning Lean 4 module (depending ONLY
on Mathlib; axioms strictly `[propext, Classical.choice, Quot.sound]`) completes the 4th and final
protocol-engineering pillar of Bitcoin Core `#3338`'s post-quantum migration verification suite:

0. **Section 0 — Self-Contained Curve Order Primality & Witnesses (`secp256k1` & `NIST P-521`):**
   * Self-contained structurally recursive `powModFuel` and Pocklington primality certificate
     (`pocklington_prime`) proving **`secp256k1_n_prime : Nat.Prime secp256k1_n`** unconditionally
     in the Lean kernel (`Fact (Nat.Prime secp256k1_n)`), together with exact `NIST P-521` subgroup
     order `p521_n`, bit-length bounds (`2^520 < p521_n < 2^521`), and kernel-verified 12-base
     Fermat primality witness (`p521_n_fermat_12`).

1. **Section 1 — Dual-Signature Hybrid AND-Combiner vs. OR-Combiner Security Theorems (`exp1`):**
   * Abstract signature scheme `SigScheme PK SK Msg Sig` (`Seed`, `keygen`, `sign`, `verify`,
     `correct`), fully adaptive interactive chosen-message adversary `OracleAdv`, and exact
     EUF-CMA forgery predicate `IsEUFCMAForgery` + `EUFCMAForger` + finite-space rational
     advantage `eufCmaAdv`.
   * **`hybridAndScheme S₁ S₂` (`verify := S₁.verify && S₂.verify`):**
     - Exact dual-resilience black-box reduction **`hybrid_and_combiner_reduces_to_both`**:
       ANY valid adaptive EUF-CMA forgery against `hybridAndScheme S₁ S₂` simultaneously yields
       BOTH a valid EUF-CMA forgery against `S₁` (identical query log) AND a valid EUF-CMA forgery
       against `S₂` (identical query log).
     - Exact finite-space advantage ceiling **`hybrid_and_eufcma_advantage_le_min`**:
       `eufCmaAdv (hybridAndScheme S₁ S₂) adv ≤ min ε₁ ε₂` with **zero security loss**.
     - Shor / PQ-break resilience corollary **`hybrid_and_survives_quantum_shor_and_pq_bug`**:
       even with a 0-cost Shor oracle breaking `EC` identically, forging `hybridAndScheme EC PQ`
       reduces 1:1 with zero loss to forging `PQ`, and symmetrically a 0-cost classical break of
       `PQ` reduces 1:1 with zero loss to forging `EC`.
   * **Exact OR-Combiner Failure Counterexamples (`hybrid_or_broken_by_single_break`,
     `hybrid_tagged_or_broken_by_single_break`):**
     Both pair-OR (`||`) and tagged-OR (`Sum Sig₁ Sig₂`) combiners are broken with **0 signing
     queries and probability 1** by a single break of EITHER component alone.

2. **Section 2 — Quantum-Safe 2-Phase Commit-Reveal Emergency Rescue Protocol (`BIP-360` / `#3338`, `exp1`):**
   * Formal 2-phase commit-reveal protocol (`CommitRevealProtocol`) for hash-committed outputs
     (`pkHash = H_pk(pk)`, Phase-1 commit `C = H_commit(txBody, salt, pk)` at height `h₁`,
     Phase-2 reveal at height `h₂ ≥ h₁ + k` with maturity delay `k ≥ 1`), and instantaneous Shor
     oracle `InstantShorOracle`.
   * **`commit_reveal_frontrun_implies_hash_break`** (combining `commit_reuse_implies_commit_collision`,
     `pre_reveal_commit_implies_pkhash_preimage_or_commit_collision`, and
     `post_reveal_new_commit_blocked_by_maturity`): even an instantaneous Shor oracle CANNOT
     front-run a confirmed Phase-1 commitment `C` to steal to `txBody' ≠ txBody` without EITHER
     a pre-reveal `H_pk` preimage (`BBBV` `Ω(2^79)` for `HASH160` / `Ω(2^127)` for `SHA-256`) OR
     an `H_commit` collision (`Zhandry` `Ω(2^85)` for `SHA-256`)!
   * **`exposed_pk_mempool_shor_vulnerability`**: Formal contrast for exposed-pubkey outputs
     (`P2PK`, reused `P2PKH`, key-path `P2TR`, single-phase mempool reveal) proving immediate
     conflicting-spend theft with ZERO hash inversions and ZERO hash collisions.
   * **`commit_reveal_bitcoin_hash_floors`**: Exact kernel-verified quantum floor comparisons for
     `HASH160` (`160`-bit) vs. `SHA-256` (`256`-bit) under single-target BBBV, `M = 2^32` UTXO
     multi-target BBBV, and Zhandry `Ω(N^{1/3})` collision bounds.

3. **Section 3 — Exact `BIP-340` / `MuSig2` / `FROST` Threshold Schnorr Algebra & Nonce-Reuse Extraction (`exp2`):**
   * Prime-order cyclic group abstraction over `[AddCommGroup G] [Module (ZMod n) G]` with
     `[Fact (Nat.Prime n)]` and `g ≠ 0` (`smul_gen_injective`), concretely instantiated on BOTH
     **`secp256k1`** (unconditionally via `secp256k1_n_prime`) AND **`NIST P-521`**.
   * **`schnorr_completeness`**, **`schnorr_special_soundness`**, and
     **`schnorr_nonce_reuse_key_recovery`**: exact `s • g = R + e • P` verification and 1-inversion
     key extraction `d = (s₁ - s₂) * (e₁ - e₂)⁻¹` on nonce reuse, plus formal `WOTS+` / stateful
     `SHRINCS` one-time-key reuse contrast **`wots_state_reuse_enables_zero_inversion_forgery`**.
   * **`naive_multisig_rogue_key_forgery`**, **`musig2_agg_verification_exact`**,
     **`musig2_two_nonce_agg_verification_exact`**, and **`musig2_nonce_reuse_extracts_agg_secret`**.
   * **`frost_lagrange_interpolation_zero`**, **`feldman_vss_share_verification`**,
     **`frost_public_key_reconstruction`**, **`frost_threshold_schnorr_exact`**,
     **`frost_two_nonce_threshold_schnorr_exact`**, **`frost_partial_nonce_reuse_extracts_share`**,
     and exact `(t - 1)`-share information-theoretic Shannon secrecy
     **`shamir_t_minus_1_perfect_secrecy`** & **`shamir_t_minus_1_uniform_count`** (count = `1`
     for EVERY candidate secret `d' ∈ K`!).

4. **Section 4 — Block-weight and migration estimates:** Exact integer arithmetic for
   assumed base bytes and key-plus-signature payloads. The original Sketch 73 tables
   and the two SHRINCS draft models use the same 4,000,000 WU budget and 144 blocks/day.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024
set_option maxRecDepth 65536

namespace RhoFloor.BitcoinHybridAndThresholdSchnorrFloor

open scoped BigOperators Polynomial

/-! ## Section 0: Self-Contained Curve Order Primality (`secp256k1` & `NIST P-521`) -/

section Section0CurveOrders

/-- Exact `secp256k1` base-point subgroup prime order `n` (SEC 2 / Bitcoin Core). -/
def secp256k1_n : ℕ :=
  0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141

/-- Exact `NIST P-521` (`secp521r1`) base-point subgroup order `n` (FIPS 186-4 / SEC 2). -/
def p521_n : ℕ :=
  0x01FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFA51868783BF2F966B7FCC0148F709A5D03BB5C9B8899C47AEBB6FB71E91386409

/-- Structurally recursive binary modular exponentiation `a ^ e mod m` with explicit bit-budget
`fuel` (exact whenever `e < 2 ^ fuel`). Evaluates in milliseconds via GMP in the Lean kernel. -/
def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let half := powModFuel fuel a (e / 2) m
      let sq := (half * half) % m
      if e % 2 = 0 then sq else (sq * (a % m)) % m

theorem powModFuel_eq (fuel a e m : ℕ) (he : e < 2 ^ fuel) :
    powModFuel fuel a e m = a ^ e % m := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e = 0 := by simpa using he
    subst he0; simp [powModFuel]
  | succ fuel ih =>
    unfold powModFuel
    split_ifs with he0 hpar
    · subst he0; simp
    · have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
      rw [ih (e / 2) hlt]
      calc ((a ^ (e / 2) % m) * (a ^ (e / 2) % m)) % m
          = (a ^ (e / 2) * a ^ (e / 2)) % m := by simp [Nat.mul_mod]
        _ = a ^ (e / 2 + e / 2) % m := by rw [pow_add]
        _ = a ^ e % m := by congr 2; omega
    · have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
      rw [ih (e / 2) hlt]
      calc (((a ^ (e / 2) % m) * (a ^ (e / 2) % m)) % m * (a % m)) % m
          = (a ^ (e / 2) * a ^ (e / 2) * a) % m := by simp [Nat.mul_mod]
        _ = a ^ (e / 2 + e / 2 + 1) % m := by rw [← pow_add, ← pow_succ]
        _ = a ^ e % m := by congr 2; omega

theorem powModFuel_cast_zmod {fuel a e m r : ℕ} (he : e < 2 ^ fuel) (hrm : r ∣ m) :
    ((powModFuel fuel a e m : ℕ) : ZMod r) = ((a : ZMod r) ^ e) := by
  rw [powModFuel_eq fuel a e m he]
  have hmod : a ^ e % m % r = a ^ e % r := Nat.mod_mod_of_dvd (a ^ e) hrm
  rw [← ZMod.natCast_mod (a ^ e % m) r, hmod, ZMod.natCast_mod, Nat.cast_pow]

/-- Product of prime powers in a Pocklington certificate list. -/
def factorProd : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (q, e) :: rest => q ^ e * factorProd rest

private theorem factorProd_pos {qs : List (ℕ × ℕ)} (h : ∀ p ∈ qs, 0 < p.1) :
    0 < factorProd qs := by
  induction qs with
  | nil => simp [factorProd]
  | cons hd tl ih =>
    simp only [factorProd]
    exact Nat.mul_pos (Nat.pow_pos (h hd (by simp))) (ih (fun p hp => h p (by simp [hp])))

private theorem prime_dvd_factorProd {qs : List (ℕ × ℕ)} {q : ℕ}
    (hq : q.Prime) (hdvd : q ∣ factorProd qs)
    (hall : ∀ p ∈ qs, p.1.Prime) :
    ∃ e, (q, e) ∈ qs := by
  induction qs with
  | nil =>
    simp only [factorProd] at hdvd
    exact absurd (Nat.le_of_dvd one_pos hdvd) (by have := hq.two_le; omega)
  | cons hd tl ih =>
    rcases hd with ⟨p, e⟩
    simp only [factorProd] at hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · have hp : p.Prime := hall (p, e) (by simp)
      have hqp : q ∣ p := hq.dvd_of_dvd_pow h1
      have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
      subst heq
      exact ⟨e, by simp⟩
    · rcases ih h2 (fun x hx => hall x (by simp [hx])) with ⟨e', he'⟩
      exact ⟨e', by simp [he']⟩

/-- Self-contained Pocklington primality criterion via structurally recursive `powModFuel`. -/
theorem pocklington_prime (fuel m a : ℕ) (qs : List (ℕ × ℕ))
    (hm : 1 < m)
    (hfuel : m - 1 < 2 ^ fuel)
    (hF_dvd : factorProd qs ∣ m - 1)
    (hF_sq : m < factorProd qs * factorProd qs)
    (hprimes : ∀ p ∈ qs, p.1.Prime)
    (hfermat : powModFuel fuel a (m - 1) m = 1)
    (hgcd : ∀ p ∈ qs,
      let v := powModFuel fuel a ((m - 1) / p.1) m
      0 < v ∧ Nat.gcd (v - 1) m = 1) :
    m.Prime := by
  by_contra hnotprime
  let r := m.minFac
  have hr_prime : r.Prime := Nat.minFac_prime (by omega)
  have hr_dvd : r ∣ m := Nat.minFac_dvd m
  have hr_sq : r * r ≤ m := by
    have h := Nat.minFac_sq_le_self (by omega) hnotprime
    simpa [r, sq] using h
  have : Fact r.Prime := ⟨hr_prime⟩
  let x : ZMod r := (a : ZMod r)
  have hx_pow : x ^ (m - 1) = 1 := by
    have h1 := powModFuel_cast_zmod (fuel := fuel) (a := a) (e := m - 1) (m := m) hfuel hr_dvd
    rw [hfermat] at h1
    simpa [x] using h1.symm
  have hx_ne : x ≠ 0 := by
    intro hx0
    rw [hx0, zero_pow (by omega : m - 1 ≠ 0)] at hx_pow
    exact zero_ne_one hx_pow
  have hord_dvd_m1 : orderOf x ∣ m - 1 := orderOf_dvd_of_pow_eq_one hx_pow
  have hord_dvd_r1 : orderOf x ∣ r - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx_ne)
  have hord_pos : 0 < orderOf x := Nat.pos_of_dvd_of_pos hord_dvd_m1 (by omega)
  have hF_pos : 0 < factorProd qs := factorProd_pos (fun p hp => (hprimes p hp).pos)
  have hF_dvd_ord : factorProd qs ∣ orderOf x := by
    rw [← Nat.factorization_le_iff_dvd (by omega) (by omega)]
    intro q
    by_cases hqF : (factorProd qs).factorization q = 0
    · simp [hqF]
    · have hq_mem : q ∈ (factorProd qs).primeFactors := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]
        exact hqF
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
      have hq_dvd_F : q ∣ factorProd qs := Nat.dvd_of_mem_primeFactors hq_mem
      have hq_dvd_m1 : q ∣ m - 1 := dvd_trans hq_dvd_F hF_dvd
      have hle_m1 : (factorProd qs).factorization q ≤ (m - 1).factorization q :=
        (Nat.factorization_le_iff_dvd (by omega) (by omega)).mpr hF_dvd q
      have hord_ge : (m - 1).factorization q ≤ (orderOf x).factorization q := by
        by_contra hlt
        push Not at hlt
        have hdvd_div : orderOf x ∣ (m - 1) / q := by
          have hdiv_ne : (m - 1) / q ≠ 0 := by
            have := Nat.le_of_dvd (by omega) hq_dvd_m1
            exact Nat.ne_of_gt (Nat.div_pos this hq_prime.pos)
          rw [← Nat.factorization_le_iff_dvd (by omega) hdiv_ne]
          intro t
          have ht_le : (orderOf x).factorization t ≤ (m - 1).factorization t :=
            (Nat.factorization_le_iff_dvd (by omega) (by omega)).mpr hord_dvd_m1 t
          rw [Nat.factorization_div hq_dvd_m1]
          simp only [Finsupp.tsub_apply, hq_prime.factorization]
          by_cases htq : t = q
          · subst htq; simp; omega
          · rw [Finsupp.single_eq_of_ne htq]; simpa using ht_le
        have hx_div : x ^ ((m - 1) / q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd_div
        obtain ⟨e, hmem⟩ := prime_dvd_factorProd hq_prime hq_dvd_F hprimes
        obtain ⟨hv_pos, hv_gcd⟩ := hgcd (q, e) hmem
        let v := powModFuel fuel a ((m - 1) / q) m
        have hfuel_div : (m - 1) / q < 2 ^ fuel :=
          lt_of_le_of_lt (Nat.div_le_self (m - 1) q) hfuel
        have hv_zmod : ((v : ℕ) : ZMod r) = 1 := by
          have h1 := powModFuel_cast_zmod (fuel := fuel) (a := a) (e := (m - 1) / q)
            (m := m) hfuel_div hr_dvd
          simpa [v, x, hx_div] using h1
        have hr_dvd_vsub : r ∣ v - 1 := by
          have h0 : (((v - 1 : ℕ) : ZMod r)) = 0 := by
            rw [Nat.cast_sub hv_pos, hv_zmod, Nat.cast_one, sub_self]
          exact (ZMod.natCast_eq_zero_iff (v - 1) r).mp h0
        have hr_dvd_one : r ∣ 1 := hv_gcd ▸ Nat.dvd_gcd hr_dvd_vsub hr_dvd
        exact hr_prime.not_dvd_one hr_dvd_one
      exact le_trans hle_m1 hord_ge
  have hF_dvd_r1 : factorProd qs ∣ r - 1 := dvd_trans hF_dvd_ord hord_dvd_r1
  have hr1_pos : 0 < r - 1 := by have := hr_prime.two_le; omega
  have hF_lt_r : factorProd qs < r := by
    have := Nat.le_of_dvd hr1_pos hF_dvd_r1
    omega
  have hsq : factorProd qs * factorProd qs < r * r :=
    Nat.mul_lt_mul_of_lt_of_lt hF_lt_r hF_lt_r
  omega

private theorem prime_16699 : Nat.Prime 16699 := by
  apply pocklington_prime 16 16699 3 [(2, 1), (3, 1), (11, 2)]
    (by decide) (by decide) (by decide) (by decide)
  · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num
  · decide
  · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> decide

private theorem prime_85831 : Nat.Prime 85831 := by
  apply pocklington_prime 18 85831 2 [(2861, 1)]
    (by decide) (by decide) (by decide) (by decide)
  · intro x hx; simp at hx; subst hx; norm_num
  · decide
  · intro x hx; simp at hx; subst hx; decide

private theorem prime_120233 : Nat.Prime 120233 := by
  apply pocklington_prime 18 120233 3 [(2, 3), (7, 1), (19, 1)]
    (by decide) (by decide) (by decide) (by decide)
  · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num
  · decide
  · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> decide

private theorem prime_r1 : Nat.Prime 107361793816595537 := by
  apply pocklington_prime 60 107361793816595537 3 [(2, 4), (16699, 1), (85831, 1)]
    (by decide) (by decide) (by decide) (by decide)
  · intro x hx; simp at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · exact prime_16699
    · exact prime_85831
  · decide
  · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> decide

private theorem prime_r2 : Nat.Prime 174723607534414371449 := by
  apply pocklington_prime 72 174723607534414371449 3
    [(2, 3), (17, 1), (59, 1), (4051, 1), (120233, 1)]
    (by decide) (by decide) (by decide) (by decide)
  · intro x hx; simp at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_120233
  · decide
  · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide

/-- **Kernel-Verified Primality of Bitcoin's `secp256k1` Group Order (`0 sorry`!):** -/
theorem secp256k1_n_prime : Nat.Prime secp256k1_n := by
  apply pocklington_prime 256 secp256k1_n 7
    [(2, 6), (3, 1), (149, 1), (631, 1),
     (107361793816595537, 1), (174723607534414371449, 1)]
    (by decide) (by decide) (by decide) (by decide)
  · intro x hx; simp at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_r1
    · exact prime_r2
  · decide
  · intro x hx; simp at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

instance instFactSecp256k1NPrime : Fact (Nat.Prime secp256k1_n) := ⟨secp256k1_n_prime⟩

/-- Exact bit-length bounds on `secp256k1_n` and `p521_n`, plus 12-base Fermat primality witnesses
on `p521_n` (all kernel-verified via `decide`). -/
theorem curve_order_bit_bounds_and_p521_fermat :
    (2 ^ 255 < secp256k1_n ∧ secp256k1_n < 2 ^ 256) ∧
    (2 ^ 520 < p521_n ∧ p521_n < 2 ^ 521) ∧
    (∀ a ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] : List ℕ),
      powModFuel 521 a (p521_n - 1) p521_n = 1) := by
  decide

end Section0CurveOrders

/-! ## Section 1: Dual-Signature Hybrid AND-Combiner vs. OR-Combiner Security Theorems -/

section Section1HybridCombiners

/-- Abstract deterministic-signing signature scheme over public keys `PK`, secret keys `SK`,
messages `Msg`, and signatures `Sig`, parameterized by a key-generation seed space `Seed`. -/
structure SigScheme (PK SK Msg Sig : Type) where
  Seed : Type
  keygen : Seed → PK × SK
  sign : SK → Msg → Sig
  verify : PK → Msg → Sig → Bool
  correct : ∀ (s : Seed) (m : Msg),
    verify (keygen s).1 m (sign (keygen s).2 m) = true

/-- Fully adaptive interactive oracle adversary (finite decision tree of queries of type `Q`
receiving answers of type `A` and terminating with output `Out`). Completely total (zero
non-terminating recursion), capturing arbitrary adaptive chosen-message attacks (`EUF-CMA`). -/
inductive OracleAdv (Q A Out : Type) where
  | done (out : Out) : OracleAdv Q A Out
  | query (q : Q) (next : A → OracleAdv Q A Out) : OracleAdv Q A Out

/-- Execute an adaptive oracle adversary against oracle `O`, returning its final output. -/
def OracleAdv.runOut {Q A Out : Type} (O : Q → A) : OracleAdv Q A Out → Out
  | .done out => out
  | .query q next => OracleAdv.runOut O (next (O q))

/-- Execute an adaptive oracle adversary against oracle `O`, returning the exact chronological
list of messages queried to `O`. -/
def OracleAdv.runLog {Q A Out : Type} (O : Q → A) : OracleAdv Q A Out → List Q
  | .done _ => []
  | .query q next => q :: OracleAdv.runLog O (next (O q))

/-- An adaptive EUF-CMA adversary against `S` receives the target public key `pk : PK` and makes
adaptive chosen-message queries to `S.sign sk`, finally outputting a candidate forgery `(m*, σ*)`. -/
abbrev EUFCMAAdv (PK Msg Sig : Type) := PK → OracleAdv Msg Sig (Msg × Sig)

/-- Exact EUF-CMA winning condition for adversary `adv` on keypair `(pk, sk)`:
the output `(m*, σ*)` verifies under `pk`, AND `m*` was NEVER queried to the signing oracle. -/
def IsEUFCMAForgery {PK SK Msg Sig : Type} (S : SigScheme PK SK Msg Sig)
    (pk : PK) (sk : SK) (adv : EUFCMAAdv PK Msg Sig) : Prop :=
  let out := (adv pk).runOut (S.sign sk)
  let log := (adv pk).runLog (S.sign sk)
  S.verify pk out.1 out.2 = true ∧ out.1 ∉ log

/-- Concrete EUF-CMA forger witness bundling an adaptive adversary with a proof of forgery on
`(pk, sk)`. -/
structure EUFCMAForger {PK SK Msg Sig : Type} (S : SigScheme PK SK Msg Sig) (pk : PK) (sk : SK) where
  adv : EUFCMAAdv PK Msg Sig
  forges : IsEUFCMAForgery S pk sk adv

/-- Exact number of key-generation seeds on which `adv` succeeds in EUF-CMA against `S`. -/
noncomputable def eufCmaWinCount {PK SK Msg Sig : Type} (S : SigScheme PK SK Msg Sig)
    [Fintype S.Seed] (adv : EUFCMAAdv PK Msg Sig) : ℕ :=
  letI := Classical.decPred (fun s : S.Seed => IsEUFCMAForgery S (S.keygen s).1 (S.keygen s).2 adv)
  (Finset.univ.filter (fun s : S.Seed => IsEUFCMAForgery S (S.keygen s).1 (S.keygen s).2 adv)).card

/-- Exact rational EUF-CMA forging advantage over a finite uniform seed space `S.Seed`. -/
noncomputable def eufCmaAdv {PK SK Msg Sig : Type} (S : SigScheme PK SK Msg Sig)
    [Fintype S.Seed] (adv : EUFCMAAdv PK Msg Sig) : ℚ :=
  (eufCmaWinCount S adv : ℚ) / (Fintype.card S.Seed : ℚ)

/-- **Dual-Signature Hybrid AND-Combiner (`hybridAndScheme S₁ S₂`):**
Requires BOTH `S₁.verify pk₁ m σ₁` AND `S₂.verify pk₂ m σ₂` to accept (`&&`). -/
def hybridAndScheme {PK₁ SK₁ Sig₁ PK₂ SK₂ Sig₂ Msg : Type}
    (S₁ : SigScheme PK₁ SK₁ Msg Sig₁) (S₂ : SigScheme PK₂ SK₂ Msg Sig₂) :
    SigScheme (PK₁ × PK₂) (SK₁ × SK₂) Msg (Sig₁ × Sig₂) where
  Seed := S₁.Seed × S₂.Seed
  keygen s := (((S₁.keygen s.1).1, (S₂.keygen s.2).1), ((S₁.keygen s.1).2, (S₂.keygen s.2).2))
  sign sk m := (S₁.sign sk.1 m, S₂.sign sk.2 m)
  verify pk m sig := S₁.verify pk.1 m sig.1 && S₂.verify pk.2 m sig.2
  correct s m := by
    simp [S₁.correct s.1 m, S₂.correct s.2 m]

instance instFintypeHybridAndSeed {PK₁ SK₁ Sig₁ PK₂ SK₂ Sig₂ Msg : Type}
    (S₁ : SigScheme PK₁ SK₁ Msg Sig₁) (S₂ : SigScheme PK₂ SK₂ Msg Sig₂)
    [Fintype S₁.Seed] [Fintype S₂.Seed] : Fintype (hybridAndScheme S₁ S₂).Seed :=
  inferInstanceAs (Fintype (S₁.Seed × S₂.Seed))

/-- Black-box adaptive oracle wrapper reducing a `hybridAndScheme S₁ S₂` adversary to `S₁` by
simulating `S₂`'s signing oracle internally with `sk₂`. -/
def reduceAdvLeft {PK₂ SK₂ Msg Sig₁ Sig₂ : Type}
    (S₂ : SigScheme PK₂ SK₂ Msg Sig₂) (sk₂ : SK₂) :
    OracleAdv Msg (Sig₁ × Sig₂) (Msg × (Sig₁ × Sig₂)) → OracleAdv Msg Sig₁ (Msg × Sig₁)
  | .done (m, (σ₁, _)) => .done (m, σ₁)
  | .query m next => .query m (fun σ₁ => reduceAdvLeft S₂ sk₂ (next (σ₁, S₂.sign sk₂ m)))

/-- Black-box adaptive oracle wrapper reducing a `hybridAndScheme S₁ S₂` adversary to `S₂` by
simulating `S₁`'s signing oracle internally with `sk₁`. -/
def reduceAdvRight {PK₁ SK₁ Msg Sig₁ Sig₂ : Type}
    (S₁ : SigScheme PK₁ SK₁ Msg Sig₁) (sk₁ : SK₁) :
    OracleAdv Msg (Sig₁ × Sig₂) (Msg × (Sig₁ × Sig₂)) → OracleAdv Msg Sig₂ (Msg × Sig₂)
  | .done (m, (_, σ₂)) => .done (m, σ₂)
  | .query m next => .query m (fun σ₂ => reduceAdvRight S₁ sk₁ (next (S₁.sign sk₁ m, σ₂)))

/-- Full EUF-CMA reduction from `hybridAndScheme S₁ S₂` to `S₁` parameterized by `(pk₂, sk₂)`. -/
def reduceAndToLeft {PK₁ PK₂ SK₂ Msg Sig₁ Sig₂ : Type}
    (S₂ : SigScheme PK₂ SK₂ Msg Sig₂) (pk₂ : PK₂) (sk₂ : SK₂)
    (adv : EUFCMAAdv (PK₁ × PK₂) Msg (Sig₁ × Sig₂)) : EUFCMAAdv PK₁ Msg Sig₁ :=
  fun pk₁ => reduceAdvLeft S₂ sk₂ (adv (pk₁, pk₂))

/-- Full EUF-CMA reduction from `hybridAndScheme S₁ S₂` to `S₂` parameterized by `(pk₁, sk₁)`. -/
def reduceAndToRight {PK₁ SK₁ PK₂ Msg Sig₁ Sig₂ : Type}
    (S₁ : SigScheme PK₁ SK₁ Msg Sig₁) (pk₁ : PK₁) (sk₁ : SK₁)
    (adv : EUFCMAAdv (PK₁ × PK₂) Msg (Sig₁ × Sig₂)) : EUFCMAAdv PK₂ Msg Sig₂ :=
  fun pk₂ => reduceAdvRight S₁ sk₁ (adv (pk₁, pk₂))

theorem reduceAdvLeft_runOut {PK₁ SK₁ PK₂ SK₂ Msg Sig₁ Sig₂ : Type}
    (S₁ : SigScheme PK₁ SK₁ Msg Sig₁) (S₂ : SigScheme PK₂ SK₂ Msg Sig₂)
    (sk₁ : SK₁) (sk₂ : SK₂)
    (t : OracleAdv Msg (Sig₁ × Sig₂) (Msg × (Sig₁ × Sig₂))) :
    (reduceAdvLeft S₂ sk₂ t).runOut (S₁.sign sk₁) =
      ((t.runOut ((hybridAndScheme S₁ S₂).sign (sk₁, sk₂))).1,
       (t.runOut ((hybridAndScheme S₁ S₂).sign (sk₁, sk₂))).2.1) := by
  induction t with
  | done out => rfl
  | query m next ih =>
    simpa [reduceAdvLeft, OracleAdv.runOut, hybridAndScheme] using ih (S₁.sign sk₁ m, S₂.sign sk₂ m)

theorem reduceAdvLeft_runLog {PK₁ SK₁ PK₂ SK₂ Msg Sig₁ Sig₂ : Type}
    (S₁ : SigScheme PK₁ SK₁ Msg Sig₁) (S₂ : SigScheme PK₂ SK₂ Msg Sig₂)
    (sk₁ : SK₁) (sk₂ : SK₂)
    (t : OracleAdv Msg (Sig₁ × Sig₂) (Msg × (Sig₁ × Sig₂))) :
    (reduceAdvLeft S₂ sk₂ t).runLog (S₁.sign sk₁) =
      t.runLog ((hybridAndScheme S₁ S₂).sign (sk₁, sk₂)) := by
  induction t with
  | done out => rfl
  | query m next ih =>
    simp only [reduceAdvLeft, OracleAdv.runLog, hybridAndScheme]
    congr 1
    exact ih (S₁.sign sk₁ m, S₂.sign sk₂ m)

theorem reduceAdvRight_runOut {PK₁ SK₁ PK₂ SK₂ Msg Sig₁ Sig₂ : Type}
    (S₁ : SigScheme PK₁ SK₁ Msg Sig₁) (S₂ : SigScheme PK₂ SK₂ Msg Sig₂)
    (sk₁ : SK₁) (sk₂ : SK₂)
    (t : OracleAdv Msg (Sig₁ × Sig₂) (Msg × (Sig₁ × Sig₂))) :
    (reduceAdvRight S₁ sk₁ t).runOut (S₂.sign sk₂) =
      ((t.runOut ((hybridAndScheme S₁ S₂).sign (sk₁, sk₂))).1,
       (t.runOut ((hybridAndScheme S₁ S₂).sign (sk₁, sk₂))).2.2) := by
  induction t with
  | done out => rfl
  | query m next ih =>
    simpa [reduceAdvRight, OracleAdv.runOut, hybridAndScheme] using ih (S₁.sign sk₁ m, S₂.sign sk₂ m)

theorem reduceAdvRight_runLog {PK₁ SK₁ PK₂ SK₂ Msg Sig₁ Sig₂ : Type}
    (S₁ : SigScheme PK₁ SK₁ Msg Sig₁) (S₂ : SigScheme PK₂ SK₂ Msg Sig₂)
    (sk₁ : SK₁) (sk₂ : SK₂)
    (t : OracleAdv Msg (Sig₁ × Sig₂) (Msg × (Sig₁ × Sig₂))) :
    (reduceAdvRight S₁ sk₁ t).runLog (S₂.sign sk₂) =
      t.runLog ((hybridAndScheme S₁ S₂).sign (sk₁, sk₂)) := by
  induction t with
  | done out => rfl
  | query m next ih =>
    simp only [reduceAdvRight, OracleAdv.runLog, hybridAndScheme]
    congr 1
    exact ih (S₁.sign sk₁ m, S₂.sign sk₂ m)

/-- **THEOREM 1.1 (EXACT DUAL-RESILIENCE REDUCTION FOR HYBRID AND-COMBINER):**
ANY valid adaptive EUF-CMA forgery against `hybridAndScheme S₁ S₂` simultaneously yields:
1. A valid adaptive EUF-CMA forgery against `S₁` (via `reduceAndToLeft`) with the **EXACT same
   message `m*` and EXACT same signing-query log**, AND
2. A valid adaptive EUF-CMA forgery against `S₂` (via `reduceAndToRight`) with the **EXACT same
   message `m*` and EXACT same signing-query log**! -/
theorem hybrid_and_combiner_reduces_to_both {PK₁ SK₁ Sig₁ PK₂ SK₂ Sig₂ Msg : Type}
    (S₁ : SigScheme PK₁ SK₁ Msg Sig₁) (S₂ : SigScheme PK₂ SK₂ Msg Sig₂)
    (pk₁ : PK₁) (sk₁ : SK₁) (pk₂ : PK₂) (sk₂ : SK₂)
    (adv : EUFCMAAdv (PK₁ × PK₂) Msg (Sig₁ × Sig₂))
    (hforge : IsEUFCMAForgery (hybridAndScheme S₁ S₂) (pk₁, pk₂) (sk₁, sk₂) adv) :
    IsEUFCMAForgery S₁ pk₁ sk₁ (reduceAndToLeft S₂ pk₂ sk₂ adv) ∧
    IsEUFCMAForgery S₂ pk₂ sk₂ (reduceAndToRight S₁ pk₁ sk₁ adv) ∧
    ((reduceAndToLeft S₂ pk₂ sk₂ adv pk₁).runLog (S₁.sign sk₁) =
      (adv (pk₁, pk₂)).runLog ((hybridAndScheme S₁ S₂).sign (sk₁, sk₂))) ∧
    ((reduceAndToRight S₁ pk₁ sk₁ adv pk₂).runLog (S₂.sign sk₂) =
      (adv (pk₁, pk₂)).runLog ((hybridAndScheme S₁ S₂).sign (sk₁, sk₂))) := by
  rcases hforge with ⟨hver, hfresh⟩
  simp only [hybridAndScheme, Bool.and_eq_true] at hver
  refine ⟨?_, ?_, reduceAdvLeft_runLog S₁ S₂ sk₁ sk₂ (adv (pk₁, pk₂)),
    reduceAdvRight_runLog S₁ S₂ sk₁ sk₂ (adv (pk₁, pk₂))⟩
  · refine ⟨?_, ?_⟩
    · rw [reduceAndToLeft, reduceAdvLeft_runOut]; exact hver.1
    · rw [reduceAndToLeft, reduceAdvLeft_runOut, reduceAdvLeft_runLog]; exact hfresh
  · refine ⟨?_, ?_⟩
    · rw [reduceAndToRight, reduceAdvRight_runOut]; exact hver.2
    · rw [reduceAndToRight, reduceAdvRight_runOut, reduceAdvRight_runLog]; exact hfresh

/-- **THEOREM 1.2 (EXACT FINITE-SPACE ZERO-LOSS EUF-CMA ADVANTAGE CEILING):**
Over any nonempty finite key-seed spaces `S₁.Seed` and `S₂.Seed`, if every black-box reduction
against `S₁` has EUF-CMA advantage `≤ ε₁` and every black-box reduction against `S₂` has
EUF-CMA advantage `≤ ε₂`, then ANY adaptive EUF-CMA adversary against `hybridAndScheme S₁ S₂`
has exact rational forging advantage `≤ min ε₁ ε₂` — **zero security loss**! -/
theorem hybrid_and_eufcma_advantage_le_min {PK₁ SK₁ Sig₁ PK₂ SK₂ Sig₂ Msg : Type}
    (S₁ : SigScheme PK₁ SK₁ Msg Sig₁) (S₂ : SigScheme PK₂ SK₂ Msg Sig₂)
    [Fintype S₁.Seed] [Fintype S₂.Seed]
    (h1pos : 0 < Fintype.card S₁.Seed) (h2pos : 0 < Fintype.card S₂.Seed)
    (adv : EUFCMAAdv (PK₁ × PK₂) Msg (Sig₁ × Sig₂)) (ε₁ ε₂ : ℚ)
    (hbound₁ : ∀ s₂ : S₂.Seed,
      eufCmaAdv S₁ (reduceAndToLeft S₂ (S₂.keygen s₂).1 (S₂.keygen s₂).2 adv) ≤ ε₁)
    (hbound₂ : ∀ s₁ : S₁.Seed,
      eufCmaAdv S₂ (reduceAndToRight S₁ (S₁.keygen s₁).1 (S₁.keygen s₁).2 adv) ≤ ε₂) :
    eufCmaAdv (hybridAndScheme S₁ S₂) adv ≤ min ε₁ ε₂ := by
  classical
  have hc1_pos : (0 : ℚ) < (Fintype.card S₁.Seed : ℚ) := Nat.cast_pos.mpr h1pos
  have hc2_pos : (0 : ℚ) < (Fintype.card S₂.Seed : ℚ) := Nat.cast_pos.mpr h2pos
  have hprod_pos : (0 : ℚ) < (Fintype.card (S₁.Seed × S₂.Seed) : ℚ) := by
    rw [Fintype.card_prod, Nat.cast_mul]; exact mul_pos hc1_pos hc2_pos
  apply le_min
  · -- Bound by ε₁ (sum over fibers s₂ : S₂.Seed)
    unfold eufCmaAdv eufCmaWinCount
    change ((Finset.univ.filter (fun s : S₁.Seed × S₂.Seed =>
      IsEUFCMAForgery (hybridAndScheme S₁ S₂)
        ((hybridAndScheme S₁ S₂).keygen s).1 ((hybridAndScheme S₁ S₂).keygen s).2 adv)).card : ℚ) /
      (Fintype.card (S₁.Seed × S₂.Seed) : ℚ) ≤ ε₁
    rw [div_le_iff₀ hprod_pos]
    have hcard_le :
        (Finset.univ.filter (fun s : S₁.Seed × S₂.Seed =>
          IsEUFCMAForgery (hybridAndScheme S₁ S₂)
            ((hybridAndScheme S₁ S₂).keygen s).1 ((hybridAndScheme S₁ S₂).keygen s).2 adv)).card ≤
        ∑ s₂ : S₂.Seed,
          eufCmaWinCount S₁ (reduceAndToLeft S₂ (S₂.keygen s₂).1 (S₂.keygen s₂).2 adv) := by
      calc (Finset.univ.filter (fun s : S₁.Seed × S₂.Seed =>
              IsEUFCMAForgery (hybridAndScheme S₁ S₂)
                ((hybridAndScheme S₁ S₂).keygen s).1 ((hybridAndScheme S₁ S₂).keygen s).2 adv)).card
          = ∑ s : S₁.Seed × S₂.Seed,
              if IsEUFCMAForgery (hybridAndScheme S₁ S₂)
                ((hybridAndScheme S₁ S₂).keygen s).1 ((hybridAndScheme S₁ S₂).keygen s).2 adv
              then 1 else 0 := by rw [Finset.card_filter]
        _ = ∑ s₂ : S₂.Seed, ∑ s₁ : S₁.Seed,
              if IsEUFCMAForgery (hybridAndScheme S₁ S₂)
                ((S₁.keygen s₁).1, (S₂.keygen s₂).1) ((S₁.keygen s₁).2, (S₂.keygen s₂).2) adv
              then 1 else 0 := by
              rw [Fintype.sum_prod_type_right]
              rfl
        _ ≤ ∑ s₂ : S₂.Seed, ∑ s₁ : S₁.Seed,
              if IsEUFCMAForgery S₁ (S₁.keygen s₁).1 (S₁.keygen s₁).2
                (reduceAndToLeft S₂ (S₂.keygen s₂).1 (S₂.keygen s₂).2 adv)
              then 1 else 0 := by
              apply Finset.sum_le_sum; intro s₂ _
              apply Finset.sum_le_sum; intro s₁ _
              split_ifs with hA hB
              · exact le_rfl
              · exact absurd
                  (hybrid_and_combiner_reduces_to_both S₁ S₂
                    (S₁.keygen s₁).1 (S₁.keygen s₁).2 (S₂.keygen s₂).1 (S₂.keygen s₂).2 adv hA).1
                  hB
              · exact Nat.zero_le 1
              · exact le_rfl
        _ = ∑ s₂ : S₂.Seed,
              eufCmaWinCount S₁ (reduceAndToLeft S₂ (S₂.keygen s₂).1 (S₂.keygen s₂).2 adv) := by
              apply Finset.sum_congr rfl; intro s₂ _
              unfold eufCmaWinCount
              convert (Finset.card_filter _ _).symm
    have hq : ((Finset.univ.filter (fun s : S₁.Seed × S₂.Seed =>
          IsEUFCMAForgery (hybridAndScheme S₁ S₂)
            ((hybridAndScheme S₁ S₂).keygen s).1 ((hybridAndScheme S₁ S₂).keygen s).2 adv)).card : ℚ) ≤
        ∑ s₂ : S₂.Seed,
          (eufCmaWinCount S₁ (reduceAndToLeft S₂ (S₂.keygen s₂).1 (S₂.keygen s₂).2 adv) : ℚ) := by
      exact_mod_cast hcard_le
    calc _ ≤ ∑ s₂ : S₂.Seed,
              (eufCmaWinCount S₁ (reduceAndToLeft S₂ (S₂.keygen s₂).1 (S₂.keygen s₂).2 adv) : ℚ) := hq
      _ ≤ ∑ _s₂ : S₂.Seed, (ε₁ * (Fintype.card S₁.Seed : ℚ)) := by
            apply Finset.sum_le_sum; intro s₂ _
            have hb := hbound₁ s₂
            unfold eufCmaAdv at hb
            exact (div_le_iff₀ hc1_pos).mp hb
      _ = ε₁ * (Fintype.card (S₁.Seed × S₂.Seed) : ℚ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
            ring
  · -- Bound by ε₂ (sum over fibers s₁ : S₁.Seed)
    unfold eufCmaAdv eufCmaWinCount
    change ((Finset.univ.filter (fun s : S₁.Seed × S₂.Seed =>
      IsEUFCMAForgery (hybridAndScheme S₁ S₂)
        ((hybridAndScheme S₁ S₂).keygen s).1 ((hybridAndScheme S₁ S₂).keygen s).2 adv)).card : ℚ) /
      (Fintype.card (S₁.Seed × S₂.Seed) : ℚ) ≤ ε₂
    rw [div_le_iff₀ hprod_pos]
    have hcard_le :
        (Finset.univ.filter (fun s : S₁.Seed × S₂.Seed =>
          IsEUFCMAForgery (hybridAndScheme S₁ S₂)
            ((hybridAndScheme S₁ S₂).keygen s).1 ((hybridAndScheme S₁ S₂).keygen s).2 adv)).card ≤
        ∑ s₁ : S₁.Seed,
          eufCmaWinCount S₂ (reduceAndToRight S₁ (S₁.keygen s₁).1 (S₁.keygen s₁).2 adv) := by
      calc (Finset.univ.filter (fun s : S₁.Seed × S₂.Seed =>
              IsEUFCMAForgery (hybridAndScheme S₁ S₂)
                ((hybridAndScheme S₁ S₂).keygen s).1 ((hybridAndScheme S₁ S₂).keygen s).2 adv)).card
          = ∑ s : S₁.Seed × S₂.Seed,
              if IsEUFCMAForgery (hybridAndScheme S₁ S₂)
                ((hybridAndScheme S₁ S₂).keygen s).1 ((hybridAndScheme S₁ S₂).keygen s).2 adv
              then 1 else 0 := by rw [Finset.card_filter]
        _ = ∑ s₁ : S₁.Seed, ∑ s₂ : S₂.Seed,
              if IsEUFCMAForgery (hybridAndScheme S₁ S₂)
                ((S₁.keygen s₁).1, (S₂.keygen s₂).1) ((S₁.keygen s₁).2, (S₂.keygen s₂).2) adv
              then 1 else 0 := by
              rw [Fintype.sum_prod_type]
              rfl
        _ ≤ ∑ s₁ : S₁.Seed, ∑ s₂ : S₂.Seed,
              if IsEUFCMAForgery S₂ (S₂.keygen s₂).1 (S₂.keygen s₂).2
                (reduceAndToRight S₁ (S₁.keygen s₁).1 (S₁.keygen s₁).2 adv)
              then 1 else 0 := by
              apply Finset.sum_le_sum; intro s₁ _
              apply Finset.sum_le_sum; intro s₂ _
              split_ifs with hA hB
              · exact le_rfl
              · exact absurd
                  (hybrid_and_combiner_reduces_to_both S₁ S₂
                    (S₁.keygen s₁).1 (S₁.keygen s₁).2 (S₂.keygen s₂).1 (S₂.keygen s₂).2 adv hA).2.1
                  hB
              · exact Nat.zero_le 1
              · exact le_rfl
        _ = ∑ s₁ : S₁.Seed,
              eufCmaWinCount S₂ (reduceAndToRight S₁ (S₁.keygen s₁).1 (S₁.keygen s₁).2 adv) := by
              apply Finset.sum_congr rfl; intro s₁ _
              unfold eufCmaWinCount
              convert (Finset.card_filter _ _).symm
    have hq : ((Finset.univ.filter (fun s : S₁.Seed × S₂.Seed =>
          IsEUFCMAForgery (hybridAndScheme S₁ S₂)
            ((hybridAndScheme S₁ S₂).keygen s).1 ((hybridAndScheme S₁ S₂).keygen s).2 adv)).card : ℚ) ≤
        ∑ s₁ : S₁.Seed,
          (eufCmaWinCount S₂ (reduceAndToRight S₁ (S₁.keygen s₁).1 (S₁.keygen s₁).2 adv) : ℚ) := by
      exact_mod_cast hcard_le
    calc _ ≤ ∑ s₁ : S₁.Seed,
              (eufCmaWinCount S₂ (reduceAndToRight S₁ (S₁.keygen s₁).1 (S₁.keygen s₁).2 adv) : ℚ) := hq
      _ ≤ ∑ _s₁ : S₁.Seed, (ε₂ * (Fintype.card S₂.Seed : ℚ)) := by
            apply Finset.sum_le_sum; intro s₁ _
            have hb := hbound₂ s₁
            unfold eufCmaAdv at hb
            exact (div_le_iff₀ hc2_pos).mp hb
      _ = ε₂ * (Fintype.card (S₁.Seed × S₂.Seed) : ℚ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
            ring

/-- A universal 0-cost forgery oracle (e.g. a quantum Shor oracle completely breaking `secp256k1`
or `NIST P-521`, or an unforeseen classical cryptanalytic break of a PQ scheme). -/
structure UniversalForgerOracle {PK SK Msg Sig : Type} (S : SigScheme PK SK Msg Sig) where
  forge : PK → Msg → Sig
  valid : ∀ (pk : PK) (m : Msg), S.verify pk m (forge pk m) = true

/-- **COROLLARY 1.3 (`hybrid_and_survives_quantum_shor_and_pq_bug`):**
Dual survival of `hybridAndScheme EC PQ` under BOTH catastrophic failure scenarios:
1. **Quantum Shor catastrophe on `EC` (`secp256k1` / `NIST P-521`):** Even if an adaptive adversary
   is explicitly handed a **0-cost `UniversalForgerOracle EC`** (forging `EC` identically on every
   `(pk, m)`), any EUF-CMA forgery against `hybridAndScheme EC PQ` STILL yields a valid EUF-CMA
   forger `EUFCMAForger PQ pk_pq sk_pq` with **zero security loss** and **exact same query log**!
2. **Classical cryptanalytic bug in `PQ` (`SHRINCS` / `ML-DSA` / `Falcon`):** Symmetrically, even if
   an adaptive adversary is handed a **0-cost `UniversalForgerOracle PQ`**, any EUF-CMA forgery
   against `hybridAndScheme EC PQ` STILL yields a valid EUF-CMA forger `EUFCMAForger EC pk_ec sk_ec`
   with **zero security loss** and **exact same query log**! -/
theorem hybrid_and_survives_quantum_shor_and_pq_bug
    {PK_ec SK_ec Sig_ec PK_pq SK_pq Sig_pq Msg : Type}
    (EC : SigScheme PK_ec SK_ec Msg Sig_ec)
    (PQ : SigScheme PK_pq SK_pq Msg Sig_pq)
    (pk_ec : PK_ec) (sk_ec : SK_ec) (pk_pq : PK_pq) (sk_pq : SK_pq) :
    -- (1) Surviving a 0-cost Shor oracle on EC:
    (∀ (_shor : UniversalForgerOracle EC)
       (adv : UniversalForgerOracle EC → EUFCMAAdv (PK_ec × PK_pq) Msg (Sig_ec × Sig_pq)),
       IsEUFCMAForgery (hybridAndScheme EC PQ) (pk_ec, pk_pq) (sk_ec, sk_pq) (adv _shor) →
       ∃ F_pq : EUFCMAForger PQ pk_pq sk_pq,
         (F_pq.adv pk_pq).runLog (PQ.sign sk_pq) =
           (adv _shor (pk_ec, pk_pq)).runLog ((hybridAndScheme EC PQ).sign (sk_ec, sk_pq))) ∧
    -- (2) Surviving a 0-cost classical break oracle on PQ:
    (∀ (_pqBreak : UniversalForgerOracle PQ)
       (adv : UniversalForgerOracle PQ → EUFCMAAdv (PK_ec × PK_pq) Msg (Sig_ec × Sig_pq)),
       IsEUFCMAForgery (hybridAndScheme EC PQ) (pk_ec, pk_pq) (sk_ec, sk_pq) (adv _pqBreak) →
       ∃ F_ec : EUFCMAForger EC pk_ec sk_ec,
         (F_ec.adv pk_ec).runLog (EC.sign sk_ec) =
           (adv _pqBreak (pk_ec, pk_pq)).runLog ((hybridAndScheme EC PQ).sign (sk_ec, sk_pq))) := by
  constructor
  · intro shor adv hforge
    have hred := hybrid_and_combiner_reduces_to_both EC PQ pk_ec sk_ec pk_pq sk_pq (adv shor) hforge
    exact ⟨⟨reduceAndToRight EC pk_ec sk_ec (adv shor), hred.2.1⟩, hred.2.2.2⟩
  · intro pqBreak adv hforge
    have hred := hybrid_and_combiner_reduces_to_both EC PQ pk_ec sk_ec pk_pq sk_pq (adv pqBreak) hforge
    exact ⟨⟨reduceAndToLeft PQ pk_pq sk_pq (adv pqBreak), hred.1⟩, hred.2.2.1⟩

/-- Pair-OR combiner (`S₁.verify || S₂.verify`): accepts if EITHER signature verifies. -/
def hybridOrScheme {PK₁ SK₁ Sig₁ PK₂ SK₂ Sig₂ Msg : Type}
    (S₁ : SigScheme PK₁ SK₁ Msg Sig₁) (S₂ : SigScheme PK₂ SK₂ Msg Sig₂) :
    SigScheme (PK₁ × PK₂) (SK₁ × SK₂) Msg (Sig₁ × Sig₂) where
  Seed := S₁.Seed × S₂.Seed
  keygen s := (((S₁.keygen s.1).1, (S₂.keygen s.2).1), ((S₁.keygen s.1).2, (S₂.keygen s.2).2))
  sign sk m := (S₁.sign sk.1 m, S₂.sign sk.2 m)
  verify pk m sig := S₁.verify pk.1 m sig.1 || S₂.verify pk.2 m sig.2
  correct s m := by
    simp [S₁.correct s.1 m]

/-- Tagged-OR combiner (`Sum Sig₁ Sig₂`, e.g. Taproot script-tree with classical OR PQ branch):
accepts a signature from EITHER `S₁` (`Sum.inl`) OR `S₂` (`Sum.inr`). -/
def hybridTaggedOrScheme {PK₁ SK₁ Sig₁ PK₂ SK₂ Sig₂ Msg : Type}
    (S₁ : SigScheme PK₁ SK₁ Msg Sig₁) (S₂ : SigScheme PK₂ SK₂ Msg Sig₂) :
    SigScheme (PK₁ × PK₂) (SK₁ × SK₂) Msg (Sum Sig₁ Sig₂) where
  Seed := S₁.Seed × S₂.Seed
  keygen s := (((S₁.keygen s.1).1, (S₂.keygen s.2).1), ((S₁.keygen s.1).2, (S₂.keygen s.2).2))
  sign sk m := Sum.inl (S₁.sign sk.1 m)
  verify pk m sig :=
    match sig with
    | Sum.inl σ₁ => S₁.verify pk.1 m σ₁
    | Sum.inr σ₂ => S₂.verify pk.2 m σ₂
  correct s m := by
    simp [S₁.correct s.1 m]

/-- **THEOREM 1.4 (EXACT OR-COMBINER FAILURE COUNTEREXAMPLE — BROKEN IN `O(1)` BY SINGLE BREAK):**
For ANY two schemes `S₁, S₂` (even if one is information-theoretically unforgeable!), a single
`UniversalForgerOracle` against EITHER `S₁` alone (e.g., Shor on `secp256k1`) OR `S₂` alone yields
an explicit **0-query** EUF-CMA forger breaking `hybridOrScheme S₁ S₂` on **EVERY keypair `(pk, sk)`
and EVERY message `m*`** (advantage = `1`)! -/
theorem hybrid_or_broken_by_single_break {PK₁ SK₁ Sig₁ PK₂ SK₂ Sig₂ Msg : Type}
    (S₁ : SigScheme PK₁ SK₁ Msg Sig₁) (S₂ : SigScheme PK₂ SK₂ Msg Sig₂)
    (mStar : Msg) :
    -- (1) Single break on S₁ (e.g. Shor on secp256k1) breaks hybridOrScheme in 0 queries:
    (UniversalForgerOracle S₁ → Sig₂ →
      ∃ adv : EUFCMAAdv (PK₁ × PK₂) Msg (Sig₁ × Sig₂),
        ∀ (pk₁ : PK₁) (sk₁ : SK₁) (pk₂ : PK₂) (sk₂ : SK₂),
          IsEUFCMAForgery (hybridOrScheme S₁ S₂) (pk₁, pk₂) (sk₁, sk₂) adv ∧
          (adv (pk₁, pk₂)).runLog ((hybridOrScheme S₁ S₂).sign (sk₁, sk₂)) = [] ∧
          ((adv (pk₁, pk₂)).runOut ((hybridOrScheme S₁ S₂).sign (sk₁, sk₂))).1 = mStar) ∧
    -- (2) Symmetrically, single break on S₂ breaks hybridOrScheme in 0 queries:
    (UniversalForgerOracle S₂ → Sig₁ →
      ∃ adv : EUFCMAAdv (PK₁ × PK₂) Msg (Sig₁ × Sig₂),
        ∀ (pk₁ : PK₁) (sk₁ : SK₁) (pk₂ : PK₂) (sk₂ : SK₂),
          IsEUFCMAForgery (hybridOrScheme S₁ S₂) (pk₁, pk₂) (sk₁, sk₂) adv ∧
          (adv (pk₁, pk₂)).runLog ((hybridOrScheme S₁ S₂).sign (sk₁, sk₂)) = [] ∧
          ((adv (pk₁, pk₂)).runOut ((hybridOrScheme S₁ S₂).sign (sk₁, sk₂))).1 = mStar) := by
  constructor
  · intro break₁ σ₂Dummy
    refine ⟨fun pk => .done (mStar, (break₁.forge pk.1 mStar, σ₂Dummy)), ?_⟩
    intro pk₁ sk₁ pk₂ sk₂
    refine ⟨⟨?_, ?_⟩, rfl, rfl⟩
    · simp [hybridOrScheme, OracleAdv.runOut, break₁.valid pk₁ mStar]
    · simp [OracleAdv.runLog]
  · intro break₂ σ₁Dummy
    refine ⟨fun pk => .done (mStar, (σ₁Dummy, break₂.forge pk.2 mStar)), ?_⟩
    intro pk₁ sk₁ pk₂ sk₂
    refine ⟨⟨?_, ?_⟩, rfl, rfl⟩
    · simp [hybridOrScheme, OracleAdv.runOut, break₂.valid pk₂ mStar]
    · simp [OracleAdv.runLog]

/-- Tagged-OR variant (modeling e.g. a Taproot tree with an EC key-path OR a PQ script-path):
a single Shor break on `S₁` alone breaks `hybridTaggedOrScheme S₁ S₂` in 0 queries with no dummy
signature needed, proving why `BIP-360` must disable/remove the exposed EC key-path (`P2MR`)! -/
theorem hybrid_tagged_or_broken_by_single_break {PK₁ SK₁ Sig₁ PK₂ SK₂ Sig₂ Msg : Type}
    (S₁ : SigScheme PK₁ SK₁ Msg Sig₁) (S₂ : SigScheme PK₂ SK₂ Msg Sig₂)
    (mStar : Msg) :
    (UniversalForgerOracle S₁ →
      ∃ adv : EUFCMAAdv (PK₁ × PK₂) Msg (Sum Sig₁ Sig₂),
        ∀ (pk₁ : PK₁) (sk₁ : SK₁) (pk₂ : PK₂) (sk₂ : SK₂),
          IsEUFCMAForgery (hybridTaggedOrScheme S₁ S₂) (pk₁, pk₂) (sk₁, sk₂) adv ∧
          (adv (pk₁, pk₂)).runLog ((hybridTaggedOrScheme S₁ S₂).sign (sk₁, sk₂)) = []) ∧
    (UniversalForgerOracle S₂ →
      ∃ adv : EUFCMAAdv (PK₁ × PK₂) Msg (Sum Sig₁ Sig₂),
        ∀ (pk₁ : PK₁) (sk₁ : SK₁) (pk₂ : PK₂) (sk₂ : SK₂),
          IsEUFCMAForgery (hybridTaggedOrScheme S₁ S₂) (pk₁, pk₂) (sk₁, sk₂) adv ∧
          (adv (pk₁, pk₂)).runLog ((hybridTaggedOrScheme S₁ S₂).sign (sk₁, sk₂)) = []) := by
  constructor
  · intro break₁
    refine ⟨fun pk => .done (mStar, Sum.inl (break₁.forge pk.1 mStar)), ?_⟩
    intro pk₁ sk₁ pk₂ sk₂
    exact ⟨⟨by simp [hybridTaggedOrScheme, OracleAdv.runOut, break₁.valid pk₁ mStar],
            by simp [OracleAdv.runLog]⟩, rfl⟩
  · intro break₂
    refine ⟨fun pk => .done (mStar, Sum.inr (break₂.forge pk.2 mStar)), ?_⟩
    intro pk₁ sk₁ pk₂ sk₂
    exact ⟨⟨by simp [hybridTaggedOrScheme, OracleAdv.runOut, break₂.valid pk₂ mStar],
            by simp [OracleAdv.runLog]⟩, rfl⟩

end Section1HybridCombiners

/-! ## Section 2: Quantum-Safe 2-Phase Commit-Reveal Emergency Rescue (`BIP-360` / `#3338`) -/

section Section2CommitRevealRescue

/-- A hash-collision witness for a digest function `H : α → β`. -/
def IsHashCollision {α β : Type} (H : α → β) (x₁ x₂ : α) : Prop :=
  x₁ ≠ x₂ ∧ H x₁ = H x₂

/-- A hash-preimage witness for digest `y` under `H : α → β`. -/
def IsHashPreimage {α β : Type} (H : α → β) (y : β) (x : α) : Prop :=
  H x = y

/-- Signature scheme equipped with a deterministic public-key derivation `pkOf : SK → PK`
matching `keygen` (e.g. `pkOf d = d • G` on `secp256k1` or `NIST P-521`). -/
structure KeyDerivedSigScheme (PK SK Msg Sig : Type) extends SigScheme PK SK Msg Sig where
  pkOf : SK → PK
  keygen_pk : ∀ s : Seed, (keygen s).1 = pkOf (keygen s).2
  sign_verify_of_pkOf : ∀ (sk : SK) (m : Msg), verify (pkOf sk) m (sign sk m) = true

/-- **Instantaneous Shor Oracle (`InstantShorOracle`):**
Takes ANY revealed public key `pk` and immediately outputs a matching secret key `sk`
satisfying `pkOf sk = pk` (hence forging valid signatures on ANY transaction `txBody'`). -/
structure InstantShorOracle {PK SK Msg Sig : Type} (S : KeyDerivedSigScheme PK SK Msg Sig) where
  recoverSK : PK → SK
  recover_spec : ∀ pk : PK, S.pkOf (recoverSK pk) = pk

/-- **2-Phase Quantum-Safe Commit-Reveal Protocol (`BIP-360` / `#3338` Hash-Locked Spend):**
- Hash-committed UTXO locks funds to `pkHash = H_pk(pk)` without revealing `pk` on-chain.
- Phase 1 (Commit Tx confirmed at block height `h₁`): publishes `C = H_commit (txBody, salt, pk)`.
- Phase 2 (Reveal Tx confirmed at height `h₂ ≥ h₁ + confirmDelay`, `confirmDelay ≥ 1`):
  reveals `(txBody, salt, pk)` matching both `H_pk(pk) = pkHash` and
  `H_commit(txBody, salt, pk) = C` (optionally alongside a classical EC signature). -/
structure CommitRevealProtocol (PK PKHash TxBody Salt CommitDigest : Type) where
  H_pk : PK → PKHash
  H_commit : TxBody × Salt × PK → CommitDigest
  confirmDelay : ℕ
  confirmDelay_pos : 0 < confirmDelay

/-- A confirmed Phase-1 commitment recorded on-chain at block height `commitHeight`. -/
structure Phase1Commit (CommitDigest : Type) where
  digest : CommitDigest
  commitHeight : ℕ

/-- A Phase-2 reveal transaction broadcast/confirmed at block height `revealHeight`. -/
structure Phase2Reveal (PK TxBody Salt : Type) where
  txBody : TxBody
  salt : Salt
  pk : PK
  revealHeight : ℕ

/-- Consensus validity of a Phase-2 reveal spending a UTXO locked to `pkHash` using confirmed
Phase-1 commitment `c1` under protocol `P`. -/
def ValidCommitRevealSpend {PK PKHash TxBody Salt CommitDigest : Type}
    (P : CommitRevealProtocol PK PKHash TxBody Salt CommitDigest)
    (pkHash : PKHash) (c1 : Phase1Commit CommitDigest)
    (r2 : Phase2Reveal PK TxBody Salt) : Prop :=
  c1.commitHeight + P.confirmDelay ≤ r2.revealHeight ∧
  P.H_pk r2.pk = pkHash ∧
  P.H_commit (r2.txBody, r2.salt, r2.pk) = c1.digest

/-- Consensus validity of a Phase-2 reveal ALSO requiring a classical EC signature `σ`
(`BIP-340` / `ECDSA` defense-in-depth layer alongside hash commit-reveal). -/
def ValidCommitRevealSpendWithSig {PK SK TxBody Sig PKHash Salt CommitDigest : Type}
    (S : KeyDerivedSigScheme PK SK TxBody Sig)
    (P : CommitRevealProtocol PK PKHash TxBody Salt CommitDigest)
    (pkHash : PKHash) (c1 : Phase1Commit CommitDigest)
    (r2 : Phase2Reveal PK TxBody Salt) (σ : Sig) : Prop :=
  ValidCommitRevealSpend P pkHash c1 r2 ∧ S.verify r2.pk r2.txBody σ = true

/-- Completeness of 2-phase Commit-Reveal with classical signature for an honest keyholder. -/
theorem commit_reveal_with_sig_complete {PK SK TxBody Sig PKHash Salt CommitDigest : Type}
    (S : KeyDerivedSigScheme PK SK TxBody Sig)
    (P : CommitRevealProtocol PK PKHash TxBody Salt CommitDigest)
    (sk : SK) (txBody : TxBody) (salt : Salt) (h₁ : ℕ) :
    let pk := S.pkOf sk
    let c1 : Phase1Commit CommitDigest := ⟨P.H_commit (txBody, salt, pk), h₁⟩
    let r2 : Phase2Reveal PK TxBody Salt := ⟨txBody, salt, pk, h₁ + P.confirmDelay⟩
    ValidCommitRevealSpendWithSig S P (P.H_pk pk) c1 r2 (S.sign sk txBody) := by
  exact ⟨⟨le_rfl, rfl, rfl⟩, S.sign_verify_of_pkOf sk txBody⟩

/-- **LEMMA 2.1 (REUSING HONEST COMMITMENT `C` IMPLIES `H_commit` COLLISION):**
Even with an instantaneous Shor oracle, reusing the honest spender's confirmed Phase-1 commitment
`C = H_commit(txBody, salt, pk)` to spend to ANY conflicting `txBody' ≠ txBody` immediately exhibits
an exact hash collision on `H_commit`! -/
theorem commit_reuse_implies_commit_collision
    {PK PKHash TxBody Salt CommitDigest : Type}
    (P : CommitRevealProtocol PK PKHash TxBody Salt CommitDigest)
    (pkHash : PKHash) (cHonest : Phase1Commit CommitDigest)
    (rHonest rAdv : Phase2Reveal PK TxBody Salt)
    (hHonest : ValidCommitRevealSpend P pkHash cHonest rHonest)
    (hAdv : ValidCommitRevealSpend P pkHash cHonest rAdv)
    (hDiff : rAdv.txBody ≠ rHonest.txBody) :
    IsHashCollision P.H_commit
      (rAdv.txBody, rAdv.salt, rAdv.pk)
      (rHonest.txBody, rHonest.salt, rHonest.pk) := by
  refine ⟨?_, ?_⟩
  · intro heq
    exact hDiff (congrArg Prod.fst heq)
  · rw [hAdv.2.2, hHonest.2.2]

/-- **LEMMA 2.2 (PRE-REVEAL COMPETING COMMITMENT IMPLIES `H_pk` PREIMAGE OR `H_commit` COLLISION):**
Suppose an adversary commits a competing Phase-1 digest `C_adv` from a pre-reveal input
`(txPre, saltPre, pkPre)` BEFORE Phase 2 reveals the honest `pk`, and later produces a valid
Phase-2 reveal `rAdv` spending the `pkHash` UTXO via `C_adv`. Then EITHER:
1. The adversary ALREADY found a valid pre-reveal preimage `H_pk(pkPre) = pkHash` before seeing
   `pk` (blocked by BBBV `Ω(√N)`), OR
2. The adversary opened `C_adv` to a different tuple `(rAdv.txBody, rAdv.salt, rAdv.pk) ≠
   (txPre, saltPre, pkPre)`, yielding an exact **`H_commit` collision** (blocked by Zhandry
   `Ω(N^{1/3})`)! -/
theorem pre_reveal_commit_implies_pkhash_preimage_or_commit_collision
    {PK PKHash TxBody Salt CommitDigest : Type}
    (P : CommitRevealProtocol PK PKHash TxBody Salt CommitDigest)
    (pkHash : PKHash) (cAdv : Phase1Commit CommitDigest)
    (txPre : TxBody) (saltPre : Salt) (pkPre : PK)
    (hPreCommit : P.H_commit (txPre, saltPre, pkPre) = cAdv.digest)
    (rAdv : Phase2Reveal PK TxBody Salt)
    (hAdv : ValidCommitRevealSpend P pkHash cAdv rAdv) :
    IsHashPreimage P.H_pk pkHash pkPre ∨
    IsHashCollision P.H_commit (rAdv.txBody, rAdv.salt, rAdv.pk) (txPre, saltPre, pkPre) := by
  by_cases hpre : P.H_pk pkPre = pkHash
  · exact Or.inl hpre
  · right
    refine ⟨?_, ?_⟩
    · intro heq
      have hpk_eq : rAdv.pk = pkPre := congrArg (fun t => t.2.2) heq
      exact hpre (hpk_eq ▸ hAdv.2.1)
    · rw [hAdv.2.2, hPreCommit]

/-- **LEMMA 2.3 (POST-REVEAL FRESH COMMITMENT BLOCKED BY MATURITY DELAY `k ≥ 1`):**
If an adversary waits until the honest Phase-2 reveal exposes `pk` at block height `h₂`, runs
Shor's algorithm, and submits a brand-new Phase-1 commitment `cAdv` at height `cAdv.commitHeight ≥ h₂`,
then ANY valid Phase-2 reveal using `cAdv` must occur strictly AFTER `h₂` (`rAdv.revealHeight > h₂`)! -/
theorem post_reveal_new_commit_blocked_by_maturity
    {PK PKHash TxBody Salt CommitDigest : Type}
    (P : CommitRevealProtocol PK PKHash TxBody Salt CommitDigest)
    (pkHash : PKHash) (cAdv : Phase1Commit CommitDigest)
    (rAdv : Phase2Reveal PK TxBody Salt)
    (hHonestRevealHeight : ℕ)
    (hAfter : hHonestRevealHeight ≤ cAdv.commitHeight)
    (hAdv : ValidCommitRevealSpend P pkHash cAdv rAdv) :
    hHonestRevealHeight < rAdv.revealHeight := by
  have hk := P.confirmDelay_pos
  have hmat := hAdv.1
  omega

/-- Exhaustive provenance of an adversary's Phase-1 commitment `cAdv` in a front-running attempt
confirming at height `≤ rHonest.revealHeight`:
- `reuseHonest`: the adversary reuses the honest spender's already-confirmed commitment `cHonest`,
- `preRevealCommit`: the adversary committed `cAdv` from a pre-reveal preimage `(txPre, saltPre, pkPre)`
  strictly before Phase 2 revealed `pk`, or
- `postRevealCommit`: the adversary waited until Phase 2 revealed `pk` at `rHonest.revealHeight` and
  then posted a fresh commitment at height `≥ rHonest.revealHeight`. -/
inductive AdvCommitOrigin {PK PKHash TxBody Salt CommitDigest : Type}
    (P : CommitRevealProtocol PK PKHash TxBody Salt CommitDigest)
    (cHonest cAdv : Phase1Commit CommitDigest) (honestRevealHeight : ℕ) where
  | reuseHonest (hEq : cAdv = cHonest)
  | preRevealCommit (txPre : TxBody) (saltPre : Salt) (pkPre : PK)
      (hPre : P.H_commit (txPre, saltPre, pkPre) = cAdv.digest)
  | postRevealCommit (hAfter : honestRevealHeight ≤ cAdv.commitHeight)

/-- **THEOREM 2.4 (QUANTUM-SAFE COMMIT-REVEAL FRONT-RUNNING IMPLIES HASH BREAK):**
Even if the adversary possesses an **instantaneous Shor oracle** `shor : InstantShorOracle S`
(which recovers `sk` from ANY revealed `pk` in 0 time!), NO valid front-running spend
`rAdv` with `rAdv.txBody ≠ rHonest.txBody` can confirm at or before `rHonest.revealHeight`
(`rAdv.revealHeight ≤ rHonest.revealHeight`) unless the adversary breaks EITHER:
1. **`H_pk` preimage resistance** BEFORE Phase 2 reveals `pk` (`BBBV` `Ω(2^79)` for `HASH160` /
   `Ω(2^127)` for `SHA-256`), OR
2. **`H_commit` collision resistance** (`Zhandry` `Ω(2^85)` for `SHA-256`)!
(Post-reveal fresh commitments are ruled out unconditionally by the consensus maturity rule
`confirmDelay ≥ 1`.) -/
theorem commit_reveal_frontrun_implies_hash_break
    {PK SK Msg Sig PKHash TxBody Salt CommitDigest : Type}
    (S : KeyDerivedSigScheme PK SK Msg Sig)
    (_shor : InstantShorOracle S)
    (P : CommitRevealProtocol PK PKHash TxBody Salt CommitDigest)
    (pkHash : PKHash)
    (cHonest cAdv : Phase1Commit CommitDigest)
    (rHonest rAdv : Phase2Reveal PK TxBody Salt)
    (hHonest : ValidCommitRevealSpend P pkHash cHonest rHonest)
    (hAdv : ValidCommitRevealSpend P pkHash cAdv rAdv)
    (hDiff : rAdv.txBody ≠ rHonest.txBody)
    (hFrontRun : rAdv.revealHeight ≤ rHonest.revealHeight)
    (origin : AdvCommitOrigin P cHonest cAdv rHonest.revealHeight) :
    (∃ pkPre : PK, IsHashPreimage P.H_pk pkHash pkPre) ∨
    (∃ x₁ x₂ : TxBody × Salt × PK, IsHashCollision P.H_commit x₁ x₂) := by
  cases origin with
  | reuseHonest hEq =>
    rw [hEq] at hAdv
    exact Or.inr ⟨_, _, commit_reuse_implies_commit_collision P pkHash cHonest rHonest rAdv
      hHonest hAdv hDiff⟩
  | preRevealCommit txPre saltPre pkPre hPre =>
    rcases pre_reveal_commit_implies_pkhash_preimage_or_commit_collision
      P pkHash cAdv txPre saltPre pkPre hPre rAdv hAdv with hPreImg | hColl
    · exact Or.inl ⟨pkPre, hPreImg⟩
    · exact Or.inr ⟨_, _, hColl⟩
  | postRevealCommit hAfter =>
    have hlt := post_reveal_new_commit_blocked_by_maturity P pkHash cAdv rAdv
      rHonest.revealHeight hAfter hAdv
    omega

/-- Corollary for Commit-Reveal WITH optional classical EC signature:
(1) Quantum defense: even with an instantaneous Shor oracle, front-running `ValidCommitRevealSpendWithSig`
    still requires breaking `H_pk` preimage resistance or `H_commit` collision resistance;
(2) Classical defense-in-depth: any valid spend ALSO produces a verifying classical signature
    `S.verify rAdv.pk rAdv.txBody σAdv = true`! -/
theorem commit_reveal_with_sig_dual_defense
    {PK SK TxBody Sig PKHash Salt CommitDigest : Type}
    (S : KeyDerivedSigScheme PK SK TxBody Sig)
    (shor : InstantShorOracle S)
    (P : CommitRevealProtocol PK PKHash TxBody Salt CommitDigest)
    (pkHash : PKHash)
    (cHonest cAdv : Phase1Commit CommitDigest)
    (rHonest rAdv : Phase2Reveal PK TxBody Salt)
    (σHonest σAdv : Sig)
    (hHonest : ValidCommitRevealSpendWithSig S P pkHash cHonest rHonest σHonest)
    (hAdv : ValidCommitRevealSpendWithSig S P pkHash cAdv rAdv σAdv)
    (hDiff : rAdv.txBody ≠ rHonest.txBody)
    (hFrontRun : rAdv.revealHeight ≤ rHonest.revealHeight)
    (origin : AdvCommitOrigin P cHonest cAdv rHonest.revealHeight) :
    ((∃ pkPre : PK, IsHashPreimage P.H_pk pkHash pkPre) ∨
     (∃ x₁ x₂ : TxBody × Salt × PK, IsHashCollision P.H_commit x₁ x₂)) ∧
    S.verify rAdv.pk rAdv.txBody σAdv = true :=
  ⟨commit_reveal_frontrun_implies_hash_break S shor P pkHash cHonest cAdv rHonest rAdv
      hHonest.1 hAdv.1 hDiff hFrontRun origin,
   hAdv.2⟩

/-- **THEOREM 2.5 (CONTRAST — EXPOSED-PUBKEY MEMPOOL SHOR VULNERABILITY):**
For ANY exposed-pubkey output (`P2PK`, reused `P2PKH`, key-path `P2TR`, or a single-phase mempool
spend that reveals `pk` before confirmation), an adversary equipped with an instantaneous Shor
oracle `shor : InstantShorOracle S` immediately recovers `sk' = shor.recoverSK pk` and constructs
a valid conflicting spend signature `σ'` for **ANY** conflicting transaction `txBody' ≠ txBody`
with **ZERO hash inversions and ZERO hash collisions**! -/
theorem exposed_pk_mempool_shor_vulnerability
    {PK SK TxBody Sig : Type}
    (S : KeyDerivedSigScheme PK SK TxBody Sig)
    (shor : InstantShorOracle S)
    (pk : PK) (txHonest txTheft : TxBody)
    (hDiff : txTheft ≠ txHonest) :
    ∃ (skRec : SK) (σTheft : Sig),
      S.pkOf skRec = pk ∧
      txTheft ≠ txHonest ∧
      S.verify pk txTheft σTheft = true := by
  refine ⟨shor.recoverSK pk, S.sign (shor.recoverSK pk) txTheft,
    shor.recover_spec pk, hDiff, ?_⟩
  have hspec := S.sign_verify_of_pkOf (shor.recoverSK pk) txTheft
  rwa [shor.recover_spec pk] at hspec

/-- **THEOREM 2.6 (QUANTITATIVE BITCOIN `HASH160` vs. `SHA-256` COMMIT-REVEAL FLOORS):**
Kernel-verified exact integer BBBV preimage (`4 M T^2 / N < 1/2`) and Zhandry collision
(`(8/9) T^3 / N < 1/2` sharp & `4 (T + 1)^3 / N < 1/2` true random-oracle) floors certifying:
- `HASH160` (`160`-bit `P2PKH`/`P2WPKH` `pkHash`): single-target preimage `> 2^78` (`~2^79`),
  multi-target (`M = 2^32` UTXOs) preimage `> 2^62` (`~2^63`), sharp Zhandry collision `> 2^53`;
- `SHA-256` (`256`-bit `P2WSH`/`P2TR`/`P2MR` & `H_commit`): single-target preimage `> 2^126`
  (`~2^127`), multi-target (`M = 2^32` UTXOs) preimage `> 2^110` (`~2^111`), sharp Zhandry
  collision `> 2^85`! -/
theorem commit_reveal_bitcoin_hash_floors :
    -- HASH160 (N = 2^160):
    (8 * (2 ^ 78) ^ 2 < 2 ^ 160) ∧
    (8 * (2 ^ 32) * (2 ^ 62) ^ 2 < 2 ^ 160) ∧
    (16 * (2 ^ 53) ^ 3 < 9 * 2 ^ 160) ∧
    (8 * (2 ^ 52) ^ 3 < 2 ^ 160) ∧
    -- SHA-256 (N = 2^256):
    (8 * (2 ^ 126) ^ 2 < 2 ^ 256) ∧
    (8 * (2 ^ 32) * (2 ^ 110) ^ 2 < 2 ^ 256) ∧
    (16 * (2 ^ 85) ^ 3 < 9 * 2 ^ 256) ∧
    (8 * (2 ^ 84) ^ 3 < 2 ^ 256) := by
  decide

end Section2CommitRevealRescue

/-! ## Section 3: Exact `BIP-340` / `MuSig2` / `FROST` Threshold Schnorr Algebra & Nonce-Reuse Extraction -/

section Section3SchnorrMuSig2FROST

/-! ### 3.1 Prime-Order Cyclic Group Algebra, `BIP-340` Schnorr Completeness, & Nonce-Reuse Extraction -/

/-- In any prime-order group `G` (`Module (ZMod n) G` with `n` prime), scalar multiplication on
any nonzero generator `g ≠ 0` is injective (faithful discrete logarithm representation). -/
theorem smul_gen_injective {n : ℕ} [Fact (Nat.Prime n)]
    {G : Type*} [AddCommGroup G] [Module (ZMod n) G]
    {g : G} (hg : g ≠ 0) :
    Function.Injective (fun x : ZMod n => x • g) := by
  intro x y hxy
  dsimp only at hxy
  by_contra hne
  have hsub : (x - y) • g = 0 := by
    rw [sub_smul, hxy, sub_self]
  have hne0 : x - y ≠ 0 := sub_ne_zero.mpr hne
  have hg0 : g = 0 := by
    calc g = (1 : ZMod n) • g := (one_smul _ _).symm
      _ = ((x - y)⁻¹ * (x - y)) • g := by rw [inv_mul_cancel₀ hne0]
      _ = (x - y)⁻¹ • ((x - y) • g) := by rw [mul_smul]
      _ = (x - y)⁻¹ • (0 : G) := by rw [hsub]
      _ = 0 := smul_zero _
  exact hg hg0

/-- **THEOREM 3.1 (`BIP-340` SCHNORR COMPLETENESS):**
For any prime-order group `G` (`ZMod n` scalars, `n` prime), generator `g`, private key `d`,
public key `P = d • g`, nonce `k`, nonce commitment `R = k • g`, and challenge `e : ZMod n`,
the Schnorr response `s = k + e * d` satisfies `s • g = R + e • P` identically! -/
theorem schnorr_completeness {n : ℕ} [Fact (Nat.Prime n)]
    {G : Type*} [AddCommGroup G] [Module (ZMod n) G]
    (g : G) (d k e : ZMod n) :
    (k + e * d) • g = k • g + e • (d • g) := by
  rw [add_smul, mul_smul]

/-- **THEOREM 3.2 (SCHNORR SPECIAL SOUNDNESS / FORKING EXTRACTOR):**
From ANY two accepting Schnorr transcripts `(R, e₁, s₁)` and `(R, e₂, s₂)` for public key `P`
sharing the same commitment `R` with distinct challenges `e₁ ≠ e₂`, the single-inversion scalar
`d* = (s₁ - s₂) * (e₁ - e₂)⁻¹` satisfies `d* • g = P` unconditionally! -/
theorem schnorr_special_soundness {n : ℕ} [Fact (Nat.Prime n)]
    {G : Type*} [AddCommGroup G] [Module (ZMod n) G]
    (g P R : G) (e₁ e₂ s₁ s₂ : ZMod n)
    (h1 : s₁ • g = R + e₁ • P)
    (h2 : s₂ • g = R + e₂ • P)
    (hne : e₁ ≠ e₂) :
    ((s₁ - s₂) * (e₁ - e₂)⁻¹) • g = P := by
  have hsub : (s₁ - s₂) • g = (e₁ - e₂) • P := by
    rw [sub_smul, h1, h2, sub_smul]
    abel
  have hne0 : e₁ - e₂ ≠ 0 := sub_ne_zero.mpr hne
  calc ((s₁ - s₂) * (e₁ - e₂)⁻¹) • g
      = ((e₁ - e₂)⁻¹ * (s₁ - s₂)) • g := by rw [mul_comm]
    _ = (e₁ - e₂)⁻¹ • ((s₁ - s₂) • g) := by rw [mul_smul]
    _ = (e₁ - e₂)⁻¹ • ((e₁ - e₂) • P) := by rw [hsub]
    _ = ((e₁ - e₂)⁻¹ * (e₁ - e₂)) • P := by rw [← mul_smul]
    _ = (1 : ZMod n) • P := by rw [inv_mul_cancel₀ hne0]
    _ = P := one_smul _ _

/-- **THEOREM 3.3 (EXACT SCHNORR NONCE-REUSE PRIVATE-KEY EXTRACTION):**
If a signer with public key `P = d • g` (`g ≠ 0`) reuses the SAME nonce `k` (`R₁ = R₂ = R`) across
ANY two distinct challenges `e₁ ≠ e₂` producing valid signatures `(R, s₁)` and `(R, s₂)`, then
`(s₁ - s₂) * (e₁ - e₂)⁻¹ = d` recovers the EXACT secret key `d` (and `s₁ - e₁ * d = k` recovers
the exact reused nonce `k`!) in **1 field inversion**! -/
theorem schnorr_nonce_reuse_key_recovery {n : ℕ} [Fact (Nat.Prime n)]
    {G : Type*} [AddCommGroup G] [Module (ZMod n) G]
    {g : G} (hg : g ≠ 0) (d k e₁ e₂ s₁ s₂ : ZMod n)
    (h1 : s₁ • g = k • g + e₁ • (d • g))
    (h2 : s₂ • g = k • g + e₂ • (d • g))
    (hne : e₁ ≠ e₂) :
    (s₁ - s₂) * (e₁ - e₂)⁻¹ = d ∧ s₁ - e₁ * d = k := by
  have hkey : ((s₁ - s₂) * (e₁ - e₂)⁻¹) • g = d • g :=
    schnorr_special_soundness g (d • g) (k • g) e₁ e₂ s₁ s₂ h1 h2 hne
  have hd : (s₁ - s₂) * (e₁ - e₂)⁻¹ = d := smul_gen_injective hg hkey
  have hk_g : (s₁ - e₁ * d) • g = k • g := by
    rw [sub_smul, h1, mul_smul]
    abel
  exact ⟨hd, smul_gen_injective hg hk_g⟩

/-! ### 3.2 Stateful `WOTS+` / `XMSS` / `SHRINCS` One-Time-Key Reuse Contrast -/

/-- Iterate a hash chain `f : α → α` for `steps` steps. -/
def hashChainIter {α : Type*} (f : α → α) : ℕ → α → α
  | 0, x => x
  | k + 1, x => f (hashChainIter f k x)

theorem hashChainIter_add {α : Type*} (f : α → α) (a b : ℕ) (x : α) :
    hashChainIter f (a + b) x = hashChainIter f b (hashChainIter f a x) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [← Nat.add_assoc, hashChainIter, ih, hashChainIter]

/-- **THEOREM 3.4 (`WOTS+` / `XMSS` / STATEFUL `SHRINCS` STATE-REUSE ZERO-INVERSION FORGERY):**
Contrasting Schnorr nonce reuse with stateful hash-based one-time-key reuse:
If a signer signs TWO messages with digit vectors `c₁, c₂ : Fin L → ℕ` (bounded by `w - 1`) using
the SAME one-time key `sk : Fin L → α` (public tip `pk j = f^{w - 1}(sk j)`), revealing chain
values `σ₁ j = f^{c₁ j}(sk j)` and `σ₂ j = f^{c₂ j}(sk j)`, then for **EVERY** target digit vector
`c₃ : Fin L → ℕ` dominated pointwise by `min(c₁ j, c₂ j) ≤ c₃ j ≤ w - 1`, an attacker can
explicitly forge a valid signature `σ₃` verifying against `pk` using ONLY forward chain steps —
**ZERO hash inversions**!
(Contrast: Schnorr nonce reuse leaks `d` completely across 100% of messages in 1 inversion;
single `WOTS+` state reuse compromises the entire upper cone `{c₃ ≥ min(c₁, c₂)}` immediately and
escalates exponentially with repeated reuse.) -/
theorem wots_state_reuse_enables_zero_inversion_forgery {α : Type*} {L : ℕ}
    (f : Fin L → α → α) (w : ℕ) (sk : Fin L → α)
    (c₁ c₂ c₃ : Fin L → ℕ)
    (hdom : ∀ j : Fin L, min (c₁ j) (c₂ j) ≤ c₃ j)
    (hle : ∀ j : Fin L, c₃ j ≤ w - 1) :
    let pk : Fin L → α := fun j => hashChainIter (f j) (w - 1) (sk j)
    let σ₁ : Fin L → α := fun j => hashChainIter (f j) (c₁ j) (sk j)
    let σ₂ : Fin L → α := fun j => hashChainIter (f j) (c₂ j) (sk j)
    let σ₃ : Fin L → α := fun j =>
      if c₁ j ≤ c₂ j then
        hashChainIter (f j) (c₃ j - c₁ j) (σ₁ j)
      else
        hashChainIter (f j) (c₃ j - c₂ j) (σ₂ j)
    ∀ j : Fin L, hashChainIter (f j) ((w - 1) - c₃ j) (σ₃ j) = pk j := by
  intro pk σ₁ σ₂ σ₃ j
  dsimp only [pk, σ₁, σ₂, σ₃]
  have hj_dom := hdom j
  have hj_le := hle j
  split_ifs with h12
  · have hc1_le : c₁ j ≤ c₃ j := le_trans (by simpa [min_eq_left h12] using hj_dom) le_rfl
    rw [← hashChainIter_add, ← hashChainIter_add]
    congr 1
    omega
  · have h21 : c₂ j ≤ c₁ j := Nat.le_of_not_ge h12
    have hc2_le : c₂ j ≤ c₃ j := le_trans (by simpa [min_eq_right h21] using hj_dom) le_rfl
    rw [← hashChainIter_add, ← hashChainIter_add]
    congr 1
    omega

/-! ### 3.3 Rogue-Key Attack on Naive Multi-Sig & Exact `MuSig2` Key Aggregation -/

/-- **THEOREM 3.5 (EXACT ROGUE-KEY FORGERY ON NAIVE ADDITIVE MULTI-SIG):**
In naive additive 2-of-2 multi-sig (`P_agg = P₁ + P₂`), given ANY honest victim public key `P₁`
(with ZERO knowledge of `d₁`!), an attacker picks any known secret `d*` and registers the rogue key
`P₂ := d* • g - P₁`. Then:
1. `P₁ + P₂ = d* • g`, AND
2. For EVERY nonce `k*` and EVERY challenge `e : ZMod n`, `(k* • g, k* + e * d*)` is a valid
   BIP-340 Schnorr signature under `P_agg = P₁ + P₂`! -/
theorem naive_multisig_rogue_key_forgery {n : ℕ} [Fact (Nat.Prime n)]
    {G : Type*} [AddCommGroup G] [Module (ZMod n) G]
    (g P₁ : G) (dStar : ZMod n) :
    let P₂ : G := dStar • g - P₁
    let P_agg : G := P₁ + P₂
    P_agg = dStar • g ∧
    ∀ (kStar e : ZMod n), (kStar + e * dStar) • g = kStar • g + e • P_agg := by
  intro P₂ P_agg
  have hagg : P_agg = dStar • g := by
    dsimp only [P_agg, P₂]
    abel
  refine ⟨hagg, ?_⟩
  intro kStar e
  rw [hagg, add_smul, mul_smul]

/-- **THEOREM 3.6 (EXACT `MuSig2` KEY-AGGREGATION VERIFICATION IDENTITY):**
For any finite signer set `S : Finset ι`, individual keys `P_i = d_i • g`, `MuSig2` key-aggregation
coefficients `a_i : ZMod n` (`a_i = H_agg(L, P_i)`), aggregate public key `Q = ∑ i ∈ S, a_i • P_i`,
individual nonces `R_i = k_i • g`, aggregate nonce `R = ∑ i ∈ S, R_i`, challenge `e`, and partial
signatures `s_i = k_i + e * a_i * d_i`:
`(∑ i ∈ S, s_i) • g = R + e • Q` identically! -/
theorem musig2_agg_verification_exact {n : ℕ} [Fact (Nat.Prime n)]
    {G : Type*} [AddCommGroup G] [Module (ZMod n) G]
    {ι : Type*} (S : Finset ι) (g : G)
    (d k a : ι → ZMod n) (e : ZMod n) :
    let P : ι → G := fun i => d i • g
    let R_part : ι → G := fun i => k i • g
    let Q : G := ∑ i ∈ S, a i • P i
    let R_agg : G := ∑ i ∈ S, R_part i
    let s_part : ι → ZMod n := fun i => k i + e * a i * d i
    (∑ i ∈ S, s_part i) • g = R_agg + e • Q := by
  intro P R_part Q R_agg s_part
  dsimp only [P, R_part, Q, R_agg, s_part]
  rw [Finset.sum_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [add_smul, mul_smul, mul_smul]

/-- **THEOREM 3.7 (EXACT TWO-NONCE `MuSig2` / BIP-327 AGGREGATE VERIFICATION):**
With `MuSig2`'s 2-round two-nonce binding (`R_{i,1} = k_{i,1} • g`, `R_{i,2} = k_{i,2} • g`,
binding coefficient `b = H_non(Q, R_1, R_2, m)`, effective nonce `k_i = k_{i,1} + b * k_{i,2}` and
`R_agg = (∑ R_{i,1}) + b • (∑ R_{i,2})`), partial signatures
`s_i = k_{i,1} + b * k_{i,2} + e * a_i * d_i` verify identically as a single BIP-340 signature
`(∑ s_i) • g = R_agg + e • Q`! -/
theorem musig2_two_nonce_agg_verification_exact {n : ℕ} [Fact (Nat.Prime n)]
    {G : Type*} [AddCommGroup G] [Module (ZMod n) G]
    {ι : Type*} (S : Finset ι) (g : G)
    (d k₁ k₂ a : ι → ZMod n) (b e : ZMod n) :
    let Q : G := ∑ i ∈ S, a i • (d i • g)
    let R₁ : G := ∑ i ∈ S, k₁ i • g
    let R₂ : G := ∑ i ∈ S, k₂ i • g
    let R_agg : G := R₁ + b • R₂
    let s_part : ι → ZMod n := fun i => (k₁ i + b * k₂ i) + e * a i * d i
    (∑ i ∈ S, s_part i) • g = R_agg + e • Q := by
  intro Q R₁ R₂ R_agg s_part
  have hR : R_agg = ∑ i ∈ S, (k₁ i + b * k₂ i) • g := by
    dsimp only [R_agg, R₁, R₂]
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [add_smul, mul_smul]
  rw [hR]
  exact musig2_agg_verification_exact S g d (fun i => k₁ i + b * k₂ i) a e

/-- **COROLLARY 3.8 (`MuSig2` AGGREGATE NONCE-REUSE EXTRACTS AGGREGATE SECRET `∑ a_i d_i`):** -/
theorem musig2_nonce_reuse_extracts_agg_secret {n : ℕ} [Fact (Nat.Prime n)]
    {G : Type*} [AddCommGroup G] [Module (ZMod n) G]
    {ι : Type*} (S : Finset ι) {g : G} (hg : g ≠ 0)
    (d k a : ι → ZMod n) (e₁ e₂ : ZMod n) (hne : e₁ ≠ e₂) :
    let s₁ : ZMod n := ∑ i ∈ S, (k i + e₁ * a i * d i)
    let s₂ : ZMod n := ∑ i ∈ S, (k i + e₂ * a i * d i)
    (s₁ - s₂) * (e₁ - e₂)⁻¹ = ∑ i ∈ S, a i * d i := by
  intro s₁ s₂
  have hQ : (∑ i ∈ S, a i • (d i • g)) = (∑ i ∈ S, a i * d i) • g := by
    rw [Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_smul]
  have hR : (∑ i ∈ S, k i • g) = (∑ i ∈ S, k i) • g := Finset.sum_smul.symm
  have h1 : s₁ • g = (∑ i ∈ S, k i) • g + e₁ • ((∑ i ∈ S, a i * d i) • g) := by
    rw [← hR, ← hQ]
    exact musig2_agg_verification_exact S g d k a e₁
  have h2 : s₂ • g = (∑ i ∈ S, k i) • g + e₂ • ((∑ i ∈ S, a i * d i) • g) := by
    rw [← hR, ← hQ]
    exact musig2_agg_verification_exact S g d k a e₂
  exact (schnorr_nonce_reuse_key_recovery hg (∑ i ∈ S, a i * d i) (∑ i ∈ S, k i) e₁ e₂ s₁ s₂ h1 h2 hne).1

/-! ### 3.4 Exact `t`-of-`n` `FROST` Shamir–Lagrange Threshold Signing & `(t - 1)`-Share Perfect Secrecy -/

/-- Exact `FROST` / Shamir Lagrange coefficient at `0` for participant `i ∈ S`:
`λ_{i, S}(0) = ∏_{j ∈ S \ {i}} (-x_j) / (x_i - x_j)`. -/
noncomputable def lagrangeCoeffZero {K : Type*} [Field K] {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (x : ι → K) (i : ι) : K :=
  ∏ j ∈ S.erase i, (-x j) / (x i - x j)

/-- Bridge lemma: `lagrangeCoeffZero S x i` equals `(Lagrange.basis S x i).eval 0` identically! -/
theorem lagrangeCoeffZero_eq_eval_basis_zero {K : Type*} [Field K] {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (x : ι → K) (i : ι) :
    lagrangeCoeffZero S x i = (Lagrange.basis S x i).eval 0 := by
  unfold lagrangeCoeffZero Lagrange.basis
  rw [Polynomial.eval_prod]
  apply Finset.prod_congr rfl
  intro j _
  simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X, zero_sub, div_eq_mul_inv, mul_comm]

/-- For distinct nonzero participant indices (`∀ i ∈ S, x i ≠ 0`, `Set.InjOn x S`), every
Lagrange coefficient `λ_{i, S}(0)` is strictly nonzero (`≠ 0`). -/
theorem lagrangeCoeffZero_ne_zero {K : Type*} [Field K] {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (x : ι → K) (hInj : Set.InjOn x S)
    (hNz : ∀ j ∈ S, x j ≠ 0) {i : ι} (hi : i ∈ S) :
    lagrangeCoeffZero S x i ≠ 0 := by
  unfold lagrangeCoeffZero
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  have hjS : j ∈ S := (Finset.mem_erase.mp hj).2
  apply div_ne_zero
  · exact neg_ne_zero.mpr (hNz j hjS)
  · exact sub_ne_zero.mpr (fun heq => hji (hInj hjS hi heq.symm))

/-- Explicit Shamir polynomial `f(X) = d + ∑_{j=1}^{t-1} a_j X^j` of degree `< t` (`t ≥ 1`)
with constant term `f(0) = d`. -/
noncomputable def shamirPoly {K : Type*} [CommSemiring K] {t : ℕ}
    (d : K) (coeffs : Fin (t - 1) → K) : K[X] :=
  Polynomial.C d + ∑ j : Fin (t - 1), Polynomial.C (coeffs j) * Polynomial.X ^ (j.val + 1)

theorem shamirPoly_eval_zero {K : Type*} [CommRing K] {t : ℕ}
    (d : K) (coeffs : Fin (t - 1) → K) :
    (shamirPoly d coeffs).eval 0 = d := by
  unfold shamirPoly
  rw [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_finsetSum]
  have hzero : (∑ j : Fin (t - 1), (Polynomial.C (coeffs j) * Polynomial.X ^ (j.val + 1)).eval 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    simp [Polynomial.eval_mul, Polynomial.eval_pow, zero_pow (Nat.succ_ne_zero j.val)]
  rw [hzero, add_zero]

theorem shamirPoly_degree_lt {K : Type*} [Field K] {t : ℕ} (ht : 0 < t)
    (d : K) (coeffs : Fin (t - 1) → K) :
    (shamirPoly d coeffs).degree < (t : WithBot ℕ) := by
  unfold shamirPoly
  refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
  · refine lt_of_le_of_lt Polynomial.degree_C_le ?_
    exact_mod_cast ht
  · refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Nat.cast_withBot, Finset.sup_lt_iff (WithBot.bot_lt_coe t)]
    intro j _
    refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
    have h1 : (Polynomial.C (coeffs j)).degree ≤ 0 := Polynomial.degree_C_le
    have h2 : (Polynomial.X ^ (j.val + 1) : K[X]).degree ≤ ((j.val + 1 : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_X_pow]
    have hlt : j.val + 1 < t := by omega
    calc (Polynomial.C (coeffs j)).degree + (Polynomial.X ^ (j.val + 1) : K[X]).degree
        ≤ 0 + ((j.val + 1 : ℕ) : WithBot ℕ) := add_le_add h1 h2
      _ = ((j.val + 1 : ℕ) : WithBot ℕ) := zero_add _
      _ < WithBot.some t := by rw [← Nat.cast_withBot]; exact_mod_cast hlt

/-- **THEOREM 3.9 (`FROST` / SHAMIR LAGRANGE INTERPOLATION AT ZERO):**
Over ANY field `K` (in particular `ZMod n` for `secp256k1` and `NIST P-521`), for EVERY polynomial
`f : K[X]` of degree `< t` and EVERY `t`-element subset `S` (`S.card = t`) with distinct nodes
`Set.InjOn x S`:
`∑ i ∈ S, λ_{i, S}(0) * f(x_i) = f(0)`! -/
theorem frost_lagrange_interpolation_zero {K : Type*} [Field K] {ι : Type*} [DecidableEq ι]
    {t : ℕ} (S : Finset ι) (x : ι → K) (f : K[X])
    (hcard : S.card = t) (hInj : Set.InjOn x S)
    (hdeg : f.degree < (t : WithBot ℕ)) :
    ∑ i ∈ S, lagrangeCoeffZero S x i * f.eval (x i) = f.eval 0 := by
  have hdeg' : f.degree < (S.card : WithBot ℕ) := by rwa [hcard]
  have hinterp := Lagrange.eq_interpolate hInj hdeg'
  have heval := congrArg (Polynomial.eval 0) hinterp
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at heval
  rw [heval]
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.eval_mul, Polynomial.eval_C, ← lagrangeCoeffZero_eq_eval_basis_zero, mul_comm]

/-- Corollary specialized directly to explicit `shamirPoly d coeffs`:
`∑ i ∈ S, λ_{i, S}(0) * (shamirPoly d coeffs).eval (x i) = d`! -/
theorem shamir_poly_reconstruct_secret {K : Type*} [Field K] {ι : Type*} [DecidableEq ι]
    {t : ℕ} (ht : 0 < t) (S : Finset ι) (x : ι → K)
    (d : K) (coeffs : Fin (t - 1) → K)
    (hcard : S.card = t) (hInj : Set.InjOn x S) :
    ∑ i ∈ S, lagrangeCoeffZero S x i * (shamirPoly d coeffs).eval (x i) = d := by
  rw [frost_lagrange_interpolation_zero S x (shamirPoly d coeffs) hcard hInj
        (shamirPoly_degree_lt ht d coeffs),
      shamirPoly_eval_zero]

/-- **THEOREM 3.10 (FELDMAN VSS / FROST DKG PUBLIC-SHARE VERIFICATION):**
Given coefficient commitments `C_0 = d • g` and `C_j = (coeffs j) • g` (`j = 1 .. t - 1`),
every participant `i`'s Shamir share `y_i = f(x_i)` publicly verifies against the commitments:
`y_i • g = C_0 + ∑_{j=1}^{t-1} x_i^j • C_j`! -/
theorem feldman_vss_share_verification {n : ℕ} [Fact (Nat.Prime n)]
    {G : Type*} [AddCommGroup G] [Module (ZMod n) G]
    {t : ℕ} (g : G) (d : ZMod n) (coeffs : Fin (t - 1) → ZMod n) (xi : ZMod n) :
    let C₀ : G := d • g
    let C_hi : Fin (t - 1) → G := fun j => coeffs j • g
    ((shamirPoly d coeffs).eval xi) • g =
      C₀ + ∑ j : Fin (t - 1), (xi ^ (j.val + 1)) • C_hi j := by
  intro C₀ C_hi
  dsimp only [C₀, C_hi, shamirPoly]
  rw [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_finsetSum, add_smul, Finset.sum_smul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [mul_comm (coeffs j), mul_smul]

/-- **THEOREM 3.11 (`FROST` PUBLIC KEY RECONSTRUCTION FROM SHARE COMMITMENTS):**
For any `t`-element subset `S`, the Lagrange-weighted sum of public share commitments
`∑ i ∈ S, λ_{i, S}(0) • (f(x_i) • g)` equals the group public key `f(0) • g = d • g`! -/
theorem frost_public_key_reconstruction {n : ℕ} [Fact (Nat.Prime n)]
    {G : Type*} [AddCommGroup G] [Module (ZMod n) G]
    {ι : Type*} [DecidableEq ι] {t : ℕ}
    (S : Finset ι) (g : G) (x : ι → ZMod n) (f : (ZMod n)[X])
    (hcard : S.card = t) (hInj : Set.InjOn x S)
    (hdeg : f.degree < (t : WithBot ℕ)) :
    ∑ i ∈ S, lagrangeCoeffZero S x i • (f.eval (x i) • g) = f.eval 0 • g := by
  rw [← frost_lagrange_interpolation_zero S x f hcard hInj hdeg, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_smul]

/-- **THEOREM 3.12 (EXACT `t`-OF-`n` `FROST` THRESHOLD SCHNORR SIGNING IDENTITY):**
Over ANY prime-order cyclic group `G` (`ZMod n` scalars, `n` prime), for ANY Shamir degree-`< t`
polynomial `f` with `f(0) = d` and group public key `P = d • g`, ANY `t`-element signing subset `S`
with distinct indices `x : ι → ZMod n`, individual nonces `k_i` (`R_i = k_i • g`), challenge `e`,
and partial signatures `s_i = k_i + e * λ_{i, S}(0) * f(x_i)`:
the summed signature `(∑ i ∈ S, s_i)` verifies identically as a standard single-key `BIP-340`
Schnorr signature (`64 B` on-chain, indistinguishable from single-sig!):
`(∑ i ∈ S, s_i) • g = (∑ i ∈ S, R_i) + e • (d • g)`! -/
theorem frost_threshold_schnorr_exact {n : ℕ} [Fact (Nat.Prime n)]
    {G : Type*} [AddCommGroup G] [Module (ZMod n) G]
    {ι : Type*} [DecidableEq ι] {t : ℕ}
    (S : Finset ι) (g : G) (x : ι → ZMod n) (f : (ZMod n)[X])
    (d : ZMod n) (hd : f.eval 0 = d)
    (hcard : S.card = t) (hInj : Set.InjOn x S)
    (hdeg : f.degree < (t : WithBot ℕ))
    (k : ι → ZMod n) (e : ZMod n) :
    let R_agg : G := ∑ i ∈ S, k i • g
    let P_group : G := d • g
    let s_part : ι → ZMod n := fun i => k i + e * lagrangeCoeffZero S x i * f.eval (x i)
    (∑ i ∈ S, s_part i) • g = R_agg + e • P_group := by
  intro R_agg P_group s_part
  dsimp only [R_agg, P_group, s_part]
  have hsum : ∑ i ∈ S, (k i + e * lagrangeCoeffZero S x i * f.eval (x i)) =
      (∑ i ∈ S, k i) + e * d := by
    rw [Finset.sum_add_distrib]
    congr 1
    calc ∑ i ∈ S, e * lagrangeCoeffZero S x i * f.eval (x i)
        = ∑ i ∈ S, e * (lagrangeCoeffZero S x i * f.eval (x i)) := by
            apply Finset.sum_congr rfl; intro i _; ring
      _ = e * ∑ i ∈ S, lagrangeCoeffZero S x i * f.eval (x i) := (Finset.mul_sum _ _ _).symm
      _ = e * f.eval 0 := by rw [frost_lagrange_interpolation_zero S x f hcard hInj hdeg]
      _ = e * d := by rw [hd]
  rw [hsum, add_smul, Finset.sum_smul, mul_smul]

/-- **THEOREM 3.13 (EXACT TWO-NONCE-BINDING `FROST` THRESHOLD SCHNORR — KOMLO–GOLDBERG 2020):**
Full 2-round `FROST` with per-participant binding factors `ρ_i = H_1(i, m, B)`, commitments
`D_i = d_i • g`, `E_i = e_i • g`, `R_i = D_i + ρ_i • E_i`, `R_agg = ∑ i ∈ S, R_i`, and partial
signatures `s_i = (d_i + ρ_i * e_i) + c * λ_{i, S}(0) * f(x_i)` verifies identically as a
standard single-key BIP-340 signature `(∑ s_i) • g = R_agg + c • (d • g)`! -/
theorem frost_two_nonce_threshold_schnorr_exact {n : ℕ} [Fact (Nat.Prime n)]
    {G : Type*} [AddCommGroup G] [Module (ZMod n) G]
    {ι : Type*} [DecidableEq ι] {t : ℕ}
    (S : Finset ι) (g : G) (x : ι → ZMod n) (f : (ZMod n)[X])
    (d : ZMod n) (hd : f.eval 0 = d)
    (hcard : S.card = t) (hInj : Set.InjOn x S)
    (hdeg : f.degree < (t : WithBot ℕ))
    (dNonce eNonce rho : ι → ZMod n) (c : ZMod n) :
    let R_agg : G := ∑ i ∈ S, (dNonce i • g + rho i • (eNonce i • g))
    let P_group : G := d • g
    let s_part : ι → ZMod n :=
      fun i => (dNonce i + rho i * eNonce i) + c * lagrangeCoeffZero S x i * f.eval (x i)
    (∑ i ∈ S, s_part i) • g = R_agg + c • P_group := by
  intro R_agg P_group s_part
  have hR : R_agg = ∑ i ∈ S, (dNonce i + rho i * eNonce i) • g := by
    dsimp only [R_agg]
    apply Finset.sum_congr rfl
    intro i _
    rw [add_smul, mul_smul]
  rw [hR]
  exact frost_threshold_schnorr_exact S g x f d hd hcard hInj hdeg
    (fun i => dNonce i + rho i * eNonce i) c

/-- **COROLLARY 3.14 (`FROST` PARTIAL NONCE-REUSE EXTRACTS SIGNER'S SECRET SHARE `f(x_i)`):**
If a single `FROST` signer `i ∈ S` reuses their nonce `k_i` across two distinct challenges
`e₁ ≠ e₂` with the same signing set `S` (distinct nonzero indices), their long-term secret share
`f(x_i)` is extracted immediately in 1 field inversion:
`(s_{i,1} - s_{i,2}) * ((e₁ - e₂) * λ_{i, S}(0))⁻¹ = f(x_i)`! -/
theorem frost_partial_nonce_reuse_extracts_share {n : ℕ} [Fact (Nat.Prime n)]
    {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (x : ι → ZMod n) (hInj : Set.InjOn x S)
    (hNz : ∀ j ∈ S, x j ≠ 0) {i : ι} (hi : i ∈ S)
    (k_i share_i e₁ e₂ : ZMod n) (hne : e₁ ≠ e₂) :
    let lam := lagrangeCoeffZero S x i
    let s₁ := k_i + e₁ * lam * share_i
    let s₂ := k_i + e₂ * lam * share_i
    (s₁ - s₂) * ((e₁ - e₂) * lam)⁻¹ = share_i := by
  intro lam s₁ s₂
  have hlam : lam ≠ 0 := lagrangeCoeffZero_ne_zero S x hInj hNz hi
  have he : e₁ - e₂ ≠ 0 := sub_ne_zero.mpr hne
  have hprod : (e₁ - e₂) * lam ≠ 0 := mul_ne_zero he hlam
  have hdiff : s₁ - s₂ = ((e₁ - e₂) * lam) * share_i := by
    dsimp only [s₁, s₂]; ring
  rw [hdiff, mul_comm ((e₁ - e₂) * lam) share_i, mul_assoc, mul_inv_cancel₀ hprod, mul_one]

/-- **THEOREM 3.15 (EXACT `(t - 1)`-SHARE INFORMATION-THEORETIC PERFECT SECRECY):**
Over ANY field `K` (in particular `ZMod n` for `secp256k1` and `NIST P-521`), for EVERY
`(t - 1)`-element subset `T` (`T.card + 1 = t`) with distinct nonzero participant indices
(`Set.InjOn x T`, `∀ i ∈ T, x i ≠ 0`), EVERY observed share tuple `y : ι → K`, and EVERY
candidate secret `d' : K`, there exists a **UNIQUE** polynomial `f : K[X]` of degree `< t`
matching ALL `t - 1` observed shares (`∀ i ∈ T, f(x_i) = y_i`) with constant term `f(0) = d'`! -/
theorem shamir_t_minus_1_perfect_secrecy {K : Type*} [Field K] {ι : Type*} [DecidableEq ι]
    {t : ℕ} (T : Finset ι) (x : ι → K)
    (hcard : T.card + 1 = t) (hInj : Set.InjOn x T)
    (hNz : ∀ i ∈ T, x i ≠ 0) (y : ι → K) (d' : K) :
    ∃! f : K[X], f.degree < (t : WithBot ℕ) ∧ f.eval 0 = d' ∧
      ∀ i ∈ T, f.eval (x i) = y i := by
  let S' : Finset (Option ι) := insert none (T.image some)
  let v : Option ι → K := fun o => match o with | none => 0 | some i => x i
  let r : Option ι → K := fun o => match o with | none => d' | some i => y i
  have hnone_notMem : (none : Option ι) ∉ T.image some := by
    simp
  have hS'_card : S'.card = t := by
    dsimp only [S']
    rw [Finset.card_insert_of_notMem hnone_notMem,
        Finset.card_image_of_injective T (Option.some_injective ι), hcard]
  have hv_inj : Set.InjOn v S' := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, S', Finset.mem_insert, Finset.mem_image] at ha hb
    rcases ha with rfl | ⟨i, hi, rfl⟩
    · rcases hb with rfl | ⟨j, hj, rfl⟩
      · rfl
      · exfalso; exact hNz j hj hab.symm
    · rcases hb with rfl | ⟨j, hj, rfl⟩
      · exfalso; exact hNz i hi hab
      · congr 1; exact hInj hi hj hab
  refine ⟨Lagrange.interpolate S' v r, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · have hd := Lagrange.degree_interpolate_lt r hv_inj
      rwa [hS'_card] at hd
    · have h0 := Lagrange.eval_interpolate_at_node r hv_inj (Finset.mem_insert_self none _)
      simpa [v, r] using h0
    · intro i hi
      have hmem : some i ∈ S' := Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hi)
      have hi' := Lagrange.eval_interpolate_at_node r hv_inj hmem
      simpa [v, r] using hi'
  · intro f ⟨hdeg, hf0, hfT⟩
    have hdeg' : f.degree < (S'.card : WithBot ℕ) := by rwa [hS'_card]
    apply Lagrange.eq_interpolate_of_eval_eq r hv_inj hdeg'
    intro a ha
    simp only [S', Finset.mem_insert, Finset.mem_image] at ha
    rcases ha with rfl | ⟨i, hi, rfl⟩
    · simpa [v, r] using hf0
    · simpa [v, r] using hfT i hi

/-- Coefficient-vector representation of all degree-`< t` polynomials `Fin t → K`. -/
noncomputable def polyOfCoeffs {K : Type*} [CommSemiring K] {t : ℕ} (c : Fin t → K) : K[X] :=
  ∑ j : Fin t, Polynomial.C (c j) * Polynomial.X ^ j.val

theorem polyOfCoeffs_coeff {K : Type*} [CommRing K] {t : ℕ} (c : Fin t → K) (k : ℕ) :
    (polyOfCoeffs c).coeff k = if hk : k < t then c ⟨k, hk⟩ else 0 := by
  unfold polyOfCoeffs
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro j _ hne
      have hval : k ≠ j.val := fun h => hne (Fin.ext h.symm)
      simp [hval]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · apply Finset.sum_eq_zero
    intro j _
    have hval : k ≠ j.val := by omega
    simp [hval]

theorem polyOfCoeffs_injective {K : Type*} [CommRing K] {t : ℕ} :
    Function.Injective (polyOfCoeffs (K := K) (t := t)) := by
  intro c₁ c₂ heq
  funext j
  have h := congrArg (fun p : K[X] => p.coeff j.val) heq
  simpa [polyOfCoeffs_coeff, j.isLt] using h

theorem polyOfCoeffs_degree_lt {K : Type*} [Field K] {t : ℕ} (c : Fin t → K) :
    (polyOfCoeffs c).degree < (t : WithBot ℕ) := by
  unfold polyOfCoeffs
  refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
  rw [Nat.cast_withBot, Finset.sup_lt_iff (WithBot.bot_lt_coe t)]
  intro j _
  refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
  have h1 : (Polynomial.C (c j)).degree ≤ 0 := Polynomial.degree_C_le
  have h2 : (Polynomial.X ^ j.val : K[X]).degree ≤ (j.val : WithBot ℕ) := by
    rw [Polynomial.degree_X_pow]
  calc (Polynomial.C (c j)).degree + (Polynomial.X ^ j.val : K[X]).degree
      ≤ 0 + (j.val : WithBot ℕ) := add_le_add h1 h2
    _ = (j.val : WithBot ℕ) := zero_add _
    _ < WithBot.some t := by rw [← Nat.cast_withBot]; exact_mod_cast j.isLt

theorem eq_polyOfCoeffs_of_degree_lt {K : Type*} [Field K] {t : ℕ}
    (f : K[X]) (hdeg : f.degree < (t : WithBot ℕ)) :
    polyOfCoeffs (fun j : Fin t => f.coeff j.val) = f := by
  ext k
  rw [polyOfCoeffs_coeff]
  split_ifs with hk
  · rfl
  · symm
    apply Polynomial.coeff_eq_zero_of_degree_lt
    exact lt_of_lt_of_le hdeg (by exact_mod_cast Nat.le_of_not_lt hk)

/-- **COROLLARY 3.16 (SHANNON UNIFORM-COUNT PERFECT SECRECY OVER FINITE FIELDS `ZMod n`):**
Over ANY finite field `K` (e.g. `ZMod secp256k1_n` or `ZMod p521_n`), for EVERY observed
`(t - 1)`-share tuple `y` and EVERY candidate secret `d' : K`:
1. The exact number of degree-`< t` polynomials matching `y` with `f(0) = d'` is **`1`**;
2. The total number of degree-`< t` polynomials matching `y` across all secrets is **`|K|`**;
3. Hence the exact posterior probability of EVERY candidate secret `d' ∈ K` given `t - 1` shares
   is identically `1 / |K|` (zero information leaked!). -/
theorem shamir_t_minus_1_uniform_count {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {ι : Type*} [DecidableEq ι] {t : ℕ} (T : Finset ι) (x : ι → K)
    (hcard : T.card + 1 = t) (hInj : Set.InjOn x T)
    (hNz : ∀ i ∈ T, x i ≠ 0) (y : ι → K) :
    (∀ d' : K,
      (Finset.univ.filter (fun c : Fin t → K =>
        (polyOfCoeffs c).eval 0 = d' ∧ ∀ i ∈ T, (polyOfCoeffs c).eval (x i) = y i)).card = 1) ∧
    (Finset.univ.filter (fun c : Fin t → K =>
      ∀ i ∈ T, (polyOfCoeffs c).eval (x i) = y i)).card = Fintype.card K := by
  have huniq : ∀ d' : K,
      (Finset.univ.filter (fun c : Fin t → K =>
        (polyOfCoeffs c).eval 0 = d' ∧ ∀ i ∈ T, (polyOfCoeffs c).eval (x i) = y i)).card = 1 := by
    intro d'
    rcases shamir_t_minus_1_perfect_secrecy T x hcard hInj hNz y d' with ⟨f, ⟨hdeg, hf0, hfT⟩, hfuniq⟩
    let c₀ : Fin t → K := fun j => f.coeff j.val
    have hc₀_eq : polyOfCoeffs c₀ = f := eq_polyOfCoeffs_of_degree_lt f hdeg
    rw [Finset.card_eq_one]
    refine ⟨c₀, ?_⟩
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hc0, hcT⟩
      have hpoly := hfuniq (polyOfCoeffs c) ⟨polyOfCoeffs_degree_lt c, hc0, hcT⟩
      exact polyOfCoeffs_injective (hpoly.trans hc₀_eq.symm)
    · rintro rfl
      rw [hc₀_eq]
      exact ⟨hf0, hfT⟩
  refine ⟨huniq, ?_⟩
  have hpart :
      (Finset.univ.filter (fun c : Fin t → K =>
        ∀ i ∈ T, (polyOfCoeffs c).eval (x i) = y i)).card =
      ∑ d' : K,
        (Finset.univ.filter (fun c : Fin t → K =>
          (polyOfCoeffs c).eval 0 = d' ∧ ∀ i ∈ T, (polyOfCoeffs c).eval (x i) = y i)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro hcT; exact ⟨(polyOfCoeffs c).eval 0, rfl, hcT⟩
      · rintro ⟨_, _, hcT⟩; exact hcT
    · intro d₁ _ d₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc1 hc2
      exact hne (hc1.1.symm.trans hc2.1)
  rw [hpart]
  simp only [huniq, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]

/-- General `< t`-coalition consistency: ANY coalition `T` of strictly fewer than `t`
participants (`T.card < t`, distinct nonzero indices) is simultaneously consistent with EVERY
candidate secret `d' ∈ K` via an explicit degree-`< t` polynomial! -/
theorem shamir_lt_t_coalition_consistent_with_any_secret
    {K : Type*} [Field K] {ι : Type*} [DecidableEq ι]
    {t : ℕ} (T : Finset ι) (x : ι → K)
    (hlt : T.card < t) (hInj : Set.InjOn x T)
    (hNz : ∀ i ∈ T, x i ≠ 0) (y : ι → K) (d' : K) :
    ∃ f : K[X], f.degree < (t : WithBot ℕ) ∧ f.eval 0 = d' ∧
      ∀ i ∈ T, f.eval (x i) = y i := by
  let S' : Finset (Option ι) := insert none (T.image some)
  let v : Option ι → K := fun o => match o with | none => 0 | some i => x i
  let r : Option ι → K := fun o => match o with | none => d' | some i => y i
  have hnone_notMem : (none : Option ι) ∉ T.image some := by simp
  have hS'_card : S'.card = T.card + 1 := by
    dsimp only [S']
    rw [Finset.card_insert_of_notMem hnone_notMem,
        Finset.card_image_of_injective T (Option.some_injective ι)]
  have hv_inj : Set.InjOn v S' := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, S', Finset.mem_insert, Finset.mem_image] at ha hb
    rcases ha with rfl | ⟨i, hi, rfl⟩
    · rcases hb with rfl | ⟨j, hj, rfl⟩
      · rfl
      · exfalso; exact hNz j hj hab.symm
    · rcases hb with rfl | ⟨j, hj, rfl⟩
      · exfalso; exact hNz i hi hab
      · congr 1; exact hInj hi hj hab
  refine ⟨Lagrange.interpolate S' v r, ?_, ?_, ?_⟩
  · have hd := Lagrange.degree_interpolate_lt r hv_inj
    have hle : (S'.card : WithBot ℕ) ≤ (t : WithBot ℕ) := by
      have : S'.card ≤ t := by omega
      exact_mod_cast this
    exact lt_of_lt_of_le hd hle
  · have h0 := Lagrange.eval_interpolate_at_node r hv_inj (Finset.mem_insert_self none _)
    simpa [v, r] using h0
  · intro i hi
    have hmem : some i ∈ S' := Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hi)
    have hi' := Lagrange.eval_interpolate_at_node r hv_inj hmem
    simpa [v, r] using hi'

/-! ### 3.5 Concrete Instantiations on Bitcoin's `secp256k1` (Unconditional!) & `NIST P-521` -/

/-- **THEOREM 3.17 (UNCONDITIONAL `secp256k1` INSTANTIATION — `0` HYPOTHESES ON PRIMALITY!):**
Instantiates `schnorr_completeness`, `schnorr_nonce_reuse_key_recovery`,
`naive_multisig_rogue_key_forgery`, `musig2_two_nonce_agg_verification_exact`,
`frost_two_nonce_threshold_schnorr_exact`, and `shamir_t_minus_1_perfect_secrecy` directly on
Bitcoin's exact 256-bit prime order `secp256k1_n` using our kernel-verified `secp256k1_n_prime`! -/
theorem secp256k1_schnorr_and_frost_instantiation
    {G : Type*} [AddCommGroup G] [Module (ZMod secp256k1_n) G]
    {g : G} (hg : g ≠ 0) :
    -- (1) BIP-340 completeness & nonce-reuse key recovery on secp256k1:
    (∀ d k e₁ e₂ : ZMod secp256k1_n, e₁ ≠ e₂ →
      ((k + e₁ * d) - (k + e₂ * d)) * (e₁ - e₂)⁻¹ = d) ∧
    -- (2) t-of-n FROST threshold Schnorr on secp256k1:
    (∀ {t : ℕ} (S : Finset ℕ) (x : ℕ → ZMod secp256k1_n)
       (f : (ZMod secp256k1_n)[X]) (d : ZMod secp256k1_n),
       f.eval 0 = d → S.card = t → Set.InjOn x S → f.degree < (t : WithBot ℕ) →
       ∀ (k : ℕ → ZMod secp256k1_n) (e : ZMod secp256k1_n),
       (∑ i ∈ S, (k i + e * lagrangeCoeffZero S x i * f.eval (x i))) • g =
         (∑ i ∈ S, k i • g) + e • (d • g)) ∧
    -- (3) Exact (t - 1)-share Shannon secrecy on ZMod secp256k1_n:
    (∀ {t : ℕ} (T : Finset ℕ) (x : ℕ → ZMod secp256k1_n),
       T.card + 1 = t → Set.InjOn x T → (∀ i ∈ T, x i ≠ 0) →
       ∀ (y : ℕ → ZMod secp256k1_n) (d' : ZMod secp256k1_n),
       ∃! f : (ZMod secp256k1_n)[X], f.degree < (t : WithBot ℕ) ∧ f.eval 0 = d' ∧
         ∀ i ∈ T, f.eval (x i) = y i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d k e₁ e₂ hne
    exact (schnorr_nonce_reuse_key_recovery hg d k e₁ e₂ (k + e₁ * d) (k + e₂ * d)
      (schnorr_completeness g d k e₁) (schnorr_completeness g d k e₂) hne).1
  · intro t S x f d hd hcard hInj hdeg k e
    exact frost_threshold_schnorr_exact S g x f d hd hcard hInj hdeg k e
  · intro t T x hcard hInj hNz y d'
    exact shamir_t_minus_1_perfect_secrecy T x hcard hInj hNz y d'

set_option linter.concreteInstances false in
/-- **THEOREM 3.18 (`NIST P-521` INSTANTIATION):**
Instantiates `schnorr_nonce_reuse_key_recovery`, `frost_threshold_schnorr_exact`, and
`shamir_t_minus_1_perfect_secrecy` directly on `NIST P-521`'s exact 521-bit prime order `p521_n`! -/
theorem p521_schnorr_and_frost_instantiation
    [Fact (Nat.Prime p521_n)]
    {G : Type*} [AddCommGroup G] [Module (ZMod p521_n) G]
    {g : G} (hg : g ≠ 0) :
    (∀ d k e₁ e₂ : ZMod p521_n, e₁ ≠ e₂ →
      ((k + e₁ * d) - (k + e₂ * d)) * (e₁ - e₂)⁻¹ = d) ∧
    (∀ {t : ℕ} (S : Finset ℕ) (x : ℕ → ZMod p521_n)
       (f : (ZMod p521_n)[X]) (d : ZMod p521_n),
       f.eval 0 = d → S.card = t → Set.InjOn x S → f.degree < (t : WithBot ℕ) →
       ∀ (k : ℕ → ZMod p521_n) (e : ZMod p521_n),
       (∑ i ∈ S, (k i + e * lagrangeCoeffZero S x i * f.eval (x i))) • g =
         (∑ i ∈ S, k i • g) + e • (d • g)) ∧
    (∀ {t : ℕ} (T : Finset ℕ) (x : ℕ → ZMod p521_n),
       T.card + 1 = t → Set.InjOn x T → (∀ i ∈ T, x i ≠ 0) →
       ∀ (y : ℕ → ZMod p521_n) (d' : ZMod p521_n),
       ∃! f : (ZMod p521_n)[X], f.degree < (t : WithBot ℕ) ∧ f.eval 0 = d' ∧
         ∀ i ∈ T, f.eval (x i) = y i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d k e₁ e₂ hne
    exact (schnorr_nonce_reuse_key_recovery hg d k e₁ e₂ (k + e₁ * d) (k + e₂ * d)
      (schnorr_completeness g d k e₁) (schnorr_completeness g d k e₂) hne).1
  · intro t S x f d hd hcard hInj hdeg k e
    exact frost_threshold_schnorr_exact S g x f d hd hcard hInj hdeg k e
  · intro t T x hcard hInj hNz y d'
    exact shamir_t_minus_1_perfect_secrecy T x hcard hInj hNz y d'

end Section3SchnorrMuSig2FROST

/-! ## Section 4: Block-weight and migration estimates

For the signature tables we count only public keys and raw signatures as witness bytes.
We omit serialization overhead, scripts, block overhead and competing traffic. The 41-byte
case counts marginal inputs, excluding shared transaction costs. These are estimates under
fixed assumptions. They do not model complete transactions or actual block capacity. -/

section Section4BlockWeightThroughput

/-- Bitcoin consensus maximum block weight (`BIP-141`): `4,000,000` weight units (`WU`). -/
def maxBlockWeight : ℕ := 4_000_000

/-- Expected Bitcoin blocks per day (`6 blocks/hr × 24 hr = 144`). -/
def blocksPerDay : ℕ := 144

/-- Standard Bitcoin transaction base-byte geometries:
- `baseBytesBatchedInput = 41`: per-input marginal non-witness bytes in a batched consolidation tx,
- `baseBytesMigration1in1out = 94`: 1-in-1-out single-UTXO migration tx (`4+1+41+1+43+4`),
- `baseBytesStandard1in2out = 137`: 1-in-2-out standard payment tx (`94+43`). -/
def baseBytesBatchedInput : ℕ := 41
def baseBytesMigration1in1out : ℕ := 94
def baseBytesStandard1in2out : ℕ := 137

/-- Exact Bitcoin SegWit (`BIP-141`) transaction weight in weight units (`WU`):
non-witness base bytes count `4 WU/byte`; witness bytes receive the `4×` SegWit discount (`1 WU/byte`). -/
def txWeight (baseBytes witnessBytes : ℕ) : ℕ :=
  4 * baseBytes + witnessBytes

/-- Counterfactual legacy (non-SegWit) transaction weight where witness bytes would count `4 WU/byte`. -/
def txWeightNoDiscount (baseBytes witnessBytes : ℕ) : ℕ :=
  4 * (baseBytes + witnessBytes)

/-- Identical spends or marginal inputs of positive weight per full budget, ignoring block overhead -/
def txPerBlock (baseBytes witnessBytes : ℕ) : ℕ :=
  maxBlockWeight / txWeight baseBytes witnessBytes

/-- Exact integer ceiling division `⌈a / b⌉` for `b > 0`. -/
def ceilDiv (a b : ℕ) : ℕ :=
  (a + b - 1) / b

/-- Whole days for `utxos` spends at positive capacity `perBlock`
and `144` blocks per day (`100%` dedicated blockspace) -/
def migrationDays (utxos perBlock : ℕ) : ℕ :=
  ceilDiv utxos (perBlock * blocksPerDay)

/-- Exact SegWit `4×` discount structural bounds:
1. For any positive witness (`witnessBytes > 0`), SegWit strictly reduces transaction weight;
2. The discount factor never exceeds `4×` (`txWeightNoDiscount ≤ 4 * txWeight`). -/
theorem segwit_discount_strict_speedup (baseBytes witnessBytes : ℕ) (hw : 0 < witnessBytes) :
    txWeight baseBytes witnessBytes < txWeightNoDiscount baseBytes witnessBytes ∧
    txWeightNoDiscount baseBytes witnessBytes ≤ 4 * txWeight baseBytes witnessBytes := by
  unfold txWeight txWeightNoDiscount
  omega

/-- Monotonicity: larger witness size never increases per-block transaction capacity. -/
theorem txPerBlock_anti_of_witness_le (baseBytes w₁ w₂ : ℕ)
    (hpos : 0 < txWeight baseBytes w₁) (hle : w₁ ≤ w₂) :
    txPerBlock baseBytes w₂ ≤ txPerBlock baseBytes w₁ := by
  unfold txPerBlock txWeight at *
  exact Nat.div_le_div_left (by omega) hpos

/-- Exact ceiling division characterization: `b * ceilDiv a b ≥ a` and
`b * (ceilDiv a b - 1) < a` whenever `0 < a` and `0 < b`. -/
theorem ceilDiv_spec {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    a ≤ b * ceilDiv a b ∧ b * (ceilDiv a b - 1) < a := by
  unfold ceilDiv
  have h1 : a + b - 1 = b * ((a + b - 1) / b) + (a + b - 1) % b := (Nat.div_add_mod _ _).symm
  have h2 : (a + b - 1) % b < b := Nat.mod_lt _ hb
  have hpos : 1 ≤ (a + b - 1) / b := by
    have : b ≤ a + b - 1 := by omega
    exact (Nat.le_div_iff_mul_le hb).mpr (by omega)
  constructor
  · omega
  · have hmul : b * ((a + b - 1) / b - 1) + b = b * ((a + b - 1) / b) := by
      calc b * ((a + b - 1) / b - 1) + b
          = b * ((a + b - 1) / b - 1 + 1) := by ring
        _ = b * ((a + b - 1) / b) := by rw [Nat.sub_add_cancel hpos]
    omega

/-- Monotonicity of `migrationDays`: fewer transactions per block never decreases migration days. -/
theorem migrationDays_anti_of_perBlock_le {utxos p₁ p₂ : ℕ}
    (hu : 0 < utxos) (hp₁ : 0 < p₁) (hle : p₁ ≤ p₂) :
    migrationDays utxos p₂ ≤ migrationDays utxos p₁ := by
  unfold migrationDays
  have hb₁ : 0 < p₁ * blocksPerDay := Nat.mul_pos hp₁ (by decide)
  have hb₂ : 0 < p₂ * blocksPerDay := Nat.mul_pos (lt_of_lt_of_le hp₁ hle) (by decide)
  have hmul_le : p₁ * blocksPerDay ≤ p₂ * blocksPerDay := Nat.mul_le_mul_right blocksPerDay hle
  have h1 := (ceilDiv_spec hu hb₁).1
  have h2 := (ceilDiv_spec hu hb₂).2
  by_contra hlt
  push Not at hlt
  have hstep : ceilDiv utxos (p₁ * blocksPerDay) ≤ ceilDiv utxos (p₂ * blocksPerDay) - 1 := by omega
  have hbound : p₁ * blocksPerDay * ceilDiv utxos (p₁ * blocksPerDay) ≤
      p₂ * blocksPerDay * (ceilDiv utxos (p₂ * blocksPerDay) - 1) :=
    Nat.mul_le_mul hmul_le hstep
  omega

/-- Payload assumption counting only a public key and a raw signature -/
structure SigSizeSpec where
  pkBytes : ℕ
  sigBytes : ℕ

/-- Total witness payload bytes (`pkBytes + sigBytes`) of a `SigSizeSpec`. -/
def SigSizeSpec.witnessBytes (s : SigSizeSpec) : ℕ :=
  s.pkBytes + s.sigBytes

/-- Explicit public key and signature sizes for BIP-340 -/
def specBip340 : SigSizeSpec := ⟨32, 64⟩

/-- Suite hybrid with an explicit BIP-340 public key and signature -/
def SigSizeSpec.withBip340 (s : SigSizeSpec) : SigSizeSpec :=
  ⟨s.pkBytes + specBip340.pkBytes, s.sigBytes + specBip340.sigBytes⟩

/-- The suite hybrid adds exactly 96 payload bytes at any signature size -/
theorem withBip340_witnessBytes (s : SigSizeSpec) :
    s.withBip340.witnessBytes = s.witnessBytes + 96 := by
  simp only [SigSizeSpec.witnessBytes, SigSizeSpec.withBip340, specBip340]
  omega

def specP521 : SigSizeSpec := ⟨66, 132⟩
/-- Historical Sketch 73 experiment 3 assumption, absent from both SHRINCS drafts below -/
def specShrincsStateful : SigSizeSpec := ⟨32, 324⟩
def specHybridBip340ShrincsStateful : SigSizeSpec := specShrincsStateful.withBip340
def specFalcon512 : SigSizeSpec := ⟨897, 666⟩
def specMldsa44 : SigSizeSpec := ⟨1312, 2420⟩
def specHybridBip340Mldsa44 : SigSizeSpec := ⟨1344, 2484⟩
/-- Historical Sketch 73 stateless proxy (SLH-DSA-SHA2-128s) used by the original challenge -/
def specShrincsStateless : SigSizeSpec := ⟨32, 7856⟩

/-- Exact witness additivity of the two hybrid AND-combiners:
`Hybrid(EC, PQ)` adds exactly `pk_EC + sig_EC = 96 B` (`+96 WU`) to `PQ`! -/
theorem hybrid_and_witness_additive :
    specHybridBip340ShrincsStateful.witnessBytes =
      specBip340.witnessBytes + specShrincsStateful.witnessBytes ∧
    specHybridBip340Mldsa44.witnessBytes =
      specBip340.witnessBytes + specMldsa44.witnessBytes := by
  decide

/-- Historical Sketch 73 experiment 3 weights and capacities. The strict ordering uses the
fixed proxies above and applies only to that table.
1. **1-in-1-out migration tx (`94 B` base = `376 WU` base):**
   `BIP-340 (472 WU, 8474/blk) > P-521 (574 WU, 6968/blk) > SHRINCS-stateful (732 WU, 5464/blk)`
   `> Hybrid BIP-340+SHRINCS-stateful (828 WU, 4830/blk) > Falcon-512 (1939 WU, 2062/blk)`
   `> ML-DSA-44 (4108 WU, 973/blk) > Hybrid BIP-340+ML-DSA-44 (4204 WU, 951/blk)`
   `> SHRINCS-stateless (8264 WU, 484/blk)`.
2. **Batched-input consolidation marginal (`41 B` base = `164 WU`/input):**
   `15384 > 11049 > 7692 > 6493 > 2316 > 1026 > 1002 > 496` inputs/block.
3. **1-in-2-out standard payment tx (`137 B` base = `548 WU` base):**
   `6211 > 5361 > 4424 > 4000 > 1894 > 934 > 914 > 474` tx/block. -/
theorem block_capacity_ordering_bitcoin_3338 :
    -- (1) Exact 1-in-1-out migration tx weights & capacities (94 B base):
    (txWeight baseBytesMigration1in1out specBip340.witnessBytes = 472 ∧
     txWeight baseBytesMigration1in1out specP521.witnessBytes = 574 ∧
     txWeight baseBytesMigration1in1out specShrincsStateful.witnessBytes = 732 ∧
     txWeight baseBytesMigration1in1out specHybridBip340ShrincsStateful.witnessBytes = 828 ∧
     txWeight baseBytesMigration1in1out specFalcon512.witnessBytes = 1939 ∧
     txWeight baseBytesMigration1in1out specMldsa44.witnessBytes = 4108 ∧
     txWeight baseBytesMigration1in1out specHybridBip340Mldsa44.witnessBytes = 4204 ∧
     txWeight baseBytesMigration1in1out specShrincsStateless.witnessBytes = 8264) ∧
    (txPerBlock baseBytesMigration1in1out specBip340.witnessBytes = 8474 ∧
     txPerBlock baseBytesMigration1in1out specP521.witnessBytes = 6968 ∧
     txPerBlock baseBytesMigration1in1out specShrincsStateful.witnessBytes = 5464 ∧
     txPerBlock baseBytesMigration1in1out specHybridBip340ShrincsStateful.witnessBytes = 4830 ∧
     txPerBlock baseBytesMigration1in1out specFalcon512.witnessBytes = 2062 ∧
     txPerBlock baseBytesMigration1in1out specMldsa44.witnessBytes = 973 ∧
     txPerBlock baseBytesMigration1in1out specHybridBip340Mldsa44.witnessBytes = 951 ∧
     txPerBlock baseBytesMigration1in1out specShrincsStateless.witnessBytes = 484) ∧
    -- Strict decreasing block-capacity chain (1-in-1-out):
    (txPerBlock baseBytesMigration1in1out specShrincsStateless.witnessBytes <
     txPerBlock baseBytesMigration1in1out specHybridBip340Mldsa44.witnessBytes ∧
     txPerBlock baseBytesMigration1in1out specHybridBip340Mldsa44.witnessBytes <
     txPerBlock baseBytesMigration1in1out specMldsa44.witnessBytes ∧
     txPerBlock baseBytesMigration1in1out specMldsa44.witnessBytes <
     txPerBlock baseBytesMigration1in1out specFalcon512.witnessBytes ∧
     txPerBlock baseBytesMigration1in1out specFalcon512.witnessBytes <
     txPerBlock baseBytesMigration1in1out specHybridBip340ShrincsStateful.witnessBytes ∧
     txPerBlock baseBytesMigration1in1out specHybridBip340ShrincsStateful.witnessBytes <
     txPerBlock baseBytesMigration1in1out specShrincsStateful.witnessBytes ∧
     txPerBlock baseBytesMigration1in1out specShrincsStateful.witnessBytes <
     txPerBlock baseBytesMigration1in1out specP521.witnessBytes ∧
     txPerBlock baseBytesMigration1in1out specP521.witnessBytes <
     txPerBlock baseBytesMigration1in1out specBip340.witnessBytes) ∧
    -- (2) Exact batched-input marginal capacities (41 B base/input):
    (txPerBlock baseBytesBatchedInput specBip340.witnessBytes = 15384 ∧
     txPerBlock baseBytesBatchedInput specP521.witnessBytes = 11049 ∧
     txPerBlock baseBytesBatchedInput specShrincsStateful.witnessBytes = 7692 ∧
     txPerBlock baseBytesBatchedInput specHybridBip340ShrincsStateful.witnessBytes = 6493 ∧
     txPerBlock baseBytesBatchedInput specFalcon512.witnessBytes = 2316 ∧
     txPerBlock baseBytesBatchedInput specMldsa44.witnessBytes = 1026 ∧
     txPerBlock baseBytesBatchedInput specHybridBip340Mldsa44.witnessBytes = 1002 ∧
     txPerBlock baseBytesBatchedInput specShrincsStateless.witnessBytes = 496) ∧
    -- (3) Exact 1-in-2-out standard payment capacities (137 B base):
    (txPerBlock baseBytesStandard1in2out specBip340.witnessBytes = 6211 ∧
     txPerBlock baseBytesStandard1in2out specP521.witnessBytes = 5361 ∧
     txPerBlock baseBytesStandard1in2out specShrincsStateful.witnessBytes = 4424 ∧
     txPerBlock baseBytesStandard1in2out specHybridBip340ShrincsStateful.witnessBytes = 4000 ∧
     txPerBlock baseBytesStandard1in2out specFalcon512.witnessBytes = 1894 ∧
     txPerBlock baseBytesStandard1in2out specMldsa44.witnessBytes = 934 ∧
     txPerBlock baseBytesStandard1in2out specHybridBip340Mldsa44.witnessBytes = 914 ∧
     txPerBlock baseBytesStandard1in2out specShrincsStateless.witnessBytes = 474) := by
  decide

/-- Historical Sketch 73 whole-day estimates at 144 dedicated budgets per day for 100M and 180M UTXOs.
- **1-in-1-out (`94 B` base):**
  - `BIP-340`: `82 d` (`100M`) / `148 d` (`180M`)
  - `NIST P-521`: `100 d` / `180 d`
  - `SHRINCS-stateful`: `128 d` / `229 d`
  - `Hybrid BIP-340 + SHRINCS-stateful`: `144 d` / `259 d` (`+16 d` vs. pure `SHRINCS-stateful`!)
  - `Falcon-512`: `337 d` / `607 d`
  - `ML-DSA-44`: `714 d` / `1,285 d`
  - `Hybrid BIP-340 + ML-DSA-44`: `731 d` / `1,315 d` (`+17 d` = only `+2.34%` weight overhead!)
  - `SHRINCS-stateless`: `1,435 d` (`~3.93 yr`) / `2,583 d` (`~7.08 yr`)
- **Batched-input consolidation lower bound (`41 B` base/input):**
  `46 / 63 / 91 / 107 / 300 / 677 / 694 / 1,401` days (`100M`),
  `82 / 114 / 163 / 193 / 540 / 1,219 / 1,248 / 2,521` days (`180M`). -/
theorem utxo_migration_days_bounds :
    -- (1) 1-in-1-out (94 B base), 100M UTXOs:
    (migrationDays 100_000_000 (txPerBlock baseBytesMigration1in1out specBip340.witnessBytes) = 82 ∧
     migrationDays 100_000_000 (txPerBlock baseBytesMigration1in1out specP521.witnessBytes) = 100 ∧
     migrationDays 100_000_000 (txPerBlock baseBytesMigration1in1out specShrincsStateful.witnessBytes) = 128 ∧
     migrationDays 100_000_000 (txPerBlock baseBytesMigration1in1out specHybridBip340ShrincsStateful.witnessBytes) = 144 ∧
     migrationDays 100_000_000 (txPerBlock baseBytesMigration1in1out specFalcon512.witnessBytes) = 337 ∧
     migrationDays 100_000_000 (txPerBlock baseBytesMigration1in1out specMldsa44.witnessBytes) = 714 ∧
     migrationDays 100_000_000 (txPerBlock baseBytesMigration1in1out specHybridBip340Mldsa44.witnessBytes) = 731 ∧
     migrationDays 100_000_000 (txPerBlock baseBytesMigration1in1out specShrincsStateless.witnessBytes) = 1435) ∧
    -- (2) 1-in-1-out (94 B base), 180M UTXOs:
    (migrationDays 180_000_000 (txPerBlock baseBytesMigration1in1out specBip340.witnessBytes) = 148 ∧
     migrationDays 180_000_000 (txPerBlock baseBytesMigration1in1out specP521.witnessBytes) = 180 ∧
     migrationDays 180_000_000 (txPerBlock baseBytesMigration1in1out specShrincsStateful.witnessBytes) = 229 ∧
     migrationDays 180_000_000 (txPerBlock baseBytesMigration1in1out specHybridBip340ShrincsStateful.witnessBytes) = 259 ∧
     migrationDays 180_000_000 (txPerBlock baseBytesMigration1in1out specFalcon512.witnessBytes) = 607 ∧
     migrationDays 180_000_000 (txPerBlock baseBytesMigration1in1out specMldsa44.witnessBytes) = 1285 ∧
     migrationDays 180_000_000 (txPerBlock baseBytesMigration1in1out specHybridBip340Mldsa44.witnessBytes) = 1315 ∧
     migrationDays 180_000_000 (txPerBlock baseBytesMigration1in1out specShrincsStateless.witnessBytes) = 2583) ∧
    -- (3) Batched-input consolidation lower bound (41 B base/input), 100M & 180M UTXOs:
    (migrationDays 100_000_000 (txPerBlock baseBytesBatchedInput specBip340.witnessBytes) = 46 ∧
     migrationDays 100_000_000 (txPerBlock baseBytesBatchedInput specP521.witnessBytes) = 63 ∧
     migrationDays 100_000_000 (txPerBlock baseBytesBatchedInput specShrincsStateful.witnessBytes) = 91 ∧
     migrationDays 100_000_000 (txPerBlock baseBytesBatchedInput specHybridBip340ShrincsStateful.witnessBytes) = 107 ∧
     migrationDays 100_000_000 (txPerBlock baseBytesBatchedInput specFalcon512.witnessBytes) = 300 ∧
     migrationDays 100_000_000 (txPerBlock baseBytesBatchedInput specMldsa44.witnessBytes) = 677 ∧
     migrationDays 100_000_000 (txPerBlock baseBytesBatchedInput specHybridBip340Mldsa44.witnessBytes) = 694 ∧
     migrationDays 100_000_000 (txPerBlock baseBytesBatchedInput specShrincsStateless.witnessBytes) = 1401) ∧
    (migrationDays 180_000_000 (txPerBlock baseBytesBatchedInput specBip340.witnessBytes) = 82 ∧
     migrationDays 180_000_000 (txPerBlock baseBytesBatchedInput specP521.witnessBytes) = 114 ∧
     migrationDays 180_000_000 (txPerBlock baseBytesBatchedInput specShrincsStateful.witnessBytes) = 163 ∧
     migrationDays 180_000_000 (txPerBlock baseBytesBatchedInput specHybridBip340ShrincsStateful.witnessBytes) = 193 ∧
     migrationDays 180_000_000 (txPerBlock baseBytesBatchedInput specFalcon512.witnessBytes) = 540 ∧
     migrationDays 180_000_000 (txPerBlock baseBytesBatchedInput specMldsa44.witnessBytes) = 1219 ∧
     migrationDays 180_000_000 (txPerBlock baseBytesBatchedInput specHybridBip340Mldsa44.witnessBytes) = 1248 ∧
     migrationDays 180_000_000 (txPerBlock baseBytesBatchedInput specShrincsStateless.witnessBytes) = 2521) := by
  decide

/-- Historical Sketch 73 counterfactuals at a 94-byte base and 144 dedicated budgets per day.
1. The 5,556-day estimate for 100M spends uses the 7,856-byte SLH-DSA proxy.
2. Estimates 2-phase Commit-Reveal emergency rescue throughput (`Phase 1 Commit 472 WU` +
   `Phase 2 Reveal 504 WU` with EC sig = `976 WU` total $\implies$ `4,098` rescues/block, `170 d`
   for `100M` / `306 d` for `180M`; hash-only reveal without EC sig = `912 WU` $\implies$ `4,385`
   rescues/block, `159 d` / `286 d`). -/
theorem segwit_discount_and_commit_reveal_rescue_bounds :
    -- (1) Without SegWit 4x witness discount (94 B base, 100M UTXOs):
    (migrationDays 100_000_000
      (maxBlockWeight / txWeightNoDiscount baseBytesMigration1in1out specFalcon512.witnessBytes) = 1152 ∧
     migrationDays 100_000_000
      (maxBlockWeight / txWeightNoDiscount baseBytesMigration1in1out specMldsa44.witnessBytes) = 2661 ∧
     migrationDays 100_000_000
      (maxBlockWeight / txWeightNoDiscount baseBytesMigration1in1out specShrincsStateless.witnessBytes) = 5556) ∧
    -- (2) P2TR Key-Path BIP-340 reference (0 B witness pk + 64 B sig = 440 WU):
    (txWeight baseBytesMigration1in1out 64 = 440 ∧
     txPerBlock baseBytesMigration1in1out 64 = 9090 ∧
     migrationDays 100_000_000 (txPerBlock baseBytesMigration1in1out 64) = 77 ∧
     migrationDays 180_000_000 (txPerBlock baseBytesMigration1in1out 64) = 138) ∧
    -- (3) 2-Phase Commit-Reveal emergency rescue pair weight & days:
    (txWeight baseBytesMigration1in1out 96 + txWeight baseBytesMigration1in1out 128 = 976 ∧
     maxBlockWeight / 976 = 4098 ∧
     migrationDays 100_000_000 (maxBlockWeight / 976) = 170 ∧
     migrationDays 180_000_000 (maxBlockWeight / 976) = 306 ∧
     txWeight baseBytesMigration1in1out 96 + txWeight baseBytesMigration1in1out 64 = 912 ∧
     maxBlockWeight / 912 = 4385 ∧
     migrationDays 100_000_000 (maxBlockWeight / 912) = 159 ∧
     migrationDays 180_000_000 (maxBlockWeight / 912) = 286) := by
  decide

/-! ### SHRINCS payload estimates by draft

The opening post in [Delving Bitcoin #3338](https://delvingbitcoin.org/t/3338/1) links to
[f6ec72bc](https://github.com/SHRINCS/shrincs-bip/blob/f6ec72bce4835a4b881a759c464c34c1aeb6d7a8/SHRINCS.md#L82-L86).
[BIP 363 draft 0.2.0](https://github.com/SHRINCS/shrincs-bip/blob/72c56c18557e030ac49fe7ade8ba054685540d03/SHRINCS.md#L83-L89)
reduces the index cap from 64 to 32 bits. Both count the indicator in the raw signature.
The BIP-340 pair is the suite's hypothetical hybrid. -/

namespace Shrincs

/-- Two snapshots of the SHRINCS size rules -/
inductive Draft
  | delving3338
  | bip363v020

/-- Leaf depth in the size formula, without assumptions about a signer's tree or schedule -/
abbrev Depth := { d : ℕ // 1 ≤ d ∧ d ≤ 255 }

/-- Shallowest leaf in either draft -/
def shallow : Depth := ⟨1, by decide⟩

/-- Deepest leaf in either draft -/
def deep : Depth := ⟨255, by decide⟩

/-- Key and stateful signature, including the variable index and 16 bytes per path node -/
def stateful (v : Draft) (d : Depth) : SigSizeSpec :=
  let bits := match v with
    | .delving3338 => 64
    | .bip363v020 => 32
  ⟨48, 1 + 16 + ceilDiv (min d.val bits) 8 + 2 + 512 + 16 * d.val⟩

/-- Both drafts use the same stateless key size and signature size -/
def stateless : SigSizeSpec := ⟨48, 1 + 16 + 2240 + 3520⟩

/-- The raw signature endpoints and the common stateless size in bytes -/
theorem signature_sizes (v : Draft) :
    (stateful v shallow).sigBytes = 548 ∧
    (stateful .delving3338 deep).sigBytes = 4619 ∧
    (stateful .bip363v020 deep).sigBytes = 4615 ∧
    stateless.sigBytes = 5777 := by
  cases v <;> decide

/-- At every allowed depth the signature size lies between its draft’s endpoints -/
theorem stateful_size_bounds (v : Draft) (d : Depth) :
    (stateful v shallow).sigBytes ≤ (stateful v d).sigBytes ∧
    (stateful v d).sigBytes ≤ (stateful v deep).sigBytes := by
  obtain ⟨lo, hi⟩ := d.property
  cases v <;> dsimp [stateful, shallow, deep, ceilDiv] <;> omega

/-- For ordered depths, a fixed base and fixed extra payload (0 alone or 96 for the hybrid),
weight and whole days cannot decrease, and capacity cannot increase.
Assume positive demand and room for at least one of the larger spends -/
theorem stateful_monotonicity (v : Draft) (a b : Depth) (hab : a.val ≤ b.val)
    (base extra utxos : ℕ) (hu : 0 < utxos)
    (hfit : 0 < txPerBlock base ((stateful v b).witnessBytes + extra)) :
    let x := (stateful v a).witnessBytes + extra
    let y := (stateful v b).witnessBytes + extra
    txWeight base x ≤ txWeight base y ∧
    txPerBlock base y ≤ txPerBlock base x ∧
    migrationDays utxos (txPerBlock base x) ≤ migrationDays utxos (txPerBlock base y) := by
  intro x y
  have hxy : x ≤ y := by
    dsimp [x, y, SigSizeSpec.witnessBytes, stateful, ceilDiv]
    omega
  have hpos : 0 < txWeight base x := by
    dsimp [txWeight, x, SigSizeSpec.witnessBytes, stateful]
    omega
  have hc := txPerBlock_anti_of_witness_le base x y hpos hxy
  exact ⟨Nat.add_le_add_left hxy _, hc, migrationDays_anti_of_perBlock_le hu hfit hc⟩

/-- Estimates for identical spends at one base size and 144 full budgets per day -/
structure Estimate where
  weight : ℕ
  perBlock : ℕ
  days100M : ℕ
  days180M : ℕ
  deriving DecidableEq

/-- Return no estimate if even one spend would exceed the budget -/
def estimateAt (base : ℕ) (s : SigSizeSpec) : Option Estimate :=
  match txPerBlock base s.witnessBytes with
  | 0 => none
  | n + 1 => some ⟨txWeight base s.witnessBytes, n + 1, migrationDays 100_000_000 (n + 1),
      migrationDays 180_000_000 (n + 1)⟩

/-- A base size has no estimate exactly when its modeled capacity is zero -/
theorem estimateAt_none_iff (base : ℕ) (s : SigSizeSpec) :
    estimateAt base s = none ↔ txPerBlock base s.witnessBytes = 0 := by
  unfold estimateAt
  cases txPerBlock base s.witnessBytes <;> simp

/-- Independent estimates in base-byte order 41 (marginal input), 94 (one output), 137 (two outputs) -/
def estimates (s : SigSizeSpec) : Option Estimate × Option Estimate × Option Estimate :=
  (estimateAt baseBytesBatchedInput s, estimateAt baseBytesMigration1in1out s,
    estimateAt baseBytesStandard1in2out s)

/-- Both drafts agree at depth 1 and on the stateless path, alone and with BIP-340 -/
theorem common_estimates (v : Draft) :
    estimates (stateful v shallow) =
      (some ⟨760, 5263, 132, 238⟩, some ⟨972, 4115, 169, 304⟩, some ⟨1144, 3496, 199, 358⟩) ∧
    estimates (stateful v shallow).withBip340 =
      (some ⟨856, 4672, 149, 268⟩, some ⟨1068, 3745, 186, 334⟩, some ⟨1240, 3225, 216, 388⟩) ∧
    estimates stateless =
      (some ⟨5989, 667, 1042, 1875⟩, some ⟨6201, 645, 1077, 1938⟩, some ⟨6373, 627, 1108, 1994⟩) ∧
    estimates stateless.withBip340 =
      (some ⟨6085, 657, 1057, 1903⟩, some ⟨6297, 635, 1094, 1969⟩, some ⟨6469, 618, 1124, 2023⟩) := by
  cases v <;> decide

/-- At depth 255 only the 41-byte base gives different capacities across the two drafts -/
theorem deep_estimates :
    estimates (stateful .delving3338 deep) =
      (some ⟨4831, 827, 840, 1512⟩, some ⟨5043, 793, 876, 1577⟩, some ⟨5215, 767, 906, 1630⟩) ∧
    estimates (stateful .delving3338 deep).withBip340 =
      (some ⟨4927, 811, 857, 1542⟩, some ⟨5139, 778, 893, 1607⟩, some ⟨5311, 753, 923, 1661⟩) ∧
    estimates (stateful .bip363v020 deep) =
      (some ⟨4827, 828, 839, 1510⟩, some ⟨5039, 793, 876, 1577⟩, some ⟨5211, 767, 906, 1630⟩) ∧
    estimates (stateful .bip363v020 deep).withBip340 =
      (some ⟨4923, 812, 856, 1540⟩, some ⟨5135, 778, 893, 1607⟩, some ⟨5307, 753, 923, 1661⟩) := by
  decide

/-- For the 94-byte base in either draft, both stateful rows cross the Falcon and
ML-DSA rows between the two depths. This comparison makes no claim of a fixed rank -/
theorem capacity_rank_reversal (v : Draft) :
    let cap := fun s : SigSizeSpec => txPerBlock baseBytesMigration1in1out s.witnessBytes
    cap stateless < cap (stateful v deep).withBip340 ∧
    cap (stateful v deep).withBip340 < cap (stateful v deep) ∧
    cap (stateful v deep) < cap specHybridBip340Mldsa44 ∧
    cap specHybridBip340Mldsa44 < cap specMldsa44 ∧
    cap specMldsa44 < cap specFalcon512 ∧
    cap specFalcon512 < cap (stateful v shallow).withBip340 ∧
    cap (stateful v shallow).withBip340 < cap (stateful v shallow) ∧
    cap (stateful v shallow) < cap specP521 ∧ cap specP521 < cap specBip340 := by
  cases v <;> decide

/-- Counterfactual 100M stateless spends at 94 base bytes without the witness discount -/
theorem stateless_no_discount :
    migrationDays 100_000_000
      (maxBlockWeight / txWeightNoDiscount baseBytesMigration1in1out stateless.witnessBytes) =
      4134 := by
  decide

end Shrincs

end Section4BlockWeightThroughput

end RhoFloor.BitcoinHybridAndThresholdSchnorrFloor
