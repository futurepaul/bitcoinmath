module

public import RhoFloor.Frontier.Track89Frame

@[expose] public section
namespace RhoFloor.Track89

open Finset Matrix
open scoped Matrix
noncomputable section

variable {n m r : ℕ} {Ω : Type}

theorem independent_strip (Y : Matrix (Fin m) (Fin n) Bit) (hr : r < Y.rank) :
    ∃ ι : Fin (r+1) → Fin m, ∀ U : Matrix (Fin (r+1)) (Fin r) Bit,
      ∃ j, ∀ v : Fin r → Bit, ∃ i, Y (ι i) j ≠ (U *ᵥ v) i := by
  classical
  obtain ⟨κ,f,hf,hs,hi⟩ := exists_linearIndependent' Bit Y.row
  let : Finite κ := Finite.of_injective f hf
  let := Fintype.ofFinite κ
  rw [rank_eq_finrank_span_row,← hs,finrank_span_eq_card hi] at hr
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (r+1)) ≤ Fintype.card κ by simpa using hr)
  refine ⟨f ∘ e,fun U => ?_⟩
  by_contra! h
  choose v hv using h
  let V : Matrix (Fin r) (Fin n) Bit := of (fun k j => v j k)
  have eq : (U*V).row = (Y.row ∘ f) ∘ e := by
    funext i j
    exact (hv j i).symm
  have hk := uv_rank U V
  rw [rank_eq_finrank_span_row,eq,finrank_span_eq_card (hi.comp e e.injective),Fintype.card_fin] at hk
  omega

def signBit (b : Bit) : ℝ := if b = 0 then 1 else -1

theorem sign_sum (x : ℕ → Bit) (k : ℕ) :
    signBit (∑ i ∈ range k, x i) = ∏ i ∈ range k, signBit (x i) := by
  have hm : ∀ a b, signBit (a+b) = signBit a*signBit b := by
    intro a b
    have splitB : ∀ x : Bit, x = 0 ∨ x = 1 := by decide
    rcases splitB a with rfl|rfl <;> rcases splitB b with rfl|rfl <;>
      simp [signBit,show (1:Bit)+1 = 0 by decide]
  induction k with
  | zero => simp [signBit]
  | succ k ih => rw [prod_range_succ,sum_range_succ,hm,ih]

def budget (r : ℕ) := r^2+3*r+1

def indicator {A : Type} [DecidableEq A] (read : Ω → A) (a : A) : Ω → ℝ :=
  fun ω => if read ω = a then 1 else 0

def prefixSpin (P : Ω → ℝ) (z : ℕ → Ω → ℝ) (k : ℕ) := P * ∏ i ∈ range k, z i

/-- q at the two ends is constant. At the next slots it is a leaf,
and in the interior it is the intervening tree wire. -/
structure StripTests (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (P : Ω → ℝ) (x : ℕ → Bit)
    (target : Bit) (r : ℕ) where
  z : ℕ → Ω → ℝ
  q : ℕ → Ω → ℝ
  input : ℕ → Ω → Bit
  start : q 0 = fun _ => signBit target
  finish : q r = 1
  fixed : ∀ i < r, ∀ ω, P ω ≠ 0 → input i ω = x i
  product : ∀ i < r, r*(r+2)+i+2 ≤ budget r →
    E (prefixSpin P z i * z i) = E (prefixSpin P z i * fun ω => signBit (input i ω))
  tree : ∀ i < r, r*(r+2)+i+2 ≤ budget r →
    E (prefixSpin P z i * q i) = E (prefixSpin P z i * (z i * q (i+1)))

theorem strip_zero (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (P : Ω → ℝ) (x : ℕ → Bit)
    (target : Bit) (T : StripTests E P x target r)
    (h : target ≠ ∑ i ∈ range r, x i) : E P = 0 := by
  have cost (i : ℕ) (hi : i < r) : r*(r+2)+i+2 ≤ budget r := by unfold budget; nlinarith
  have tree (i : ℕ) (hi : i ≤ r) :
      E (prefixSpin P T.z i * T.q i) = signBit target * E P := by
    induction i with
    | zero =>
      rw [T.start]
      have eq : prefixSpin P T.z 0 * (fun _ => signBit target) = signBit target • P := by
        ext; simp [prefixSpin,mul_comm]
      rw [eq,map_smul,smul_eq_mul]
    | succ k ih =>
      rw [← ih (by omega),T.tree k hi (cost k hi)]
      simp [prefixSpin,prod_range_succ,mul_assoc]
  have leaf (i : ℕ) (hi : i ≤ r) :
      E (prefixSpin P T.z i) = signBit (∑ j ∈ range i, x j) * E P := by
    rw [sign_sum]
    induction i with
    | zero => simp [prefixSpin]
    | succ k ih =>
      have step : prefixSpin P T.z (k+1) = prefixSpin P T.z k * T.z k := by
        simp [prefixSpin,prod_range_succ,mul_assoc]
      have eq : prefixSpin P T.z k * (fun ω => signBit (T.input k ω)) =
          signBit (x k) • prefixSpin P T.z k := by
        funext ω
        by_cases hz : P ω = 0
        · simp [prefixSpin,hz]
        simp [T.fixed k hi ω hz,mul_comm]
      rw [step,T.product k hi (cost k hi),eq,map_smul,smul_eq_mul,ih (by omega),prod_range_succ]
      ring
  have ht := tree r le_rfl
  rw [T.finish,mul_one,leaf r le_rfl] at ht
  have inj : Function.Injective signBit := by
    intro a b
    have splitB : ∀ x : Bit, x = 0 ∨ x = 1 := by decide
    rcases splitB a with rfl|rfl <;> rcases splitB b with rfl|rfl <;> norm_num [signBit]
  exact (mul_eq_zero.mp (by rw [sub_mul,ht,sub_self] :
    (signBit (∑ i ∈ range r, x i) - signBit target)*E P = 0)).resolve_left
      (sub_ne_zero.mpr (inj.ne h.symm))


theorem sum_indicators {A : Type} [Fintype A] [DecidableEq A] (read : Ω → A) :
    ∑ a, indicator read a = 1 := by
  ext ω
  simp [Finset.sum_apply,indicator]

def fixedBits (U : Matrix (Fin (r+1)) (Fin r) Bit) (i : Fin (r+1)) (v : Fin r → Bit)
    (k : ℕ) := if h : k < r then U i ⟨k,h⟩ * v ⟨k,h⟩ else (0 : Bit)

theorem wire_upper (Y : Matrix (Fin m) (Fin n) Bit) (hr : r < Y.rank)
    (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (hn : E 1 = 1)
    (rows : (Fin (r+1) → Fin m) → Ω → Matrix (Fin (r+1)) (Fin r) Bit)
    (cols : Fin n → Ω → Fin r → Bit)
    (tests : ∀ ι U j v i, Nonempty (StripTests E (indicator (rows ι) U * indicator (cols j) v)
      (fixedBits U i v) (Y (ι i) j) r)) : False := by
  classical
  obtain ⟨ι,hι⟩ := independent_strip Y hr
  have van (U) : E (indicator (rows ι) U) = 0 := by
    obtain ⟨j,hj⟩ := hι U
    rw [← mul_one (indicator (rows ι) U),← sum_indicators (cols j),mul_sum,map_sum]
    apply sum_eq_zero
    intro v _
    obtain ⟨i,hi⟩ := hj v
    obtain ⟨T⟩ := tests ι U j v i
    apply strip_zero E _ _ _ T
    rw [← Fin.sum_univ_eq_sum_range]
    simpa [fixedBits,mulVec,dotProduct] using hi
  rw [← sum_indicators (rows ι),map_sum,sum_eq_zero (fun U _ => van U)] at hn
  exact zero_ne_one hn
