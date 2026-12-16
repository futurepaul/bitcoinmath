module
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.ZMod.Basic

@[expose] public section
noncomputable section
namespace RhoFloor.Track101
open Real Filter Topology Finset

def cap (n w K : ℕ) := min n (Nat.sqrt (w^K))

theorem job_clock {n w K r : ℕ} (hr : r ≤ n) :
    r*cap n w K ≤ n^2 ∧ n*cap n w K ≤ n^2 ∧
    r*n^20 ≤ n^21 ∧ r*2^cap n w K*n^20 ≤ n^21*2^(w^K) := by
  have h : cap n w K ≤ n := min_le_left _ _
  have e : cap n w K ≤ w^K := (min_le_right _ _).trans (Nat.sqrt_le_self _)
  have p : r*n^20 ≤ n^21 := by rw [show n^21 = n*n^20 by ring]; gcongr
  refine ⟨by rw [sq]; gcongr,by rw [sq]; gcongr,p,?_⟩
  rw [mul_right_comm]
  exact Nat.mul_le_mul p (Nat.pow_le_pow_right (by decide) e)

-- The subtype accepts precisely when every sequential continuation succeeds.
theorem sequential {r : ℕ} (P : Fin r → Type) [∀ i, Fintype (P i)]
    (ok : (i : Fin r) → P i → Bool) :
    (∃ e : {p : ∀ i, P i // ∀ i, ok i (p i)} ≃ ((i : Fin r) → {x // ok i x}),
      ∀ p i, (e p i).val = p.val i) ∧
    Fintype.card {p : ∀ i, P i // ∀ i, ok i (p i)} =
      ∏ i, Fintype.card {x // ok i x} := by
  let e : {p : ∀ i, P i // ∀ i, ok i (p i)} ≃ ((i : Fin r) → {x // ok i x}) :=
    ⟨fun p i => ⟨p.val i,p.property i⟩,fun p => ⟨fun i => (p i).val,fun i => (p i).property⟩,
      fun _ => rfl,fun _ => rfl⟩
  exact ⟨⟨e,fun _ _ => rfl⟩,(Fintype.card_congr e).trans Fintype.card_pi⟩

def joinedPaths (valid : Bool) (mode : Option Bool) (counts : List ℕ) : ℕ :=
  if valid then mode.elim counts.prod Bool.toNat else 0

theorem modes (m : Option Bool) (a : List ℕ) (b : Bool) :
    joinedPaths false m a = 0 ∧ joinedPaths true (some b) a = b.toNat ∧
    joinedPaths true none [] = 1 ∧ (joinedPaths true none a : ZMod 2) =
    (a.map (fun n => (n : ZMod 2))).prod ∧ joinedPaths true none [2] % 2 = 0 := by
  refine ⟨rfl,rfl,rfl,?_,rfl⟩
  change (a.prod : ZMod 2) = _
  induction a with
  | nil => simp
  | cons x a ih => rw [List.prod_cons, Nat.cast_mul, ih]; rfl

-- One postorder step. Each child has its own assignment type and receives a
-- possibly different slice of the local tuple x. Instantiation at leaves uses Fin 0.
theorem postorder {I X B : Type} [Fintype I] [DecidableEq I] [Fintype X]
    {P : I → Type} [∀ i, Fintype (P i)] (node : B → X → ZMod 2)
    (child : (i : I) → X → P i → ZMod 2) (b : B) :
    (∑ x, ∑ p : ∀ i, P i, node b x * ∏ i, child i x (p i)) =
    ∑ x, node b x * ∏ i, ∑ p, child i x p := by
  simp_rw [Fintype.prod_sum, mul_sum]

-- H contains the exposed coordinates exactly once, even on heavy-heavy edges.
-- split is a partition of indices, free of any assumption about parity.
theorem heavy_exposure {I H X : Type} [Fintype I] [DecidableEq I] [Fintype H] [Fintype X]
    {P : I → Type} [∀ i, Fintype (P i)] (split : X ≃ H × ((i : I) → P i))
    (heavy : H → ZMod 2) (light : (i : I) → H → P i → ZMod 2) :
    (∑ x, heavy (split x).1 * ∏ i, light i (split x).1 ((split x).2 i)) =
    ∑ h, heavy h * ∏ i, ∑ p, light i h p := by
  rw [← Equiv.sum_comp split.symm, Fintype.sum_prod_type]
  simp_rw [Equiv.apply_symm_apply, Fintype.prod_sum, mul_sum]

theorem matched_copy {X : Type} [Fintype X] [DecidableEq X] (a : X) (f : X → ZMod 2) :
    (∑ b, if a = b then f b else 0) = f a := by simp

-- Universal deterministic mode, with malformed inputs and timeout rejecting.
def deterministic (program : ℕ → Option Bool) (n : ℕ) : Bool :=
  (program (n^100)).getD false

def endpoint (mode : Bool) (program : ℕ → Option Bool) (n : ℕ) (fourier : Bool) : Bool :=
  if mode then fourier else deterministic program n

theorem endpoint_pins (p : ℕ → Option Bool) (n : ℕ) (v : Bool) :
    endpoint false p n v = (p (n^100)).getD false ∧ endpoint true p n v = v ∧
    endpoint false (fun _ => some true) n v = true ∧
    endpoint false (fun _ => none) n v = false := by
  simp [endpoint,deterministic]

theorem word_cap {n : ℕ} (hn : 1 < n) : 2^(Nat.clog 2 n) ≤ 2*n := by
  have h := Nat.pow_pred_clog_lt_self 2 hn
  exact (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show Nat.clog 2 n ≤ (Nat.clog 2 n).pred+1 by rw [Nat.pred_eq_sub_one]; omega)).trans
    (by rw [pow_succ']; gcongr)

theorem table_budget {n w r : ℕ} (hr : r ≤ n) (hw : 2^w ≤ 2*n)
    (b c h : Fin r → ℕ) (fit : ∀ i, b i+c i+h i ≤ w) :
    (∀ i, 2^b i ≤ 2^(b i+c i+h i) ∧ 2^(b i+c i+h i) ≤ 2*n) ∧
    (∑ i, 2^b i) ≤ 2*n^2 ∧ (∑ i, 2^(b i+c i+h i)) ≤ 2*n^2 ∧
    (∑ i, 2^(b i+c i+h i)) * ((∑ i, 2^b i)+n^20) ≤ 2*n^2*(2*n^2+n^20) := by
  have h1 (i) : 2^b i ≤ 2^(b i+c i+h i) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 (i) : 2^(b i+c i+h i) ≤ 2*n := (Nat.pow_le_pow_right (by decide) (fit i)).trans hw
  have u : (∑ i, 2^(b i+c i+h i)) ≤ 2*n^2 := by
    calc
      _ ≤ ∑ _i : Fin r, 2*n := sum_le_sum fun i _ => h2 i
      _ = r*(2*n) := by simp
      _ ≤ n*(2*n) := by gcongr
      _ = _ := by ring
  have v := (sum_le_sum (s := univ) fun i _ => h1 i).trans u
  exact ⟨fun i => ⟨h1 i,h2 i⟩,v,u,Nat.mul_le_mul u (Nat.add_le_add_right v _)⟩

theorem irregular_instance :
    (∑ x : Bool × (Fin 2 → Bool), if x.2 0 = x.1 ∧ x.2 1 = x.1 ∧ x.1 then
      (1 : ZMod 2) else 0) = 1 ∧
    (∀ i : Fin 2, (if i = 0 then 1 else 0) + 1 + 1 ≤ Nat.clog 2 8) ∧
    cap 3 2 20 = 3 := by
  refine ⟨by decide,by decide,?_⟩
  unfold cap
  norm_num [min_eq_left,Nat.le_sqrt]

-- A single machine guesses all jobs. The right side is exactly what the
-- deterministic implementation computes by enumerating one tape at a time.
theorem parity_qp {n r K : ℕ} (hr : r ≤ n)
    (test : Fin r → (Fin (cap n (Nat.clog 2 n) K) → Bool) → Bool) :
    let G := cap n (Nat.clog 2 n) K
    let accept := fun (i : Fin r) p => if test i p then (1:ZMod 2) else 0
    r*G ≤ n^2 ∧ r*n^20 ≤ n^21 ∧ r*2^G*n^20 ≤ n^21*2^((Nat.clog 2 n)^K) ∧
    Fintype.card (Fin G → Bool) = 2^G ∧
    (∑ p : Fin r → Fin G → Bool, ∏ i, accept i (p i)) = ∏ i, ∑ p, accept i p := by
  intro G accept
  obtain ⟨a,_,b,c⟩ := job_clock (w := Nat.clog 2 n) (K := K) hr
  exact ⟨a,b,c,by simp,(Fintype.prod_sum accept).symm⟩

theorem polynomial_two {n : ℕ} (hn : 1 < n) : 2^cap n (Nat.clog 2 n) 2 ≤ 2*n := by
  apply le_trans _ (word_cap hn)
  apply Nat.pow_le_pow_right (by decide)
  unfold cap
  exact (min_le_right _ _).trans (by rw [sq,Nat.sqrt_eq])

theorem jobs_model :
    joinedPaths true none [2,3,5] = 30 ∧
    Fintype.card (Fin (cap 8 3 2) → Bool) = 8 ∧ (0:ℕ)*cap 0 0 1 ≤ 0^2 := by
  refine ⟨rfl,?_,by simp⟩
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  unfold cap
  rw [sq,Nat.sqrt_eq]; norm_num

end RhoFloor.Track101
