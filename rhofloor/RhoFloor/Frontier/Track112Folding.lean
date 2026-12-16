module
public import RhoFloor.Frontier.Track112Wires

@[expose] public section
noncomputable section
namespace RhoFloor.Track112
open Finset Track105
open scoped Classical

variable {u t : ℕ}

def bankChain (x : Fin t → Cube u) := 1 + ∏ i, (1 + ∏ j, x i j)

theorem legal_bank (s d B g i : ℕ) (low : d+2 < B) (cap : 2*B+g+1 < s)
    (idx : i < B) : d+2 ≤ B+i ∧ B+i < 2*B ∧
      (B+i) % (d+2+2*B+g) = B+i ∧ 0 < s-g-2*B-1 := by
  exact ⟨by omega,by omega,Nat.mod_eq_of_lt (by omega),by omega⟩

theorem exceptional_address (x : Cube u) :
    (∏ j, x j) = if x = (fun _ => 1) then 1 else 0 := by
  have bin : ∀ v : Bit, v = 0 ∨ v = 1 := by decide
  have h (i) : x i = if x i = 1 then 1 else 0 := by rcases bin (x i) with h|h <;> simp [h]
  rw [prod_congr rfl (fun i _ => h i),prod_boole]
  simp [funext_iff]

theorem odd_chain (ht : 0 < t) (hu : 0 < u) :
    (∑ x : Fin t → Cube u, bankChain x) = 1 := by
  have even (n : ℕ) (pos : 0 < n) : (∑ _ : Cube n, (1:Bit)) = 0 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    simp only [sum_const,card_univ,Cube,Fintype.card_fun,Fintype.card_fin,
      show Fintype.card Bit = 2 by decide,pow_succ,mul_smul,two_smul,CharTwo.add_self_eq_zero,smul_zero]
  have one : (∑ x : Cube u, (1 + ∏ j, x j)) = 1 := by
    rw [sum_add_distrib,even _ hu,zero_add]
    simp_rw [exceptional_address]
    simp
  let e : Cube (t*u) ≃ (Fin t → Cube u) :=
    (finProdFinEquiv.symm.arrowCongr (Equiv.refl Bit)).trans (Equiv.curry _ _ _)
  unfold bankChain
  rw [sum_add_distrib,← e.sum_comp (fun _ => (1:Bit)),even _ (Nat.mul_pos ht hu),zero_add,
    ← Fintype.prod_sum (fun _ : Fin t => fun x : Cube u => 1+∏ j, x j)]
  simp [one]

theorem chain_degree (ht : 0 < t) (hu : 0 < u) (d : ℕ)
    (bound : Degree d (bankChain (u := u) (t := t))) : t*u ≤ d := by
  by_contra! small
  let e : Cube (t*u) ≃ (Fin t → Cube u) :=
    (finProdFinEquiv.symm.arrowCongr (Equiv.refl Bit)).trans (Equiv.curry _ _ _)
  have h := cube_parity _ _ e (by intros; rfl) _ bound small
  rw [e.sum_comp,odd_chain ht hu] at h
  exact one_ne_zero h

theorem chain_upper (t u : ℕ) : Degree (t*u) (bankChain (u := u) (t := t)) := by
  apply degree_sum _ _ _ (degree_const _ _)
  have h (i : Fin t) : Degree u (fun x : Fin t → Cube u => 1 + ∏ j, x i j) := by
    apply degree_sum _ _ _ (degree_const _ _)
    have coord (j : Fin u) : Degree 1 (fun x : Fin t → Cube u => x i j) := by
      rw [degree_step]; intro v; rw [degree_base]; intros; simp [derivBit]
    simpa using system_degree univ 1 (fun j (x : Fin t → Cube u) => x i j)
      (fun j _ => coord j)
  simpa using system_degree univ u (fun i (x : Fin t → Cube u) => 1 + ∏ j, x i j)
    (fun i _ => h i)

theorem extension_degree {X : Type} [AddCommGroup X] (c : X → Bit)
    (embed : (Fin t → Cube u) → X) (linear : ∀ x y, embed (x+y) = embed x+embed y)
    (base : X) (same : ∀ x, c (embed x+base) = bankChain x)
    (ht : 0 < t) (hu : 0 < u) (e : ℕ) (degree : Degree e c) : t*u ≤ e := by
  have bound := Track106.restrict_degree embed linear _ _ (degree_shift _ _ degree base)
  simp only [same] at bound
  exact chain_degree ht hu e bound

variable {W : Type} [Fintype W] [DecidableEq W]

def hist (pool : List W) (w : W) := pool.count w

def bump (h : W → ℕ) (v w : W) := h w + if v = w then 1 else 0

def weight (z : W) (extra : ℕ) (h : W → ℕ) (w : W) :=
  h w + if w = z then extra else 0

omit [Fintype W] in
theorem pointer_multiplicity (z : W) (extra : ℕ) (p : List W) :
    hist (p ++ List.replicate extra z) = weight z extra (hist p) := by
  funext w
  by_cases eq : w = z
  · simp [hist,weight,eq]
  simp [hist,weight,eq,List.count_replicate,Ne.symm eq]

omit [Fintype W] in
theorem update_hist (v : W) (p : List W) : hist (p++[v]) = bump (hist p) v := by
  funext w
  by_cases eq : v = w <;> simp [hist,bump,eq]

def sumPool (p : List W) (f : W → ℕ) := (p.map f).sum

theorem histogram_sum (p : List W) (f : W → ℕ) :
    sumPool p f = ∑ x, hist p x * f x := by
  induction p with
  | nil => simp [hist,sumPool]
  | cons x p ih =>
    have h (y) : hist (x::p) y = hist p y + if x = y then 1 else 0 := by
      by_cases e : x = y <;> simp [hist,e]
    simp only [h,add_mul,sum_add_distrib,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,
      ite_true,← ih]
    simp [sumPool,add_comm]

-- Separate the output field from the head-to-tail list of record surpluses.
def rawFold (op : Fin 16 → W → W → W) (z target : W) (finalExtra : ℕ) : List ℕ → List W → ℕ
  | [], p => hist (p ++ List.replicate finalExtra z) target
  | e::es, p =>
    let q := p ++ List.replicate e z
    sumPool q fun x => sumPool q fun y => ∑ c, rawFold op z target finalExtra es (p++[op c x y])

def histFold (op : Fin 16 → W → W → W) (z target : W) (finalExtra : ℕ) : List ℕ → (W → ℕ) → ℕ
  | [], h => weight z finalExtra h target
  | e::es, h =>
    let w := weight z e h
    ∑ x, w x * ∑ y, w y * ∑ c, histFold op z target finalExtra es (bump h (op c x y))

theorem histogram_dp (op : Fin 16 → W → W → W) (z target : W) (finalExtra : ℕ)
    (es : List ℕ) (p : List W) :
    rawFold op z target finalExtra es p = histFold op z target finalExtra es (hist p) := by
  induction es generalizing p with
  | nil => simp [rawFold,histFold,pointer_multiplicity]
  | cons e es ih =>
    simp only [rawFold,histFold,histogram_sum,pointer_multiplicity,ih,update_hist]

theorem fair_truth_bit (x y : Bool) :
    #{f : Bool → Bool → Bool | f x y} = 8 := by
  cases x <;> cases y <;> decide +kernel

theorem one_row {d s : ℕ} (P w₁ : ℕ) (w : Fin d → ℕ) (v : Fin s → ℕ)
    (x : Row d) (gate : Fin s → ℕ) (balance : ∀ i, 2*gate i = P) :
    2*(P*w₁+(∑ j, P*w j*(x j).toNat)+∑ i, gate i*v i) =
      P*(2*w₁+2*(∑ j, w j*(x j).toNat)+∑ i, v i) := by
  have e : 2*∑ i, gate i*v i = P*∑ i, v i := by
    rw [mul_sum,mul_sum]
    exact sum_congr rfl fun i _ => by rw [← mul_assoc,balance]
  have r : ∑ j, P*w j*(x j).toNat = P*∑ j, w j*(x j).toNat := by simp [mul_sum,mul_assoc]
  rw [r]
  linarith

end RhoFloor.Track112
