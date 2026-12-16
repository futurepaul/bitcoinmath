module
public import RhoFloor.Frontier.Track106Degree

@[expose] public section
noncomputable section
namespace RhoFloor.Track106
open Finset Real

open Track105
variable {q : ℕ}

def graphBit (B : Cube q →ₗ[Bit] Cube q) (v : Cube q × Cube q) : Bit :=
  ∏ i, (1 + (B v.1 i - v.2 i))

abbrev Input (q : ℕ) := Bit × Cube q × Cube q × Cube q

def balanced (B : Cube q →ₗ[Bit] Cube q) (v : Input q) : Bit :=
  v.1 + ∏ i, (1 + (B v.2.1 i - v.2.2.2 i) + v.2.1 i*v.2.2.1 i)

theorem graph_value (B : Cube q →ₗ[Bit] Cube q) (x y : Cube q) :
    graphBit B (x,y) = if y = B x then 1 else 0 := by
  unfold graphBit
  split
  · subst y; simp
  rename_i h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have bit : ∀ a b : Bit, b ≠ a → 1+(a-b) = 0 := by decide
  exact prod_eq_zero (mem_univ i) (bit _ _ hi)

theorem balance_pin (B : Cube q →ₗ[Bit] Cube q) (x z y : Cube q) :
    balanced B (0,x,0,y) = graphBit B (x,y) ∧
    balanced B (0,x,z,y) + balanced B (1,x,z,y) = 1 := by
  simp only [balanced,graphBit,Pi.zero_apply,mul_zero,add_zero,zero_add,← add_assoc]
  constructor
  · trivial
  rw [add_right_comm,CharTwo.add_self_eq_zero,zero_add]

theorem graph_gates (B : Cube q →ₗ[Bit] Cube q) (hq : 0 < q) :
    Circuit (q-1) _ (graphBit B) := by
  have : Nonempty (Fin q) := ⟨⟨0,hq⟩⟩
  unfold graphBit
  rw [show q-1 = #(univ : Finset (Fin q))-1 by simp]
  apply conjunction_gates _ univ_nonempty
  intro i _
  rw [degree_step]; intro v; rw [degree_base]; intro x y
  simp [derivBit]; ring

theorem balanced_gates (B : Cube q →ₗ[Bit] Cube q) (hq : 0 < q) :
    Circuit (2*q-1) _ (balanced B) := by
  have : Nonempty (Fin q) := ⟨⟨0,hq⟩⟩
  let f := fun i (v : Input q) => 1 + (B v.2.1 i - v.2.2.2 i)
  let a := fun i (v : Input q) => v.2.1 i
  let b := fun i (v : Input q) => v.2.2.1 i
  have h := product_bank univ f a b
    (by intro i; rw [degree_step]; intro v; rw [degree_base]; intro x y; simp [f,derivBit]; ring)
    (by intro i; rw [degree_step]; intro v; rw [degree_base]; intro x y; simp [a,derivBit])
    (by intro i; rw [degree_step]; intro v; rw [degree_base]; intro x y; simp [b,derivBit])
  have e := xor_affine _ _ (fun x => x.1) h
    (by rw [degree_step]; intro v; rw [degree_base]; intro x y; simp [derivBit])
  unfold balanced
  simpa [f,a,b,show q+(q-1) = 2*q-1 by omega] using e

theorem exact_graph (B : Cube q →ₗ[Bit] Cube q) (hq : 0 < q) :
    Degree q (graphBit B) ∧ (∀ d, Degree d (graphBit B) → q ≤ d) ∧
    (∀ s, Circuit s _ (graphBit B) → q-1 ≤ s) := by
  have lower (d : ℕ) (h : Degree d (graphBit B)) : q ≤ d := by
    by_contra! small
    have u := cube_parity q d (fun x => (0,x)) (by intros; simp) _ h small
    simp [graph_value] at u
  refine ⟨?_,lower,fun s hs => by have := lower _ (circuit_degree s _ hs); omega⟩
  simpa only [Nat.sub_add_cancel hq] using circuit_degree _ _ (graph_gates B hq)

theorem quadratic_parity (B : Cube q →ₗ[Bit] Cube q) :
    ∑ x : Cube q, ∑ z : Cube q, balanced B (0,x,z,0) = 1 := by
  have bits : (univ : Finset Bit) = {0,1} := by decide
  have row (x : Cube q) : ∑ z : Cube q, balanced B (0,x,z,0) = ∏ i, x i := by
    let f := fun i (t : Bit) => 1+B x i+x i*t
    have h (i : Fin q) : ∑ t, f i t = x i := by
      rw [bits,sum_pair (by decide : (0:Bit) ≠ 1)]
      simp only [f,mul_zero,add_zero,mul_one,← add_assoc,CharTwo.add_self_eq_zero,zero_add]
    rw [show (∏ i, x i) = ∏ i, ∑ t, f i t from prod_congr rfl fun i _ => (h i).symm,
      Fintype.prod_sum]
    simp [balanced,f]
  simp_rw [row]
  rw [← Fintype.prod_sum (fun (_ : Fin q) (t : Bit) => t)]
  simp [bits]

theorem exact_balanced (B : Cube q →ₗ[Bit] Cube q) (hq : 0 < q) :
    Degree (2*q) (balanced B) ∧ (∀ d, Degree d (balanced B) → 2*q ≤ d) ∧
    (∀ s, Circuit s _ (balanced B) → 2*q-1 ≤ s) := by
  have lower (d : ℕ) (h : Degree d (balanced B)) : 2*q ≤ d := by
    by_contra! small
    let A := fun v : Cube (q+q) => ((0:Bit),(fun i => v (Fin.castAdd q i) : Cube q),
      (fun i => v (Fin.natAdd q i) : Cube q),(0 : Cube q))
    have u := cube_parity (q+q) d A (by intro x y; simp [A]; exact ⟨rfl,rfl⟩) _ h (by omega)
    rw [← Equiv.sum_comp (Fin.appendEquiv q q) (fun v => balanced B (A v)),Fintype.sum_prod_type] at u
    simp only [A,Fin.appendEquiv,Equiv.coe_fn_mk,Fin.append_left,Fin.append_right] at u
    exact one_ne_zero ((quadratic_parity B).symm.trans u)
  refine ⟨?_,lower,fun s hs => by have := lower _ (circuit_degree s _ hs); omega⟩
  simpa only [Nat.sub_add_cancel (by omega : 1 ≤ 2*q)] using circuit_degree _ _ (balanced_gates B hq)

end RhoFloor.Track106
