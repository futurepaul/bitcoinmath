module

public import RhoFloor.Frontier.Track82Raw

@[expose] public section
noncomputable section
namespace RhoFloor.Track82
open Track67 Finset Module Submodule

open Polynomial Track72
variable {A K : Type} [Field K] [Algebra B K] {S : Space A}
variable {n m k : ℕ} {u : A → K} {p : A → B[X]}

def unpack (e : PowerBasis B K) := e.basis.constr B (fun i => (X : B[X])^i.val)

theorem unpack_power (e : PowerBasis B K) (i : ℕ) (hi : i < e.dim) :
    unpack e (e.gen^i) = X^i := by
  rw [← show e.basis ⟨i,hi⟩ = e.gen^i from e.basis_eq_pow _]
  exact e.basis.constr_basis B _ _

theorem unpack_eval (e : PowerBasis B K) (p : B[X]) (h : p.natDegree < e.dim) :
    unpack e (aeval e.gen p) = p := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' h]
  conv_rhs => rw [p.as_sum_range_C_mul_X_pow' h]
  rw [map_sum,map_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [← Polynomial.smul_eq_C_mul,map_smul,map_pow,aeval_X,map_smul,unpack_power e _ (mem_range.mp hi)]

theorem eval_unpack (e : PowerBasis B K) (x : K) : aeval e.gen (unpack e x) = x := by
  conv_lhs => rw [← e.basis.sum_repr x]
  conv_rhs => rw [← e.basis.sum_repr x]
  rw [map_sum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,unpack,Basis.constr_basis,map_smul,map_pow,aeval_X,e.basis_eq_pow]

theorem deg_unpack (e : PowerBasis B K) (x : K) (h : 0 < e.dim) :
    (unpack e x).natDegree < e.dim := by
  rw [← e.basis.sum_repr x,map_sum]
  apply Nat.lt_of_le_of_lt _ (Nat.sub_lt h (by decide : (0:ℕ)<1))
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  rw [map_smul,unpack,Basis.constr_basis]
  exact (natDegree_smul_le _ _).trans (by rw [natDegree_X_pow]; have := i.isLt; omega)

theorem poly_of_linear (h : Signal S u) (l : K →ₗ[B] B[X]) :
    PolyWord S (fun x => l (u x)) := by
  intro f
  let g : K →ₗ[B] B := {
    toFun := fun x => f (l x)
    map_add' := by intros; simp
    map_smul' := by intro c x; rcases bit c with rfl|rfl <;> simp }
  exact bit_signal (h.read g)

theorem PolyWord.evalAt (hp : PolyWord S p) (a : K) (h : ∀ x, (p x).natDegree < n) :
    Signal S (fun x => aeval a (p x)) := by
  have he (x) : aeval a (p x) = ∑ i ∈ range n, (p x).coeff i • a^i := by
    conv_lhs => rw [(p x).as_sum_range_C_mul_X_pow' (h x)]
    rw [map_sum]
    exact sum_congr rfl fun i _ => by rw [← Polynomial.smul_eq_C_mul,map_smul,map_pow,aeval_X]
  simp_rw [he]
  exact sigSum _ (a := fun i x => (p x).coeff i • a^i) (fun i _ => .bitwire _ _ (hp.get i))

theorem raw_to_multiplier (h : Raw n m) (hn : 0 < n) : Multiplier (GF n) m := by
  intro A S ho u v hu hv
  let e := Field.powerBasisOfFiniteOfSeparable B (GF n)
  have hd : e.dim = n := e.finrank.symm.trans (GaloisField.finrank _ hn.ne')
  have hd' (x) : (unpack e x).natDegree < n := (deg_unpack e x (by omega)).trans_eq hd
  obtain ⟨T,t,ht⟩ := h _ S ho _ _ (poly_of_linear hu (unpack e)) (poly_of_linear hv (unpack e))
    (fun _ => hd' _) (fun _ => hd' _)
  have hs := ht.evalAt e.gen (n := n+n) (fun x => natDegree_mul_le.trans_lt
    (Nat.add_lt_add (hd' _) (hd' _)))
  exact ⟨_,t,by simpa only [map_mul,eval_unpack] using hs⟩

theorem mu_le (hn : 0 < n) (h : Multiplier (GF n) m) : mu n ≤ m := by
  rw [mu,dite_eq_left hn]
  let e := binaryBasis n hn
  have a (i : Fin 2) : Signal (inputs (2*n)) (fun x => e.symm (splitBlocks 2 n x i)) :=
    sigBits e.symm.toLinearMap (u := fun x => splitBlocks 2 n x i)
      (fun j => aff_mem (coords id) (finProdFinEquiv (i,j)))
  obtain ⟨T,t,ht⟩ := h _ _ (aff_one _) _ _ (a 0) (a 1)
  exact mc_le ⟨_,t,aff_le ((aff_one _).trans t.le)
    (fun i => ht.read ((LinearMap.proj i).comp e.toLinearMap))⟩

theorem raw_bound (hn : 0 < n) (h : Raw n m) : mu n ≤ m :=
  mu_le hn (raw_to_multiplier h hn)

end RhoFloor.Track82
