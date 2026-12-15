module

public import RhoFloor.Frontier.Track67

@[expose] public section
noncomputable section
namespace RhoFloor.Track82
open Track67 Finset Module Submodule

open scoped Classical
open Polynomial
variable {K : Type} [Field K] [Fintype K] [CharP K 2] {b : ℕ}

theorem cm_identity (p : K[X]) (h : p.natDegree < Fintype.card K-1) :
    ∑ s : Kˣ, p.eval (s : K) = p.eval 0 := by
  classical
  have hz : ∑ x : K, p.eval x = 0 := by
    simp_rw [eval_eq_sum_range' h]
    rw [sum_comm]
    exact sum_eq_zero fun i hi => by
      rw [← mul_sum,FiniteField.sum_pow_lt_card_sub_one K i (mem_range.mp hi),mul_zero]
  let e : Kˣ ↪ K := ⟨fun x => x,Units.val_injective⟩
  have he : univ.map e = univ.erase 0 := by
    ext x
    simpa only [mem_map,mem_univ,Function.Embedding.coeFn_mk,true_and,mem_erase,and_true,e] using! (isUnit_iff_ne_zero (a := x))
  apply CharTwo.add_eq_zero.mp
  change ∑ s : Kˣ, p.eval (e s) + p.eval 0 = _
  rw [← sum_map (f := fun z => p.eval z),he,sum_erase_add _ _ (mem_univ _),hz]

abbrev Register (K : Type) (b : ℕ) := Fin b → K
abbrev Registers (K : Type) (b : ℕ) := Register K b × Register K b × Register K b

def Restores (run : Registers K b → Registers K b) (v : Register K b) :=
  ∀ o a b, run (o,a,b) = (o+v,a,b)

def LineDegree (F : Register K b → Register K b → Register K b) :=
  ∀ x y a b i, ∃ p : K[X], p.natDegree < Fintype.card K-1 ∧
    ∀ s : K, p.eval s = F (s • a + x) (s • b + y) i

omit [CharP K 2] in
theorem multilinear (h : 2*b < Fintype.card K-1) (f : Cube b → Cube b → Cube b) :
    ∃ F : Register K b → Register K b → Register K b, LineDegree F ∧
    ∀ x y : Cube b, F (fun i => if x i = 1 then 1 else 0)
      (fun i => if y i = 1 then 1 else 0) = fun i => if f x y i = 1 then 1 else 0 := by
  classical
  let bitK (a : B) : K := if a = 1 then 1 else 0
  let basis (x : Cube b) (a : Register K b) := ∏ i, (1 + (a i - bitK (x i)) *
    (if x i = 1 then 1 else -1))
  have delta (x y : Cube b) : basis x (bitK ∘ y) = if x = y then 1 else 0 := by
    split
    · next he => subst y; simp [basis]
    · next he =>
      obtain ⟨i,hi⟩ := Function.ne_iff.mp he
      apply prod_eq_zero (mem_univ i)
      rcases bit (x i) with ha|ha <;> rcases bit (y i) with hb|hb <;>
        simp [bitK,ha,hb] at hi ⊢
  let F (a c : Register K b) (i : Fin b) := ∑ x, ∑ y, basis x a * basis y c * bitK (f x y i)
  refine ⟨F,?_,fun x y => ?_⟩
  · intro x y a c i
    let g (z : Cube b) (a x : Register K b) := ∏ l, (1 +
      (C (a l)*X+C (x l)-C (bitK (z l))) * C (if z l = 1 then 1 else (-1:K)))
    have dg (z a x) : (g z a x).natDegree ≤ b := by
      apply (natDegree_prod_le _ _).trans
      apply le_trans (b := ∑ _ : Fin b, (1:ℕ)) _ (by simp)
      apply sum_le_sum
      intro l _
      apply (natDegree_add_le ..).trans
      apply max_le (by simp)
      apply natDegree_mul_le.trans
      rw [natDegree_C,add_zero]
      apply (natDegree_sub_le ..).trans
      refine max_le ((natDegree_add_le ..).trans (max_le (natDegree_mul_le.trans ?_) ?_)) ?_ <;> simp
    refine ⟨∑ u, ∑ v, g u a x * g v c y * C (bitK (f u v i)),?_,?_⟩
    · apply lt_of_le_of_lt _ h
      refine natDegree_sum_le_of_forall_le _ _ fun u _ =>
        natDegree_sum_le_of_forall_le _ _ fun v _ => natDegree_mul_le.trans ?_
      rw [natDegree_C,add_zero,two_mul]
      exact natDegree_mul_le.trans (Nat.add_le_add (dg ..) (dg ..))
    · intro s; simp [g,F,eval_finsetSum,eval_prod,basis,show ∀ z : K, s*z = z*s from fun z => mul_comm _ _]
  · change F (bitK ∘ x) (bitK ∘ y) = _
    funext i; simp [F,delta]; rfl

theorem cm_line (F : Register K b → Register K b → Register K b) (h : LineDegree F)
    (x y a c : Register K b) :
    ∑ s : Kˣ, F ((s : K) • a + x) ((s : K) • c + y) = F x y := by
  funext i
  obtain ⟨p,hp,he⟩ := h x y a c i
  simpa [sum_apply,he] using cm_identity p hp

def iteration (F : Register K b → Register K b → Register K b)
    (L R : Registers K b → Registers K b) (s : Kˣ) (r : Registers K b) : Registers K b :=
  let (o,a,c) := r
  let (a',c',o') := L ((s : K) • a,c,o)
  let (c'',a'',o'') := R ((s : K) • c',a',o')
  let (d,u,v) := R (c'',a'',o'' + F a'' c'')
  let (w,z,t) := L (u,(s : K)⁻¹ • d,v)
  (t,(s : K)⁻¹ • w,z)

omit [Fintype K] in
theorem restore_step (F : Register K b → Register K b → Register K b)
    {L R : Registers K b → Registers K b} {x y : Register K b}
    (hl : Restores L x) (hr : Restores R y) (s : Kˣ) (o a c : Register K b) :
    iteration F L R s (o,a,c) = (o+F ((s : K) • a + x) ((s : K) • c + y),a,c) := by
  have h (x : Register K b) : x+x = 0 := by ext; exact CharTwo.add_self_eq_zero _
  unfold Restores at hl hr
  rw [iteration]
  simp only [hl,hr,add_assoc,h,add_zero,inv_smul_smul₀ s.ne_zero]

def replay (F : Register K b → Register K b → Register K b)
    (L R : Registers K b → Registers K b) (r : Registers K b) :=
  univ.toList.foldl (fun u s : _ => iteration F L R s u) r

theorem restore_node (F : Register K b → Register K b → Register K b)
    (h : LineDegree F) {L R : Registers K b → Registers K b} {x y : Register K b}
    (hl : Restores L x) (hr : Restores R y) : Restores (replay F L R) (F x y) := by
  intro o a c
  let v (s : Kˣ) := F ((s : K) • a+x) ((s : K) • c+y)
  have fold (l : List Kˣ) (o) : l.foldl (fun u s => iteration F L R s u) (o,a,c) =
      (o+(l.map v).sum,a,c) := by
    induction l generalizing o with
    | nil => simp
    | cons s l ih => rw [List.foldl_cons,restore_step F hl hr,ih,List.map_cons,List.sum_cons,add_assoc]
  rw [replay,fold,← List.sum_toFinset _ (Finset.nodup_toList _)]; simp only [Finset.toList_toFinset,v,cm_line F h]

end RhoFloor.Track82
