module

public import RhoFloor.Frontier.Track82Raw

@[expose] public section
noncomputable section
namespace RhoFloor.Track82
open Track67 Finset Module Submodule

open Track72 Polynomial
variable {n m j : ℕ}

theorem affine_parity {f : Word (Cube n)} (h : f ∈ inputs n) (x y : Cube n) :
    f 0 + f x + f y + f (x+y) = 0 := by
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp h
  obtain ⟨c,rfl⟩ := (mem_span_range_iff_exists_fun B).mp hv
  have parity (b a d : B) : b + (b+a) + (b+d) + (b+(a+d)) = 0 := by
    revert b a d; decide
  obtain ⟨b,rfl⟩ := mem_one.mp hu
  simp only [Pi.add_apply,Finset.sum_apply,coords,id_eq,Pi.zero_apply,
    Pi.smul_apply,smul_eq_mul,mul_zero,Finset.sum_const_zero,add_zero,mul_add,
    Finset.sum_add_distrib]
  exact parity _ _ _

/-- Independent second differences, without restrictions on intermediate gates. -/
theorem polar_direct (F : Cube n → Cube m) (h0 : F 0 = 0)
    (h : ∀ i, ∃ a b, F a = 0 ∧ F b = 0 ∧ F (a+b) = Pi.single i 1) :
    j*m ≤ mc (copies j F) := by
  let g (i : Fin j × Fin m) (x : Cube (j*n)) := F (splitBlocks j n x i.1) i.2
  have key (c : Fin j × Fin m → B) (hc : ∑ i, c i • g i ∈ inputs (j*n)) (i : Fin j × Fin m) :
      c i = 0 := by
    obtain ⟨a,b,ha,hb,hab⟩ := h i.2
    let e (v : Cube n) := (splitBlocks j n).symm (Pi.single i.1 v)
    have he : e a + e b = e (a+b) := by
      apply (splitBlocks j n).injective
      change splitBlocks j n (e a) + splitBlocks j n (e b) = _
      simp [e,Pi.single_add]
    have hv (v : Cube n) (l : Fin j × Fin m) : g l (e v) =
        if l.1 = i.1 then F v l.2 else 0 := by
      by_cases hh : l.1 = i.1 <;> simp [g,e,hh,h0]
    have hh (l) : g l 0 = 0 := by change F 0 _ = _; rw [h0]; rfl
    have hd (l) : g l (e (a+b)) = if l = i then 1 else 0 := by
      by_cases h : l.1 = i.1 <;> simp [hv,hab,Pi.single_apply,Prod.ext_iff,h]
    have := affine_parity hc (e a) (e b)
    rw [he] at this
    simpa [sum_apply,hh,hd,hv,ha,hb,hab,Pi.single_apply] using this
  have hi : LinearIndependent B g := Fintype.linearIndependent_iff.mpr fun c hc =>
    key c (hc.symm ▸ zero_mem _)
  have hd : Disjoint (inputs (j*n)) (lin g) := by
    apply disjoint_def.mpr
    intro f hf hg
    obtain ⟨c,rfl⟩ := (mem_span_range_iff_exists_fun B).mp hg
    simp [key _ hf]
  obtain ⟨P,p,hp⟩ := mc_spec (copies j F)
  have hl : lin g ≤ P := span_le.mpr (by
    rintro _ ⟨i,rfl⟩; exact hp (output_seen F i.1 i.2))
  have he := (finrank_mono (sup_le p.le hl)).trans p.cost
  have eq := finrank_sup_add_finrank_inf_eq (inputs (j*n)) (lin g)
  rw [hd.eq_bot,finrank_bot,add_zero] at eq
  rw [eq,lin,finrank_span_eq_card hi,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_fin] at he
  exact Nat.le_of_add_le_add_left he

def asPoly (x : Cube n) := ∑ i : Fin n, C (x i) * X^i.val

def convolution (n : ℕ) (x : Cube (2*n)) : Cube (2*n-1) :=
  fun i => (asPoly (splitBlocks 2 n x 0) * asPoly (splitBlocks 2 n x 1)).coeff i.val

theorem asPoly_single (i : Fin n) : asPoly (Pi.single i 1) = X^i.val := by
  simp [asPoly,Pi.single_apply]

theorem convolution_floor (hn : 1 ≤ n) (j : ℕ) :
    j*(2*n-1) ≤ mc (copies j (convolution n)) := by
  have hz : asPoly (0 : Cube n) = 0 := by simp [asPoly]
  refine polar_direct _ (by funext i; change (asPoly (0 : Cube n)*asPoly (0 : Cube n)).coeff _ = _
                            simp [hz]) ?_
  intro i
  let a : Fin n := ⟨min (n-1) i.val,by omega⟩
  let b : Fin n := ⟨i.val-a.val,by unfold a; simp; omega⟩
  let u : Cube n := Pi.single a 1
  let v : Cube n := Pi.single b 1
  let p := (splitBlocks 2 n).symm ![u,0]
  let q := (splitBlocks 2 n).symm ![0,v]
  have e : splitBlocks 2 n (p+q) = ![u,v] := by
    change splitBlocks 2 n p + splitBlocks 2 n q = _
    funext l; fin_cases l <;> simp [p,q]
  refine ⟨p,q,?_,?_,?_⟩
  · funext l; simp [p,convolution,hz]
  · funext l; simp [q,convolution,hz]
  funext l
  have he : a.val+b.val = i.val := by unfold b a; simp
  simp [convolution,e,u,v,asPoly_single,← pow_add,he,coeff_X_pow,Fin.val_inj,Pi.single_apply,eq_comm]

theorem convolution_upper (hn : 0 < n) (h : Raw n m) : mc (convolution n) ≤ m := by
  let p (i : Fin 2) (x : Cube (2*n)) := asPoly (splitBlocks 2 n x i)
  have hp (i) : PolyWord (inputs (2*n)) (p i) := by
    intro f
    simp only [p,asPoly,map_sum]
    exact sigSum _ (a := fun j : Fin n => fun x => f (C (splitBlocks 2 n x i j) * X^j.val))
      (fun j _ => PolyWord.term (bit_signal (aff_mem (coords id) (finProdFinEquiv (i,j)))) _ _)
  have hd (i x) : (p i x).natDegree < n := by
    refine lt_of_le_of_lt (b := n-1) ?_ (Nat.sub_lt hn (by decide))
    exact natDegree_sum_le_of_forall_le _ _ fun j _ =>
      (natDegree_C_mul_X_pow_le ..).trans (Nat.le_sub_one_of_lt j.isLt)
  obtain ⟨T,t,ht⟩ := h _ _ (aff_one _) _ _ (hp 0) (hp 1) (hd 0) (hd 1)
  exact mc_le ⟨_,t,aff_le ((aff_one _).trans t.le) (fun i => ht.get _)⟩

theorem mul_two_exact (j : ℕ) : mc (copies j (convolution 2)) = j*3 :=
  le_antisymm ((copies_le ..).trans (Nat.mul_le_mul_left _ (convolution_upper (by decide) raw_two)))
    (convolution_floor (n := 2) (by decide) j)

theorem mul_two_amort : amort (fun j => mc (copies j (convolution 2))) = 3 := by
  refine le_antisymm ((rate_le _ (k := 1) (by decide)).trans ?_) ?_
  · simp [mul_two_exact]
  · apply rate_lower; intro k _; simp [mul_two_exact]

end RhoFloor.Track82
