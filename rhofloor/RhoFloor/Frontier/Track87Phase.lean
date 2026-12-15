module

public import RhoFloor.Frontier.Track87Indicator
public import RhoFloor.Frontier.Track87Orbit

@[expose] public section
noncomputable section
namespace RhoFloor.Track87
open Track67 Track72 Finset Module Submodule Equiv
open scoped Classical
variable {n j k m r : ℕ}

private theorem table {X : Type} (S : Space X) (v : X → Cube m) (h : aff (coords v) ≤ S) :
    ∃ i, i+m+1 ≤ 2^m ∧ ∃ P, Program S i P ∧ ∀ f : Word (Cube m), f ∘ v ∈ P := by
  let e := Fintype.equivFin (Word (Cube m))
  let G (x : Cube m) (i) := e.symm i x
  obtain ⟨_,P,p,hp⟩ := single_cost G
  obtain ⟨i,q,he⟩ := p.compact
  have hd := P.finrank_le
  rw [show finrank B (Word (Cube m)) = 2^m by exact (finrank_pi B).trans (Track67.cube_card _)] at hd
  rw [input_dim] at he
  have hh := (precomp q v).enlarge S
  rw [inputs,map_aff,show (fun i => coords id i ∘ v) = coords v from rfl,sup_eq_left.mpr h] at hh
  refine ⟨i,by change dim P ≤ _ at hd; omega,_,hh,fun f => mem_sup_right ⟨f,?_,rfl⟩⟩
  have ht := hp (aff_mem _ (e f))
  change e.symm (e f) ∈ P at ht
  simpa using ht

theorem split_table (f : Word (Cube (m+r))) :
    Cheap (inputs (m+r)) (2*2^m+2^r-(m+r)-2) f := by
  let u (x : Cube (m+r)) (i : Fin m) := x (i.castAdd r)
  let v (x : Cube (m+r)) (i : Fin r) := x (i.natAdd m)
  obtain ⟨a,ha,P,p,hp⟩ := table (inputs _) u (aff_le (aff_one _) (fun _ => aff_mem (coords id) _))
  obtain ⟨b,hb,Q,q,hq⟩ := table P v (le_trans
    (aff_le (aff_one _) (fun _ => aff_mem (coords id) _)) p.le)
  let A (z : Cube m) (x : Cube (m+r)) : B := if z = u x then 1 else 0
  let D (z : Cube m) (x : Cube (m+r)) := f (Fin.append z (v x))
  obtain ⟨T,t,ht⟩ := parallel A D (S := Q) (fun z => q.le (hp (fun w => if z = w then 1 else 0)))
    (fun z => hq (fun w => f (Fin.append z w)))
  rw [Track67.cube_card] at t
  refine ⟨_,by omega,T,seqProg (seqProg p q) t,?_⟩
  have eq : f = ∑ z, A z * D z := by
    funext x
    simp [Finset.sum_apply,A,D,u,v,Fin.append_castAdd_natAdd]
  rw [eq]
  exact sum_mem fun z _ => ht z

private theorem cylinder (F : Perm (Cube (k+1+r))) :
    ∃ S : Finset (Cube (k+1+r)), S.card = 2^r ∧
      Cheap (aff (coords F)) k (fun x => if x ∈ S then 1 else 0) ∧
      (fun x => if x ∈ S then (1:B) else 0) ∉ (1 : Space (Cube (k+1+r))) := by
  let e (z : Cube r) := F.symm (Fin.append (0 : Cube (k+1)) z)
  let S := univ.image e
  have hi : Function.Injective e := by
    intro z w h
    have he := F.symm.injective h
    funext i
    simpa using congrFun he (i.natAdd (k+1))
  have hc : S.card = 2^r := by rw [show S = _ from rfl,card_image_of_injective _ hi,card_univ,Track67.cube_card]
  let a (i : Fin (k+1)) (x : Cube (k+1+r)) := 1+F x (i.castAdd r)
  obtain ⟨P,p,hp⟩ := chain a (S := aff (coords F)) (fun i =>
    add_mem (one_le.mp (aff_one _)) (aff_mem _ _)) (aff_one _)
  refine ⟨S,hc,⟨_,by omega,P,p,?_⟩,?_⟩
  · convert hp using 1
    funext x
    rw [Finset.prod_apply]
    by_cases hx : x ∈ S
    · rw [ite_eq_left hx]
      obtain ⟨z,_,rfl⟩ := mem_image.mp hx
      simp [a,e]
    rw [ite_eq_right hx]
    have hn : ∃ i : Fin (k+1), F x (i.castAdd r) ≠ 0 := by
      by_contra! he
      apply hx
      refine mem_image.mpr ⟨fun i => F x (i.natAdd (k+1)),mem_univ _,?_⟩
      apply F.injective
      have hz : (0 : Cube (k+1)) = fun i => F x (i.castAdd r) := funext fun i => (he i).symm
      unfold e; rw [F.apply_symm_apply,hz,Fin.append_castAdd_natAdd]
    obtain ⟨i,hi'⟩ := hn
    exact (prod_eq_zero (mem_univ i) (by simp [a,(bit _).resolve_left hi'] : a i x = 0)).symm
  intro h
  have hh : S.card < (univ : Finset (Cube (k+1+r))).card := by
    rw [hc,card_univ,Track67.cube_card]; exact Nat.pow_lt_pow_right (by decide) (by omega)
  obtain ⟨x,hx⟩ := exists_mem_notMem_of_card_lt_card hh
  obtain ⟨y,hy⟩ := card_pos.mp (by rw [hc]; positivity : 0 < S.card)
  obtain ⟨c,hc'⟩ := mem_one.mp h
  have hxy : (if x ∈ S then (1:B) else 0) = if y ∈ S then (1:B) else 0 :=
    (congrFun hc' x).symm.trans (congrFun hc' y)
  simp [hx.2,hy] at hxy

theorem phase_upper (F : Perm (Cube n)) (hk : k+2 ≤ n) (h : Separated F j k) :
    j < min (n+2^(n-(k+1))-4) (2*2^(n/2)+2^(n-n/2)-n-2) := by
  have ex : ∃ S : Finset (Cube n), S.card = 2^(n-(k+1)) ∧
      Cheap (aff (coords F)) k (fun x => if x ∈ S then 1 else 0) ∧
      (fun x => if x ∈ S then (1:B) else 0) ∉ (1 : Space (Cube n)) := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ n by omega)
    rw [Nat.add_sub_cancel_left]
    exact cylinder F
  obtain ⟨S,hs,hy,hn⟩ := ex
  have lt (t) (hc : Cheap (inputs n) t (fun x => if x ∈ S then 1 else 0)) : j < t := by
    by_contra! he
    obtain ⟨i,hi,P,p,hp⟩ := hc
    exact hn (h _ ⟨_,hi.trans he,_,p,hp⟩ hy)
  refine lt_min ?_ (lt _ ?_)
  · rw [← hs]
    exact lt _ (indicator S (by omega) (by rw [hs]; exact Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ n-(k+1) by omega)))
  have aux (a b) (e : a+b = n) : Cheap (inputs n) (2*2^a+2^b-n-2)
      (fun x => if x ∈ S then 1 else 0) := by subst n; exact split_table _
  exact aux _ _ (by omega)

theorem crash (hn : 3 ≤ n) (F : Perm (Cube n)) (h : Separated F j (n-3)) :
    j < n-2 ∧ n+j+(n-3) ≤ 3*n-6 := by
  by_cases h' : n-3 ≤ j
  · have := Track82.balanced_ceiling hn F h h' le_rfl; omega
  omega

theorem exponential_window (hm : 5 ≤ m) :
    (∃ F : Perm (Cube (2*m)), Separated F (2^m-(2*m+1)) 0 ∧ 2^m-1 ≤ Tclean F) ∧
    ∀ (G : Perm (Cube (2*m))) (j : ℕ), Separated G j 0 → j < 3*2^m-(2*m)-2 := by
  have h : 2*m+1 ≤ 2^m := by
    induction m,hm using Nat.le_induction with
    | base => decide
    | succ m hm ih => rw [pow_succ]; omega
  have hg : 2*m+1+bits (2*m) 1 (2^m-(2*m+1))+2*m+1 ≤ 2^(2*m) := by
    rw [mul_comm 2 m,pow_mul 2 m 2]
    unfold bits
    have he := Nat.sub_add_cancel h
    rw [mul_comm m 2]
    nlinarith [congrArg (· ^ 2) he]
  obtain ⟨F,hF,ht⟩ := balanced_lower (by omega) hg
  refine ⟨⟨F,hF,by omega⟩,fun G j hG => ?_⟩
  have hx := (lt_min_iff.mp (phase_upper G (by omega) hG)).2
  rw [show 2*m/2 = m by omega,show 2*m-m = m by omega] at hx
  omega

end RhoFloor.Track87
