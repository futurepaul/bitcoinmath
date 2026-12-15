module

public import RhoFloor.Frontier.Track88Rank

@[expose] public section
noncomputable section
namespace RhoFloor.Track88
open RhoFloor.Track74 Finset

open Module Submodule
variable {n m d t : ℕ}

theorem product_degree {X I : Type} [AddCommGroup X] (s : Finset I) (f : I → X → F)
    (hf : ∀ i, Deg d (f i)) : Deg (d*s.card) (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact .const _ _
  | @insert i s hi ih =>
    simp only [card_insert_of_notMem hi,Nat.mul_succ,prod_insert hi]
    rw [Nat.add_comm]
    exact (hf i).mul ih

def orTest (A : Fin t → Cube m) (x : Cube m) : F := 1 + ∏ j, (1 + dot (A j) x)

theorem local_degree (P : Fin m → Cube n → F) (hp : ∀ i, Deg d (P i)) (A : Fin t → Cube m) :
    Deg (d*t) (fun x => orTest A (fun i => P i x)) := by
  have h := product_degree univ (fun j x => 1+parity P (A j) x)
    (fun j => (Deg.const 1 d).add (parity_degree hp (A j)))
  rw [card_univ,Fintype.card_fin] at h
  exact (Deg.const 1 _).add h

theorem local_failure (t : ℕ) (x : Cube m) (hx : x ≠ 0) :
    2^t * (univ.filter (fun A : Fin t → Cube m => orTest A x = 0)).card =
      Fintype.card (Fin t → Cube m) := by
  let Z := univ.filter (fun a : Cube m => dot a x = 0)
  have half : 2*Z.card = Fintype.card (Cube m) := by
    have e : (∑ a, chi x a) = 0 := by
      rw [← Fintype.card_mul_expect,chi_orthogonal hx,mul_zero]
    have k (a) : chi x a = 2*(if dot a x = 0 then 1 else 0)-1 := by
      rw [chi,dot_comm,sign]; split <;> norm_num
    simp_rw [k,sum_sub_distrib,← mul_sum,sum_boole,sum_const,card_univ,nsmul_eq_mul,mul_one] at e
    unfold Z
    exact_mod_cast (sub_eq_zero.mp e)
  have h (A : Fin t → Cube m) : orTest A x = 0 ↔ ∀ i, A i ∈ Z := by
    by_cases k : ∀ i, A i ∈ Z
    · have e (i) := (mem_filter.mp (k i)).2
      simp [orTest,e,k]
    · obtain ⟨i,hi⟩ := not_forall.mp k
      have e : dot (A i) x = 1 := (bit _).resolve_left fun z => hi (mem_filter.mpr ⟨mem_univ _,z⟩)
      have hz : (∏ j, (1 + dot (A j) x)) = 0 := prod_eq_zero (mem_univ i) (by rw [e,twice])
      simp [orTest,hz,k]
  have count : (univ.filter fun A : Fin t → Cube m => orTest A x = 0).card = Z.card^t := by
    rw [← Fintype.card_coe]
    let e : ↥(univ.filter fun A : Fin t → Cube m => orTest A x = 0) ≃ (Fin t → ↥Z) :=
      { toFun := fun a i => ⟨a.val i, (h a.val).mp (mem_filter.mp a.property).2 i⟩
        invFun := fun a => ⟨fun i => (a i).val,mem_filter.mpr ⟨mem_univ _,(h _).mpr
          (fun i => (a i).property)⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
  rw [count,← mul_pow,half,Fintype.card_fun (α := Fin t),Fintype.card_fin]

theorem freeze_coins {X R : Type} [Fintype X] [Fintype R] [Nonempty R]
    (s t : ℕ) (bad : X → R → Finset (Fin s)) (ht : 32*s ≤ 2^t)
    (h : ∀ x i, 2^t * (univ.filter fun r => i ∈ bad x r).card ≤ Fintype.card R) :
    ∃ r, 32 * (univ.filter fun x => bad x r ≠ ∅).card ≤ Fintype.card X := by
  classical
  have point (x : X) : 32 * (univ.filter fun r => bad x r ≠ ∅).card ≤ Fintype.card R := by
    by_cases hs : s = 0
    · subst s; simp [Subsingleton.elim (bad x _) (∅ : Finset (Fin 0))]
    let A := fun i => univ.filter fun r => i ∈ bad x r
    have sub : (univ.filter fun r => bad x r ≠ ∅) ⊆ univ.biUnion A := by
      intro r hr
      obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr (mem_filter.mp hr).2
      exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    have b := sum_le_sum (s := univ) fun i _ => h x i
    rw [← mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at b
    apply le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hs)
    rw [← mul_assoc,mul_comm s 32]
    exact (Nat.mul_le_mul ht ((card_le_card sub).trans card_biUnion_le)).trans b
  by_contra! h'
  have l := sum_lt_sum_of_nonempty univ_nonempty fun r _ => h' r
  have u := sum_le_sum (s := univ) fun x _ => point x
  have e {Y : Type} [Fintype Y] (p : Y → Prop) [DecidablePred p] :
      (univ.filter p).card = ∑ y, if p y then (1:ℕ) else 0 := by simp
  simp only [e] at l u
  simp only [← mul_sum,sum_const,card_univ,smul_eq_mul] at l u
  rw [sum_comm,mul_comm (Fintype.card R)] at l
  simp only [← nonempty_iff_ne_empty] at u
  exact l.not_ge u

theorem rank_ceiling {f p : Cube n → F} (hp : Deg t p) (E : Submodule F (Cube n → F))
    (err : ∀ v ∈ low n d, (f-p)*v ∈ E) :
    finrank F (augmented (low n d) f) ≤ finrank F (low n (d+t)) + finrank F E := by
  have h : augmented (low n d) f ≤ low n (d+t) ⊔ E := by
    refine sup_le (fun v hv => Submodule.mem_sup_left (show v ∈ low n (d+t) from
      Deg.mono hv (by omega))) ?_
    rintro _ ⟨v,rfl⟩
    have hd : Deg d (v : Cube n → F) := v.property
    refine mem_sup.mpr ⟨v.val*p,hd.mul hp,(f-p)*v.val,err _ v.property,?_⟩
    change v.val * p + (f-p)*v.val = f * v.val
    ring
  exact (finrank_mono h).trans (by
    have e := finrank_sup_add_finrank_inf_eq (low n (d+t)) E
    omega)

end RhoFloor.Track88
