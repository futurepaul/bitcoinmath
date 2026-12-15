module

public import RhoFloor.Frontier.Track84Core

@[expose] public section
noncomputable section
namespace RhoFloor.Track84
open RhoFloor.Track67 Finset Module Submodule

open RhoFloor.Track80
variable {n m k s : ℕ} {U W Y D P : Bank n} {F : Cube n → Cube m}

private theorem table (s : Finset (Fin n)) :
    ∃ P, Program (A n) (2^s.card) P ∧ ∀ t ⊆ s, mon X t ∈ P := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨_,pad .start (Nat.zero_le _),?_⟩
    intro t ht
    rw [subset_empty.mp ht,mon,prod_empty]
    exact one_le.mp unitA
  | @insert i s hi ih =>
    obtain ⟨P,p,hp⟩ := ih
    obtain ⟨R,r,hr⟩ := batch s.powerset (fun _ _ => p.le (coordinate i))
      (fun t ht => hp t (mem_powerset.mp ht))
    rw [card_powerset] at r
    rw [card_insert_of_notMem hi,pow_succ,mul_two]
    refine ⟨_,chain p r le_rfl,?_⟩
    intro t ht
    have hh : t.erase i ⊆ s := fun j hj =>
      (mem_insert.mp (ht (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1
    by_cases h : i ∈ t
    · rw [← insert_erase h,mon_insert]
      exact mem_sup_right (hr _ (mem_powerset.mpr hh))
    rw [erase_eq_of_notMem h] at hh
    exact mem_sup_left (hp t hh)

private theorem group_terms (s : Finset (Fin n)) (h : ∀ t ⊆ sᶜ, mon X t ∈ P)
    (f : Signal n) :
    ∃ v : ↥s.powerset → Signal n, (∀ i, v i ∈ P) ∧ f = ∑ i, mon X i.val * v i := by
  have hf : f ∈ A n ^ n := by
    rw [← flat_one (S := A n ^ n)]
    exact interpolate (by rw [dim_A,dim_one]; omega) unitA _
  refine degree_induction (C := fun f => ∃ v : ↥s.powerset → Signal n, (∀ i, v i ∈ P) ∧
      f = ∑ i, mon X i.val * v i) hf ⟨0,fun _ => zero_mem _,by simp⟩ ?_ ?_
  · rintro a b ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    exact ⟨u+v,fun i => add_mem (hu i) (hv i),by simp [mul_add,sum_add_distrib]⟩
  intro t _
  let j : ↥s.powerset := ⟨t ∩ s,mem_powerset.mpr inter_subset_right⟩
  have ht : t \ s ⊆ sᶜ := fun _ e => mem_compl.mpr (mem_sdiff.mp e).2
  refine ⟨Pi.single j (mon X (t \ s)),?_,?_⟩
  · intro i
    by_cases he : i = j
    · rw [he,Pi.single_eq_same]; exact h _ ht
    rw [Pi.single_eq_of_ne he]; exact zero_mem _
  rw [sum_eq_single_of_mem j (mem_univ _) (fun i _ he => by rw [Pi.single_eq_of_ne he,mul_zero]),
    Pi.single_eq_same]
  exact (prod_inter_mul_prod_sdiff t s X).symm

theorem split_synthesis (H : Cube n → Cube k) (j : ℕ) (hj : j ≤ n) :
    Computes H (2^(n-j) + (k+1)*2^j) := by
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq (n := j) (s := (univ : Finset (Fin n))) (by simpa using hj)
  obtain ⟨P,p,hp⟩ := table s
  obtain ⟨Q,q,hq⟩ := table sᶜ
  rw [hs] at p
  rw [card_compl,hs,Fintype.card_fin] at q
  choose v hv e using fun i => group_terms s hq (coords H i)
  have w := chain q p q.le
  obtain ⟨T,r,hr⟩ := products
    (fun l : Fin k × ↥s.powerset => show mon X l.2.val ∈ Q ⊔ P from
      mem_sup_right (hp _ (mem_powerset.mp l.2.property)))
    (fun l => mem_sup_left (hv l.1 l.2))
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,card_powerset,hs] at r
  rw [add_mul,one_mul,add_comm (k*_ : ℕ),← add_assoc]
  refine ⟨_,chain w r le_rfl,aff_le (unitA.trans (w.le.trans le_sup_left)) ?_⟩
  intro i
  rw [e i]
  exact Submodule.sum_mem _ (fun j _ => mem_sup_right (hr (i,j)))

theorem section_synthesis (h : Computes F s) :
    ∃ G, SectionOf F G ∧ ∀ j ≤ 3*s, Computes G (2^(3*s-j) + (3*s+1)*2^j) := by
  obtain ⟨G,w,k,hG,hf,hw,hk,_⟩ := core_width h
  obtain ⟨H,hh⟩ := factor_cost hf
  refine ⟨G,hG,fun j _ => hh _ ?_⟩
  obtain ⟨P,p,hp⟩ := split_synthesis H (min w j) (min_le_left ..)
  exact ⟨_,pad p (Nat.add_le_add (Nat.pow_le_pow_right (by decide) (by omega))
    (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (min_le_right ..)))),hp⟩

end RhoFloor.Track84
