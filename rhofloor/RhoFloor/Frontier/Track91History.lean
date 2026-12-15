module
public import RhoFloor.Frontier.Track91Substitution

@[expose] public section
noncomputable section
namespace RhoFloor.Track91
open RhoFloor.Track67 RhoFloor.Track84 Finset Module Submodule

open scoped Classical
variable {ι : Type} {I O : ι → Type} {s : Finset ι} {t : ℕ}
  {P W : Space (Grid I)} {f g : Word (Grid I)} {i : ι}
variable [DecidableEq ι]
private theorem single (hf : f ∈ J I s) (he : s.erase i = ∅) :
    f = liftAt I i (pull (injectAt I i) f) := by
  have h := mem_map_of_mem (f := pull (clearAt I i)) hf
  rw [J,clear_bank,he] at h
  replace h := (bank_le (W := (1 : Space (Grid I))) le_rfl (by simp)) h
  have eq (x) : f (clearAt I i x) = f 0 := by
    have hz : clearAt I i 0 = 0 := Function.update_eq_self i 0
    have e : f (clearAt I i x) = f (clearAt I i 0) := by
      change pull (clearAt I i) f x = pull (clearAt I i) f 0
      rcases const_cases h with h|h <;> rw [h] <;> rfl
    rwa [hz] at e
  ext x
  rw [split_block hf i x,eq,add_left_comm,twice,add_zero]
  rfl

variable [Fintype ι] [∀ i, Fintype (I i)]

theorem eliminate_mixed {F : ∀ i, Word (I i) → Word (O i)}
    (p : Program (A I s) t W) (h : Solves s F W) (hn : mu s W ≠ 0) :
    ∃ i ∈ s, (s.erase i).Nonempty ∧ ∃ v u f g j P,
      Program (A I s) j P ∧ P ≤ J I s ∧ P ≤ W ∧ f ∈ P ∧ g ∈ P ∧
      f*g ∈ W ∧ f*g ∉ J I s ∧ u = pull (clearAt I i) f ∧
      let T := pull (replaceBit i v u)
      (∀ a b, T (a*b) = T a*T b) ∧ T (f*g) = 0 ∧
      (J I s).map T ≤ J I (s.erase i) ∧
      Program (A I (s.erase i)) (j+t) (W.map T) ∧ Solves (s.erase i) F (W.map T) ∧
      mu (s.erase i) (W.map T) + 1 ≤ mu s W ∧
      debt (s.erase i) (W.map T) + rho (F i) + 1 ≤ debt s W := by
  obtain ⟨j,P,q,hp,hw,a,ha,b,hb,hm,hn'⟩ :=
    first_exit separate p (fun e => hn (unmixed_iff.mpr e))
  have hv : a ≠ fun _ => a 0 := by
    intro e
    apply hn'
    rw [e]; exact unary le_sup_left (hp hb) (fun z => a 0*z)
  obtain ⟨i,hi,v,he⟩ := varying (hp ha) hv
  have hne : (s.erase i).Nonempty := by
    by_contra! hh
    apply hn'
    rw [single (hp ha) hh,single (hp hb) hh]
    exact bank_mem (I := I) (V := fun _ => ⊤) hi (show pull (injectAt I i) a * pull (injectAt I i) b ∈
      (⊤ : Space (Word (I i))) from mem_top)
  let u := pull (clearAt I i) a
  have hu : u ∈ P.map (pull (clearAt I i)) := mem_map_of_mem ha
  have hk := kill_factor (hp ha) he b
  obtain ⟨r,hr⟩ := replay hi v p q hp hw hu
  exact ⟨i,hi,hne,v,u,a,b,j,P,q,hp,hw,ha,hb,hm,hn',rfl,fun _ _ => rfl,hk,hr,r,
    survives h i (fun x => u x • v),drop_mu hr hm hn' hk,mixed_charge hi v q hp hw h hu hm hn' hk⟩

omit [DecidableEq ι] in
theorem historical_bound {F : ∀ i, Word (I i) → Word (O i)} {c r : ℕ}
    (p : Program (A I s) t W) (h : Solves s F W)
    (hc : ∀ i ∈ s, Exact (F i) c) (hr : ∀ i ∈ s, r ≤ rho (F i)) :
    debt s W ≤ t ∧ ∃ l ≤ min (mu s W) (s.card-1),
      (s.card-l)*c + l*(r+1) ≤ debt s W := by
  refine ⟨Nat.sub_le_iff_le_add'.mpr p.cost,?_⟩
  induction s using Finset.strongInductionOn generalizing t W with
  | _ s ih =>
    by_cases hn : mu s W = 0
    · exact ⟨0,Nat.zero_le _,by simpa using unmixed_bound p hn h hc⟩
    obtain ⟨i,hi,he,v,u,a,b,j,P,_,_,_,_,_,_,_,_,_,_,_,q,hq,hm,hd⟩ :=
      eliminate_mixed p h hn
    obtain ⟨l,hl,hh⟩ := ih _ (erase_ssubset hi) q hq
      (fun _ hj => hc _ (mem_erase.mp hj).2) (fun _ hj => hr _ (mem_erase.mp hj).2)
    have e := card_erase_add_one hi
    have := card_pos.mpr he
    refine ⟨l+1,by omega,?_⟩
    rw [show s.card-(l+1) = (s.erase i).card-l by omega,Nat.succ_mul]
    have := hr i hi
    omega

omit [DecidableEq ι] in
theorem saving {F : ∀ i, Word (I i) → Word (O i)} {c r : ℕ}
    (p : Program (A I s) t W) (h : Solves s F W)
    (hc : ∀ i ∈ s, Exact (F i) c) (hr : ∀ i ∈ s, r ≤ rho (F i))
    (hs : t < s.card*c) :
    r+1 < c ∧ s.card*c-t ≤ mu s W * (c-r-1) := by
  obtain ⟨ht,l,hl,he⟩ := historical_bound p h hc hr
  have e : (s.card-l)*c + l*c = s.card*c := by
    rw [← add_mul,Nat.sub_add_cancel (show l ≤ s.card by omega)]
  have hh : r+1 < c := by
    by_contra! h'
    have := Nat.mul_le_mul_left l h'
    omega
  refine ⟨hh,le_trans ?_ (Nat.mul_le_mul_right _ (le_min_iff.mp hl).1)⟩
  rw [show c-r-1=c-(r+1) by omega,Nat.mul_sub]
  omega

end RhoFloor.Track91
