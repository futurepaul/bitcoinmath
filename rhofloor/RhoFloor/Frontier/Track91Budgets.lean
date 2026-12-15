module
public import RhoFloor.Frontier.Track91Plant

@[expose] public section
noncomputable section
namespace RhoFloor.Track91
open RhoFloor.Frontier.Track52 Finset

variable {X Y I : Type} {k m n : ℕ}

def hits (l : List (Slot k)) (x : Bits k) := l.filter (fun i => decide (x i ≠ 0))

def scanMask (odd : Bool) (l : List (Slot k)) := if odd then oddMask l else firstMask l
def flag (odd : Bool) (n : ℕ) : ZMod 2 := if odd then 1+n else if n=0 then 1 else 0

private theorem append_hit (d : Bool) (l : List (Slot k)) (p : Slot k) :
    scanMask d (l++[p]) = scanMask d l + flag d l.length • atom p := by
  cases d
  · cases l <;> simp [scanMask,firstMask,flag]
  induction l using List.twoStepInduction with
  | nil => simp [scanMask,oddMask,flag]
  | singleton a =>
    have h : (1 : ZMod 2) + 1 = 0 := by decide
    simp [scanMask,oddMask,flag,h]
  | cons_cons a b l ih _ =>
    have h : ∀ a : ZMod 2, a+1+1=a := by decide
    simp only [scanMask,flag,ite_true,oddMask,List.cons_append,List.length_cons,
      Nat.cast_add,Nat.cast_one,h] at ih ⊢
    rw [ih,add_assoc]

private theorem absent (d : Bool) (l : List (Slot k)) (p : Slot k) (h : p ∉ l) :
    scanMask d l p = 0 := by
  cases d
  · cases l <;> simp_all [scanMask,firstMask,atom]
  induction l using List.twoStepInduction with
  | nil => rfl
  | singleton a => simp_all [scanMask,oddMask,atom]
  | cons_cons a b l ih _ =>
    simp only [List.mem_cons,not_or] at h
    change atom a p + scanMask true l p = 0
    simp [ih h.2.2,atom,h.1]

private theorem scan_update (d : Bool) (l : List (Slot k)) (p : Slot k) (h : p ∉ l)
    (x : Bits k) :
    let a := hits l x
    let b := hits (l++[p]) x
    let q := flag d a.length
    flag d b.length = q + (if d then x p else x p*q) ∧
    scanMask d b p = x p*q ∧ ∀ i ∈ l, scanMask d b i = scanMask d a i := by
  dsimp only
  have hz : scanMask d (hits l x) p = 0 := absent _ _ _ fun hh => h (List.mem_filter.mp hh).1
  rcases (show ∀ a : ZMod 2, a=0 ∨ a=1 by decide) (x p) with he|he
  · rw [show hits (l++[p]) x = hits l x by simp [hits,he]]
    simp [hz,he]
  rw [show hits (l++[p]) x = hits l x ++ [p] by simp [hits,he],append_hit,he]
  refine ⟨?_,by simp [hz,atom],?_⟩
  · cases d
    · simp only [List.length_append,List.length_singleton,flag,Bool.false_eq_true,ite_false,
        Nat.succ_ne_zero,one_mul]
      split <;> decide
    simp [flag,add_assoc]
  intro i hi
  have hn : i ≠ p := fun e => h (e ▸ hi)
  simp [atom,hn]

def ordered (x : Bits k) := hits univ.toList x

theorem ordered_bits (x : Bits k) :
    packed (ordered x) = x ∧ (ordered x).length = (nz x).card := by
  have h : (ordered x).Nodup := (nodup_toList _).filter _
  have he : (ordered x).toFinset = nz x := by simp [ordered,hits,List.toFinset_filter,nz]
  refine ⟨?_,by rw [← List.toFinset_card_of_nodup h,he]⟩
  rw [← (pack_active x).1] -- compare sums in the two enumerations
  conv_lhs => rw [(pack_active x).1]
  unfold packed active
  rw [← List.sum_toFinset _ h,he,← List.sum_toFinset _ (nodup_toList _),toList_toFinset]

theorem scan_cost (k : ℕ) (d : Bool) {W : Pool (Bits k)} (hw : Input k ⊆ W) :
    ∃ V, Build W (4*(3^k)^2) V ∧ HasBits V (fun x => scanMask d (ordered x)) := by
  have aux (l : List (Slot k)) (hl : l.Nodup) :
      ∃ V, Build W (l.length*2) V ∧ (fun x => flag d (hits l x).length) ∈ V ∧
        ∀ i ∈ l, (fun x => scanMask d (hits l x) i) ∈ V := by
    induction l using List.reverseRecOn with
    | nil =>
      refine ⟨_,Build.start,hw (Or.inr (Or.inl ?_)),by simp⟩
      funext x; cases d <;> rfl
    | append_singleton l p ih =>
      have hn : p ∉ l := fun h => hl.disjoint h (by simp)
      obtain ⟨V,v,hv,hm⟩ := ih hl.of_append_left
      have hx := v.le (hw (input_bits p))
      have u := v.mul hx hv
      have hq : (fun x => if d then x p else x p*flag d (hits l x).length) ∈
          insert ((fun x => x p)*(fun x => flag d (hits l x).length)) V := by
        cases d
        · exact Or.inl rfl
        exact Or.inr hx
      have b := u.xor (Or.inr hv) hq
      rw [List.length_append,List.length_singleton,Nat.succ_mul]
      refine ⟨_,b,Or.inl (funext fun x => (scan_update d l p hn x).1),?_⟩
      intro i hi
      rcases List.mem_append.mp hi with hi|hi
      · rw [show (fun x => scanMask d (hits (l++[p]) x) i) =
            (fun x => scanMask d (hits l x) i) from funext fun x => (scan_update d l p hn x).2.2 i hi]
        exact Or.inr (Or.inr (hm i hi))
      rw [List.mem_singleton.mp hi]
      exact Or.inr (Or.inl (funext fun x => (scan_update d l p hn x).2.1))
  obtain ⟨V,v,_,hm⟩ := aux univ.toList (nodup_toList _)
  rw [length_toList,card_univ,slots,show 2*(3^k)^2*2=4*(3^k)^2 by omega] at v
  exact ⟨_,v,fun i => hm _ (by simp)⟩

private theorem tail_cost {W : Pool (Bits k)} (hw : Input k ⊆ W) :
    ∃ V, Build W (6*(3^k)^2) V ∧ HasBits V (fun x => packed (ordered x).tail) := by
  obtain ⟨V,v,hv⟩ := scan_cost k false hw
  have h (x : Bits k) : packed (ordered x).tail = x + firstMask (ordered x) := by
    conv_rhs => lhs; rw [← (ordered_bits x).1]
    generalize ordered x = l
    cases l with
    | nil => exact (add_zero _).symm
    | cons p l =>
      rw [pack_cons,firstMask,add_comm (atom p),add_assoc]
      have hz : atom p + atom p = 0 := funext fun i =>
        (show ∀ a : ZMod 2, a+a=0 by decide) _
      rw [hz,add_zero]; rfl
  obtain ⟨U,u,hu⟩ := batch_build
    (fun i V => (fun x : Bits k => packed (ordered x).tail i) ∈ V)
    (fun _ _ _ z e => z e) (W := V) (n := 1) (fun i =>
      ⟨_,Build.xor .start (v.le (hw (input_bits i))) (hv i),Or.inl
        (funext fun x => congrFun (h x) i)⟩)
  rw [slots] at u
  exact ⟨_,(v.thenAdd u).pad (by omega),hu⟩

theorem charged_two {W : Pool (Bits k)} (p : Plant k n W) :
    Corrects W 2 (46*(3^k)^2) := by
  obtain ⟨_,u,hu⟩ := scan_cost k false p.1.le
  obtain ⟨_,v,_,hv⟩ := project_all hu (u.le (p.1.le (Or.inl rfl)))
  refine cross_finish p.2.2.2 (u.thenAdd v) hv (extend_proj (u.thenAdd v).le p.2.2.1) ?_ (by omega)
  intro x hx
  obtain ⟨he,hl⟩ := ordered_bits x
  simpa only [he,scanMask,Bool.false_eq_true,ite_false,id_eq] using mask_two (ordered x) (hl.trans_le hx)

theorem charged_three {W : Pool (Bits k)} (p : Plant k n W) :
    Corrects W 3 (64*(3^k)^2) := by
  obtain ⟨_,u,hu⟩ := scan_cost k true p.1.le
  obtain ⟨_,v,hv⟩ := tail_cost p.1.le
  obtain ⟨_,a,_,ha⟩ := project_all hu (u.le (p.1.le (Or.inl rfl)))
  obtain ⟨_,b,_,hb⟩ := project_all hv (v.le (p.1.le (Or.inl rfl)))
  refine cross_finish p.2.2.2 ((u.thenAdd a).union (v.thenAdd b))
    (extend_proj Set.subset_union_left ha) (extend_proj Set.subset_union_right hb) ?_ (by omega)
  intro x hx
  obtain ⟨he,hl⟩ := ordered_bits x
  simpa only [he,scanMask,ite_true] using mask_three (ordered x) (hl.trans_le hx)

theorem fixed_budgets (k : ℕ) :
    ∃ W p q r, Plant k p W ∧ Corrects W 2 q ∧ Corrects W 3 r ∧
      p+q ≤ 71*(3^k)^2 ∧ p+r ≤ 89*(3^k)^2 := by
  obtain ⟨W,h⟩ := direct_plant k
  exact ⟨_,_,_,_,h,charged_two h,charged_three h,by omega,by omega⟩

end RhoFloor.Track91
