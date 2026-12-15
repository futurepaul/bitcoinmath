module
public import RhoFloor.Frontier.Track84

@[expose] public section
noncomputable section
namespace RhoFloor.Track91
open RhoFloor.Track67 RhoFloor.Track84 Finset Module Submodule

variable {ι : Type} {I O : ι → Type}

/-- Keep the original address space. Erased blocks have no input generators. -/
abbrev Grid (I : ι → Type) := ∀ i, Word (I i)

def pull {X Y : Type} (e : Y → X) := LinearMap.funLeft B B e

def liftAt (I : ι → Type) (i : ι) := pull (fun x : Grid I => x i)

def bank (s : Finset ι) (V : ∀ i, Space (Word (I i))) : Space (Grid I) :=
  1 ⊔ ⨆ i ∈ s, (V i).map (liftAt I i)

def A (I : ι → Type) (s : Finset ι) := bank s (fun i => vars (I i))
def J (I : ι → Type) (s : Finset ι) := bank (I := I) s (fun _ => ⊤)

def debt (s : Finset ι) (W : Space (Grid I)) := dim W - dim (A I s)
def mu (s : Finset ι) (W : Space (Grid I)) := finrank B (W.map (J I s).mkQ)
def rho {K L : Type} (F : Word K → Word L) := finrank B ((aff (coords F)).map (vars K).mkQ)

def Solves (s : Finset ι) (F : ∀ i, Word (I i) → Word (O i)) (W : Space (Grid I)) :=
  ∀ i ∈ s, ∀ k, liftAt I i (coords (F i) k) ∈ W

variable {s : Finset ι} {t : ℕ} {P W : Space (Grid I)} {f g : Word (Grid I)} {i : ι}
  {V : ∀ i, Space (Word (I i))}

theorem bank_le (ho : 1 ≤ W) (h : ∀ i ∈ s, ∀ a ∈ V i, liftAt I i a ∈ W) :
    bank s V ≤ W :=
  sup_le ho (iSup_le fun j => iSup_le fun hj => map_le_iff_le_comap.mpr (h j hj))

theorem bank_mem (hi : i ∈ s) {a : SignalOn (I i)} (ha : a ∈ V i) :
    liftAt I i a ∈ bank s V :=
  mem_sup_right ((le_iSup₂ (f := fun j (_ : j ∈ s) => (V j).map (liftAt I j)) i hi)
    (mem_map_of_mem ha))

theorem unitA : 1 ≤ A I s := le_sup_left
theorem separate : A I s ≤ J I s :=
  bank_le le_sup_left fun _ hi _ _ => bank_mem hi mem_top

theorem con {X : Type} {U : Space X} (h : 1 ≤ U) (c : B) : (fun _ => c) ∈ U := by
  rcases bit c with rfl|rfl
  · exact zero_mem _
  exact one_le.mp h

theorem unary {X : Type} {U : Space X} {a : Word X} (h : 1 ≤ U) (ha : a ∈ U) (k : B → B) :
    (fun x => k (a x)) ∈ U := by
  have e : (fun x => k (a x)) = (fun _ => k 0) + (k 0 + k 1) • a := by
    ext x
    rcases bit (a x) with hx|hx <;> simp [hx,← add_assoc]
  rw [e]; exact add_mem (con h _) (smul_mem _ _ ha)

variable [DecidableEq ι]

def clearAt (I : ι → Type) (i : ι) (x : Grid I) : Grid I := Function.update x i 0
def injectAt (I : ι → Type) (i : ι) (w : Word (I i)) : Grid I := Function.update 0 i w

theorem project_bank (hi : i ∈ s) (ho : 1 ≤ V i) :
    (bank s V).map (pull (injectAt I i)) = V i := by
  refine le_antisymm (map_le_iff_le_comap.mpr (bank_le (one_le.mpr (show (1 : SignalOn (I i)) ∈ V i from one_le.mp ho)) ?_)) ?_
  · intro j _ a ha
    change (fun w => a (Function.update (0 : Grid I) i w j)) ∈ V i
    by_cases h : j = i
    · subst j; simpa using ha
    simp only [Function.update_of_ne h]
    exact con ho _
  intro a ha
  exact ⟨_,bank_mem hi ha,funext fun w => congrArg a (Function.update_self ..)⟩

theorem clear_bank (s : Finset ι) (i : ι) (V : ∀ i, Space (Word (I i))) :
    (bank s V).map (pull (clearAt I i)) = bank (s.erase i) V := by
  refine le_antisymm (map_le_iff_le_comap.mpr (bank_le (one_le.mpr (show (1 : Word (Grid I)) ∈ bank (s.erase i) V from one_le.mp le_sup_left)) ?_)) (bank_le ?_ ?_)
  · intro j hj a ha
    change (fun x : Grid I => a (Function.update x i 0 j)) ∈ bank (s.erase i) V
    by_cases h : j = i
    · subst j; simp only [Function.update_self]; exact con le_sup_left _
    simp only [Function.update_of_ne h]
    exact bank_mem (mem_erase.mpr ⟨h,hj⟩) ha
  · exact one_le.mpr ⟨1,one_le.mp le_sup_left,rfl⟩
  intro j hj a ha
  exact ⟨_,bank_mem (mem_erase.mp hj).2 ha,funext fun x =>
    congrArg a (Function.update_of_ne (mem_erase.mp hj).1 _ x)⟩

theorem outside (hf : f ∈ bank s V) (hi : i ∉ s) (x : Grid I) (v : Word (I i)) :
    f (Function.update x i v) = f x := by
  let L := LinearMap.proj (R := B) (φ := fun _ : Grid I => B)
  have h : bank s V ≤ (L (Function.update x i v) - L x).ker := by
    apply bank_le (one_le.mpr (LinearMap.mem_ker.mpr (sub_self (1 : B))))
    intro j hj a _
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (congrArg a
      (Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj)) _ x)))
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (h hf))

theorem rectangle (hf : f ∈ J I s) (i : ι) (x : Grid I) (v : Word (I i)) :
    f (Function.update x i v) + f (clearAt I i x) =
    f (injectAt I i v) + f 0 := by
  let L := LinearMap.proj (R := B) (φ := fun _ : Grid I => B)
  have h : J I s ≤ (L (Function.update x i v) + L (clearAt I i x) -
      (L (injectAt I i v) + L 0)).ker := by
    apply bank_le (one_le.mpr (LinearMap.mem_ker.mpr (sub_self ((1 : B)+1))))
    intro j _ a _
    apply LinearMap.mem_ker.mpr
    rw [LinearMap.sub_apply,sub_eq_zero]
    change a (Function.update x i v j) + a (Function.update x i 0 j) =
      a (Function.update (0 : Grid I) i v j) + a 0
    by_cases he : j = i
    · subst j; simp
    simp [Function.update_of_ne he]
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (h hf))

theorem split_block (hf : f ∈ J I s) (i : ι) (x : Grid I) :
    f x = f (clearAt I i x) + (f (injectAt I i (x i)) + f 0) := by
  rw [← rectangle hf,Function.update_eq_self,add_left_comm,twice,add_zero]

/-- For any cut, a new separable product has both inputs on the same side. -/
theorem cut_gate (h : 1 ≤ P) (ha : f ∈ P) (hb : g ∈ P)
    (hf : f ∈ J I s) (hg : g ∈ J I s) (hm : f*g ∈ J I s)
    (hn : f*g ∉ P) (i : ι) :
    ((∀ x, f (clearAt I i x) = f 0) ∧ (∀ x, g (clearAt I i x) = g 0)) ∨
    ((∀ x, f (clearAt I i x) = f x) ∧ (∀ x, g (clearAt I i x) = g x)) := by
  let l (a : Word (Grid I)) v := a (injectAt I i v) + a 0
  let r (a : Word (Grid I)) x := a (clearAt I i x) + a 0
  have eq (v x) : l f v * r g x = l g v * r f x := by
    have a := rectangle hf i x v
    have b := rectangle hg i x v
    have c := rectangle hm i x v
    exact (show ∀ a b c d e f g k : B, a+b=c+d → e+f=g+k → a*e+b*f=c*g+d*k →
      (c+d)*(f+k)=(g+k)*(b+d) by decide) _ _ _ _ _ _ _ _ a b c
  by_cases hr : ∀ x, r f x = 0 ∧ r g x = 0
  · left
    have aux (a b : B) : a+b = 0 → a=b := by revert a b; decide
    exact ⟨fun x => aux _ _ (hr x).1,fun x => aux _ _ (hr x).2⟩
  by_cases hl : ∀ v, l f v = 0 ∧ l g v = 0
  · right
    exact ⟨fun x => by simpa only [l,(hl (x i)).1,add_zero] using (split_block hf i x).symm,
      fun x => by simpa only [l,(hl (x i)).2,add_zero] using (split_block hg i x).symm⟩
  obtain ⟨x,hx⟩ := not_forall.mp hr
  obtain ⟨v,hv⟩ := not_forall.mp hl
  have det (y : Grid I) : (f y + f 0)*r g x = (g y + g 0)*r f x := by
    have aux : ∀ a b c d e k u w : B, ¬ (a=0 ∧ b=0) →
        a*d=b*c → a*k=b*e → u*d=w*c → (e+u)*d=(k+w)*c := by decide
    have hh := aux _ _ _ _ _ _ _ _ hv (eq v x) (eq v y) (eq (y i) x)
    rw [split_block hf i y,split_block hg i y]
    simpa only [l,r,add_right_comm (f (clearAt I i y)) _ (f 0),
      add_right_comm (g (clearAt I i y)) _ (g 0)] using hh
  exfalso
  apply hn
  rcases bit (r f x) with a|a <;> rcases bit (r g x) with b|b
  · exact (hx ⟨a,b⟩).elim
  · have he : f = fun _ => f 0 := by
      ext y; have hh := det y; rw [a,b,mul_one,mul_zero] at hh
      exact (show ∀ u v : B, u+v=0 → u=v by decide) _ _ hh
    rw [he]; exact unary h hb (fun z => f 0*z)
  · have he : g = fun _ => g 0 := by
      ext y; have hh := (det y).symm; rw [a,b,mul_one,mul_zero] at hh
      exact (show ∀ u v : B, u+v=0 → u=v by decide) _ _ hh
    rw [he]; exact unary h ha (fun z => z*g 0)
  have he : g = fun y => f y + f 0 + g 0 := by
    ext y; have hh := det y; rw [a,b,mul_one,mul_one] at hh
    exact (show ∀ u v c d : B, u+c=v+d → v=u+c+d by decide) _ _ _ _ hh
  rw [he]; exact unary h ha (fun z => z*(z+f 0+g 0))

theorem prefix_split (p : Program (A I s) t P) (hp : P ≤ J I s) (i : ι) :
    P.map (pull (clearAt I i)) ≤ P := by
  induction p with
  | start =>
    rw [A,clear_bank]
    exact bank_le unitA (fun _ hj _ ha => bank_mem (mem_erase.mp hj).2 ha)
  | @gate j Q a b q ha hb ih =>
    have hq := le_trans (show Q ≤ plus Q (a*b) from le_sup_left) hp
    by_cases h : a*b ∈ Q
    · rw [plus_absorb h]; exact ih hq
    rw [plus,Submodule.map_sup,Submodule.map_span,Set.image_singleton]
    apply plus_le ((ih hq).trans le_sup_left)
    rcases cut_gate (unitA.trans q.le) ha hb (hq ha) (hq hb) (hp (new_mem _ _)) h i with
      ⟨e,d⟩|⟨e,d⟩
    · change (fun x => a (clearAt I i x)*b (clearAt I i x)) ∈ _
      simp only [e,d]; exact con ((unitA.trans q.le).trans le_sup_left) _
    convert new_mem Q (a*b) using 1
    · rfl
    exact funext fun x => congrArg₂ (· * ·) (e x) (d x)

end RhoFloor.Track91
