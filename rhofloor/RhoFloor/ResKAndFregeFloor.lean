module

public import RhoFloor.AC0Floor
public import RhoFloor.ExpanderSpectralFloor

@[expose] public section

namespace RhoFloor.ResKAndFregeFloor

open ResolutionProofFloor

variable {n k : ℕ} {F : CNF n}

/-! ## Frege and Extended Frege -/

inductive PropForm (n : ℕ) where
  | var (v : Fin n)
  | bot
  | imp (a b : PropForm n)
  | and (a b : PropForm n)
  | or (a b : PropForm n)
  deriving DecidableEq

def PropForm.neg (a : PropForm n) : PropForm n := .imp a .bot

def PropForm.iffForm (a b : PropForm n) : PropForm n := .and (.imp a b) (.imp b a)

def PropForm.eval (x : Fin n → Bool) : PropForm n → Prop
  | .var v => x v = true
  | .bot => False
  | .imp a b => a.eval x → b.eval x
  | .and a b => a.eval x ∧ b.eval x
  | .or a b => a.eval x ∨ b.eval x

def PropForm.rename {m : ℕ} (f : Fin n → Fin m) : PropForm n → PropForm m
  | .var v => .var (f v)
  | .bot => .bot
  | .imp a b => .imp (a.rename f) (b.rename f)
  | .and a b => .and (a.rename f) (b.rename f)
  | .or a b => .or (a.rename f) (b.rename f)

theorem PropForm.eval_rename {m : ℕ} (f : Fin n → Fin m) (x : Fin m → Bool)
    (a : PropForm n) : (a.rename f).eval x ↔ a.eval (x ∘ f) := by
  induction a <;> simp_all [PropForm.rename, PropForm.eval, Function.comp_def]

def litForm (l : Lit n) : PropForm n :=
  if l.2 then .var l.1 else (PropForm.var l.1).neg

def disjoin (s : List (PropForm n)) : PropForm n := s.foldr .or .bot

def conjoin (s : List (PropForm n)) : PropForm n := s.foldr .and (.imp .bot .bot)

theorem eval_litForm (x : Fin n → Bool) (l : Lit n) :
    (litForm l).eval x ↔ evalLit x l := by
  obtain ⟨v,b⟩ := l
  cases b <;> cases h : x v <;> simp [litForm, PropForm.neg, PropForm.eval, evalLit, h]

theorem eval_disjoin (x : Fin n → Bool) (s : List (PropForm n)) :
    (disjoin s).eval x ↔ ∃ a ∈ s, a.eval x := by
  induction s with
  | nil => simp [disjoin, PropForm.eval]
  | cons a s ih => change (_ ∨ (disjoin s).eval x) ↔ _; simp [ih]

theorem eval_conjoin (x : Fin n → Bool) (s : List (PropForm n)) :
    (conjoin s).eval x ↔ ∀ a ∈ s, a.eval x := by
  induction s with
  | nil => simp [conjoin, PropForm.eval]
  | cons a s ih => change (_ ∧ (conjoin s).eval x) ↔ _; simp [ih]

noncomputable def clauseForm (C : Clause n) : PropForm n := disjoin (C.toList.map litForm)

def cnfForm (F : CNF n) : Set (PropForm n) := {a | ∃ C ∈ F, clauseForm C = a}

theorem eval_clauseForm (x : Fin n → Bool) (C : Clause n) :
    (clauseForm C).eval x ↔ evalClause x C := by
  rw [clauseForm, eval_disjoin]
  simp only [List.mem_map, Finset.mem_toList, evalClause]
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, h⟩
    exact ⟨l, hl, (eval_litForm x l).mp h⟩
  · rintro ⟨l, hl, h⟩
    exact ⟨_, ⟨l, hl, rfl⟩, (eval_litForm x l).mpr h⟩

/-- A Hilbert basis for classical propositional logic with primitive conjunction and
disjunction. Negation abbreviates implication into falsity. -/
inductive FregeSchema : PropForm n → Prop
  | id (a : PropForm n) : FregeSchema (.imp a a)
  | K (a b : PropForm n) : FregeSchema (.imp a (.imp b a))
  | S (a b c : PropForm n) :
      FregeSchema (.imp (.imp a (.imp b c)) (.imp (.imp a b) (.imp a c)))
  | dne (a : PropForm n) : FregeSchema (.imp a.neg.neg a)
  | truth (a : PropForm n) : FregeSchema (.imp a (.imp .bot .bot))
  | doubleNeg (a : PropForm n) : FregeSchema (.imp a a.neg.neg)
  | explosion (a : PropForm n) : FregeSchema (.imp .bot a)
  | andLeft (a b : PropForm n) : FregeSchema (.imp (.and a b) a)
  | andRight (a b : PropForm n) : FregeSchema (.imp (.and a b) b)
  | andIntro (a b : PropForm n) : FregeSchema (.imp a (.imp b (.and a b)))
  | orLeft (a b : PropForm n) : FregeSchema (.imp a (.or a b))
  | orRight (a b : PropForm n) : FregeSchema (.imp b (.or a b))
  | orElim (a b c : PropForm n) :
      FregeSchema (.imp (.imp a c) (.imp (.imp b c) (.imp (.or a b) c)))

theorem FregeSchema.sound {a : PropForm n} (h : FregeSchema a) (x : Fin n → Bool) :
    a.eval x := by
  cases h <;> simp only [PropForm.eval, PropForm.neg] <;> tauto

inductive FregeRule (I : Set (PropForm n)) (s : List (PropForm n)) : PropForm n → Prop
  | input {a : PropForm n} : a ∈ I → FregeRule I s a
  | schema {a : PropForm n} : FregeSchema a → FregeRule I s a
  | mp {a b : PropForm n} : a ∈ s → PropForm.imp a b ∈ s → FregeRule I s b
  | compose {a b c : PropForm n} :
      PropForm.imp a b ∈ s → PropForm.imp b c ∈ s → FregeRule I s (.imp a c)
  | casesOr {a b c : PropForm n} :
      PropForm.imp a c ∈ s → PropForm.imp b c ∈ s → FregeRule I s (.imp (.or a b) c)
  | resolveOr {a b c p : PropForm n} :
      a ∈ s → b ∈ s → PropForm.imp a (.or p c) ∈ s →
      PropForm.imp b (.or p.neg c) ∈ s → FregeRule I s c

  | pairConsequents {a b c : PropForm n} :
      PropForm.imp a b ∈ s → PropForm.imp a c ∈ s → FregeRule I s (.imp a (.and b c))
  | clash {a b c d : PropForm n} :
      PropForm.imp a c.neg ∈ s → PropForm.imp b c ∈ s → FregeRule I s (.imp a (.or b.neg d))
  | combineOr {a b c p q : PropForm n} :
      a ∈ s → b ∈ s → PropForm.imp a (.or p c) ∈ s → PropForm.imp b (.or q c) ∈ s →
      PropForm.imp (.and p q) c ∈ s → FregeRule I s c

inductive FregeTrace (I : Set (PropForm n)) : List (PropForm n) → Prop
  | nil : FregeTrace I []
  | cons {s : List (PropForm n)} {a : PropForm n} :
      FregeTrace I s → FregeRule I s a → FregeTrace I (a :: s)

structure FregeProof (I : Set (PropForm n)) where
  steps : List (PropForm n)
  valid : FregeTrace I steps
  ends : steps.head? = some .bot

def FregeProof.size {I : Set (PropForm n)} (p : FregeProof I) : ℕ := p.steps.length

theorem FregeTrace.sound {I : Set (PropForm n)} {s : List (PropForm n)}
    (h : FregeTrace I s) (x : Fin n → Bool) (hx : ∀ a ∈ I, PropForm.eval x a) :
    ∀ a ∈ s, PropForm.eval x a := by
  induction h with
  | nil => simp
  | @cons s a _ r ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · cases r with
      | input hr => exact hx _ hr
      | schema hr => exact hr.sound x
      | mp ha hab => exact ih _ hab (ih _ ha)
      | compose hab hbc => exact fun h => ih _ hbc (ih _ hab h)
      | casesOr hleft hright => exact fun h => h.elim (ih _ hleft) (ih _ hright)
      | resolveOr hleft hright h₁ h₂ =>
        have h := ih _ h₁ (ih _ hleft)
        have j := ih _ h₂ (ih _ hright)
        simp only [PropForm.eval, PropForm.neg] at h j
        tauto
      | pairConsequents hleft hright => exact fun h => ⟨ih _ hleft h, ih _ hright h⟩
      | clash hleft hright =>
        exact fun h => Or.inl (fun j => ih _ hleft h (ih _ hright j))
      | combineOr hleft hright h₁ h₂ h₃ =>
        have h := ih _ h₁ (ih _ hleft)
        have j := ih _ h₂ (ih _ hright)
        have z := ih _ h₃
        simp only [PropForm.eval] at h j z
        tauto
    · exact ih _ hb

private theorem mem_of_head {α : Type} {s : List α} {a : α}
    (h : s.head? = some a) : a ∈ s := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp h
  exact List.mem_cons_self

theorem fregeProof_sound {I : Set (PropForm n)} (p : FregeProof I) (x : Fin n → Bool) :
    ¬ (∀ a ∈ I, PropForm.eval x a) :=
  fun hx => p.valid.sound x hx .bot (mem_of_head p.ends)

/-- A sequence of definitions whose (i)-th right-hand side uses only the original
variables and definitions with index less than (i). -/
def Extension (n t : ℕ) := (i : Fin t) → PropForm (n + i.val)

def Extension.equation {t : ℕ} (E : Extension n t) (i : Fin t) : PropForm (n + t) :=
  PropForm.iffForm (.var ⟨n + i.val, by omega⟩)
    ((E i).rename (Fin.castLE (by omega)))

def efInputs {t : ℕ} (I : Set (PropForm n)) (E : Extension n t) :
    Set (PropForm (n + t)) :=
  Set.image (PropForm.rename (Fin.castLE (Nat.le_add_right n t))) I ∪
    Set.range E.equation

structure EFProof (I : Set (PropForm n)) where
  fresh : ℕ
  extension : Extension n fresh
  proof : FregeProof (efInputs I extension)

/-- Count the extension prelude and the lines of the Frege trace. -/
def EFProof.size {I : Set (PropForm n)} (p : EFProof I) : ℕ :=
  p.fresh + p.proof.size

private noncomputable def truth (P : Prop) : Bool := @decide P (Classical.propDecidable P)

private theorem truth_eq_true (P : Prop) : truth P = true ↔ P := by
  classical
  simp [truth]

private noncomputable def extensionValue {t : ℕ} (E : Extension n t) (x : Fin n → Bool)
    (j : ℕ) : Bool :=
  if hn : j < n then x ⟨j, hn⟩
  else if ht : j - n < t then
    truth ((E ⟨j - n, ht⟩).eval fun i =>
      extensionValue E x i.val)
  else false
termination_by j
decreasing_by omega

private theorem extensionValue_base {t : ℕ} (E : Extension n t) (x : Fin n → Bool)
    (j : Fin n) : extensionValue E x j.val = x j := by
  rw [extensionValue]
  simp [j.isLt]

private theorem extensionValue_fresh {t : ℕ} (E : Extension n t) (x : Fin n → Bool)
    (j : Fin t) : extensionValue E x (n + j.val) = true ↔
      (E j).eval (fun i => extensionValue E x i.val) := by
  conv_lhs => rw [extensionValue]
  have eq (h : n + j.val - n < t) : (⟨n + j.val - n, h⟩ : Fin t) = j :=
    Fin.ext (by change n + j.val - n = j.val; omega)
  rw [dite_eq_right (Nat.not_lt.mpr (Nat.le_add_right n j.val)),
    dite_eq_left (show n + j.val - n < t by omega), truth_eq_true, eq]

theorem efProof_sound {I : Set (PropForm n)} (p : EFProof I) (x : Fin n → Bool) :
    ¬ (∀ a ∈ I, PropForm.eval x a) := by
  intro hx
  let y : Fin (n + p.fresh) → Bool := fun j => extensionValue p.extension x j.val
  apply fregeProof_sound p.proof y
  intro a ha
  rcases ha with ha | ha
  · obtain ⟨b, hb, rfl⟩ := ha
    rw [PropForm.eval_rename]
    have he : y ∘ Fin.castLE (Nat.le_add_right n p.fresh) = x :=
      funext (extensionValue_base p.extension x)
    rw [he]
    exact hx _ hb
  · obtain ⟨j, rfl⟩ := ha
    have h := extensionValue_fresh p.extension x j
    unfold Extension.equation PropForm.iffForm
    simp only [PropForm.eval, PropForm.eval_rename]
    exact ⟨h.mp, h.mpr⟩

private theorem fregeTrace_inputs {I J : Set (PropForm n)} {s : List (PropForm n)}
    (h : FregeTrace I s) (hIJ : I ⊆ J) : FregeTrace J s := by
  induction h with
  | nil => exact .nil
  | cons _ r ih =>
    refine .cons ih ?_
    cases r with
    | input hr => exact .input (hIJ hr)
    | schema hr => exact .schema hr
    | mp ha hab => exact .mp ha hab
    | compose hab hbc => exact .compose hab hbc
    | casesOr ha hb => exact .casesOr ha hb
    | resolveOr ha hb h₁ h₂ => exact .resolveOr ha hb h₁ h₂
    | pairConsequents h j => exact .pairConsequents h j
    | clash h j => exact .clash h j
    | combineOr h j h₁ h₂ h₃ => exact .combineOr h j h₁ h₂ h₃

private theorem rename_castLE_zero (a : PropForm n) :
    a.rename (Fin.castLE (Nat.le_add_right n 0)) = a := by
  induction a <;> simp_all [PropForm.rename, Fin.castLE]

theorem fregeProof_to_efProof {I : Set (PropForm n)} (p : FregeProof I) :
    ∃ q : EFProof I, q.size = p.size := by
  let E : Extension n 0 := fun j => Fin.elim0 j
  have sub : I ⊆ efInputs I E := fun a ha =>
    Or.inl ⟨a, ha, rename_castLE_zero a⟩
  refine ⟨⟨0, E, ⟨p.steps, fregeTrace_inputs p.valid sub, p.ends⟩⟩, ?_⟩
  simp [EFProof.size, FregeProof.size]

/-! ## Resolution with bounded conjunctions -/

abbrev KTerm (n : ℕ) := Finset (Lit n)
abbrev KDNF (n : ℕ) := Finset (KTerm n)

def Bounded (k : ℕ) (D : KDNF n) : Prop := ∀ T ∈ D, T.card ≤ k

def HoldsTerm (x : Fin n → Bool) (T : KTerm n) : Prop := ∀ l ∈ T, evalLit x l

def HoldsDNF (x : Fin n → Bool) (D : KDNF n) : Prop := ∃ T ∈ D, HoldsTerm x T

def clauseDNF (C : Clause n) : KDNF n := C.image fun l => {l}

def negTerm (T : KTerm n) : KDNF n := clauseDNF (T.image ResolutionProofFloor.flip)

theorem holds_clauseDNF (x : Fin n → Bool) (C : Clause n) :
    HoldsDNF x (clauseDNF C) ↔ evalClause x C := by
  simp only [HoldsDNF, HoldsTerm, clauseDNF, Finset.mem_image, evalClause]
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, h⟩
    exact ⟨l, hl, h l (Finset.mem_singleton_self _)⟩
  · rintro ⟨l, hl, h⟩
    exact ⟨{l}, ⟨l, hl, rfl⟩, by simpa⟩

private theorem holds_flip (x : Fin n → Bool) (l : Lit n) :
    evalLit x (ResolutionProofFloor.flip l) ↔ ¬ evalLit x l := by
  obtain ⟨v,b⟩ := l
  cases b <;> cases h : x v <;> simp [ResolutionProofFloor.flip, evalLit, h]

theorem holds_negTerm (x : Fin n → Bool) (T : KTerm n) :
    HoldsDNF x (negTerm T) ↔ ¬ HoldsTerm x T := by
  classical
  rw [negTerm, holds_clauseDNF]
  simp only [evalClause, HoldsTerm, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, h⟩ ht
    exact (holds_flip x l).mp h (ht l hl)
  · intro h
    push Not at h
    obtain ⟨l, hl, ht⟩ := h
    exact ⟨_, ⟨l, hl, rfl⟩, (holds_flip x l).mpr ht⟩

private theorem holds_union (x : Fin n → Bool) (A B : KDNF n) :
    HoldsDNF x (A ∪ B) ↔ HoldsDNF x A ∨ HoldsDNF x B := by
  unfold HoldsDNF
  simp only [Finset.mem_union]
  aesop

private theorem holds_insert (x : Fin n → Bool) (A : KDNF n) (T : KTerm n) :
    HoldsDNF x (insert T A) ↔ HoldsTerm x T ∨ HoldsDNF x A := by
  unfold HoldsDNF
  simp only [Finset.mem_insert]
  aesop

inductive ResKRule (F : CNF n) (s : List (KDNF n)) : KDNF n → Prop
  | input {C : Clause n} : C ∈ F → ResKRule F s (clauseDNF C)
  | weaken {A B : KDNF n} : A ∈ s → A ⊆ B → ResKRule F s B
  | dropLits {A : KDNF n} {T U : KTerm n} :
      insert T A ∈ s → U ⊆ T → ResKRule F s (insert U A)
  | andIntro {A B : KDNF n} {T U : KTerm n} :
      insert T A ∈ s → insert U B ∈ s → ResKRule F s (insert (T ∪ U) (A ∪ B))
  | cut {A B : KDNF n} {T : KTerm n} :
      insert T A ∈ s → B ∪ negTerm T ∈ s → ResKRule F s (A ∪ B)

inductive ResKTrace (k : ℕ) (F : CNF n) : List (KDNF n) → Prop
  | nil : ResKTrace k F []
  | cons {s : List (KDNF n)} {D : KDNF n} :
      ResKTrace k F s → Bounded k D → ResKRule F s D → ResKTrace k F (D :: s)

structure ResKProof (k : ℕ) (F : CNF n) where
  steps : List (KDNF n)
  valid : ResKTrace k F steps
  ends : steps.head? = some ∅

def ResKProof.size (p : ResKProof k F) : ℕ := p.steps.length

theorem ResKTrace.bounded {s : List (KDNF n)} (h : ResKTrace k F s) :
    ∀ D ∈ s, Bounded k D := by
  induction h with
  | nil => simp
  | cons _ hb _ ih => simpa using And.intro hb ih

theorem ResKRule.sound {s : List (KDNF n)} {D : KDNF n} (h : ResKRule F s D)
    (x : Fin n → Bool) (hx : evalCNF x F) (hs : ∀ A ∈ s, HoldsDNF x A) :
    HoldsDNF x D := by
  cases h with
  | input hi => exact (holds_clauseDNF _ _).mpr (hx _ hi)
  | weaken ha sub =>
    obtain ⟨T, hT, ht⟩ := hs _ ha
    exact ⟨T, sub hT, ht⟩
  | dropLits ha sub =>
    rw [holds_insert]
    exact ((holds_insert _ _ _).mp (hs _ ha)).imp_left fun ht l hl => ht l (sub hl)
  | andIntro ha hb =>
    have h₁ := (holds_insert _ _ _).mp (hs _ ha)
    have h₂ := (holds_insert _ _ _).mp (hs _ hb)
    rw [holds_insert, holds_union]
    unfold HoldsTerm at *
    simp only [Finset.mem_union] at *
    aesop
  | cut ha hb =>
    have h₁ := (holds_insert _ _ _).mp (hs _ ha)
    have h₂ := (holds_union _ _ _).mp (hs _ hb)
    rw [holds_negTerm] at h₂
    rw [holds_union]
    tauto

theorem ResKTrace.sound {s : List (KDNF n)} (h : ResKTrace k F s)
    (x : Fin n → Bool) (hx : evalCNF x F) : ∀ D ∈ s, HoldsDNF x D := by
  induction h with
  | nil => simp
  | cons _ _ r ih =>
    intro D hD
    rcases List.mem_cons.mp hD with rfl | hD
    · exact r.sound x hx ih
    · exact ih _ hD

theorem resKProof_sound (p : ResKProof k F) : Unsat F := by
  intro x hx
  obtain ⟨T, hT, _⟩ := p.valid.sound x hx ∅ (mem_of_head p.ends)
  exact Finset.notMem_empty T hT

theorem resKTrace_mono {j : ℕ} {s : List (KDNF n)}
    (h : ResKTrace k F s) (hkj : k ≤ j) : ResKTrace j F s := by
  induction h with
  | nil => exact .nil
  | cons _ hb r ih => exact .cons ih (fun T hT => (hb T hT).trans hkj) r

def resKProof_mono {j : ℕ} (hkj : k ≤ j) (p : ResKProof k F) : ResKProof j F :=
  ⟨p.steps, resKTrace_mono p.valid hkj, p.ends⟩

private theorem clauseDNF_union (A B : Clause n) :
    clauseDNF (A ∪ B) = clauseDNF A ∪ clauseDNF B := Finset.image_union ..

private theorem clauseDNF_insert (l : Lit n) (A : Clause n) :
    clauseDNF (insert l A) = insert {l} (clauseDNF A) := Finset.image_insert ..

theorem resTrace_to_resKTrace {s : List (Clause n)} (h : Trace F s) (hk : 1 ≤ k) :
    ResKTrace k F (s.map clauseDNF) := by
  induction h with
  | nil => exact .nil
  | @cons s C _ r ih =>
    refine .cons ih (fun T hT => ?_) ?_
    · obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hT
      simpa using hk
    have mem {D : Clause n} (hD : D ∈ s) : clauseDNF D ∈ s.map clauseDNF :=
      List.mem_map_of_mem hD
    cases r with
    | input hr => exact .input hr
    | weaken ha hs => exact .weaken (mem ha) (Finset.image_subset_image hs)
    | @resolve A B C ha hb hr =>
      obtain ⟨v, ht, hf, rfl⟩ := hr
      rw [clauseDNF_union]
      apply ResKRule.cut (T := {(v,true)})
      · rw [← clauseDNF_insert, Finset.insert_erase ht]
        exact mem ha
      · rw [negTerm, Finset.image_singleton, ← clauseDNF_union]
        simp only [ResolutionProofFloor.flip, Bool.not_true, Finset.union_singleton, Finset.insert_erase hf]
        exact mem hb

def resProof_to_resKProof (hk : 1 ≤ k) (p : ResProof F) : ResKProof k F :=
  ⟨p.steps.map clauseDNF, resTrace_to_resKTrace p.valid hk, by
    obtain ⟨s, hs⟩ := List.head?_eq_some_iff.mp p.ends
    simp [hs, clauseDNF]⟩

theorem resProof_to_resKProof_size (hk : 1 ≤ k) (p : ResProof F) :
    (resProof_to_resKProof hk p).size = p.size := by
  simp [resProof_to_resKProof, ResKProof.size, ResProof.size]


/-! ## Restrictions -/

abbrev Restriction := AC0Floor.Restriction

def Killed (ρ : Restriction n) (T : KTerm n) : Prop :=
  ∃ l ∈ T, ρ l.1 = some (!l.2)

instance (ρ : Restriction n) (T : KTerm n) : Decidable (Killed ρ T) :=
  inferInstanceAs (Decidable (∃ l ∈ T, ρ l.1 = some (!l.2)))

def liveLits (ρ : Restriction n) (T : KTerm n) : KTerm n :=
  T.filter fun l => ρ l.1 = none

def restrictDNF (ρ : Restriction n) (D : KDNF n) : KDNF n :=
  (D.filter fun T => ¬ Killed ρ T).image (liveLits ρ)

def restrictFormula (ρ : Restriction n) (F : CNF n) : CNF n :=
  (F.filter fun C => ¬ ∃ l ∈ C, ρ l.1 = some l.2).image (liveLits ρ)

def restrictKLines (ρ : Restriction n) (s : List (KDNF n)) : List (KDNF n) :=
  (s.map (restrictDNF ρ)).filter fun D => decide (∅ ∉ D)

private theorem restrictDNF_union (ρ : Restriction n) (A B : KDNF n) :
    restrictDNF ρ (A ∪ B) = restrictDNF ρ A ∪ restrictDNF ρ B := by
  rw [restrictDNF, Finset.filter_union, Finset.image_union]
  rfl

private theorem restrictDNF_insert (ρ : Restriction n) (A : KDNF n) (T : KTerm n) :
    restrictDNF ρ (insert T A) =
      if Killed ρ T then restrictDNF ρ A else insert (liveLits ρ T) (restrictDNF ρ A) := by
  by_cases h : Killed ρ T <;> simp [restrictDNF, Finset.filter_insert, h]

private theorem liveLits_union (ρ : Restriction n) (T U : KTerm n) :
    liveLits ρ (T ∪ U) = liveLits ρ T ∪ liveLits ρ U := Finset.filter_union ..

private theorem killed_union (ρ : Restriction n) (T U : KTerm n) :
    Killed ρ (T ∪ U) ↔ Killed ρ T ∨ Killed ρ U := by
  simp only [Killed, Finset.mem_union]
  aesop

private theorem liveLits_mono {ρ : Restriction n} {T U : KTerm n} (h : T ⊆ U) :
    liveLits ρ T ⊆ liveLits ρ U := Finset.filter_subset_filter _ h

private theorem killed_mono {ρ : Restriction n} {T U : KTerm n} (h : T ⊆ U)
    (ht : Killed ρ T) : Killed ρ U :=
  let ⟨l, hl, he⟩ := ht
  ⟨l, h hl, he⟩

private theorem restrictDNF_mono {ρ : Restriction n} {A B : KDNF n} (h : A ⊆ B) :
    restrictDNF ρ A ⊆ restrictDNF ρ B :=
  Finset.image_subset_image (Finset.filter_subset_filter _ h)

private theorem restrictDNF_bounded {ρ : Restriction n} {D : KDNF n} (h : Bounded k D) :
    Bounded k (restrictDNF ρ D) := by
  intro U hU
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hU
  exact (Finset.card_le_card (Finset.filter_subset ..)).trans (h T (Finset.mem_filter.mp hT).1)

private theorem restrict_clauseDNF (ρ : Restriction n) (C : Clause n) :
    (∅ ∈ restrictDNF ρ (clauseDNF C) ↔ ∃ l ∈ C, ρ l.1 = some l.2) ∧
    ((∃ l ∈ C, ρ l.1 = some l.2) → clauseDNF (liveLits ρ C) ⊆ restrictDNF ρ (clauseDNF C)) ∧
    ((¬ ∃ l ∈ C, ρ l.1 = some l.2) → restrictDNF ρ (clauseDNF C) = clauseDNF (liveLits ρ C)) := by
  have singleton (l : Lit n) :
      Killed ρ {l} ↔ ρ l.1 = some (!l.2) := by simp [Killed]
  have dead (l : Lit n) (h : ρ l.1 = some l.2) :
      ¬ Killed ρ {l} ∧ liveLits ρ {l} = ∅ := by
    cases hb : l.2 <;> simp [singleton, liveLits, h, hb]
  have surviving (l : Lit n) (h : ρ l.1 = none) :
      ¬ Killed ρ {l} ∧ liveLits ρ {l} = {l} := by simp [singleton, liveLits, h]
  have inspect {U : KTerm n} (h : U ∈ restrictDNF ρ (clauseDNF C)) :
      ∃ l ∈ C, ¬ Killed ρ {l} ∧ liveLits ρ {l} = U := by
    obtain ⟨T, hT, hEq⟩ := Finset.mem_image.mp h
    obtain ⟨hT, hNot⟩ := Finset.mem_filter.mp hT
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hT
    exact ⟨l, hl, hNot, hEq⟩
  have put {l : Lit n} (hl : l ∈ C) (hk : ¬ Killed ρ {l}) :
      liveLits ρ {l} ∈ restrictDNF ρ (clauseDNF C) :=
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hl, hk⟩)
  have allLive : clauseDNF (liveLits ρ C) ⊆ restrictDNF ρ (clauseDNF C) := by
    intro U hU
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hU
    have h := Finset.mem_filter.mp hl
    simpa only [(surviving l h.2).2] using put h.1 (surviving l h.2).1
  refine ⟨⟨?_, ?_⟩, fun _ => allLive, fun h => Finset.Subset.antisymm ?_ allLive⟩
  · intro hz
    obtain ⟨l, hl, hk, hz⟩ := inspect hz
    refine ⟨l, hl, ?_⟩
    cases hr : ρ l.1 with
    | none => simp [(surviving l hr).2] at hz
    | some b =>
      rw [singleton, hr, Option.some.injEq] at hk
      cases b <;> cases hv : l.2 <;> simp_all
  · rintro ⟨l, hl, h⟩
    simpa only [(dead l h).2] using put hl (dead l h).1
  · intro U hU
    obtain ⟨l, hl, hk, rfl⟩ := inspect hU
    cases hr : ρ l.1 with
    | none =>
      rw [(surviving l hr).2]
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hl, hr⟩)
    | some b =>
      exfalso
      apply h
      refine ⟨l, hl, ?_⟩
      rw [singleton, hr, Option.some.injEq] at hk
      cases b <;> cases hv : l.2 <;> simp_all

private theorem restrict_negTerm {ρ : Restriction n} {T : KTerm n} (h : ¬ Killed ρ T) :
    restrictDNF ρ (negTerm T) = negTerm (liveLits ρ T) := by
  have ht : ¬ ∃ l ∈ T.image ResolutionProofFloor.flip, ρ l.1 = some l.2 := by
    rintro ⟨l, hl, he⟩
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hl
    exact h ⟨z, hz, he⟩
  rw [negTerm, (restrict_clauseDNF ρ _).2.2 ht, negTerm]
  congr 1
  ext l
  simp only [liveLits, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, he⟩
    exact ⟨a, ⟨ha, he⟩, rfl⟩
  · rintro ⟨a, ⟨ha, he⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, he⟩

private theorem no_top_negTerm (T : KTerm n) : ∅ ∉ negTerm T := by
  intro h
  obtain ⟨l, _, he⟩ := Finset.mem_image.mp h
  exact Finset.singleton_ne_empty l he

private theorem restrictKRule {s : List (KDNF n)} {D : KDNF n} (r : ResKRule F s D)
    (ρ : Restriction n) (hD : ∅ ∉ restrictDNF ρ D) :
    ResKRule (restrictFormula ρ F) (restrictKLines ρ s) (restrictDNF ρ D) := by
  have mem {A : KDNF n} (ha : A ∈ s) (hn : ∅ ∉ restrictDNF ρ A) :
      restrictDNF ρ A ∈ restrictKLines ρ s :=
    List.mem_filter.mpr ⟨List.mem_map_of_mem ha, decide_eq_true hn⟩
  cases r with
  | @input C hc =>
    have h := fun h => hD ((restrict_clauseDNF ρ C).1.mpr h)
    rw [(restrict_clauseDNF ρ C).2.2 h]
    exact .input (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hc, h⟩))
  | weaken ha sub =>
    have hs := restrictDNF_mono (ρ := ρ) sub
    exact .weaken (mem ha (fun h => hD (hs h))) hs
  | @dropLits A T U ha sub =>
    have hA : ∅ ∉ restrictDNF ρ A :=
      fun h => hD (restrictDNF_mono (Finset.subset_insert _ _) h)
    by_cases ht : Killed ρ T
    · refine .weaken (mem ha (by simpa [restrictDNF_insert, ht] using hA)) ?_
      rw [restrictDNF_insert, ite_eq_left ht]
      exact restrictDNF_mono (Finset.subset_insert _ _)
    · have hu := fun hu => ht (killed_mono sub hu)
      rw [restrictDNF_insert, ite_eq_right hu] at hD ⊢
      have ht' : ∅ ∉ insert (liveLits ρ T) (restrictDNF ρ A) := by
        simp only [Finset.mem_insert, not_or] at hD ⊢
        exact ⟨fun he => hD.1 (Finset.eq_empty_of_forall_notMem
          (fun l hl => Finset.notMem_empty l (he ▸ liveLits_mono (ρ := ρ) sub hl))).symm, hD.2⟩
      apply ResKRule.dropLits _ (liveLits_mono sub)
      simpa [restrictDNF_insert, ht] using mem ha (by simpa [restrictDNF_insert, ht] using ht')
  | @andIntro A B T U ha hb =>
    have hAB : ∅ ∉ restrictDNF ρ A ∪ restrictDNF ρ B :=
      fun h => hD (restrictDNF_mono (Finset.subset_insert _ _) (by
        rwa [restrictDNF_union]))
    have hA : ∅ ∉ restrictDNF ρ A := fun h => hAB (Finset.mem_union_left _ h)
    have hB : ∅ ∉ restrictDNF ρ B := fun h => hAB (Finset.mem_union_right _ h)
    simp only [restrictDNF_insert, restrictDNF_union, killed_union] at hD ⊢
    by_cases ht : Killed ρ T
    · simp only [ht, true_or, ite_true]
      refine .weaken (mem ha (by simpa [restrictDNF_insert, ht] using hA)) ?_
      rw [restrictDNF_insert, ite_eq_left ht]
      exact Finset.subset_union_left
    by_cases hu : Killed ρ U
    · simp only [hu, or_true, ite_true]
      refine .weaken (mem hb (by simpa [restrictDNF_insert, hu] using hB)) ?_
      rw [restrictDNF_insert, ite_eq_left hu]
      exact Finset.subset_union_right
    simp only [ht, hu, or_self, ite_false, liveLits_union] at hD ⊢
    by_cases hT : liveLits ρ T = ∅
    · have hU : liveLits ρ U ≠ ∅ := by simpa [hT, Finset.mem_insert, hAB, eq_comm] using hD
      refine .weaken (mem hb ?_) ?_
      · simp [restrictDNF_insert, hu, Finset.mem_insert, Ne.symm hU, hB]
      · rw [restrictDNF_insert, ite_eq_right hu, hT, Finset.empty_union]
        exact Finset.insert_subset_insert _ Finset.subset_union_right
    by_cases hU : liveLits ρ U = ∅
    · refine .weaken (mem ha ?_) ?_
      · simp [restrictDNF_insert, ht, Finset.mem_insert, Ne.symm hT, hA]
      · rw [restrictDNF_insert, ite_eq_right ht, hU, Finset.union_empty]
        exact Finset.insert_subset_insert _ Finset.subset_union_left
    apply ResKRule.andIntro
    · simpa [restrictDNF_insert, ht] using mem ha
        (by simp [restrictDNF_insert, ht, Ne.symm hT, hA])
    · simpa [restrictDNF_insert, hu] using mem hb
        (by simp [restrictDNF_insert, hu, Ne.symm hU, hB])
  | @cut A B T ha hb =>
    rw [restrictDNF_union] at hD ⊢
    have hA : ∅ ∉ restrictDNF ρ A := fun h => hD (Finset.mem_union_left _ h)
    have hB : ∅ ∉ restrictDNF ρ B := fun h => hD (Finset.mem_union_right _ h)
    by_cases ht : Killed ρ T
    · refine .weaken (mem ha (by simpa [restrictDNF_insert, ht] using hA)) ?_
      rw [restrictDNF_insert, ite_eq_left ht]
      exact Finset.subset_union_left
    have eq := restrict_negTerm ht
    have hb' := mem hb (by simpa [restrictDNF_union, eq, hB] using no_top_negTerm (liveLits ρ T))
    rw [restrictDNF_union, eq] at hb'
    by_cases hT : liveLits ρ T = ∅
    · have hm : restrictDNF ρ B ∈ restrictKLines ρ s := by
        simpa [hT, negTerm, clauseDNF] using hb'
      exact .weaken hm Finset.subset_union_right
    · have hn : ∅ ∉ restrictDNF ρ (insert T A) := by
        simp [restrictDNF_insert, ht, Ne.symm hT, hA]
      have hm := mem ha hn
      rw [restrictDNF_insert, ite_eq_right ht] at hm
      exact .cut hm hb'

theorem restrictKTrace {s : List (KDNF n)} (h : ResKTrace k F s) (ρ : Restriction n) :
    ResKTrace k (restrictFormula ρ F) (restrictKLines ρ s) := by
  induction h with
  | nil => exact .nil
  | @cons s D _ hb r ih =>
    by_cases hD : ∅ ∈ restrictDNF ρ D
    · simpa [restrictKLines, hD] using ih
    · simpa [restrictKLines, hD] using ResKTrace.cons ih (restrictDNF_bounded hb) (restrictKRule r ρ hD)

def restrict_resKProof (p : ResKProof k F) (ρ : Restriction n) :
    ResKProof k (restrictFormula ρ F) :=
  ⟨restrictKLines ρ p.steps, restrictKTrace p.valid ρ, by
    obtain ⟨s, h⟩ := List.head?_eq_some_iff.mp p.ends
    simp [restrictKLines, restrictDNF, h]⟩

theorem restrict_resKProof_size (p : ResKProof k F) (ρ : Restriction n) :
    (restrict_resKProof p ρ).size ≤ p.size := by
  simpa [restrict_resKProof, ResKProof.size, restrictKLines] using
    List.length_filter_le (fun D : KDNF n => decide (∅ ∉ D)) (p.steps.map (restrictDNF ρ))


/-! ## Decision trees and narrow Resolution -/

open AC0Floor (DecTree)

/-- The literals of a falsified clause record answers along a decision tree path.
The positive literal records the low branch and the negative literal the high branch. -/
inductive Follows : DecTree n → Clause n → Bool → Prop
  | leaf {C : Clause n} {b : Bool} : Follows (.leaf b) C b
  | low {C : Clause n} {v : Fin n} {l r : DecTree n} {b : Bool} :
      (v, true) ∈ C → Follows l C b → Follows (.branch v l r) C b
  | high {C : Clause n} {v : Fin n} {l r : DecTree n} {b : Bool} :
      (v, false) ∈ C → Follows r C b → Follows (.branch v l r) C b

private theorem Follows.mono {t : DecTree n} {B C : Clause n} {b : Bool}
    (h : Follows t B b) (sub : B ⊆ C) : Follows t C b := by
  induction h with
  | leaf => exact .leaf
  | low hv _ ih => exact .low (sub hv) (ih sub)
  | high hv _ ih => exact .high (sub hv) (ih sub)

private theorem Follows.correct {t : DecTree n} {C : Clause n} {b : Bool}
    (h : Follows t C b) (x : Fin n → Bool) (hx : ¬ evalClause x C) : t.eval x = b := by
  induction h with
  | leaf => rfl
  | @low C v l r b hv _ ih =>
    have he : x v = false := by
      cases h : x v
      · rfl
      · exact (hx ⟨_, hv, h⟩).elim
    simpa [AC0Floor.DecTree.eval, he] using ih hx
  | @high C v l r b hv _ ih =>
    have he : x v = true := by
      cases h : x v
      · exact (hx ⟨_, hv, h⟩).elim
      · rfl
    simpa [AC0Floor.DecTree.eval, he] using ih hx

private theorem Follows.small {t : DecTree n} {C : Clause n} {b : Bool}
    (h : Follows t C b) : ∃ B ⊆ C, B.card ≤ t.depth ∧ Follows t B b := by
  induction h with
  | leaf => exact ⟨∅, Finset.empty_subset _, by simp [AC0Floor.DecTree.depth], .leaf⟩
  | @low C v l r b hv _ ih =>
    obtain ⟨B, sub, hb, h⟩ := ih
    refine ⟨insert (v,true) B, Finset.insert_subset_iff.mpr ⟨hv, sub⟩, ?_,
      .low (Finset.mem_insert_self _ _) (h.mono (Finset.subset_insert _ _))⟩
    have := Finset.card_insert_le (a := (v,true)) (s := B)
    simp only [AC0Floor.DecTree.depth]
    omega
  | @high C v l r b hv _ ih =>
    obtain ⟨B, sub, hb, h⟩ := ih
    refine ⟨insert (v,false) B, Finset.insert_subset_iff.mpr ⟨hv, sub⟩, ?_,
      .high (Finset.mem_insert_self _ _) (h.mono (Finset.subset_insert _ _))⟩
    have := Finset.card_insert_le (a := (v,false)) (s := B)
    simp only [AC0Floor.DecTree.depth]
    omega

private theorem consistent_subset {C D : Clause n} (h : Consistent D) (sub : C ⊆ D) :
    Consistent C := fun v b hv hn => h v b (sub hv) (sub hn)

private theorem consistent_insert {C : Clause n} {v : Fin n} {b : Bool}
    (h : Consistent C) (hn : (v,!b) ∉ C) : Consistent (insert (v,b) C) := by
  intro u c hu hc
  simp only [Finset.mem_insert, Prod.mk.injEq] at hu hc
  rcases hu with ⟨rfl, rfl⟩ | hu <;> rcases hc with ⟨he, he'⟩ | hc
  · cases c <;> simp_all
  · exact hn hc
  · subst u
    cases b <;> cases c <;> simp_all
  · exact h u c hu hc

private theorem input_subset_of_entails {B C : Clause n} (hC : Consistent C)
    (h : ∀ x, evalClause x B → evalClause x C) : B ⊆ C := by
  rintro ⟨v,b⟩ hb
  by_contra hn
  let x : Fin n → Bool := fun u => if u = v then b else decide ((u,false) ∈ C)
  obtain ⟨⟨u,c⟩, hu, he⟩ := h x ⟨(v,b), hb, by simp [x, evalLit]⟩
  change x u = c at he
  by_cases hv : u = v
  · subst u
    simp [x] at he
    exact hn (he.symm ▸ hu)
  · cases c with
    | false => simp [x, hv, hu] at he
    | true =>
      have hf : (u,false) ∈ C := by simpa [x, hv] using he
      exact hC u false hf hu

private theorem exists_falsifier {C : Clause n} (hC : Consistent C) :
    ∃ x, ¬ evalClause x C := by
  refine ⟨fun u => decide ((u,false) ∈ C), ?_⟩
  rintro ⟨⟨u,b⟩, hu, he⟩
  cases b with
  | false => simp [evalLit, hu] at he
  | true =>
    have hf : (u,false) ∈ C := by simpa [evalLit] using he
    exact hC u false hf hu

/-- Replay a query tree in Resolution, using available derivations at its leaves. -/
private theorem replay {w : ℕ} (t : DecTree n) (C : Clause n)
    (hC : Consistent C) (hw : C.card + t.depth ≤ w)
    (finish : ∀ (D : Clause n) (b : Bool), C ⊆ D → Consistent D →
      D.card ≤ C.card + t.depth → Follows t D b → Derives F w D) :
    Derives F w C := by
  induction t generalizing C with
  | leaf b =>
    exact finish C b (Finset.Subset.refl _) hC (Nat.le_add_right ..) .leaf
  | branch v l r il ir =>
    simp only [AC0Floor.DecTree.depth] at hw finish
    by_cases hp : (v,true) ∈ C
    · refine il C hC (by omega) ?_
      intro D b hs hd hcard hb
      exact finish D b hs hd (by omega) (.low (hs hp) hb)
    by_cases hn : (v,false) ∈ C
    · refine ir C hC (by omega) ?_
      intro D b hs hd hcard hb
      exact finish D b hs hd (by omega) (.high (hs hn) hb)
    have lc : (insert (v,true) C).card ≤ C.card + 1 := Finset.card_insert_le _ _
    have rc : (insert (v,false) C).card ≤ C.card + 1 := Finset.card_insert_le _ _
    have hl : Derives F w (insert (v,true) C) := by
      refine il _ (consistent_insert hC hn) (by omega) ?_
      intro D b hs hd hcard hb
      exact finish D b ((Finset.subset_insert _ _).trans hs) hd (by omega)
        (.low (hs (Finset.mem_insert_self _ _)) hb)
    have hr : Derives F w (insert (v,false) C) := by
      refine ir _ (consistent_insert hC hp) (by omega) ?_
      intro D b hs hd hcard hb
      exact finish D b ((Finset.subset_insert _ _).trans hs) hd (by omega)
        (.high (hs (Finset.mem_insert_self _ _)) hb)
    exact hl.resolve hr ⟨v, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _,
      by rw [Finset.erase_insert hp, Finset.erase_insert hn, Finset.union_idempotent]⟩ (by omega)

private theorem derive_from_one {w d : ℕ} {A D : KDNF n} {a : DecTree n}
    (ha : a.depth ≤ d) (ea : ∀ x, a.eval x = true ↔ HoldsDNF x A)
    (premise : ∀ B : Clause n, Consistent B → B.card ≤ d → Follows a B false → Derives F w B)
    (C : Clause n) (hc : Consistent C) (hw : C.card + d ≤ w)
    (impossible : ∀ x, ¬ evalClause x C → HoldsDNF x A → HoldsDNF x D)
    (falseD : ∀ x, ¬ evalClause x C → ¬ HoldsDNF x D) : Derives F w C := by
  refine replay a C hc (by omega) ?_
  intro B b sub hB hcard hb
  cases b with
  | false =>
    obtain ⟨P, hsub, hP, hp⟩ := hb.small
    exact (premise P (consistent_subset hB hsub) (hP.trans ha) hp).weaken hsub (by omega)
  | true =>
    obtain ⟨x, hx⟩ := exists_falsifier hB
    have hn : ¬ evalClause x C := fun ⟨l, hl, he⟩ => hx ⟨l, sub hl, he⟩
    exact (falseD x hn (impossible x hn ((ea x).mp (hb.correct x hx)))).elim

private theorem derive_from_two {w d : ℕ} {A B D : KDNF n} {a b : DecTree n}
    (ha : a.depth ≤ d) (hb : b.depth ≤ d)
    (ea : ∀ x, a.eval x = true ↔ HoldsDNF x A)
    (eb : ∀ x, b.eval x = true ↔ HoldsDNF x B)
    (first : ∀ P : Clause n, Consistent P → P.card ≤ d → Follows a P false → Derives F w P)
    (second : ∀ P : Clause n, Consistent P → P.card ≤ d → Follows b P false → Derives F w P)
    (C : Clause n) (hc : Consistent C) (hw : C.card + d + d ≤ w)
    (entails : ∀ x, HoldsDNF x A → HoldsDNF x B → HoldsDNF x D)
    (falseD : ∀ x, ¬ evalClause x C → ¬ HoldsDNF x D) : Derives F w C := by
  refine replay a C hc (by omega) ?_
  intro P bit sub hP hcard hp
  cases bit with
  | false =>
    obtain ⟨Q, hsub, hQ, hq⟩ := hp.small
    exact (first Q (consistent_subset hP hsub) (hQ.trans ha) hq).weaken hsub (by omega)
  | true =>
    have liftFalse (x : Fin n → Bool) (hx : ¬ evalClause x P) : ¬ HoldsDNF x D :=
      falseD x (fun ⟨l, hl, he⟩ => hx ⟨l, sub hl, he⟩)
    exact derive_from_one hb eb second P hP (by omega)
      (fun x hx h => entails x ((ea x).mp (hp.correct x hx)) h) liftFalse

theorem resK_switching_to_narrow_res (p : ResKProof k F) (d : ℕ)
    (trees : ∀ D ∈ p.steps, ∃ t : DecTree n, t.depth ≤ d ∧
      ∀ x, t.eval x = true ↔ HoldsDNF x D) :
    HasResWidth F (3 * d) := by
  classical
  let w := 3 * d
  have hdw : 3 * d ≤ w := le_rfl
  suffices conv : ∀ D ∈ p.steps, ∀ (t : DecTree n),
      (∀ x, t.eval x = true ↔ HoldsDNF x D) →
      ∀ C : Clause n, Consistent C → C.card ≤ d → Follows t C false → Derives F w C by
    have emp : (∅ : KDNF n) ∈ p.steps := mem_of_head p.ends
    have h := conv ∅ emp (.leaf false) (by simp [AC0Floor.DecTree.eval, HoldsDNF])
      ∅ (by simp [Consistent]) (by simp) .leaf
    obtain ⟨t, ht⟩ := h
    exact ⟨treeToDAG t, (treeToDAG_width t).symm ▸ ht⟩
  generalize he : p.steps = s at trees ⊢
  have hv : ResKTrace k F s := he ▸ p.valid
  clear he p
  induction hv with
  | nil => simp
  | @cons s D _ _ r ih =>
    have old : ∀ A ∈ s, ∃ t : DecTree n, t.depth ≤ d ∧
        ∀ x, t.eval x = true ↔ HoldsDNF x A :=
      fun A hA => trees A (List.mem_cons_of_mem _ hA)
    intro A hA t ht C hc hcard hf
    rcases List.mem_cons.mp hA with heq | hA
    · subst A
      have falseD (x : Fin n → Bool) (hx : ¬ evalClause x C) : ¬ HoldsDNF x D :=
        fun h => by simpa [hf.correct x hx] using (ht x).mpr h
      have first {B : KDNF n} (hB : B ∈ s) :
          ∃ b : DecTree n, b.depth ≤ d ∧ (∀ x, b.eval x = true ↔ HoldsDNF x B) ∧
            ∀ P : Clause n, Consistent P → P.card ≤ d → Follows b P false → Derives F w P := by
        obtain ⟨b, hb, eb⟩ := old B hB
        exact ⟨b, hb, eb, ih old B hB b eb⟩
      have single {B : KDNF n} (hB : B ∈ s) (h : ∀ x, HoldsDNF x B → HoldsDNF x D) :
          Derives F w C := by
        obtain ⟨b, hb, eb, db⟩ := first hB
        exact derive_from_one hb eb db C hc (by omega) (fun x _ => h x) falseD
      have double {B E : KDNF n} (hB : B ∈ s) (hE : E ∈ s)
          (h : ∀ x, HoldsDNF x B → HoldsDNF x E → HoldsDNF x D) : Derives F w C := by
        obtain ⟨b, hb, eb, db⟩ := first hB
        obtain ⟨e, he, ee, de⟩ := first hE
        exact derive_from_two hb he eb ee db de C hc (by omega) h falseD
      cases r with
      | @input B hB =>
        have sub : B ⊆ C := input_subset_of_entails hc (fun x h => by
          by_contra hn
          exact falseD x hn ((holds_clauseDNF _ _).mpr h))
        exact (Derives.input hB ((Finset.card_le_card sub).trans (by omega))).weaken sub (by omega)
      | weaken hB sub =>
        exact single hB (fun _ ⟨T, hT, ht⟩ => ⟨T, sub hT, ht⟩)
      | dropLits hB sub =>
        exact single hB (fun x h => (holds_insert _ _ _).mpr
          (((holds_insert x _ _).mp h).imp_left fun h l hl => h l (sub hl)))
      | andIntro hB hE =>
        apply double hB hE
        intro x h j
        rw [holds_insert] at h j ⊢
        rw [holds_union]
        unfold HoldsTerm at *
        simp only [Finset.mem_union] at *
        aesop
      | cut hB hE =>
        apply double hB hE
        intro x h j
        rw [holds_insert] at h
        rw [holds_union, holds_negTerm] at j
        rw [holds_union]
        tauto
    · exact ih old _ hA t ht C hc hcard hf


private def fill (ρ : Restriction n) (x : Fin n → Bool) (v : Fin n) : Bool :=
  (ρ v).getD (x v)

private theorem fill_extends (ρ : Restriction n) (x : Fin n → Bool) :
    AC0Floor.Extends (fill ρ x) ρ := by
  intro v b h
  simp [fill, h]

private theorem holds_restrictDNF (ρ : Restriction n) (x : Fin n → Bool) (D : KDNF n) :
    HoldsDNF x (restrictDNF ρ D) ↔ HoldsDNF (fill ρ x) D := by
  constructor
  · rintro ⟨U, hU, hu⟩
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨hT, hk⟩ := Finset.mem_filter.mp hT
    refine ⟨T, hT, fun l hl => ?_⟩
    cases hρ : ρ l.1 with
    | none => simpa [fill, evalLit, hρ] using hu l (Finset.mem_filter.mpr ⟨hl, hρ⟩)
    | some b =>
      have h := fun he => hk ⟨l, hl, hρ.trans (congrArg some he)⟩
      cases b <;> cases he : l.2 <;> simp_all [fill, evalLit]
  · rintro ⟨T, hT, ht⟩
    have hk : ¬ Killed ρ T := by
      rintro ⟨l, hl, hρ⟩
      have h := ht l hl
      simp [evalLit, fill, hρ] at h
    refine ⟨liveLits ρ T, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hT, hk⟩), ?_⟩
    intro l hl
    obtain ⟨hl, hρ⟩ := Finset.mem_filter.mp hl
    simpa [evalLit, fill, hρ] using ht l hl

private def prune (ρ : Restriction n) : DecTree n → DecTree n
  | .leaf b => .leaf b
  | .branch v l r =>
    match ρ v with
    | none => .branch v (prune ρ l) (prune ρ r)
    | some false => prune ρ l
    | some true => prune ρ r

private theorem prune_depth (ρ : Restriction n) (t : DecTree n) :
    (prune ρ t).depth ≤ t.depth := by
  induction t with
  | leaf => rfl
  | branch v l r il ir =>
    cases h : ρ v with
    | none =>
      simp only [prune, h, AC0Floor.DecTree.depth]
      omega
    | some b => cases b <;> simp only [prune, h, AC0Floor.DecTree.depth] <;> omega

private theorem prune_eval (ρ : Restriction n) (t : DecTree n) (x : Fin n → Bool) :
    (prune ρ t).eval x = t.eval (fill ρ x) := by
  induction t with
  | leaf => rfl
  | branch v l r il ir =>
    cases h : ρ v with
    | none => simp [prune, h, AC0Floor.DecTree.eval, fill, il, ir]
    | some b => cases b <;> simp_all [prune, AC0Floor.DecTree.eval, fill]

private noncomputable def cleanDNF (D : KDNF n) : AC0Floor.DNF n := by
  classical
  exact ((D.filter Consistent).toList).map fun T => T.toList.map fun l => ⟨l.1,l.2⟩

private theorem cleanDNF_clean {D : KDNF n} (h : Bounded k D) :
    AC0Floor.IsCleanDNF k (cleanDNF D) := by
  classical
  intro T hT
  obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hT
  have hu := Finset.mem_filter.mp (Finset.mem_toList.mp hU)
  refine ⟨by simpa using h U hu.1, ?_⟩
  rw [List.map_map]
  apply List.Nodup.map_on _ (Finset.nodup_toList U)
  intro l hl q hq he
  change l.1 = q.1 at he
  obtain ⟨v,b⟩ := l
  obtain ⟨u,c⟩ := q
  change v = u at he
  subst u
  by_cases he : b = c
  · cases he
    rfl
  · exfalso
    have hbc : c = !b := by cases b <;> cases c <;> simp_all
    subst c
    exact hu.2 v b (Finset.mem_toList.mp hl) (Finset.mem_toList.mp hq)

private theorem eval_cleanDNF (D : KDNF n) (x : Fin n → Bool) :
    AC0Floor.evalDNF (cleanDNF D) x = true ↔ HoldsDNF x D := by
  classical
  have evalT (T : KTerm n) :
      AC0Floor.evalTerm (T.toList.map fun l => ⟨l.1,l.2⟩) x = true ↔ HoldsTerm x T := by
    simp only [AC0Floor.evalTerm, List.all_eq_true, List.mem_map, Finset.mem_toList,
      decide_eq_true_eq, HoldsTerm]
    constructor
    · intro h l hl
      exact h _ ⟨l, hl, rfl⟩
    · rintro h _ ⟨l, hl, rfl⟩
      exact h l hl
  simp only [cleanDNF, AC0Floor.evalDNF, List.any_eq_true, List.mem_map, Finset.mem_toList]
  constructor
  · rintro ⟨_, ⟨T, hT, rfl⟩, h⟩
    exact ⟨T, (Finset.mem_filter.mp hT).1, (evalT T).mp h⟩
  · rintro ⟨T, hT, h⟩
    have hc : Consistent T := by
      intro v b ha hb
      have e₁ := h (v,b) ha
      have e₂ := h (v,!b) hb
      simp only [evalLit] at e₁ e₂
      cases b <;> simp_all
    exact ⟨_, ⟨T, Finset.mem_filter.mpr ⟨hT,hc⟩, rfl⟩, (evalT T).mpr h⟩

private theorem restricted_tree {D : KDNF n} (hD : Bounded k D) (ρ : Restriction n) :
    ∃ t : DecTree n, t.depth ≤ (AC0Floor.canonicalDT (cleanDNF D) ρ).depth ∧
      ∀ x, t.eval x = true ↔ HoldsDNF x (restrictDNF ρ D) := by
  let t := AC0Floor.canonicalDT (cleanDNF D) ρ
  refine ⟨prune ρ t, prune_depth ρ t, fun x => ?_⟩
  rw [prune_eval, AC0Floor.canonicalDT_eval (cleanDNF_clean hD) ρ _ (fill_extends ρ x),
    eval_cleanDNF, holds_restrictDNF]

/-- A finite counting form of the switching argument. The family of good restrictions
is supplied explicitly so that width resilience and switching use the same sample space. -/
theorem resK_switching_size_lower (π : ResKProof k F) {p s : ℕ}
    (hsp : s ≤ p) (hpn : p ≤ n) (good : Finset (AC0Floor.ResSpace n p))
    (hard : ∀ ρ ∈ good, ¬ HasResWidth (restrictFormula ρ.val F)
      (3 * (s - 1))) :
    (n - p + 1) ^ s * good.card ≤
      π.size * ((8 * p * k) ^ s * Fintype.card (AC0Floor.ResSpace n p)) := by
  classical
  let bad (D : KDNF n) : Finset (AC0Floor.ResSpace n p) :=
    Finset.univ.filter fun ρ => s ≤ (AC0Floor.canonicalDT (cleanDNF D) ρ.val).depth
  let lines := π.steps.toFinset
  have cover : good ⊆ lines.biUnion bad := by
    intro ρ hρ
    by_contra h
    apply hard ρ hρ
    apply resK_switching_to_narrow_res (restrict_resKProof π ρ.val) (s - 1)
    intro E hE
    obtain ⟨D, hD, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hE).1
    have small : ¬ s ≤ (AC0Floor.canonicalDT (cleanDNF D) ρ.val).depth :=
      fun hh => h (Finset.mem_biUnion.mpr
        ⟨D, List.mem_toFinset.mpr hD, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩⟩)
    obtain ⟨t, ht, et⟩ := restricted_tree (π.valid.bounded D hD) ρ.val
    exact ⟨t, by omega, et⟩
  calc
    _ ≤ (n - p + 1) ^ s * (lines.biUnion bad).card :=
      Nat.mul_le_mul_left _ (Finset.card_le_card cover)
    _ ≤ (n - p + 1) ^ s * ∑ D ∈ lines, (bad D).card :=
      Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ = ∑ D ∈ lines, (n - p + 1) ^ s * (bad D).card := Finset.mul_sum ..
    _ ≤ ∑ _D ∈ lines, (8 * p * k) ^ s * Fintype.card (AC0Floor.ResSpace n p) := by
      apply Finset.sum_le_sum
      intro D hD
      exact AC0Floor.hastad_switching_ratio (cleanDNF D)
        (cleanDNF_clean (π.valid.bounded D (List.mem_toFinset.mp hD))) hsp hpn
    _ = lines.card * ((8 * p * k) ^ s * Fintype.card (AC0Floor.ResSpace n p)) := by
      rw [Finset.sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (List.toFinset_card_le π.steps)


/-! ## Compiling Resolution into Frege

The additional Frege inference schemas above are fixed classical tautological
rules. In particular their use is independent of the sizes of the substituted
formulas. The compiler constructs membership implications by traversing
disjunctions and uses a single fixed rule to combine the two pivot cases.
-/

private theorem FregeRule.monoLines {I : Set (PropForm n)} {s t : List (PropForm n)}
    {a : PropForm n} (r : FregeRule I s a) (sub : s ⊆ t) : FregeRule I t a := by
  cases r with
  | input h => exact .input h
  | schema h => exact .schema h
  | mp h j => exact .mp (sub h) (sub j)
  | compose h j => exact .compose (sub h) (sub j)
  | casesOr h j => exact .casesOr (sub h) (sub j)
  | resolveOr h j h₁ h₂ => exact .resolveOr (sub h) (sub j) (sub h₁) (sub h₂)
  | pairConsequents h j => exact .pairConsequents (sub h) (sub j)
  | clash h j => exact .clash (sub h) (sub j)
  | combineOr h j h₁ h₂ h₃ => exact .combineOr (sub h) (sub j) (sub h₁) (sub h₂) (sub h₃)

private def Emit {I : Set (PropForm n)} (s : List (PropForm n)) (a : PropForm n) (c : ℕ) : Prop :=
  ∀ t, s ⊆ t → FregeTrace I t →
    ∃ u, FregeTrace I u ∧ t ⊆ u ∧ a ∈ u ∧ u.length ≤ t.length + c

private theorem emit_rule {I : Set (PropForm n)} {s : List (PropForm n)} {a : PropForm n}
    (r : FregeRule I s a) : Emit (I := I) s a 1 := by
  intro t sub ht
  exact ⟨a :: t, .cons ht (r.monoLines sub), fun _ h => List.mem_cons_of_mem _ h,
    List.mem_cons_self, by simp⟩

private theorem Emit.budget {I : Set (PropForm n)} {s : List (PropForm n)} {a : PropForm n}
    {c d : ℕ} (e : Emit (I := I) s a c) (h : c ≤ d) : Emit (I := I) s a d := by
  intro t sub ht
  obtain ⟨u, hu, hs, ha, hl⟩ := e t sub ht
  exact ⟨u, hu, hs, ha, by omega⟩

private theorem Emit.two {I : Set (PropForm n)} {s : List (PropForm n)}
    {a b c : PropForm n} {i j : ℕ} (e : Emit (I := I) s a i) (f : Emit (I := I) s b j)
    (r : ∀ t, s ⊆ t → a ∈ t → b ∈ t → FregeRule I t c) :
    Emit (I := I) s c (i + j + 1) := by
  intro t sub ht
  obtain ⟨u, hu, htu, ha, hl⟩ := e t sub ht
  obtain ⟨v, hv, huv, hb, hm⟩ := f u (fun _ h => htu (sub h)) hu
  have rule := r v (fun _ h => huv (htu (sub h))) (huv ha) hb
  exact ⟨c :: v, .cons hv rule, fun _ h => List.mem_cons_of_mem _ (huv (htu h)),
    List.mem_cons_self, by simp; omega⟩

private theorem emit_mem_disjoin {I : Set (PropForm n)} {s : List (PropForm n)}
    {a : PropForm n} {L : List (PropForm n)} (ha : a ∈ L) :
    Emit (I := I) s (.imp a (disjoin L)) (2 * L.length + 1) := by
  induction L with
  | nil => simp at ha
  | cons b L ih =>
    rcases List.mem_cons.mp ha with rfl | h
    · exact (emit_rule (.schema (FregeSchema.orLeft a (disjoin L)))).budget (by simp)
    · have step : Emit (I := I) s (.imp (disjoin L) (.or b (disjoin L))) 1 :=
        emit_rule (.schema (FregeSchema.orRight b (disjoin L)))
      exact ((ih h).two step (fun _ _ => FregeRule.compose)).budget (by simp; omega)

private theorem emit_imp_disjoin {I : Set (PropForm n)} {s : List (PropForm n)}
    (L : List (PropForm n)) (b : PropForm n) (c : ℕ)
    (point : ∀ a ∈ L, Emit (I := I) s (.imp a b) c) :
    Emit (I := I) s (.imp (disjoin L) b) ((c + 1) * L.length + 1) := by
  induction L with
  | nil => exact emit_rule (.schema (FregeSchema.explosion b))
  | cons a L ih =>
    have e := point a List.mem_cons_self
    have f := ih (fun a h => point a (List.mem_cons_of_mem _ h))
    exact (e.two f (fun _ _ => FregeRule.casesOr)).budget (by
      simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
      omega)

private theorem emit_clause_subset {I : Set (PropForm n)} {s : List (PropForm n)}
    {A B : Clause n} (sub : A ⊆ B) :
    Emit (I := I) s (.imp (clauseForm A) (clauseForm B))
      ((2 * B.card + 2) * A.card + 1) := by
  unfold clauseForm
  have h := emit_imp_disjoin (I := I) (s := s) (A.toList.map litForm)
    (disjoin (B.toList.map litForm)) (2 * B.card + 1) (fun a ha => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ha
      simpa using emit_mem_disjoin (I := I) (s := s)
        (List.mem_map_of_mem (f := litForm) (Finset.mem_toList.mpr (sub (Finset.mem_toList.mp hl)))))
  simpa using h

private theorem emit_clause_pivot {I : Set (PropForm n)} {s : List (PropForm n)}
    {A B : Clause n} (l : Lit n) (sub : A.erase l ⊆ B) :
    Emit (I := I) s (.imp (clauseForm A) (.or (litForm l) (clauseForm B)))
      ((2 * B.card + 4) * A.card + 1) := by
  unfold clauseForm
  have point (a : PropForm n) (ha : a ∈ A.toList.map litForm) :
      Emit (I := I) s (.imp a (.or (litForm l) (disjoin (B.toList.map litForm))))
        (2 * B.card + 3) := by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
    by_cases he : u = l
    · subst u
      exact (emit_rule (.schema (FregeSchema.orLeft _ _))).budget (by omega)
    · have hl : u ∈ B := sub (Finset.mem_erase.mpr ⟨he, Finset.mem_toList.mp hu⟩)
      have e := emit_mem_disjoin (I := I) (s := s)
        (List.mem_map_of_mem (f := litForm) (Finset.mem_toList.mpr hl))
      have f := emit_rule (I := I) (s := s) (.schema
        (FregeSchema.orRight (litForm l) (disjoin (B.toList.map litForm))))
      exact (e.two f (fun _ _ => FregeRule.compose)).budget (by simp)
  simpa using emit_imp_disjoin (I := I) (s := s) _ _ _ point

private theorem clause_card_le (C : Clause n) : C.card ≤ 2 * n := by
  simpa [Nat.mul_comm] using Finset.card_le_univ C

/-- Uniform per-step cost for compiling a Resolution proof over `n` variables. -/
def fregeResolutionCost (n : ℕ) : ℕ := 2 * ((2 * (2 * n) + 4) * (2 * n) + 1) + 1

private theorem frege_of_res_trace {s : List (Clause n)} (h : Trace F s) :
    ∃ t, FregeTrace (cnfForm F) t ∧ (∀ C ∈ s, clauseForm C ∈ t) ∧
      t.length ≤ s.length * fregeResolutionCost n := by
  induction h with
  | nil => exact ⟨[], .nil, by simp, by simp⟩
  | @cons s C _ r ih =>
    obtain ⟨t, ht, hsub, hlen⟩ := ih
    have cost (A B : Clause n) :
        (2 * B.card + 4) * A.card + 1 ≤ (2 * (2 * n) + 4) * (2 * n) + 1 := by
      gcongr
      · exact clause_card_le B
      · exact clause_card_le A
    have e : Emit (I := cnfForm F) t (clauseForm C) (fregeResolutionCost n) := by
      cases r with
      | input hC =>
        exact (emit_rule (I := cnfForm F) (s := t) (a := clauseForm C)
          (.input ⟨C, hC, rfl⟩)).budget (by unfold fregeResolutionCost; omega)
      | @weaken A _ hA sub =>
        have e := emit_clause_subset (I := cnfForm F) (s := t) sub
        have c : (2 * C.card + 2) * A.card + 1 ≤ (2 * C.card + 4) * A.card + 1 := by
          gcongr
          decide
        intro u htu hu
        obtain ⟨v, hv, huv, he, hl⟩ := e u htu hu
        refine ⟨clauseForm C :: v, .cons hv (.mp (huv (htu (hsub _ hA))) he),
          fun _ h => List.mem_cons_of_mem _ (huv h), List.mem_cons_self, ?_⟩
        have := c.trans (cost A C)
        simp only [List.length_cons, fregeResolutionCost]
        omega
      | @resolve A B C hA hB hr =>
        obtain ⟨v, _, _, he⟩ := hr
        have h₁ : A.erase (v,true) ⊆ C := he.symm ▸ Finset.subset_union_left
        have h₂ : B.erase (v,false) ⊆ C := he.symm ▸ Finset.subset_union_right
        have e := emit_clause_pivot (I := cnfForm F) (s := t) (v,true) h₁
        have f := emit_clause_pivot (I := cnfForm F) (s := t) (v,false) h₂
        have g := e.two f (c := clauseForm C) (fun _ sub x y =>
          FregeRule.resolveOr (p := .var v) (sub (hsub A hA)) (sub (hsub B hB))
            (by simpa [litForm] using x) (by simpa [litForm] using y))
        apply g.budget
        have := cost A C
        have := cost B C
        unfold fregeResolutionCost
        omega
    obtain ⟨u, hu, htu, hC, hsz⟩ := e t (fun _ h => h) ht
    exact ⟨u, hu, fun D hD => (List.mem_cons.mp hD).elim (fun h => h ▸ hC)
      (fun h => htu (hsub _ h)), by
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        omega⟩

theorem resProof_to_fregeProof (p : ResProof F) :
    ∃ q : FregeProof (cnfForm F), q.size ≤ p.size * fregeResolutionCost n + 2 := by
  obtain ⟨s, hs, sub, hsz⟩ := frege_of_res_trace p.valid
  have hb : PropForm.bot ∈ s := by
    simpa [clauseForm, disjoin] using sub ∅ (mem_of_head p.ends)
  have h₁ : FregeTrace (cnfForm F) (.imp .bot .bot :: s) :=
    .cons hs (.schema (.id .bot))
  have h₂ : FregeTrace (cnfForm F) (.bot :: .imp .bot .bot :: s) :=
    .cons h₁ (.mp (List.mem_cons_of_mem _ hb) List.mem_cons_self)
  refine ⟨⟨_, h₂, rfl⟩, ?_⟩
  simpa [FregeProof.size, ResProof.size, Nat.add_assoc] using Nat.add_le_add_right hsz 2

theorem secp256k1_ef_simulates_res {V : Type} [Fintype V] [DecidableEq V]
    {d : ℕ} (G : ExpanderSpectralFloor.RegGraph V d) (v₀ : V)
    (p : ResProof (ExpanderSpectralFloor.secp256k1ExpanderCNF G v₀)) :
    ∃ q : EFProof (cnfForm (ExpanderSpectralFloor.secp256k1ExpanderCNF G v₀)),
      q.size ≤ p.size * fregeResolutionCost (ExpanderSpectralFloor.edgeCount G) + 2 := by
  obtain ⟨r, hr⟩ := resProof_to_fregeProof p
  obtain ⟨q, hq⟩ := fregeProof_to_efProof r
  exact ⟨q, hq ▸ hr⟩


/-! ## Width resilience of parallel-edge XOR lifts

Each original edge is replaced by a block of parallel edge variables. A
restriction fixes charges at the endpoints and deletes the fixed edges. If
every block retains a variable, each original cut still contains an injective
copy of its boundary. Side conditions on width and counting are stated
explicitly when composing this fact with switching.
-/

section Parity

variable {V : Type} [Fintype V]

def bitValue (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem bit_bitValue (b : Bool) : bit (bitValue b) = b := by
  cases b <;> decide

private theorem bitValue_bit (z : ZMod 2) : bitValue (bit z) = z := by
  have hz : z = 0 ∨ z = 1 := by fin_cases z <;> first | exact Or.inl rfl | exact Or.inr rfl
  rcases hz with rfl | rfl <;> decide

/-- Delete fixed edges and move their parity contributions to their endpoints. -/
def restrictParity (G : ParitySystem V n) (ρ : Restriction n) : ParitySystem V n where
  incident v := (G.incident v).filter fun e => ρ e = none
  charge v := G.charge v - ∑ e ∈ G.incident v, bitValue ((ρ e).getD false)

private def fillParity (ρ : Restriction n) (x : Fin n → ZMod 2) (e : Fin n) : ZMod 2 :=
  (ρ e).elim (x e) bitValue

omit [Fintype V] in
private theorem restrictParity_checks (G : ParitySystem V n) (ρ : Restriction n)
    (v : V) (x : Fin n → ZMod 2) : Checks (restrictParity G ρ) x v ↔
      Checks G (fillParity ρ x) v := by
  classical
  have add (e : Fin n) : fillParity ρ x e =
      (if ρ e = none then x e else 0) + bitValue ((ρ e).getD false) := by
    cases h : ρ e with
    | none => simp [fillParity, bitValue, h]
    | some b => simp [fillParity, h]
  simp only [Checks, restrictParity]
  rw [Finset.sum_congr (g := fun e => _) rfl (fun e _ => add e), Finset.sum_add_distrib,
    Finset.sum_filter]
  exact eq_sub_iff_add_eq

omit [Fintype V] in
private theorem restrictParity_forbidden (G : ParitySystem V n) (ρ : Restriction n)
    (v : V) (x : Fin n → ZMod 2) :
    liveLits ρ (forbidden G v x) = forbidden (restrictParity G ρ) v x := by
  ext l
  simp only [liveLits, forbidden, restrictParity, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨e, he, rfl⟩, hρ⟩
    exact ⟨e, ⟨he, hρ⟩, rfl⟩
  · rintro ⟨e, ⟨he, hρ⟩, rfl⟩
    exact ⟨⟨e, he, rfl⟩, hρ⟩

omit [Fintype V] in
private theorem forbidden_survives (G : ParitySystem V n) (ρ : Restriction n)
    (v : V) (x : Fin n → ZMod 2) :
    (¬ ∃ l ∈ forbidden G v x, ρ l.1 = some l.2) ↔
      ∀ e ∈ G.incident v, fillParity ρ x e = x e := by
  constructor
  · intro h e he
    cases hρ : ρ e with
    | none => simp [fillParity, hρ]
    | some b =>
      have hn : b ≠ !bit (x e) := fun hbad =>
        h ⟨(e,!bit (x e)), Finset.mem_image_of_mem _ he, hρ.trans (congrArg some hbad)⟩
      have heq : b = bit (x e) := by cases b <;> cases hx : bit (x e) <;> simp_all
      simp [fillParity, hρ, heq, bitValue_bit]
  · rintro h ⟨l, hl, hρ⟩
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hl
    have hb := congrArg bit (h e he)
    simp only [fillParity, hρ, Option.elim, bit_bitValue] at hb
    cases b : bit (x e) <;> simp [b] at hb

theorem restrictFormula_tseitin (G : ParitySystem V n) (ρ : Restriction n) :
    restrictFormula ρ (tseitinCNF G) = tseitinCNF (restrictParity G ρ) := by
  classical
  ext C
  simp only [restrictFormula, tseitinCNF, Finset.mem_image, Finset.mem_filter,
    Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨⟨v, x, hx, rfl⟩, hl⟩, rfl⟩
    refine ⟨v, x, fun h => hx ?_, (restrictParity_forbidden G ρ v x).symm⟩
    have e := (forbidden_survives G ρ v x).mp hl
    exact (Finset.sum_congr rfl (fun i hi => (e i hi).symm)).trans
      ((restrictParity_checks G ρ v x).mp h)
  · rintro ⟨v, x, hx, rfl⟩
    let y := fillParity ρ x
    have hfree (e : Fin n) (h : ρ e = none) : y e = x e := by simp [y, fillParity, h]
    have hy : ∀ e : Fin n, fillParity ρ y e = y e := by
      intro e
      cases h : ρ e <;> simp [y, fillParity, h]
    refine ⟨forbidden G v y, ⟨⟨v, y, ?_, rfl⟩,
      (forbidden_survives G ρ v y).mpr (fun e _ => hy e)⟩, ?_⟩
    · exact fun h => hx ((restrictParity_checks G ρ v x).mpr h)
    · rw [restrictParity_forbidden]
      unfold forbidden
      apply Finset.image_congr
      intro e he
      dsimp only
      rw [hfree e (Finset.mem_filter.mp he).2]

/-- Replace each variable by the XOR of its block of parallel copies. -/
def xorLift (G : ParitySystem V n) (r : ℕ) : ParitySystem V (n * r) where
  incident v := Finset.univ.filter fun e => (finProdFinEquiv.symm e).1 ∈ G.incident v
  charge := G.charge

def HitsBlocks {r : ℕ} (ρ : Restriction (n * r)) : Prop :=
  ∀ e : Fin n, ∃ j : Fin r, ρ (finProdFinEquiv (e,j)) = none

instance {r : ℕ} (ρ : Restriction (n * r)) : Decidable (HitsBlocks ρ) :=
  inferInstanceAs (Decidable (∀ e : Fin n, ∃ j : Fin r, ρ (finProdFinEquiv (e,j)) = none))

variable [DecidableEq V]

private theorem liveLift_boundary {r : ℕ} (G : ParitySystem V n) {ρ : Restriction (n * r)}
    (hρ : HitsBlocks ρ) (S : Finset V) :
    (boundary G S).card ≤ (boundary (restrictParity (xorLift G r) ρ) S).card := by
  classical
  let choose (e : Fin n) := Classical.choose (hρ e)
  let f : Fin n → Fin (n * r) := fun e => finProdFinEquiv (e, choose e)
  have hf : Function.Injective f := fun a b h =>
    congrArg Prod.fst (finProdFinEquiv.injective h)
  apply Finset.card_le_card_of_injOn f ?_ hf.injOn
  intro e he
  have live : ρ (f e) = none := Classical.choose_spec (hρ e)
  have incidence (v : V) : f e ∈ (restrictParity (xorLift G r) ρ).incident v ↔
      e ∈ G.incident v := by
    simp only [restrictParity, Finset.mem_filter, live, and_true, xorLift, Finset.mem_univ, true_and]
    rw [show finProdFinEquiv.symm (f e) = (e, choose e) from finProdFinEquiv.symm_apply_apply _]
  obtain ⟨v, hv, he, uniq⟩ := (Finset.mem_filter.mp he).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv, (incidence v).mpr he,
    fun u hu hin => uniq u hu ((incidence u).mp hin)⟩

theorem xorLift_restricted_width (G : ParitySystem V n) {r a w : ℕ}
    (ha : 1 ≤ a) (hV : a < Fintype.card V)
    (conn : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → (boundary G S).Nonempty)
    (expand : ∀ S : Finset V, a < S.card → S.card ≤ 2 * a → w ≤ (boundary G S).card)
    {ρ : Restriction (n * r)} (hρ : HitsBlocks ρ)
    (p : ResProof (restrictFormula ρ (tseitinCNF (xorLift G r)))) : w ≤ p.width := by
  classical
  generalize he : restrictFormula ρ (tseitinCNF (xorLift G r)) = H at p
  rw [restrictFormula_tseitin] at he
  subst H
  apply tseitin_width_of_boundary _ p ha hV
  · intro S hS hproper
    exact Finset.card_pos.mp ((Finset.card_pos.mpr (conn S hS hproper)).trans_le
      (liveLift_boundary G hρ S))
  · intro S hlo hhi
    exact (expand S hlo hhi).trans (liveLift_boundary G hρ S)

end Parity


/-! ### Counting restrictions that hit all blocks -/

private theorem fixed_positions_card {N p : ℕ} (S : Finset (Fin N)) :
    (Finset.univ.filter fun ρ : AC0Floor.ResSpace N p =>
      ∀ i ∈ S, ρ.val i ≠ none).card ≤ (N - S.card).choose p * 2 ^ (N - p) := by
  classical
  let X := {ρ : AC0Floor.ResSpace N p // ∀ i ∈ S, ρ.val i ≠ none}
  let M := N - S.card
  let e : (↑Sᶜ : Type) ≃ Fin M := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, Fintype.card_fin])
  let part (ρ : X) (j : Fin M) := ρ.val.val (e.symm j).val
  have hstar (ρ : X) : (AC0Floor.stars (part ρ)).card = p := by
    let e' : {j : Fin M // part ρ j = none} ≃ {i : Fin N // ρ.val.val i = none} :=
      { toFun := fun j => ⟨(e.symm j.val).val, j.property⟩
        invFun := fun i =>
          have hn : i.val ∉ S := fun h => ρ.property i.val h i.property
          ⟨e ⟨i.val, Finset.mem_compl.mpr hn⟩, by
            simpa [part] using i.property⟩
        left_inv := fun j => Subtype.ext (e.apply_symm_apply j.val)
        right_inv := fun i => Subtype.ext (by simp) }
    have he := Fintype.card_congr e'
    simp only [Fintype.card_subtype] at he
    exact he.trans ρ.val.property
  let encode (ρ : X) : AC0Floor.ResSpace M p × (↑S → Bool) :=
    (⟨part ρ, hstar ρ⟩, fun i => (ρ.val.val i.val).getD false)
  have inj : Function.Injective encode := by
    intro x y eq
    apply Subtype.ext
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ S
    · have h := congrFun (congrArg Prod.snd eq) ⟨i, hi⟩
      have hx := x.property i hi
      have hy := y.property i hi
      change (x.val.val i).getD false = (y.val.val i).getD false at h
      cases hx' : x.val.val i <;> cases hy' : y.val.val i <;> simp_all
    · have h := congrFun (congrArg (fun z => z.1.val) eq) (e ⟨i, Finset.mem_compl.mpr hi⟩)
      simpa [encode, part] using h
  have h := Fintype.card_le_of_injective encode inj
  change Fintype.card X ≤ _ at h
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_bool,
    AC0Floor.card_resSpace] at h
  have hx : Fintype.card X = (Finset.univ.filter fun ρ : AC0Floor.ResSpace N p =>
      ∀ i ∈ S, ρ.val i ≠ none).card := Fintype.card_subtype _
  rw [hx] at h
  by_cases hp : p ≤ M
  · rwa [Nat.mul_assoc, ← pow_add, show M - p + S.card = N - p by
      have := Finset.card_le_univ S
      simp only [Fintype.card_fin] at this
      dsimp [M] at *
      omega] at h
  · have hz : (N - S.card).choose p = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hp)
    change _ ≤ (N - S.card).choose p * 2 ^ (M - p) * 2 ^ S.card at h
    simp only [hz, Nat.zero_mul] at h ⊢
    exact h

private theorem choose_restriction_ratio (N p r : ℕ) (hr : r ≤ N) :
    N ^ r * (N - r).choose p ≤ (N - p) ^ r * N.choose p := by
  have one (M : ℕ) (hM : M < N) :
      N * M.choose p ≤ (N - p) * (M + 1).choose p := by
    by_cases hp : p ≤ M + 1
    · calc
        N * M.choose p = (M + 1) * M.choose p + (N - (M + 1)) * M.choose p := by
          rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
        _ = (M + 1 - p) * (M + 1).choose p + (N - (M + 1)) * M.choose p := by
          rw [Nat.mul_comm (M + 1), Nat.choose_mul_succ_eq, Nat.mul_comm ((M + 1).choose p)]
        _ ≤ (M + 1 - p) * (M + 1).choose p + (N - (M + 1)) * (M + 1).choose p :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.choose_le_choose p (by omega))) _
        _ = _ := by rw [← Nat.add_mul, show M + 1 - p + (N - (M + 1)) = N - p by omega]
    · simp [Nat.choose_eq_zero_of_lt (show M < p by omega)]
  induction r with
  | zero => simp
  | succ r ih =>
    have step := one (N - (r + 1)) (by omega)
    rw [show N - (r + 1) + 1 = N - r by omega] at step
    calc
      _ = N ^ r * (N * (N - (r + 1)).choose p) := by rw [pow_succ, Nat.mul_assoc]
      _ ≤ N ^ r * ((N - p) * (N - r).choose p) := Nat.mul_le_mul_left _ step
      _ = (N - p) * (N ^ r * (N - r).choose p) := by ring
      _ ≤ (N - p) * ((N - p) ^ r * N.choose p) :=
        Nat.mul_le_mul_left _ (ih (by omega))
      _ = _ := by rw [pow_succ', Nat.mul_assoc]

/-- At least half the fixed-cardinality restrictions preserve a live variable
in every block when the union-bound estimate is at most one half. -/
theorem hitsBlocks_at_least_half {m r p : ℕ} (hm : 0 < m) (hr : 0 < r)
    (hit : 2 * m * (m * r - p) ^ r ≤ (m * r) ^ r) :
    Fintype.card (AC0Floor.ResSpace (m * r) p) ≤
      2 * (Finset.univ.filter fun ρ : AC0Floor.ResSpace (m * r) p =>
        HitsBlocks ρ.val).card := by
  classical
  let N := m * r
  let Q := AC0Floor.ResSpace N p
  let bad (i : Fin m) : Finset Q :=
    Finset.univ.filter fun ρ => ∀ j : Fin r, ρ.val (finProdFinEquiv (i,j)) ≠ none
  let badAll : Finset Q := Finset.univ.biUnion bad
  let good : Finset Q := Finset.univ.filter fun ρ => HitsBlocks ρ.val
  have one (i : Fin m) : N ^ r * (bad i).card ≤ (N - p) ^ r * Fintype.card Q := by
    let S : Finset (Fin N) := Finset.univ.image fun j : Fin r => finProdFinEquiv (i,j)
    have hc : S.card = r := by
      rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd (finProdFinEquiv.injective h)),
        Finset.card_univ, Fintype.card_fin]
    have hEq : bad i = Finset.univ.filter fun ρ : Q => ∀ e ∈ S, ρ.val e ≠ none := by
      ext ρ
      simp only [bad, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro h e ⟨j, rfl⟩
        exact h j
      · exact fun h j => h _ ⟨j, rfl⟩
    rw [hEq, AC0Floor.card_resSpace]
    have h := fixed_positions_card (p := p) S
    rw [hc] at h
    calc
      _ ≤ N ^ r * ((N - r).choose p * 2 ^ (N - p)) := Nat.mul_le_mul_left _ h
      _ = (N ^ r * (N - r).choose p) * 2 ^ (N - p) := by ring
      _ ≤ ((N - p) ^ r * N.choose p) * 2 ^ (N - p) := Nat.mul_le_mul_right _
        (choose_restriction_ratio N p r (by dsimp [N]; nlinarith))
      _ = _ := by ring
  have total : badAll.card + good.card = Fintype.card Q := by
    have h : good = Finset.univ \ badAll := by
      ext ρ
      simp only [good, badAll, bad, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_sdiff, Finset.mem_biUnion]
      unfold HitsBlocks
      push Not
      rfl
    rw [h, add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
  have count : N ^ r * badAll.card ≤ m * ((N - p) ^ r * Fintype.card Q) := by
    calc
      _ ≤ N ^ r * ∑ i : Fin m, (bad i).card := Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ i : Fin m, N ^ r * (bad i).card := Finset.mul_sum ..
      _ ≤ ∑ _i : Fin m, (N - p) ^ r * Fintype.card Q := Finset.sum_le_sum fun i _ => one i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have half : N ^ r * (2 * badAll.card) ≤ N ^ r * Fintype.card Q := by
    calc
      _ = 2 * (N ^ r * badAll.card) := by ring
      _ ≤ 2 * (m * ((N - p) ^ r * Fintype.card Q)) := Nat.mul_le_mul_left _ count
      _ = (2 * m * (N - p) ^ r) * Fintype.card Q := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hit
  have hb := Nat.le_of_mul_le_mul_left half (pow_pos (Nat.mul_pos hm hr) _)
  change Fintype.card Q ≤ 2 * good.card
  omega


theorem restrictFormula_initWidth (ρ : Restriction n) (F : CNF n) :
    initWidth (restrictFormula ρ F) ≤ initWidth F := by
  apply Finset.sup_le
  intro C hc
  obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hc
  exact (Finset.card_le_card (Finset.filter_subset ..)).trans (Finset.le_sup (Finset.mem_filter.mp hB).1)

theorem xorLift_initWidth {V : Type} [Fintype V] {d : ℕ}
    (G : ParitySystem V n) (r : ℕ) (h : ∀ v, (G.incident v).card ≤ d) :
    initWidth (tseitinCNF (xorLift G r)) ≤ d * r := by
  classical
  apply tseitin_initWidth
  intro v
  have eq : (xorLift G r).incident v =
      ((G.incident v) ×ˢ (Finset.univ : Finset (Fin r))).image finProdFinEquiv := by
    ext e
    simp only [xorLift, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_product]
    constructor
    · intro he
      exact ⟨finProdFinEquiv.symm e, ⟨he, trivial⟩, finProdFinEquiv.apply_symm_apply _⟩
    · rintro ⟨z, ⟨hz, _⟩, rfl⟩
      rwa [Equiv.symm_apply_apply]
  rw [eq, Finset.card_image_of_injective _ finProdFinEquiv.injective, Finset.card_product,
    Finset.card_univ, Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (h v)

/-- Explicit exponential bound for the XOR lift. The inequalities require the
same uniform fixed-star restrictions to preserve the cut width and to switch
the proof lines. -/
theorem xorLift_resK_exp_lower {V : Type} [Fintype V] [DecidableEq V]
    (G : ParitySystem V n) {r a w p s : ℕ}
    (hn : 0 < n) (hr : 0 < r) (ha : 1 ≤ a) (hV : a < Fintype.card V)
    (conn : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → (boundary G S).Nonempty)
    (expand : ∀ S : Finset V, a < S.card → S.card ≤ 2 * a → w ≤ (boundary G S).card)
    (hw : 3 * (s - 1) < w)
    (hsp : s ≤ p) (hpn : p ≤ n * r) (hs : 0 < s)
    (rate : 16 * p * k ≤ n * r - p + 1)
    (hit : 2 * n * (n * r - p) ^ r ≤ (n * r) ^ r)
    (π : ResKProof k (tseitinCNF (xorLift G r))) : 2 ^ (s - 1) ≤ π.size := by
  classical
  let N := n * r
  let Q := AC0Floor.ResSpace N p
  let good : Finset Q := Finset.univ.filter fun ρ => HitsBlocks ρ.val
  have goodHalf : Fintype.card Q ≤ 2 * good.card := hitsBlocks_at_least_half hn hr hit
  have hard : ∀ ρ ∈ good, ¬ HasResWidth (restrictFormula ρ.val (tseitinCNF (xorLift G r)))
      (3 * (s - 1)) := by
    intro ρ hρ h
    obtain ⟨proof, hb⟩ := h
    have h₁ := xorLift_restricted_width G ha hV conn expand (Finset.mem_filter.mp hρ).2 proof
    exact hw.not_ge (h₁.trans hb)
  have lo := resK_switching_size_lower π hsp hpn good hard
  have hcard : 0 < Fintype.card Q := by
    rw [AC0Floor.card_resSpace]
    exact Nat.mul_pos (Nat.choose_pos hpn) (pow_pos (by decide) _)
  by_cases hk : k = 0
  · have h := Nat.mul_le_mul_left ((N - p + 1) ^ s) goodHalf
    have hpos : 0 < (N - p + 1) ^ s * Fintype.card Q :=
      Nat.mul_pos (pow_pos (by omega) _) hcard
    have hz : (N - p + 1) ^ s * good.card = 0 := by
      apply Nat.eq_zero_of_le_zero
      simpa [N, hk, Nat.ne_of_gt hs] using lo
    rw [← Nat.mul_assoc, Nat.mul_comm ((N - p + 1) ^ s) 2, Nat.mul_assoc, hz, Nat.mul_zero] at h
    omega
  have hpow : 0 < (8 * p * k) ^ s * Fintype.card Q :=
    Nat.mul_pos (pow_pos (Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hk)) _) hcard
  have hrate : 2 ^ s * (8 * p * k) ^ s ≤ (N - p + 1) ^ s := by
    rw [← mul_pow]
    apply Nat.pow_le_pow_left
    calc 2 * (8 * p * k) = 16 * p * k := by ring
         _ ≤ N - p + 1 := rate
  have hmul : 2 ^ s * ((8 * p * k) ^ s * Fintype.card Q) ≤
      2 * (π.size * ((8 * p * k) ^ s * Fintype.card Q)) := by
    calc
      _ = (2 ^ s * (8 * p * k) ^ s) * Fintype.card Q := by ring
      _ ≤ (N - p + 1) ^ s * Fintype.card Q := Nat.mul_le_mul_right _ hrate
      _ ≤ (N - p + 1) ^ s * (2 * good.card) := Nat.mul_le_mul_left _ goodHalf
      _ = 2 * ((N - p + 1) ^ s * good.card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ lo
  have he : 2 ^ s = 2 * 2 ^ (s - 1) := by
    conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
  rw [he, ← Nat.mul_assoc 2 π.size] at hmul
  have hsize := Nat.le_of_mul_le_mul_right hmul hpow
  omega


/-! ## Spectral expanders and curve-labeled instances

The curve results concern local curve-sum consistency on the XORs of edge
blocks. Bit-blasted elliptic-curve scalar multiplication lies outside their
scope. -/

section Expander

open ExpanderSpectralFloor

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

theorem expander_xorLift_resK_exp_lower {G : RegGraph V d} {lam : ℝ}
    (hG : IsSpectralExpander G lam) (hd : 0 < d) (hlam : lam < 1) (v₀ : V)
    {r p s : ℕ} (hr : 0 < r) (hsp : s ≤ p) (hpn : p ≤ edgeCount G * r) (hs : 0 < s)
    (rate : 16 * p * k ≤ edgeCount G * r - p + 1)
    (hit : 2 * edgeCount G * (edgeCount G * r - p) ^ r ≤ (edgeCount G * r) ^ r)
    (gap : ((3 * (s - 1) : ℕ) : ℝ) <
      (2 * (1 - lam) * (d : ℝ) / 9) * (Fintype.card V : ℝ))
    (π : ResKProof k (tseitinCNF (xorLift (tseitinExpanderParity G v₀) r))) :
    2 ^ (s - 1) ≤ π.size := by
  let H := tseitinExpanderParity G v₀
  let a := Fintype.card V / 3
  let x := (2 * (1 - lam) * (d : ℝ) / 9) * (Fintype.card V : ℝ)
  have v3 := three_le_card_of_spectralExpander hG hd hlam v₀
  have hdeg (v : V) : (H.incident v).card = d := expander_incident_card G v₀ v
  have hn : 0 < edgeCount G :=
    hd.trans_le (by simpa [hdeg] using Finset.card_le_univ (H.incident v₀))
  refine xorLift_resK_exp_lower H (a := a) (w := ⌈x⌉₊) hn hr
    (by dsimp [a]; omega) (by dsimp [a]; omega) ?_ ?_ ?_ hsp hpn hs rate hit π
  · intro S hS hproper
    apply Finset.card_pos.mp
    rw [expander_boundary_card_eq_cutEdges G v₀ S]
    exact cutEdges_pos_of_spectralExpander hG hd hlam hS hproper
  · intro S hlo hhi
    rw [expander_boundary_card_eq_cutEdges G v₀ S]
    apply Nat.ceil_le.mpr
    apply cheeger_balanced_cut hG (by omega)
    · dsimp [a] at hlo
      omega
    · dsimp [a] at hhi
      omega
  · exact_mod_cast (show ((3 * (s - 1) : ℕ) : ℝ) < (⌈x⌉₊ : ℝ) from
      (show _ < x from gap).trans_le (Nat.le_ceil x))

/-- The XOR value fed to an original edge check. -/
def blockParity {m r : ℕ} (x : Fin (m * r) → ZMod 2) (e : Fin m) : ZMod 2 :=
  ∑ j : Fin r, x (finProdFinEquiv (e,j))

omit [Fintype V] [DecidableEq V] in
private theorem xorLift_incident {m : ℕ} (H : ParitySystem V m) (r : ℕ) (v : V) :
    (xorLift H r).incident v =
      ((H.incident v) ×ˢ (Finset.univ : Finset (Fin r))).map finProdFinEquiv.toEmbedding := by
  ext e
  simp only [xorLift, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Finset.mem_product, Equiv.toEmbedding_apply]
  constructor
  · intro he
    exact ⟨finProdFinEquiv.symm e, ⟨he, trivial⟩, finProdFinEquiv.apply_symm_apply _⟩
  · rintro ⟨z, ⟨hz, _⟩, rfl⟩
    rwa [Equiv.symm_apply_apply]

omit [Fintype V] [DecidableEq V] in
theorem xorLift_checks {m r : ℕ} (H : ParitySystem V m) (x : Fin (m * r) → ZMod 2) (v : V) :
    Checks (xorLift H r) x v ↔ Checks H (blockParity x) v := by
  unfold Checks
  rw [xorLift_incident H r v, Finset.sum_map, Finset.sum_product]
  rfl

theorem expanderCurveChecks_xorLift_iff (G : RegGraph V d) (v₀ : V)
    (hdn : d + 1 < Secp256k1.n) {r : ℕ} (x : Fin (edgeCount G * r) → ZMod 2) (v : V) :
    expanderCurveChecks G v₀ (blockParity x) v ↔ Checks (xorLift (tseitinExpanderParity G v₀) r) x v :=
  (expanderCurveChecks_iff G v₀ hdn _ v).trans (xorLift_checks _ _ _).symm

noncomputable def secp256k1LiftedExpanderCNF (G : RegGraph V d) (v₀ : V) (r : ℕ) :
    CNF (edgeCount G * r) := by
  classical
  exact Finset.univ.biUnion fun v =>
    (Finset.univ.filter fun x => ¬ expanderCurveChecks G v₀ (blockParity x) v).image
      (forbidden (xorLift (tseitinExpanderParity G v₀) r) v)

theorem secp256k1LiftedExpanderCNF_eq (G : RegGraph V d) (v₀ : V)
    (hdn : d + 1 < Secp256k1.n) (r : ℕ) :
    secp256k1LiftedExpanderCNF G v₀ r = tseitinCNF (xorLift (tseitinExpanderParity G v₀) r) := by
  classical
  unfold secp256k1LiftedExpanderCNF tseitinCNF
  simp only [expanderCurveChecks_xorLift_iff G v₀ hdn]

private theorem resK_size_cast {F₁ F₂ : CNF n} (h : F₁ = F₂)
    (p : ResKProof k F₁) : (h ▸ p : ResKProof k F₂).size = p.size := by
  subst F₂
  rfl

theorem secp256k1_expander_curve_resK_exp_lower {G : RegGraph V d} {lam : ℝ}
    (hG : IsSpectralExpander G lam) (hd : 0 < d) (hlam : lam < 1) (v₀ : V)
    (hdn : d + 1 < Secp256k1.n) {r p s : ℕ}
    (hr : 0 < r) (hsp : s ≤ p) (hpn : p ≤ edgeCount G * r) (hs : 0 < s)
    (rate : 16 * p * k ≤ edgeCount G * r - p + 1)
    (hit : 2 * edgeCount G * (edgeCount G * r - p) ^ r ≤ (edgeCount G * r) ^ r)
    (gap : ((3 * (s - 1) : ℕ) : ℝ) <
      (2 * (1 - lam) * (d : ℝ) / 9) * (Fintype.card V : ℝ))
    (π : ResKProof k (secp256k1LiftedExpanderCNF G v₀ r)) : 2 ^ (s - 1) ≤ π.size := by
  let q : ResKProof k (tseitinCNF (xorLift (tseitinExpanderParity G v₀) r)) :=
    secp256k1LiftedExpanderCNF_eq G v₀ hdn r ▸ π
  have he : q.size = π.size := resK_size_cast (secp256k1LiftedExpanderCNF_eq G v₀ hdn r) π
  rw [← he]
  exact expander_xorLift_resK_exp_lower hG hd hlam v₀ hr hsp hpn hs rate hit gap q

end Expander


theorem secp256k1_paley_resK_exp_lower (q : ℕ) [hq : Fact q.Prime] (hq4 : q % 4 = 1)
    (hqn : q ≤ Secp256k1.n) (v₀ : {P : Secp256k1.Subgroup // P ∈
      ExpanderSpectralFloor.secp256k1VertexSet q})
    {r p s : ℕ} (hr : 0 < r) (hsp : s ≤ p) (hs : 0 < s)
    (hpn : p ≤ ExpanderSpectralFloor.edgeCount
      (ExpanderSpectralFloor.secp256k1LabeledPaley q hq4 hqn) * r)
    (rate : 16 * p * k ≤ ExpanderSpectralFloor.edgeCount
      (ExpanderSpectralFloor.secp256k1LabeledPaley q hq4 hqn) * r - p + 1)
    (hit : 2 * ExpanderSpectralFloor.edgeCount
      (ExpanderSpectralFloor.secp256k1LabeledPaley q hq4 hqn) *
        (ExpanderSpectralFloor.edgeCount (ExpanderSpectralFloor.secp256k1LabeledPaley q hq4 hqn) * r - p) ^ r ≤
        (ExpanderSpectralFloor.edgeCount (ExpanderSpectralFloor.secp256k1LabeledPaley q hq4 hqn) * r) ^ r)
    (gap : ((3 * (s - 1) : ℕ) : ℝ) <
      (2 * (1 - ExpanderSpectralFloor.paleyLambda q) * (((q - 1) / 2 : ℕ) : ℝ) / 9) * (q : ℝ))
    (π : ResKProof k (secp256k1LiftedExpanderCNF
      (ExpanderSpectralFloor.secp256k1LabeledPaley q hq4 hqn) v₀ r)) :
    2 ^ (s - 1) ≤ π.size := by
  open ExpanderSpectralFloor in
  have hcard : Fintype.card {P : Secp256k1.Subgroup // P ∈ secp256k1VertexSet q} = q := by
    rw [Fintype.card_congr (secp256k1VertexEquiv q hqn).symm, ZMod.card]
  open ExpanderSpectralFloor in
  have hd : 0 < (q - 1) / 2 := by have := hq.out.two_le; omega
  open ExpanderSpectralFloor in
  exact secp256k1_expander_curve_resK_exp_lower
    (secp256k1LabeledPaley_isSpectralExpander q hq4 hqn) hd
    (paleyLambda_lt_one hq4) v₀ (by omega) hr hsp hpn hs rate hit (by rwa [hcard]) π


/-! ## Compiling bounded DNFs into Frege -/

noncomputable def termForm (T : KTerm n) : PropForm n := conjoin (T.toList.map litForm)

noncomputable def dnfForm (D : KDNF n) : PropForm n := disjoin (D.toList.map termForm)

private theorem Emit.one {I : Set (PropForm n)} {s : List (PropForm n)}
    {a b : PropForm n} {i : ℕ} (e : Emit (I := I) s a i)
    (r : ∀ t, s ⊆ t → a ∈ t → FregeRule I t b) : Emit (I := I) s b (i + 1) := by
  intro t sub ht
  obtain ⟨u, hu, htu, ha, hlen⟩ := e t sub ht
  exact ⟨b :: u, .cons hu (r u (fun _ h => htu (sub h)) ha),
    fun _ h => List.mem_cons_of_mem _ (htu h), List.mem_cons_self, by simp; omega⟩

private theorem Emit.three {I : Set (PropForm n)} {s : List (PropForm n)}
    {a b c d : PropForm n} {i j k : ℕ} (e : Emit (I := I) s a i)
    (f : Emit (I := I) s b j) (g : Emit (I := I) s c k)
    (r : ∀ t, s ⊆ t → a ∈ t → b ∈ t → c ∈ t → FregeRule I t d) :
    Emit (I := I) s d (i + j + k + 1) := by
  intro t sub ht
  obtain ⟨u, hu, htu, ha, hi⟩ := e t sub ht
  obtain ⟨v, hv, huv, hb, hj⟩ := f u (fun _ h => htu (sub h)) hu
  obtain ⟨z, hz, hvz, hc, hk⟩ := g v (fun _ h => huv (htu (sub h))) hv
  have rule := r z (fun _ h => hvz (huv (htu (sub h)))) (hvz (huv ha)) (hvz hb) hc
  exact ⟨d :: z, .cons hz rule, fun _ h => List.mem_cons_of_mem _ (hvz (huv (htu h))),
    List.mem_cons_self, by simp; omega⟩

private theorem emit_mem_conjoin {I : Set (PropForm n)} {s : List (PropForm n)}
    {a : PropForm n} {L : List (PropForm n)} (ha : a ∈ L) :
    Emit (I := I) s (.imp (conjoin L) a) (2 * L.length + 1) := by
  induction L with
  | nil => simp at ha
  | cons b L ih =>
    rcases List.mem_cons.mp ha with rfl | h
    · exact (emit_rule (.schema (FregeSchema.andLeft a (conjoin L)))).budget (by simp)
    · have step : Emit (I := I) s (.imp (.and b (conjoin L)) (conjoin L)) 1 :=
        emit_rule (.schema (FregeSchema.andRight b (conjoin L)))
      exact (step.two (ih h) (fun _ _ => FregeRule.compose)).budget (by simp; omega)

private theorem emit_imp_conjoin {I : Set (PropForm n)} {s : List (PropForm n)}
    (L : List (PropForm n)) (a : PropForm n) (c : ℕ)
    (point : ∀ b ∈ L, Emit (I := I) s (.imp a b) c) :
    Emit (I := I) s (.imp a (conjoin L)) ((c + 1) * L.length + 1) := by
  induction L with
  | nil =>
    have h : Emit (I := I) s (.imp a (.imp .bot .bot)) 1 := by
      -- The implication into truth has its own fixed classical schema.
      exact emit_rule (.schema (FregeSchema.truth a))
    exact h
  | cons b L ih =>
    have e := point b List.mem_cons_self
    have f := ih (fun b h => point b (List.mem_cons_of_mem _ h))
    exact (e.two f (fun _ _ => FregeRule.pairConsequents)).budget (by
      simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
      omega)

def accessCost (c : ℕ) : ℕ := 2 * c + 1
def termCost (c : ℕ) : ℕ := (accessCost c + 3) * c + 1
def pointCost (c : ℕ) : ℕ := termCost c + 3 * accessCost c + 10
def dnfCost (c : ℕ) : ℕ := (pointCost c + 1) * c + 1

private theorem emit_term_access {I : Set (PropForm n)} {s : List (PropForm n)}
    {c : ℕ} {T : KTerm n} {l : Lit n} (hl : l ∈ T) (hc : T.card ≤ c) :
    Emit (I := I) s (.imp (termForm T) (litForm l)) (accessCost c) := by
  have h := emit_mem_conjoin (I := I) (s := s)
    (List.mem_map_of_mem (f := litForm) (Finset.mem_toList.mpr hl))
  simpa [termForm] using h.budget (by simp [accessCost]; omega)

private theorem emit_dnf_access {I : Set (PropForm n)} {s : List (PropForm n)}
    {c : ℕ} {D : KDNF n} {T : KTerm n} (hT : T ∈ D) (hc : D.card ≤ c) :
    Emit (I := I) s (.imp (termForm T) (dnfForm D)) (accessCost c) := by
  have h := emit_mem_disjoin (I := I) (s := s)
    (List.mem_map_of_mem (f := termForm) (Finset.mem_toList.mpr hT))
  simpa [dnfForm] using h.budget (by simp [accessCost]; omega)

private theorem emit_term_target {I : Set (PropForm n)} {s : List (PropForm n)}
    {c : ℕ} {T : KTerm n} (hT : T.card ≤ c) (A : PropForm n)
    (point : ∀ l ∈ T, Emit (I := I) s (.imp A (litForm l)) (accessCost c + 2)) :
    Emit (I := I) s (.imp A (termForm T)) (termCost c) := by
  have e := emit_imp_conjoin (I := I) (s := s) (T.toList.map litForm) A (accessCost c + 2)
    (fun b hb => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hb
      exact point l (Finset.mem_toList.mp hl))
  apply e.budget
  simp only [termCost, List.length_map, Finset.length_toList]
  gcongr

private theorem emit_dnf_source {I : Set (PropForm n)} {s : List (PropForm n)}
    {c : ℕ} {D : KDNF n} (hD : D.card ≤ c) (B : PropForm n)
    (point : ∀ T ∈ D, Emit (I := I) s (.imp (termForm T) B) (pointCost c)) :
    Emit (I := I) s (.imp (dnfForm D) B) (dnfCost c) := by
  have e := emit_imp_disjoin (I := I) (s := s) (D.toList.map termForm) B (pointCost c)
    (fun a ha => by
      obtain ⟨T, hT, rfl⟩ := List.mem_map.mp ha
      exact point T (Finset.mem_toList.mp hT))
  apply e.budget
  simp only [dnfCost, List.length_map, Finset.length_toList]
  gcongr

private theorem emit_or_access {I : Set (PropForm n)} {s : List (PropForm n)}
    {c : ℕ} {D : KDNF n} {T : KTerm n} (hT : T ∈ D) (hD : D.card ≤ c) (A : PropForm n) :
    Emit (I := I) s (.imp (termForm T) (.or A (dnfForm D))) (accessCost c + 2) :=
  (emit_dnf_access hT hD).two (emit_rule (.schema (.orRight A _))) (fun _ _ => FregeRule.compose)

private theorem emit_dnf_case {I : Set (PropForm n)} {s : List (PropForm n)}
    {c : ℕ} {A D : KDNF n} {T : KTerm n} (hA : (insert T A).card ≤ c)
    (hD : D.card ≤ c) (sub : A ⊆ D) :
    Emit (I := I) s (.imp (dnfForm (insert T A)) (.or (termForm T) (dnfForm D))) (dnfCost c) := by
  apply emit_dnf_source hA
  intro U hU
  rcases Finset.mem_insert.mp hU with rfl | h
  · exact (emit_rule (.schema (.orLeft _ _))).budget (by unfold pointCost; omega)
  · exact (emit_or_access (sub h) hD _).budget (by unfold pointCost; omega)

private theorem emit_opposite {I : Set (PropForm n)} {s : List (PropForm n)} (l : Lit n) :
    Emit (I := I) s (.imp (litForm (ResolutionProofFloor.flip l)) (litForm l).neg) 1 := by
  obtain ⟨v,b⟩ := l
  cases b
  · exact emit_rule (.schema (.doubleNeg (.var v)))
  · exact emit_rule (.schema (.id _))

private theorem emit_cut_negative {I : Set (PropForm n)} {s : List (PropForm n)}
    {c : ℕ} {B D : KDNF n} {T : KTerm n}
    (hB : (B ∪ negTerm T).card ≤ c) (hD : D.card ≤ c) (hT : T.card ≤ c) (sub : B ⊆ D) :
    Emit (I := I) s (.imp (dnfForm (B ∪ negTerm T)) (.or (termForm T).neg (dnfForm D)))
      (dnfCost c) := by
  apply emit_dnf_source hB
  intro U hU
  rcases Finset.mem_union.mp hU with h | h
  · exact (emit_or_access (sub h) hD _).budget (by unfold pointCost; omega)
  · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hl
    have hn := emit_term_access (I := I) (s := s)
      (Finset.mem_singleton_self (ResolutionProofFloor.flip a))
      (show ({ResolutionProofFloor.flip a} : KTerm n).card ≤ c by
        have := Finset.card_pos.mpr ⟨a, ha⟩
        simpa using (show 1 ≤ c by omega))
    have e := hn.two (emit_opposite a) (fun _ _ => FregeRule.compose)
    have f := emit_term_access (I := I) (s := s) ha hT
    exact (e.two f (fun _ _ => FregeRule.clash)).budget (by unfold pointCost; omega)

private theorem emit_merge_terms {I : Set (PropForm n)} {s : List (PropForm n)}
    {c : ℕ} {T U : KTerm n} (hT : T.card ≤ c) (hU : U.card ≤ c) (hu : (T ∪ U).card ≤ c) :
    Emit (I := I) s (.imp (.and (termForm T) (termForm U)) (termForm (T ∪ U))) (termCost c) := by
  apply emit_term_target hu
  intro l hl
  rcases Finset.mem_union.mp hl with ht | hu
  · have e := emit_rule (I := I) (s := s) (.schema (.andLeft (termForm T) (termForm U)))
    exact (e.two (emit_term_access ht hT) (fun _ _ => FregeRule.compose)).budget (by omega)
  · have e := emit_rule (I := I) (s := s) (.schema (.andRight (termForm T) (termForm U)))
    exact (e.two (emit_term_access hu hU) (fun _ _ => FregeRule.compose)).budget (by omega)

/-- A cubic bound on added lines per step in the maximum line cardinality and
number of variables. -/
def fregeResKCost (c : ℕ) : ℕ := 3 * dnfCost c + termCost c + accessCost c + 4

private theorem emit_resKRule {c : ℕ} {s : List (KDNF n)} {D : KDNF n}
    (h : ResKRule F s D) (hc : D.card ≤ c) (hs : ∀ A ∈ s, (A : KDNF n).card ≤ c)
    (hn : 2 * n ≤ c) {t : List (PropForm n)} (sub : ∀ A ∈ s, dnfForm A ∈ t) :
    Emit (I := cnfForm F) t (dnfForm D) (fregeResKCost c) := by
  have ht (T : KTerm n) : T.card ≤ c := (clause_card_le T).trans hn
  have room : dnfCost c + 1 ≤ fregeResKCost c := by unfold fregeResKCost; omega
  cases h with
  | @input C hC =>
    have e := emit_imp_disjoin (I := cnfForm F) (s := t) (C.toList.map litForm)
      (dnfForm (clauseDNF C)) (pointCost c) (fun a ha => by
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ha
        have single : Emit (I := cnfForm F) t (.imp (litForm l) (termForm {l})) 3 := by
          simpa [termForm, conjoin] using
            (emit_rule (I := cnfForm F) (s := t) (.schema (.id (litForm l)))).two
              (emit_rule (.schema (.truth (litForm l)))) (fun _ _ => FregeRule.pairConsequents)
        have hT : {l} ∈ clauseDNF C := Finset.mem_image_of_mem _ (Finset.mem_toList.mp hl)
        exact (single.two (emit_dnf_access hT hc) (fun _ _ => FregeRule.compose)).budget
          (by unfold pointCost; omega))
    have ee : Emit (I := cnfForm F) t (.imp (clauseForm C) (dnfForm (clauseDNF C))) (dnfCost c) := by
      apply e.budget
      simp only [dnfCost, List.length_map, Finset.length_toList]
      gcongr
      exact ht C
    have ax : Emit (I := cnfForm F) t (clauseForm C) 1 := emit_rule (.input ⟨C, hC, rfl⟩)
    exact (ax.two ee (fun _ _ => FregeRule.mp)).budget (by unfold fregeResKCost; omega)
  | @weaken A _ hA incl =>
    have e := emit_dnf_source (I := cnfForm F) (s := t) (hs A hA) (dnfForm D)
      (fun T hT => (emit_dnf_access (incl hT) hc).budget (by unfold pointCost; omega))
    exact (e.one (fun _ hsub he => FregeRule.mp (hsub (sub _ hA)) he)).budget room
  | @dropLits A T U hA incl =>
    have e := emit_dnf_source (I := cnfForm F) (s := t) (hs _ hA) (dnfForm (insert U A)) (fun P hP => by
      rcases Finset.mem_insert.mp hP with he | hP
      · subst P
        have e := emit_term_target (I := cnfForm F) (s := t) (ht U) (termForm T)
          (fun l hl => (emit_term_access (incl hl) (ht T)).budget (by omega))
        have f := emit_dnf_access (I := cnfForm F) (s := t) (Finset.mem_insert_self U A) hc
        exact (e.two f (fun _ _ => FregeRule.compose)).budget (by unfold pointCost; omega)
      · exact (emit_dnf_access (Finset.mem_insert_of_mem hP) hc).budget
          (by unfold pointCost; omega))
    exact (e.one (fun _ hsub he => FregeRule.mp (hsub (sub _ hA)) he)).budget room
  | @andIntro A B T U hA hB =>
    let D := insert (T ∪ U) (A ∪ B)
    have e := emit_dnf_case (I := cnfForm F) (s := t) (hs _ hA) hc
      (D := D) (fun _ hh => Finset.mem_insert_of_mem (Finset.mem_union_left _ hh))
    have f := emit_dnf_case (I := cnfForm F) (s := t) (hs _ hB) hc
      (D := D) (fun _ hh => Finset.mem_insert_of_mem (Finset.mem_union_right _ hh))
    have g := (emit_merge_terms (I := cnfForm F) (s := t) (ht T) (ht U) (ht (T ∪ U))).two
      (emit_dnf_access (Finset.mem_insert_self (T ∪ U) (A ∪ B)) hc) (fun _ _ => FregeRule.compose)
    exact (e.three f g (fun _ hsub le re both =>
      FregeRule.combineOr (hsub (sub _ hA)) (hsub (sub _ hB)) le re both)).budget
      (by unfold fregeResKCost; omega)
  | @cut A B T hA hB =>
    have e := emit_dnf_case (I := cnfForm F) (s := t) (hs _ hA) hc Finset.subset_union_left
    have f := emit_cut_negative (I := cnfForm F) (s := t) (hs _ hB) hc (ht T) Finset.subset_union_right
    exact (e.two f (fun _ hsub le re =>
      FregeRule.resolveOr (hsub (sub _ hA)) (hsub (sub _ hB)) le re)).budget
      (by unfold fregeResKCost; omega)

private theorem frege_of_resKTrace {s : List (KDNF n)} {c : ℕ} (h : ResKTrace k F s)
    (hs : ∀ A ∈ s, (A : KDNF n).card ≤ c) (hn : 2 * n ≤ c) :
    ∃ t, FregeTrace (cnfForm F) t ∧ (∀ D ∈ s, dnfForm D ∈ t) ∧
      t.length ≤ s.length * fregeResKCost c := by
  induction h with
  | nil => exact ⟨[], .nil, by simp, by simp⟩
  | @cons s D _ _ r ih =>
    have hs' : ∀ A ∈ s, (A : KDNF n).card ≤ c := fun A hA => hs A (List.mem_cons_of_mem _ hA)
    obtain ⟨t, ht, sub, hlen⟩ := ih hs'
    have e := emit_resKRule r (hs D List.mem_cons_self) hs' hn sub
    obtain ⟨u, hu, htu, hD, hsz⟩ := e t (fun _ h => h) ht
    exact ⟨u, hu, fun A hA => (List.mem_cons.mp hA).elim (fun h => h ▸ hD)
      (fun h => htu (sub _ h)), by
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        omega⟩

theorem resKProof_to_fregeProof (p : ResKProof k F) (c : ℕ) (hn : 2 * n ≤ c)
    (hc : ∀ D ∈ p.steps, (D : KDNF n).card ≤ c) :
    ∃ q : FregeProof (cnfForm F), q.size ≤ p.size * fregeResKCost c + 2 := by
  obtain ⟨s, hs, sub, hsz⟩ := frege_of_resKTrace p.valid hc hn
  have hb : PropForm.bot ∈ s := by
    simpa [dnfForm, disjoin] using sub ∅ (mem_of_head p.ends)
  have h₁ : FregeTrace (cnfForm F) (.imp .bot .bot :: s) :=
    .cons hs (.schema (.id .bot))
  have h₂ : FregeTrace (cnfForm F) (.bot :: .imp .bot .bot :: s) :=
    .cons h₁ (.mp (List.mem_cons_of_mem _ hb) List.mem_cons_self)
  refine ⟨⟨_, h₂, rfl⟩, ?_⟩
  simpa [FregeProof.size, ResKProof.size, Nat.add_assoc] using Nat.add_le_add_right hsz 2


/-! ### A logarithmic choice of block length -/

private theorem double_prev_pow_le (b : ℕ) (hb : 2 ≤ b) :
    2 * (b - 1) ^ b ≤ b ^ b := by
  let a : ℝ := (b - 1 : ℕ)
  have ha : 0 < a := by dsimp [a]; exact_mod_cast (show 0 < b - 1 by omega)
  have one : (2 : ℝ) ≤ (1 + a⁻¹) ^ b := by
    apply le_trans _ (one_add_mul_le_pow (show (-2 : ℝ) ≤ a⁻¹ by linarith [inv_nonneg.mpr ha.le]) b)
    have hle : a ≤ (b : ℝ) := by
      dsimp [a]
      exact_mod_cast (Nat.sub_le b 1)
    have hm : (1 : ℝ) ≤ (b : ℝ) * a⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ ha, one_mul]
      exact hle
    linarith
  have h := mul_le_mul_of_nonneg_right one (pow_nonneg ha.le b)
  rw [← mul_pow, add_mul, one_mul, inv_mul_cancel₀ ha.ne'] at h
  have he : a + 1 = (b : ℝ) := by
    dsimp [a]
    exact_mod_cast (show b - 1 + 1 = b by omega)
  rw [he] at h
  dsimp [a] at h
  exact_mod_cast h

/-- With `r = 32 k L` and `p = m L`, the switching-rate and surviving-block
inequalities both follow from `2m ≤ 2^L`. -/
theorem xorLift_log_parameters {m k L : ℕ} (hk : 1 ≤ k) (hL : 2 * m ≤ 2 ^ L) :
    let r := 32 * k * L
    let p := m * L
    p ≤ m * r ∧ 16 * p * k ≤ m * r - p + 1 ∧
      2 * m * (m * r - p) ^ r ≤ (m * r) ^ r := by
  let b := 32 * k
  let p := m * L
  have hb : 2 ≤ b := by dsimp [b]; omega
  have hp : m * (32 * k * L) = p * b := by dsimp [p, b]; ring
  have hsub : p * b - p = p * (b - 1) := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  change p ≤ m * (32 * k * L) ∧ 16 * p * k ≤ m * (32 * k * L) - p + 1 ∧
    2 * m * (m * (32 * k * L) - p) ^ (b * L) ≤ (m * (32 * k * L)) ^ (b * L)
  rw [hp, hsub]
  refine ⟨?_, ?_, ?_⟩
  · simpa using Nat.mul_le_mul_left p (show 1 ≤ b by omega)
  · rw [show 16 * p * k = p * (16 * k) by ring]
    have h := Nat.mul_le_mul_left p (show 16 * k ≤ b - 1 by dsimp [b]; omega)
    omega
  · have perBlock : 2 * (p * (b - 1)) ^ b ≤ (p * b) ^ b := by
      calc
        _ = p ^ b * (2 * (b - 1) ^ b) := by rw [mul_pow]; ring
        _ ≤ p ^ b * b ^ b := Nat.mul_le_mul_left _ (double_prev_pow_le b hb)
        _ = _ := (mul_pow p b b).symm
    calc
      _ ≤ 2 ^ L * (p * (b - 1)) ^ (b * L) := Nat.mul_le_mul_right _ hL
      _ = (2 * (p * (b - 1)) ^ b) ^ L := by rw [mul_pow 2, ← pow_mul]
      _ ≤ ((p * b) ^ b) ^ L := Nat.pow_le_pow_left perBlock _
      _ = _ := (pow_mul ..).symm

open ExpanderSpectralFloor in
theorem expander_xorLift_resK_exp_lower_log {V : Type} [Fintype V] [DecidableEq V]
    {d : ℕ} {G : RegGraph V d} {lam : ℝ} (hG : IsSpectralExpander G lam)
    (hd : 0 < d) (hlam : lam < 1) (v₀ : V) (hk : 1 ≤ k)
    {L s : ℕ} (hL : 2 * edgeCount G ≤ 2 ^ L) (hLpos : 0 < L)
    (hs : 0 < s) (hsp : s ≤ edgeCount G * L)
    (gap : ((3 * (s - 1) : ℕ) : ℝ) <
      (2 * (1 - lam) * (d : ℝ) / 9) * (Fintype.card V : ℝ))
    (π : ResKProof k (tseitinCNF (xorLift (tseitinExpanderParity G v₀) (32 * k * L)))) :
    2 ^ (s - 1) ≤ π.size := by
  obtain ⟨hpn, rate, hit⟩ := xorLift_log_parameters hk hL
  exact expander_xorLift_resK_exp_lower hG hd hlam v₀ (by positivity) hsp hpn hs rate hit gap π

/-- The verified simulations with their line bounds. -/
theorem ef_vs_res_hierarchy_summary (h : 1 ≤ k) :
    (∀ p : ResProof F, ∃ q : ResKProof k F, q.size = p.size) ∧
    (∀ (q : ResKProof k F) (c : ℕ), 2 * n ≤ c → (∀ D ∈ q.steps, (D : KDNF n).card ≤ c) →
      ∃ r : FregeProof (cnfForm F), r.size ≤ q.size * fregeResKCost c + 2) ∧
    (∀ r : FregeProof (cnfForm F), ∃ u : EFProof (cnfForm F), u.size = r.size) :=
  ⟨fun p => ⟨resProof_to_resKProof h p, resProof_to_resKProof_size h p⟩,
    resKProof_to_fregeProof, fregeProof_to_efProof⟩


/-! ## Cook's pigeonhole reduction

This section verifies the matrix transformation on the exact pigeonhole CNF.
The reduction theorem is about assignments. A line-count bound for Extended
Frege also requires a syntactic derivation of the next-stage clauses.
-/

abbrev phpBit {m : ℕ} (x : Fin ((m + 1) * m) → Bool) (i : Fin (m + 1))
    (j : Fin m) : Bool := x (finProdFinEquiv (i,j))

theorem php_eval_iff (m : ℕ) (x : Fin ((m + 1) * m) → Bool) :
    evalCNF x (PHP m) ↔
      (∀ i : Fin (m + 1), ∃ j : Fin m, phpBit x i j = true) ∧
      (∀ i i' : Fin (m + 1), i ≠ i' → ∀ j : Fin m,
        phpBit x i j = true → phpBit x i' j = false) := by
  have row (i : Fin (m + 1)) :
      evalClause x (phpPigeon i) ↔ ∃ j : Fin m, phpBit x i j = true := by
    constructor
    · rintro ⟨_, h, he⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
      exact ⟨j, he⟩
    · rintro ⟨j,hj⟩
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ j), hj⟩
  have pair (i i' : Fin (m + 1)) (j : Fin m) :
      evalClause x (phpHole i i' j) ↔ (phpBit x i j = false ∨ phpBit x i' j = false) := by
    unfold evalClause phpHole
    constructor
    · rintro ⟨l, hl, hev⟩
      rcases Finset.mem_insert.mp hl with rfl | h
      · exact Or.inl hev
      · obtain rfl := Finset.mem_singleton.mp h
        exact Or.inr hev
    · rintro (h | h)
      · exact ⟨_, Finset.mem_insert_self _ _, h⟩
      · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), h⟩
  constructor
  · intro h
    refine ⟨fun i => (row i).mp (h _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)))), ?_⟩
    intro i i' hi j hix
    have hh : phpHole i i' j ∈ PHP m :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (i,i',j), hi⟩))
    exact ((pair i i' j).mp (h _ hh)).resolve_left (by simp [hix])
  · rintro ⟨rows, holes⟩ C hC
    rcases Finset.mem_union.mp hC with hC | hC
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
      exact (row i).mpr (rows i)
    · obtain ⟨⟨i,i',j⟩, hh, rfl⟩ := Finset.mem_image.mp hC
      apply (pair i i' j).mpr
      cases h : phpBit x i j
      · exact Or.inl rfl
      · exact Or.inr (holes i i' (Finset.mem_filter.mp hh).2 j h)

/-- Remove the last pigeon and hole. A pigeon occupying the last hole may use
any remaining hole occupied by the eliminated pigeon. -/
def cookReduce {m : ℕ} (x : Fin ((m + 2) * (m + 1)) → Bool) :
    Fin ((m + 1) * m) → Bool := fun v =>
  let (i,j) := finProdFinEquiv.symm v
  phpBit x i.castSucc j.castSucc ||
    (phpBit x i.castSucc (Fin.last m) && phpBit x (Fin.last (m + 1)) j.castSucc)

theorem cook_php_elimination {m : ℕ} (x : Fin ((m + 2) * (m + 1)) → Bool)
    (h : evalCNF x (PHP (m + 1))) : evalCNF (cookReduce x) (PHP m) := by
  obtain ⟨rows, holes⟩ := (php_eval_iff (m + 1) x).mp h
  apply (php_eval_iff m (cookReduce x)).mpr
  have reduced (i : Fin (m + 1)) (j : Fin m) :
      phpBit (cookReduce x) i j =
      (phpBit x i.castSucc j.castSucc ||
        (phpBit x i.castSucc (Fin.last m) && phpBit x (Fin.last (m + 1)) j.castSucc)) := by
    change (let (i',j') := finProdFinEquiv.symm (finProdFinEquiv (i,j))
      phpBit x i'.castSucc j'.castSucc ||
        (phpBit x i'.castSucc (Fin.last m) && phpBit x (Fin.last (m + 1)) j'.castSucc)) = _
    rw [Equiv.symm_apply_apply]
  have lastNe (i : Fin (m + 1)) : i.castSucc ≠ Fin.last (m + 1) := Fin.castSucc_ne_last i
  constructor
  · intro i
    obtain ⟨j, hj⟩ := rows i.castSucc
    revert hj
    refine Fin.lastCases ?_ (fun j hj => ⟨j, by simp [reduced, hj]⟩) j
    intro hlast
    obtain ⟨q, hq⟩ := rows (Fin.last (m + 1))
    revert hq
    refine Fin.lastCases ?_ (fun q hq => ⟨q, by simp [reduced, hlast, hq]⟩) q
    intro he
    have := holes i.castSucc (Fin.last (m + 1)) (lastNe i) (Fin.last m) hlast
    simp_all
  · intro i i' hi j h
    have ne : i.castSucc ≠ i'.castSucc := fun he => hi (Fin.castSucc_injective _ he)
    rw [reduced, Bool.or_eq_true, Bool.and_eq_true] at h
    rw [reduced]
    rcases h with direct | ⟨atLast, redir⟩
    · have h₁ := holes i.castSucc i'.castSucc ne j.castSucc direct
      have h₂ := holes i.castSucc (Fin.last (m + 1)) (lastNe i) j.castSucc direct
      simp [h₁, h₂]
    · have h₁ := holes (Fin.last (m + 1)) i'.castSucc (Ne.symm (lastNe i')) j.castSucc redir
      have h₂ := holes i.castSucc i'.castSucc ne (Fin.last m) atLast
      simp [h₁, h₂]

/-! ### Syntactic reduction and refutation -/

section Cook

variable {I : Set (PropForm n)} {s : List (PropForm n)}

private theorem cook_keep {a : PropForm n} (ha : a ∈ s) : Emit (I := I) s a 0 :=
  fun t sub ht => ⟨t, ht, (fun _ h => h), sub ha, by simp⟩

private theorem cook_batch {α : Type} (L : List α) (f : α → PropForm n) (c : ℕ)
    (each : ∀ x ∈ L, Emit (I := I) s (f x) c) (hs : FregeTrace I s) :
    ∃ t, FregeTrace I t ∧ s ⊆ t ∧ (∀ x ∈ L, f x ∈ t) ∧
      t.length ≤ s.length + c * L.length := by
  induction L with
  | nil => exact ⟨s, hs, (fun _ h => h), by simp, by simp⟩
  | cons x L ih =>
    obtain ⟨t, ht, sub, covers, htlen⟩ :=
      ih (fun y hy => each y (List.mem_cons_of_mem _ hy))
    obtain ⟨u, hu, sub', hx, hulen⟩ := each x List.mem_cons_self t sub ht
    refine ⟨u, hu, (fun _ h => sub' (sub h)), ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact sub' (covers _ hy)
    · simp only [List.length_cons, Nat.mul_succ]
      omega

private theorem cook_access (L : List (PropForm n)) (b : PropForm n)
    (h : (.imp (disjoin L) b : PropForm n) ∈ s) (hs : FregeTrace I s) :
    ∃ t, FregeTrace I t ∧ s ⊆ t ∧ (∀ a ∈ L, PropForm.imp a b ∈ t) ∧
      t.length ≤ s.length + 4 * L.length := by
  induction L generalizing s with
  | nil => exact ⟨s, hs, (fun _ h => h), by simp, by simp⟩
  | cons a L ih =>
    have left := (emit_rule (I := I) (s := s) (.schema (.orLeft a (disjoin L)))).one
      (fun _ sub he => FregeRule.compose he (sub h))
    obtain ⟨t, ht, sub, ha, htlen⟩ := left s (fun _ h => h) hs
    have right := (emit_rule (I := I) (s := t) (.schema (.orRight a (disjoin L)))).one
      (fun _ sub' he => FregeRule.compose he (sub' (sub h)))
    obtain ⟨u, hu, sub', htail, hulen⟩ := right t (fun _ h => h) ht
    obtain ⟨v, hv, sub'', hall, hvlen⟩ := ih htail hu
    refine ⟨v, hv, (fun _ h => sub'' (sub' (sub h))), ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact sub'' (sub' ha)
      · exact hall _ hx
    · simp only [List.length_cons, Nat.mul_succ]
      omega

private theorem cook_disjoin_subset (A B : List (PropForm n)) (sub : A ⊆ B) :
    Emit (I := I) s (.imp (disjoin A) (disjoin B)) (A.length + 4 * B.length + 2) := by
  intro t _ ht
  obtain ⟨u, hu, htu, hb, hulen⟩ := emit_rule
    (.schema (.id (disjoin B))) t (fun _ h => h) ht
  obtain ⟨v, hv, huv, access, hvlen⟩ := cook_access B (disjoin B) hb hu
  obtain ⟨w, hw, hvw, ha, hwlen⟩ :=
    emit_imp_disjoin (I := I) (s := v) A (disjoin B) 0
      (fun a ha => cook_keep (access a (sub ha))) v (fun _ h => h) hv
  refine ⟨w, hw, (fun _ h => hvw (huv (htu h))), ha, ?_⟩
  simp only [Nat.zero_add, one_mul] at hwlen
  omega

/-- A change of disjunction order uses linear many lines, by sharing the
implications from suffix disjunctions to the target. -/
theorem frege_disjoin_of_subset {I : Set (PropForm n)} {s : List (PropForm n)}
    (hs : FregeTrace I s) {A B : List (PropForm n)} (sub : A ⊆ B) :
    ∃ t, FregeTrace I t ∧ s ⊆ t ∧ PropForm.imp (disjoin A) (disjoin B) ∈ t ∧
      t.length ≤ s.length + A.length + 4 * B.length + 2 := by
  simpa [Nat.add_assoc] using cook_disjoin_subset A B sub s (fun _ h => h) hs

/-- A Hilbert derivation tree is used only for the fixed local inferences.
The list proofs share intermediate lines explicitly. -/
private inductive CookHilbert (Γ : List (PropForm n)) : PropForm n → ℕ → Prop
  | hyp {a : PropForm n} : a ∈ Γ → CookHilbert Γ a 1
  | ax {a : PropForm n} : FregeSchema a → CookHilbert Γ a 1
  | mp {a b : PropForm n} {i j : ℕ} :
      CookHilbert Γ a i → CookHilbert Γ (.imp a b) j → CookHilbert Γ b (i + j + 1)
  | budget {a : PropForm n} {i j : ℕ} :
      CookHilbert Γ a i → i ≤ j → CookHilbert Γ a j

private theorem CookHilbert.deduct {Γ : List (PropForm n)} {a b : PropForm n} {c : ℕ}
    (d : CookHilbert (a :: Γ) b c) : CookHilbert Γ (.imp a b) (3 * c) := by
  induction d with
  | hyp h =>
    rcases List.mem_cons.mp h with rfl | h
    · exact (CookHilbert.ax (Γ := Γ) (.id _)).budget (by omega)
    · exact .mp (.hyp h) (.ax (.K _ _))
  | ax h => exact .mp (.ax h) (.ax (.K _ _))
  | mp _ _ hi hj =>
    exact (CookHilbert.mp hi (.mp hj (.ax (.S _ _ _)))).budget (by omega)
  | budget _ h ih => exact ih.budget (by omega)

private theorem CookHilbert.emit {Γ : List (PropForm n)} {a : PropForm n} {c : ℕ}
    (d : CookHilbert Γ a c) (hΓ : Γ ⊆ s) : Emit (I := I) s a c := by
  induction d with
  | hyp h => exact (cook_keep (hΓ h)).budget (by decide)
  | ax h => exact emit_rule (.schema h)
  | mp _ _ ih jh => exact ih.two jh (fun _ _ => FregeRule.mp)
  | budget _ h ih => exact ih.budget h

private theorem cook_or_intro {Γ : List (PropForm n)} {a b : PropForm n} {c : ℕ}
    (h : CookHilbert Γ a c) : CookHilbert Γ (.or a b) (c + 2) :=
  .mp h (.ax (.orLeft _ _))

private theorem cook_or_intro_right {Γ : List (PropForm n)} {a b : PropForm n} {c : ℕ}
    (h : CookHilbert Γ b c) : CookHilbert Γ (.or a b) (c + 2) :=
  .mp h (.ax (.orRight _ _))

private theorem cook_cases {Γ : List (PropForm n)} {a b c : PropForm n} {i j k : ℕ}
    (h : CookHilbert Γ (.or a b) i) (l : CookHilbert (a :: Γ) c j)
    (r : CookHilbert (b :: Γ) c k) : CookHilbert Γ c (i + (3 * k + (3 * j + 2) + 1) + 1) :=
  .mp h (.mp r.deduct (.mp l.deduct (.ax (.orElim _ _ _))))

private theorem cook_and_left {Γ : List (PropForm n)} {a b : PropForm n} {i : ℕ}
    (h : CookHilbert Γ (.and a b) i) : CookHilbert Γ a (i + 2) :=
  .mp h (.ax (.andLeft _ _))

private theorem cook_and_right {Γ : List (PropForm n)} {a b : PropForm n} {i : ℕ}
    (h : CookHilbert Γ (.and a b) i) : CookHilbert Γ b (i + 2) :=
  .mp h (.ax (.andRight _ _))

private theorem cook_and_intro {Γ : List (PropForm n)} {a b : PropForm n} {i j : ℕ}
    (h : CookHilbert Γ a i) (g : CookHilbert Γ b j) :
    CookHilbert Γ (.and a b) (j + (i + 2) + 1) :=
  .mp g (.mp h (.ax (.andIntro _ _)))

private theorem cook_explode {Γ : List (PropForm n)} {a : PropForm n} {i : ℕ}
    (h : CookHilbert Γ .bot i) : CookHilbert Γ a (i + 2) :=
  .mp h (.ax (.explosion _))

local macro "cook_member" : tactic => `(tactic| (simp (config := { zetaDelta := true }) only [List.mem_cons, List.not_mem_nil]; tauto))
local macro "cook_hyp " a:term:max : term => `(CookHilbert.hyp (a := $a) (by cook_member))

private theorem cook_row_direct {a b c q T : PropForm n}
    (hq : PropForm.iffForm q (.or a (.and b c)) ∈ s) (hT : PropForm.imp q T ∈ s) :
    Emit (I := I) s (.imp a T) 40 := by
  have d : CookHilbert [a, PropForm.iffForm q (.or a (.and b c)), .imp q T] T _ :=
    .mp (.mp (cook_or_intro (cook_hyp a)) (cook_and_right (cook_hyp (PropForm.iffForm q (.or a (.and b c)))))) (cook_hyp (PropForm.imp q T))
  exact (d.deduct.emit (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption)).budget (by decide)

private theorem cook_row_redirect {a b c q T : PropForm n}
    (hq : PropForm.iffForm q (.or a (.and b c)) ∈ s) (hT : PropForm.imp q T ∈ s) :
    Emit (I := I) s (.imp c (.imp b T)) 130 := by
  have d : CookHilbert [b, c, PropForm.iffForm q (.or a (.and b c)), .imp q T] T _ :=
    .mp (.mp (cook_or_intro_right (cook_and_intro (cook_hyp b) (cook_hyp c)))
      (cook_and_right (cook_hyp (PropForm.iffForm q (.or a (.and b c)))))) (cook_hyp (PropForm.imp q T))
  exact (d.deduct.deduct.emit (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption)).budget (by decide)

private theorem cook_row_last {b d T : PropForm n}
    (h : PropForm.or b.neg d.neg ∈ s) :
    Emit (I := I) s (.imp d (.imp b T)) 330 := by
  have d' : CookHilbert [b, d, .or b.neg d.neg] T _ :=
    cook_cases (cook_hyp (PropForm.or b.neg d.neg))
      (cook_explode (.mp (cook_hyp b) (cook_hyp b.neg)))
      (cook_explode (.mp (cook_hyp d) (cook_hyp d.neg)))
  exact (d'.deduct.deduct.emit (by simpa using h)).budget (by decide)

private theorem cook_conflict {Γ : List (PropForm n)} {a b : PropForm n} {i j k : ℕ}
    (ha : CookHilbert Γ a i) (hb : CookHilbert Γ b j)
    (h : CookHilbert Γ (.or a.neg b.neg) k) :
    CookHilbert Γ .bot (k + (3 * (j + 2) + (3 * (i + 2) + 2) + 1) + 1) := by
  have lift {x y : PropForm n} {r : ℕ} (d : CookHilbert Γ x r) :
      CookHilbert (y :: Γ) x r := by
    induction d with
    | hyp hx => exact .hyp (List.mem_cons_of_mem _ hx)
    | ax h => exact .ax h
    | mp _ _ il ir => exact .mp il ir
    | budget _ h ih => exact ih.budget h
  exact cook_cases h (.mp (lift ha) (.hyp List.mem_cons_self))
    (.mp (lift hb) (.hyp List.mem_cons_self))

private theorem cook_hole_local {a b c d e q r : PropForm n}
    (hh₁ : PropForm.or a.neg d.neg ∈ s) (hh₂ : PropForm.or a.neg c.neg ∈ s)
    (hh₃ : PropForm.or c.neg d.neg ∈ s) (hh₄ : PropForm.or b.neg e.neg ∈ s)
    (hq : PropForm.iffForm q (.or a (.and b c)) ∈ s)
    (hr : PropForm.iffForm r (.or d (.and e c)) ∈ s) :
    Emit (I := I) s (.or q.neg r.neg) 11000 := by
  let E := q.iffForm (.or a (.and b c))
  let F := r.iffForm (.or d (.and e c))
  let H₁ := PropForm.or a.neg d.neg
  let H₂ := PropForm.or a.neg c.neg
  let H₃ := PropForm.or c.neg d.neg
  let H₄ := PropForm.or b.neg e.neg
  let T := PropForm.or q.neg r.neg
  let Γ := [H₁, H₂, H₃, H₄, E, F]
  have d₀ : CookHilbert (r :: q :: Γ) .bot _ :=
    cook_cases (.mp (cook_hyp q) (cook_and_left (cook_hyp E)))
      (cook_cases (.mp (cook_hyp r) (cook_and_left (cook_hyp F)))
        (cook_conflict (cook_hyp a) (cook_hyp d) (cook_hyp H₁))
        (cook_conflict (cook_hyp a)
          (cook_and_right (cook_hyp (PropForm.and e c))) (cook_hyp H₂)))
      (cook_cases (.mp (cook_hyp r) (cook_and_left (cook_hyp F)))
        (cook_conflict (cook_and_right (cook_hyp (PropForm.and b c)))
          (cook_hyp d) (cook_hyp H₃))
        (cook_conflict (cook_and_left (cook_hyp (PropForm.and b c)))
          (cook_and_left (cook_hyp (PropForm.and e c))) (cook_hyp H₄)))
  have close : Emit (I := I) s (.imp q r.neg) _ :=
    d₀.deduct.deduct.emit (by
      intro x hx
      simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
  intro t sub ht
  obtain ⟨u, hu, htu, h, hulen⟩ := close t sub ht
  let U := PropForm.imp q r.neg
  have h₁ : CookHilbert (T.neg :: [U]) q _ :=
    .mp ((CookHilbert.mp (cook_or_intro (cook_hyp q.neg)) (cook_hyp T.neg)).deduct)
      (.ax (.dne q))
  have h₂ : CookHilbert (T.neg :: [U]) r _ :=
    .mp ((CookHilbert.mp (cook_or_intro_right (cook_hyp r.neg)) (cook_hyp T.neg)).deduct)
      (.ax (.dne r))
  have finish : CookHilbert [U] T _ :=
    .mp ((CookHilbert.mp h₂ (.mp h₁ (cook_hyp U))).deduct) (.ax (.dne T))
  obtain ⟨v, hv, huv, he, hvlen⟩ := finish.emit (I := I) (s := u)
    (by simpa [U] using h) u (fun _ hx => hx) hu
  exact ⟨v, hv, fun _ hx => huv (htu hx), he, by omega⟩

private theorem cook_then {a b : PropForm n} {i j : ℕ} (e : Emit (I := I) s a i)
    (f : ∀ t, s ⊆ t → a ∈ t → Emit (I := I) t b j) : Emit (I := I) s b (i + j) := by
  intro t sub ht
  obtain ⟨u, hu, htu, ha, hulen⟩ := e t sub ht
  obtain ⟨v, hv, huv, hb, hvlen⟩ := f u (fun _ h => htu (sub h)) ha u (fun _ h => h) hu
  exact ⟨v, hv, fun _ h => huv (htu h), hb, by omega⟩

private theorem cook_rename_disjoin {N : ℕ} (f : Fin n → Fin N) (L : List (PropForm n)) :
    (disjoin L).rename f = disjoin (L.map (PropForm.rename f)) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    change PropForm.or (a.rename f) ((disjoin L).rename f) = PropForm.or (a.rename f) (disjoin (L.map _))
    rw [ih]

private noncomputable def cook_lits {N : ℕ} (f : Fin n → Fin N) (C : Clause n) :
    List (PropForm N) := C.toList.map (fun l => (litForm l).rename f)

private theorem cook_clause {N : ℕ} (f : Fin n → Fin N) (C : Clause n) :
    (clauseForm C).rename f = disjoin (cook_lits f C) := by
  rw [clauseForm, cook_rename_disjoin, List.map_map]
  rfl

private theorem cook_lits_length {N : ℕ} (f : Fin n → Fin N) (C : Clause n) :
    (cook_lits f C).length = C.card := by simp [cook_lits]

private abbrev cook_var {m N : ℕ} (f : Fin ((m + 1) * m) → Fin N)
    (i : Fin (m + 1)) (j : Fin m) : PropForm N := .var (f (finProdFinEquiv (i,j)))

private theorem cook_row_mem {m N : ℕ} (f : Fin ((m + 1) * m) → Fin N)
    (i : Fin (m + 1)) (a : PropForm N) :
    a ∈ cook_lits f (phpPigeon i) ↔ ∃ j : Fin m, cook_var f i j = a := by
  simp only [cook_lits, List.mem_map, Finset.mem_toList, phpPigeon, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨_, ⟨j, rfl⟩, rfl⟩

private theorem cook_row_length {m N : ℕ} (f : Fin ((m + 1) * m) → Fin N)
    (i : Fin (m + 1)) : (cook_lits f (phpPigeon i)).length ≤ m := by
  rw [cook_lits_length, phpPigeon]
  exact Finset.card_image_le.trans (by simp)

private theorem cook_hole_mem {m N : ℕ} (f : Fin ((m + 1) * m) → Fin N)
    (i i' : Fin (m + 1)) (j : Fin m) (a : PropForm N) :
    a ∈ cook_lits f (phpHole i i' j) ↔ a = (cook_var f i j).neg ∨ a = (cook_var f i' j).neg := by
  simp only [cook_lits, List.mem_map, Finset.mem_toList, phpHole, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨_, rfl | rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨_, Or.inl rfl, rfl⟩
    · exact ⟨_, Or.inr rfl, rfl⟩

private theorem cook_hole_length {m N : ℕ} (f : Fin ((m + 1) * m) → Fin N)
    (i i' : Fin (m + 1)) (j : Fin m) : (cook_lits f (phpHole i i' j)).length ≤ 2 := by
  rw [cook_lits_length, phpHole]
  exact (Finset.card_insert_le ..).trans (by simp)

private theorem cook_hole_read {L : List (PropForm n)} {a b : PropForm n}
    (hL : L.length ≤ 2) (hm : ∀ x ∈ L, x = a ∨ x = b)
    (e : Emit (I := I) s (disjoin L) 1) : Emit (I := I) s (.or a b) 7 := by
  have h := emit_imp_disjoin (I := I) (s := s) L (.or a b) 1 (fun x hx => by
    rcases hm x hx with he | he
    all_goals subst x
    · exact emit_rule (.schema (.orLeft a b))
    · exact emit_rule (.schema (.orRight a b)))
  exact (e.two h (fun _ _ => FregeRule.mp)).budget (by omega)

private theorem cook_hole_write {L : List (PropForm n)} {a b : PropForm n}
    (hL : L.length ≤ 2) (ha : a ∈ L) (hb : b ∈ L)
    {c : ℕ} (e : Emit (I := I) s (.or a b) c) :
    Emit (I := I) s (disjoin L) (c + 12) := by
  have h := (emit_mem_disjoin (I := I) (s := s) ha).two
    (emit_mem_disjoin hb) (fun _ _ => FregeRule.casesOr)
  exact (e.two h (fun _ _ => FregeRule.mp)).budget (by omega)

private theorem cook_pigeon_input {m : ℕ} (i : Fin (m + 1)) :
    clauseForm (phpPigeon i) ∈ cnfForm (PHP m) :=
  ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)), rfl⟩

private theorem cook_hole_input {m : ℕ} {i i' : Fin (m + 1)} (h : i ≠ i') (j : Fin m) :
    clauseForm (phpHole i i' j) ∈ cnfForm (PHP m) :=
  ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _
    (Finset.mem_filter.mpr ⟨Finset.mem_univ (i,i',j), h⟩)), rfl⟩

private theorem cook_stage_row {m : ℕ}
    (f : Fin ((m + 2) * (m + 1)) → Fin n) (g : Fin ((m + 1) * m) → Fin n)
    (old : ∀ a ∈ cnfForm (PHP (m + 1)), (a.rename f) ∈ I)
    (eqs : ∀ (i : Fin (m + 1)) (j : Fin m),
      PropForm.iffForm (cook_var g i j) (.or (cook_var f i.castSucc j.castSucc)
        (.and (cook_var f i.castSucc (Fin.last m))
          (cook_var f (Fin.last (m + 1)) j.castSucc))) ∈ I)
    (i : Fin (m + 1)) :
    Emit (I := I) s ((clauseForm (phpPigeon i)).rename g) (500 * (m + 1)) := by
  rw [cook_clause]
  let L := cook_lits g (phpPigeon i)
  let T := disjoin L
  let b := cook_var f i.castSucc (Fin.last m)
  let d := cook_var f (Fin.last (m + 1)) (Fin.last m)
  let A := cook_lits f (phpPigeon i.castSucc)
  let B := cook_lits f (phpPigeon (Fin.last (m + 1)))
  have readRow (z : Fin (m + 2)) :
      Emit (I := I) s (disjoin (cook_lits f (phpPigeon z))) 1 := by
    rw [← cook_clause]
    exact emit_rule (.input (old _ (cook_pigeon_input z)))
  have readHole : Emit (I := I) s (.or b.neg d.neg) 7 := by
    apply cook_hole_read (cook_hole_length f i.castSucc (Fin.last (m + 1)) (Fin.last m))
    · exact fun x hx => (cook_hole_mem f _ _ _ x).mp hx
    · rw [← cook_clause]
      exact emit_rule (.input (old _ (cook_hole_input (Fin.castSucc_ne_last i) (Fin.last m))))
  intro t sub ht
  obtain ⟨t₁, ht₁, h01, hA, l₁⟩ := readRow i.castSucc t sub ht
  obtain ⟨t₂, ht₂, h12, hB, l₂⟩ := readRow (Fin.last (m + 1)) t₁ (fun _ h => h01 (sub h)) ht₁
  obtain ⟨t₃, ht₃, h23, hhole, l₃⟩ := readHole t₂ (fun _ h => h12 (h01 (sub h))) ht₂
  obtain ⟨t₄, ht₄, h34, hT, l₄⟩ :=
    emit_rule (.schema (.id T)) t₃ (fun _ h => h) ht₃
  obtain ⟨t₅, ht₅, h45, access, l₅⟩ := cook_access L T hT ht₄
  have aq (j : Fin m) := access _ ((cook_row_mem g i _).mpr ⟨j, rfl⟩)
  have redirect (x : PropForm n) (hx : x ∈ B) :
      Emit (I := I) t₅ (.imp x (.imp b T)) 330 := by
    obtain ⟨j, rfl⟩ := (cook_row_mem f _ _).mp hx
    refine Fin.lastCases ?_ (fun k => ?_) j
    · exact cook_row_last (h45 (h34 hhole))
    · exact (cook_then (emit_rule (.input (eqs i k))) (fun _ sub h =>
        cook_row_redirect h (sub (aq k)))).budget (by decide)
  obtain ⟨t₆, ht₆, h56, hb, l₆⟩ :=
    (emit_imp_disjoin (I := I) (s := t₅) B (.imp b T) 330 redirect).one
      (fun _ sub h => FregeRule.mp (sub (h45 (h34 (h23 hB)))) h) t₅ (fun _ h => h) ht₅
  have direct (x : PropForm n) (hx : x ∈ A) :
      Emit (I := I) t₆ (.imp x T) 41 := by
    obtain ⟨j, rfl⟩ := (cook_row_mem f _ _).mp hx
    refine Fin.lastCases ?_ (fun k => ?_) j
    · exact (cook_keep hb).budget (by decide)
    · exact cook_then (emit_rule (.input (eqs i k))) (fun _ sub h =>
        cook_row_direct h (sub (h56 (aq k))))
  obtain ⟨t₇, ht₇, h67, hdone, l₇⟩ :=
    (emit_imp_disjoin (I := I) (s := t₆) A T 41 direct).one
      (fun _ sub h => FregeRule.mp (sub (h56 (h45 (h34 (h23 (h12 hA)))))) h)
      t₆ (fun _ h => h) ht₆
  have hL := cook_row_length g i
  have hAl := cook_row_length f i.castSucc
  have hBl := cook_row_length f (Fin.last (m + 1))
  exact ⟨t₇, ht₇, fun _ h => h67 (h56 (h45 (h34 (h23 (h12 (h01 h)))))), hdone, by
    change L.length ≤ m at hL
    change A.length ≤ m + 1 at hAl
    change B.length ≤ m + 1 at hBl
    omega⟩

private theorem cook_stage_hole {m : ℕ}
    (f : Fin ((m + 2) * (m + 1)) → Fin n) (g : Fin ((m + 1) * m) → Fin n)
    (old : ∀ a ∈ cnfForm (PHP (m + 1)), (a.rename f) ∈ I)
    (eqs : ∀ (i : Fin (m + 1)) (j : Fin m),
      PropForm.iffForm (cook_var g i j) (.or (cook_var f i.castSucc j.castSucc)
        (.and (cook_var f i.castSucc (Fin.last m))
          (cook_var f (Fin.last (m + 1)) j.castSucc))) ∈ I)
    {i i' : Fin (m + 1)} (h : i ≠ i') (j : Fin m) :
    Emit (I := I) s ((clauseForm (phpHole i i' j)).rename g) 11042 := by
  let k := j.castSucc
  have hn : i.castSucc ≠ i'.castSucc := fun he => h (Fin.castSucc_injective _ he)
  have readHole {u v : Fin (m + 2)} (ne : u ≠ v) (l : Fin (m + 1))
      (t : List (PropForm n)) :
      Emit (I := I) t (.or (cook_var f u l).neg (cook_var f v l).neg) 7 := by
    apply cook_hole_read (cook_hole_length f u v l)
    · exact fun x hx => (cook_hole_mem f u v l x).mp hx
    · rw [← cook_clause]
      exact emit_rule (.input (old _ (cook_hole_input ne l)))
  rw [cook_clause]
  apply cook_hole_write (cook_hole_length g i i' j)
    ((cook_hole_mem g i i' j _).mpr (Or.inl rfl))
    ((cook_hole_mem g i i' j _).mpr (Or.inr rfl))
  refine cook_then (j := 11023) (readHole hn k _) (fun t₁ _ h₁ => ?_)
  refine cook_then (j := 11016) (readHole (Fin.castSucc_ne_last i) k _) (fun t₂ s₁ h₂ => ?_)
  refine cook_then (j := 11009) (readHole (Ne.symm (Fin.castSucc_ne_last i')) k _) (fun t₃ s₂ h₃ => ?_)
  refine cook_then (j := 11002) (readHole hn (Fin.last m) _) (fun t₄ s₃ h₄ => ?_)
  refine cook_then (j := 11001) (emit_rule (.input (eqs i j))) (fun t₅ s₄ h₅ => ?_)
  refine cook_then (j := 11000) (emit_rule (.input (eqs i' j))) (fun _ s₅ h₆ => ?_)
  exact cook_hole_local (s₅ (s₄ (s₃ (s₂ (s₁ h₁))))) (s₅ (s₄ (s₃ (s₂ h₂))))
    (s₅ (s₄ (s₃ h₃))) (s₅ (s₄ h₄)) (s₅ h₅) h₆

private abbrev cook_matrix (m : ℕ) := (m + 1) * m

private def cookRhs (m : ℕ) (v : Fin (cook_matrix m)) : PropForm (cook_matrix (m + 1)) :=
  let (i,j) := finProdFinEquiv.symm v
  .or (cook_var id i.castSucc j.castSucc)
    (.and (cook_var id i.castSucc (Fin.last m))
      (cook_var id (Fin.last (m + 1)) j.castSucc))

/-- Define one fresh variable for each entry of the reduced matrix. -/
@[no_expose] def cookPhpExtension (m : ℕ) : Extension ((m + 2) * (m + 1)) ((m + 1) * m) :=
  fun v => (cookRhs m v).rename (Fin.castLE (Nat.le_add_right _ _))

/-- Include a block of fresh variables immediately after the original variables. -/
abbrev cookPhpShift (n t : ℕ) (v : Fin t) : Fin (n + t) := ⟨n + v.val, by omega⟩

private theorem cook_rename_comp {N K : ℕ} (a : PropForm n) (f : Fin n → Fin N)
    (g : Fin N → Fin K) : (a.rename f).rename g = a.rename (g ∘ f) := by
  induction a <;> simp_all [PropForm.rename, Function.comp_def]

private theorem cook_rename_iff {N : ℕ} (a b : PropForm n) (f : Fin n → Fin N) :
    (a.iffForm b).rename f = (a.rename f).iffForm (b.rename f) := rfl

private theorem cook_step_eqs (m : ℕ) (i : Fin (m + 1)) (j : Fin m) :
    (cookPhpExtension m).equation (finProdFinEquiv (i,j)) =
    PropForm.iffForm (cook_var (cookPhpShift (cook_matrix (m + 1)) (cook_matrix m)) i j)
      (.or (cook_var (Fin.castLE (Nat.le_add_right _ (cook_matrix m))) i.castSucc j.castSucc)
        (.and (cook_var (Fin.castLE (Nat.le_add_right _ (cook_matrix m))) i.castSucc (Fin.last m))
          (cook_var (Fin.castLE (Nat.le_add_right _ (cook_matrix m))) (Fin.last (m + 1)) j.castSucc))) := by
  unfold Extension.equation cookPhpExtension cookPhpShift
  rw [cook_rename_comp]
  unfold cookRhs
  rw [Equiv.symm_apply_apply]
  rfl

/-- Cook's elimination derives all clauses of the reduced pigeonhole instance.
The total counts the Frege lines after the extension prelude. -/
theorem cook_php_ef_step (m : ℕ) :
    ∃ s, FregeTrace (efInputs (cnfForm (PHP (m + 1))) (cookPhpExtension m)) s ∧
      (∀ a ∈ cnfForm (PHP m),
        a.rename (cookPhpShift ((m + 2) * (m + 1)) ((m + 1) * m)) ∈ s) ∧
      s.length ≤ 500 * (m + 1) ^ 2 + 11042 * ((m + 1) ^ 2 * m) := by
  classical
  let I := efInputs (cnfForm (PHP (m + 1))) (cookPhpExtension m)
  let f := Fin.castLE (Nat.le_add_right (cook_matrix (m + 1)) (cook_matrix m))
  let g := cookPhpShift (cook_matrix (m + 1)) (cook_matrix m)
  have old : ∀ a ∈ cnfForm (PHP (m + 1)), (a.rename f) ∈ I :=
    fun a ha => Or.inl ⟨a, ha, rfl⟩
  have eqs (i : Fin (m + 1)) (j : Fin m) :
      PropForm.iffForm (cook_var g i j) (.or (cook_var f i.castSucc j.castSucc)
        (.and (cook_var f i.castSucc (Fin.last m))
          (cook_var f (Fin.last (m + 1)) j.castSucc))) ∈ I :=
    Or.inr ⟨finProdFinEquiv (i,j), cook_step_eqs m i j⟩
  let rows := (Finset.univ : Finset (Fin (m + 1))).toList
  let triples := (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1) × Fin m)).filter
    fun x => x.1 ≠ x.2.1
  obtain ⟨s, hs, _, hrows, hslen⟩ := cook_batch rows
    (fun i => (clauseForm (phpPigeon i)).rename g) (500 * (m + 1))
    (fun i _ => cook_stage_row f g old eqs i) (FregeTrace.nil (I := I))
  obtain ⟨t, ht, sub, hholes, htlen⟩ := cook_batch triples.toList
    (fun x => (clauseForm (phpHole x.1 x.2.1 x.2.2)).rename g) 11042
    (fun x hx => cook_stage_hole f g old eqs
      (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2 x.2.2) hs
  refine ⟨t, ht, ?_, ?_⟩
  · rintro a ⟨C, hC, rfl⟩
    rcases Finset.mem_union.mp hC with h | h
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact sub (hrows i (by simp [rows]))
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
      exact hholes x (Finset.mem_toList.mpr hx)
  · have hr : rows.length = m + 1 := by simp [rows]
    have hh : triples.toList.length ≤ (m + 1) ^ 2 * m := by
      rw [Finset.length_toList]
      refine (Finset.card_filter_le ..).trans ?_
      simp [Fintype.card_prod, pow_two, Nat.mul_assoc]
    rw [List.length_nil, Nat.zero_add, hr, Nat.mul_assoc, ← pow_two] at hslen
    exact htlen.trans (Nat.add_le_add hslen (Nat.mul_le_mul_left _ hh))

/-- The empty row is the one-line refutation of the zero-hole instance. -/
theorem php_zero_frege : ∃ p : FregeProof (cnfForm (PHP 0)), p.size = 1 := by
  have h := cook_pigeon_input (0 : Fin (0 + 1))
  have he : phpPigeon (0 : Fin (0 + 1)) = ∅ := by
    ext l
    simp [phpPigeon]
  rw [he] at h
  exact ⟨⟨[.bot], .cons .nil (.input (by simpa [clauseForm, disjoin] using h)), rfl⟩, rfl⟩

private theorem cook_rename_schema {N : ℕ} (f : Fin n → Fin N)
    {a : PropForm n} (h : FregeSchema a) : FregeSchema (a.rename f) := by
  cases h with
  | id _ => exact .id _
  | K _ _ => exact .K _ _
  | S _ _ _ => exact .S _ _ _
  | dne _ => exact .dne _
  | truth _ => exact .truth _
  | doubleNeg _ => exact .doubleNeg _
  | explosion _ => exact .explosion _
  | andLeft _ _ => exact .andLeft _ _
  | andRight _ _ => exact .andRight _ _
  | andIntro _ _ => exact .andIntro _ _
  | orLeft _ _ => exact .orLeft _ _
  | orRight _ _ => exact .orRight _ _
  | orElim _ _ _ => exact .orElim _ _ _

private theorem cook_replay {N : ℕ} (f : Fin n → Fin N)
    {J : Set (PropForm N)} {t : List (PropForm N)}
    (hs : FregeTrace I s) (ht : FregeTrace J t)
    (hi : ∀ b ∈ I, b.rename f ∈ J ∨ b.rename f ∈ t) :
    ∃ u, FregeTrace J u ∧ t ⊆ u ∧ (∀ b ∈ s, b.rename f ∈ u) ∧
      u.length ≤ t.length + s.length := by
  induction hs with
  | nil => exact ⟨t, ht, fun _ h => h, by simp, by simp⟩
  | @cons s a _ r ih =>
    obtain ⟨u, hu, sub, derived, hulen⟩ := ih
    have add (rule : FregeRule J u (a.rename f)) :
        ∃ v, FregeTrace J v ∧ t ⊆ v ∧ (∀ b ∈ a :: s, b.rename f ∈ v) ∧
          v.length ≤ t.length + (a :: s).length := by
      refine ⟨a.rename f :: u, .cons hu rule, fun _ h => List.mem_cons_of_mem _ (sub h), ?_, ?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (derived _ hb)
      · simp only [List.length_cons]
        omega
    cases r with
    | input h =>
      rcases hi _ h with j | j
      · exact add (.input j)
      · refine ⟨u, hu, sub, ?_, by simp only [List.length_cons]; omega⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact sub j
        · exact derived _ hb
    | schema h =>
      exact add (.schema (cook_rename_schema f h))
    | mp h j => exact add (.mp (derived _ h) (derived _ j))
    | compose h j => exact add (.compose (derived _ h) (derived _ j))
    | casesOr h j => exact add (.casesOr (derived _ h) (derived _ j))
    | resolveOr h j h₁ h₂ => exact add (.resolveOr (derived _ h) (derived _ j) (derived _ h₁) (derived _ h₂))
    | pairConsequents h j => exact add (.pairConsequents (derived _ h) (derived _ j))
    | clash h j => exact add (.clash (derived _ h) (derived _ j))
    | combineOr h j h₁ h₂ h₃ =>
      exact add (.combineOr (derived _ h) (derived _ j) (derived _ h₁) (derived _ h₂) (derived _ h₃))

private def cook_widen (n t u : ℕ) : Fin (n + t) → Fin (n + (t + u)) :=
  Fin.castLE (by omega)

private def cook_append {t u : ℕ} (E : Extension n t) (D : Extension t u) :
    Extension n (t + u) := fun i =>
  if h : i.val < t then E ⟨i.val, h⟩ else
    let j : Fin u := ⟨i.val - t, by omega⟩
    (D j).rename fun v => ⟨n + v.val, by
      have hv : v.val < t + (i.val - t) := v.isLt
      omega⟩

private theorem cook_append_left {t u : ℕ} (E : Extension n t) (D : Extension t u) (i : Fin t) :
    (cook_append E D).equation (Fin.castLE (Nat.le_add_right t u) i) =
      (E.equation i).rename (cook_widen n t u) := by
  unfold Extension.equation
  rw [cook_rename_iff]
  simp only [cook_append, Fin.val_castLE, i.isLt, dite_true, cook_rename_comp]
  rfl

private theorem cook_append_right {t u : ℕ} (E : Extension n t) (D : Extension t u) (j : Fin u) :
    (cook_append E D).equation (cookPhpShift t u j) =
      (D.equation j).rename (cookPhpShift n (t + u)) := by
  unfold Extension.equation
  rw [cook_rename_iff]
  have h : ¬ t + j.val < t := by omega
  simp only [cook_append, cookPhpShift, Fin.val_mk, cook_rename_comp]
  rw [dite_eq_right h]
  simp only [cook_rename_comp]
  let lift (k : Fin u) : PropForm (n + (t + u)) :=
    (D k).rename (cookPhpShift n (t + u) ∘ Fin.castLE (by omega))
  have hj : (⟨t + j.val - t, by omega⟩ : Fin u) = j := Fin.ext (by simp)
  exact congrArg (PropForm.iffForm (.var (cookPhpShift n (t + u) (cookPhpShift t u j))))
    (congrArg lift hj)

private theorem cook_lift_inputs {t u : ℕ} (E : Extension n t) (D : Extension t u)
    {a : PropForm (n + t)} (h : a ∈ efInputs I E) :
    a.rename (cook_widen n t u) ∈ efInputs I (cook_append E D) := by
  rcases h with ⟨b, hb, rfl⟩ | ⟨j, rfl⟩
  · exact Or.inl ⟨b, hb, by
      rw [cook_rename_comp]
      rfl⟩
  · exact Or.inr ⟨_, cook_append_left E D j⟩

private theorem cook_poly_succ (m : ℕ) :
    (m + 1) * m + (500 * (m + 1) ^ 2 + 11042 * ((m + 1) ^ 2 * m)) + 2 +
        12000 * (m + 1) ^ 4 ≤ 12000 * (m + 1 + 1) ^ 4 := by
  have h : 12000 * (m + 1 + 1) ^ 4 =
      ((m + 1) * m + (500 * (m + 1) ^ 2 + 11042 * ((m + 1) ^ 2 * m)) + 2 +
        12000 * (m + 1) ^ 4) +
      (36958 * m ^ 3 + 193415 * m ^ 2 + 323957 * m + 179498) := by ring
  omega

/-- Count both extension definitions and Frege lines in the iterated reduction. -/
theorem php_ef_poly_size (m : ℕ) :
    ∃ p : EFProof (cnfForm (PHP m)), p.size ≤ 12000 * (m + 1) ^ 4 := by
  induction m with
  | zero =>
    obtain ⟨p, hp⟩ := php_zero_frege
    obtain ⟨q, hq⟩ := fregeProof_to_efProof p
    exact ⟨q, by rw [hq, hp]; decide⟩
  | succ m ih =>
    let N := cook_matrix (m + 1)
    let T := cook_matrix m
    let E := cookPhpExtension m
    obtain ⟨p, hp⟩ := ih
    let D := p.extension
    let J := efInputs (cnfForm (PHP (m + 1))) (cook_append E D)
    obtain ⟨s, hs, covered, hslen⟩ := cook_php_ef_step m
    obtain ⟨t, ht, _, hcarry, htlen⟩ := cook_replay (cook_widen N T p.fresh)
      hs (FregeTrace.nil (I := J)) (fun _ h => Or.inl (cook_lift_inputs E D h))
    have next (a : PropForm (T + p.fresh)) (ha : a ∈ efInputs (cnfForm (PHP m)) D) :
        a.rename (cookPhpShift N (T + p.fresh)) ∈ J ∨
        a.rename (cookPhpShift N (T + p.fresh)) ∈ t := by
      rcases ha with ⟨b, hb, rfl⟩ | ⟨j, rfl⟩
      · right
        have h := hcarry _ (covered b hb)
        rw [cook_rename_comp] at h ⊢
        exact h
      · exact Or.inl (Or.inr ⟨_, cook_append_right E D j⟩)
    obtain ⟨u, hu, _, hbot, hulen⟩ := cook_replay (cookPhpShift N (T + p.fresh))
      p.proof.valid ht next
    have hb : PropForm.bot ∈ u := hbot _ (mem_of_head p.proof.ends)
    have h₁ := FregeTrace.cons hu (.schema (.id .bot))
    have h₂ := FregeTrace.cons h₁ (.mp (List.mem_cons_of_mem _ hb) List.mem_cons_self)
    refine ⟨⟨T + p.fresh, cook_append E D, ⟨_, h₂, rfl⟩⟩, ?_⟩
    simp only [EFProof.size, FregeProof.size, List.length_cons] at hp ⊢
    have hc := cook_poly_succ m
    simp only [T, cook_matrix]
    simp only [List.length_nil, Nat.zero_add] at htlen
    omega

/-! The published tree lower bound uses exponent `m - 1`. Counting the
resolution node itself and excluding a killed input when one hole remains
gives the following bound for the same tree-size convention. -/

variable {m : ℕ}

private theorem cook_tree_pos {C : Clause n} (t : Tree F C) : 1 ≤ t.treeSize := by
  cases t <;> simp [Tree.treeSize]

private theorem cook_match_insert {M : Finset (Pair m)} (h : Matching M) {i : Fin (m+1)} {j : Fin m}
    (hi : i ∉ rows M) (hj : j ∉ holes M) : Matching (insert (i,j) M) := by
  have new {α : Type} [DecidableEq α] (f : Pair m → α) (hf : Set.InjOn f (M : Set _))
      (hn : f (i,j) ∉ M.image f) : Set.InjOn f (↑(insert (i,j) M) : Set _) := by
    intro a ha b hb he
    simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exact False.elim (hn (he ▸ Finset.mem_image_of_mem f hb))
    · exact False.elim (hn (he ▸ Finset.mem_image_of_mem f ha))
    · exact hf ha hb he
  exact ⟨new _ h.1 hi,new _ h.2 hj⟩

private def cook_forces (M : Finset (Pair m)) (q : Pair m) (b : Bool) : Prop :=
  match b with
  | true => q ∈ M
  | false => ∃ a ∈ M, a ≠ q ∧ (a.1 = q.1 ∨ a.2 = q.2)

private def cook_killed (M : Finset (Pair m)) (C : Clause ((m+1)*m)) :=
  ∀ l ∈ C, cook_forces M (finProdFinEquiv.symm l.1) (!l.2)

private theorem cook_forces_mono {M N : Finset (Pair m)} (sub : M ⊆ N) {q : Pair m} {b : Bool}
    (h : cook_forces M q b) : cook_forces N q b := by
  cases b with
  | true => exact sub h
  | false => obtain ⟨a,ha,he,hr⟩ := h; exact ⟨a,sub ha,he,hr⟩

private theorem cook_input_survives {M : Finset (Pair m)} (hm : Matching M) (hs : M.card < m)
    {C : Clause ((m+1)*m)} (hC : C ∈ PHP m) : ¬ cook_killed M C := by
  intro hf
  rcases Finset.mem_union.mp hC with h | h
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    have row (j : Fin m) : cook_forces M (i,j) false := by
      have e := hf _ (Finset.mem_image_of_mem (fun j : Fin m => (finProdFinEquiv (i,j),true)) (Finset.mem_univ j))
      simpa only [Equiv.symm_apply_apply,Bool.not_true] using e
    by_cases hr : i ∈ rows M
    · obtain ⟨⟨a,j⟩,hj,rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨e,he,ne,hr | hh⟩ := row j
      · exact ne (hm.1 he hj hr)
      · exact ne (hm.2 he hj hh)
    · have free : ∃ j : Fin m, j ∉ holes M := by
        by_contra! hall
        have he := Finset.eq_univ_of_forall hall
        have bound : (holes M).card ≤ M.card := Finset.card_image_le
        simp [he] at bound
        omega
      obtain ⟨j, hj⟩ := free
      obtain ⟨e,he,_,hr' | hh⟩ := row j
      · exact hr (Finset.mem_image.mpr ⟨e,he,hr'⟩)
      · exact hj (Finset.mem_image.mpr ⟨e,he,hh⟩)
  · obtain ⟨⟨i,k,j⟩,hk,rfl⟩ := Finset.mem_image.mp h
    have h1 := hf (finProdFinEquiv (i,j),false) (by simp [phpHole])
    have h2 := hf (finProdFinEquiv (k,j),false) (by simp [phpHole])
    simp only [Bool.not_false,Equiv.symm_apply_apply,cook_forces] at h1 h2
    exact (Finset.mem_filter.mp hk).2 (congrArg Prod.fst (hm.2 h1 h2 rfl))

private theorem cook_tree_bound {C : Clause ((m+1)*m)} (t : Tree (PHP m) C)
    (M : Finset (Pair m)) (hm : Matching M) (hf : cook_killed M C) :
    2^(m - M.card) ≤ t.treeSize := by
  induction t generalizing M with
  | input h =>
    by_cases hs : M.card < m
    · exact False.elim (cook_input_survives hm hs h hf)
    · simp [show m - M.card = 0 by omega,Tree.treeSize]
  | weaken t sub ih =>
    exact (ih M hm (fun l hl => hf l (sub hl))).trans (Nat.le_succ _)
  | @resolve A B C t u res ih jh =>
    obtain ⟨v,hv,hn,eq⟩ := res
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective v
    let q : Pair m := (i,j)
    have left {N : Finset (Pair m)} (sub : M ⊆ N) (hN : Matching N) (hp : cook_forces N q false) :
        2^(m-N.card) ≤ t.treeSize := by
      apply ih N hN
      intro l hl
      by_cases h : l = (finProdFinEquiv (i,j),true)
      · simpa only [h,Bool.not_true,Equiv.symm_apply_apply] using hp
      · apply cook_forces_mono sub
        apply hf; rw [eq]; exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h,hl⟩)
    have right {N : Finset (Pair m)} (sub : M ⊆ N) (hN : Matching N) (hp : cook_forces N q true) :
        2^(m-N.card) ≤ u.treeSize := by
      apply jh N hN
      intro l hl
      by_cases h : l = (finProdFinEquiv (i,j),false)
      · simpa only [h,Bool.not_false,Equiv.symm_apply_apply] using hp
      · apply cook_forces_mono sub
        apply hf; rw [eq]; exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨h,hl⟩)
    change _ ≤ t.treeSize + u.treeSize + 1
    by_cases hq : q ∈ M
    · have := right Finset.Subset.rfl hm hq; omega
    by_cases row : i ∈ rows M
    · obtain ⟨e,he,hi⟩ := Finset.mem_image.mp row
      have := left Finset.Subset.rfl hm ⟨e,he,by rintro rfl; contradiction,Or.inl hi⟩
      omega
    by_cases hole : j ∈ holes M
    · obtain ⟨e,he,hj⟩ := Finset.mem_image.mp hole
      have := left Finset.Subset.rfl hm ⟨e,he,by rintro rfl; contradiction,Or.inr hj⟩
      omega
    by_cases hs : m ≤ M.card+1
    · have ht := cook_tree_pos t
      have hu := cook_tree_pos u
      have he : m - M.card = 0 ∨ m - M.card = 1 := by omega
      rcases he with he | he <;> rw [he] <;> norm_num
      omega
    have free : ∃ k : Fin m, k ∉ insert j (holes M) := by
      by_contra! hall
      have eq := Finset.eq_univ_of_forall hall
      have hc := Finset.card_insert_le j (holes M)
      rw [eq] at hc
      have hbound : (holes M).card ≤ M.card := Finset.card_image_le
      simp at hc
      omega
    obtain ⟨k,hk⟩ := free
    simp only [Finset.mem_insert,not_or] at hk
    have neat : (i,k) ∉ M := fun h => hk.2 (Finset.mem_image_of_mem Prod.snd h)
    have l := left (Finset.subset_insert (i,k) M) (cook_match_insert hm row hk.2)
      ⟨(i,k), Finset.mem_insert_self .., by simpa [q] using hk.1, Or.inl rfl⟩
    have r := right (Finset.subset_insert q M) (cook_match_insert hm row hole) (Finset.mem_insert_self ..)
    rw [Finset.card_insert_of_notMem neat] at l
    rw [Finset.card_insert_of_notMem hq] at r
    rw [show m-M.card = (m-(M.card+1))+1 by omega,pow_succ]
    omega

/-- Counting all nodes sharpens the tree-like Resolution bound to `2^m`. -/
theorem php_tree_size_lower_full (m : ℕ) (t : TreeResProof (PHP m)) : 2 ^ m ≤ t.treeSize := by
  cases m with
  | zero => exact php_tree_size_lower t
  | succ m =>
    simpa using cook_tree_bound t ∅ (by simp [Matching]) (by simp [cook_killed])

private theorem cook_poly_lt_exp (m : ℕ) (hm : 40 ≤ m) :
    12000 * (m + 1) ^ 4 < 2 ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction k with
  | zero => decide
  | succ k ih =>
    have hd : 2 * (40 + k + 1) ^ 4 =
        (40 + k + 1 + 1) ^ 4 +
          (k ^ 4 + 160 * k ^ 3 + 9588 * k ^ 2 + 255016 * k + 2539826) := by ring
    have hl : (40 + k + 1 + 1) ^ 4 ≤ 2 * (40 + k + 1) ^ 4 := by omega
    rw [Nat.add_succ, pow_succ]
    calc
      _ ≤ 12000 * (2 * (40 + k + 1) ^ 4) := Nat.mul_le_mul_left _ hl
      _ = (12000 * (40 + k + 1) ^ 4) * 2 := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right ih (by decide)

/-- Extended Frege has polynomial-size refutations of `PHP m`, while every
tree-like Resolution refutation has at least `2^m` nodes. The exhibited Extended
Frege refutation is strictly smaller for every `m ≥ 40`. -/
theorem ef_exponentially_stronger_than_treeRes (m : ℕ) :
    ∃ p : EFProof (cnfForm (PHP m)),
      p.size ≤ 12000 * (m + 1) ^ 4 ∧
      (∀ t : TreeResProof (PHP m), 2 ^ m ≤ t.treeSize) ∧
      (40 ≤ m → ∀ t : TreeResProof (PHP m), p.size < t.treeSize) := by
  obtain ⟨p, hp⟩ := php_ef_poly_size m
  exact ⟨p, hp, php_tree_size_lower_full m, fun hm t =>
    (hp.trans_lt (cook_poly_lt_exp m hm)).trans_le (php_tree_size_lower_full m t)⟩

end Cook

end RhoFloor.ResKAndFregeFloor
