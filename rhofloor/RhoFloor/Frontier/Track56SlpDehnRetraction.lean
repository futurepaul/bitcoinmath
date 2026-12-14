module

public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
set_option autoImplicit false
namespace RhoFloor.Track56
open FreeGroup hiding map_mul map_inv
noncomputable section

variable {X Y A : Type}

/-- A topological program. Registers are named by their values, and may be read repeatedly.
Each instruction costs one even when two registers coincide. -/
inductive Run (op : Set A → A → Prop) (S : Set A) : ℕ → Set A → Prop
  | nil : Run op S 0 S
  | snoc {n T a} : Run op S n T → op T a → Run op S (n+1) (insert a T)

variable {op : Set A → A → Prop} {S T U : Set A} {n m : ℕ}

theorem Run.weaken (p : Run op S n T) : S ⊆ T := by
  induction p with
  | nil => exact Set.Subset.rfl
  | snoc _ _ ih => exact ih.trans (Set.subset_insert _ _)

theorem Run.join (p : Run op S n T) (q : Run op T m U) : Run op S (n+m) U := by
  induction q with
  | nil => exact p
  | snoc _ h ih => exact ih.snoc h

inductive WordOp (S : Set (FreeGroup X)) : FreeGroup X → Prop
  | gen (x : X) : WordOp S (of x)
  | neg (x : X) : WordOp S (of x)⁻¹
  | inv {x} : x ∈ S → WordOp S x⁻¹
  | cat {x y} : x ∈ S → y ∈ S → WordOp S (x*y)

structure WordDag (X : Type) where
  wordSize : ℕ
  words : Set (FreeGroup X)
  build : Run WordOp ∅ wordSize words
  evalWord : FreeGroup X
  output : evalWord ∈ words

def conjW {G : Type} [Group G] (g x : G) := g * x * g⁻¹
def commW {G : Type} [Group G] (x y : G) := conjW x y * y⁻¹

abbrev Bank (X : Type) := Set (FreeGroup X × ℕ)

inductive ProofOp (R W : Set (FreeGroup X)) (S : Bank X) : FreeGroup X × ℕ → Prop
  | rel {r} : r ∈ R → ProofOp R W S (r,0)
  | inv {x d} : (x,d) ∈ S → ProofOp R W S (x⁻¹,d)
  | shift {g x d} : g ∈ W → (x,d) ∈ S → ProofOp R W S (conjW g x,d)
  | mul {x y d e} : (x,d) ∈ S → (y,e) ∈ S → ProofOp R W S (x*y,max d e + 1)

/-- An empty output register denotes the empty derivation of the free identity. -/
structure ProofDag (X : Type) (R : Set (FreeGroup X)) where
  wordSize : ℕ
  words : Set (FreeGroup X)
  wordCode : Run WordOp ∅ wordSize words
  proofSize : ℕ
  proofs : Bank X
  proofCode : Run (ProofOp R words) ∅ proofSize proofs
  evalProof : FreeGroup X
  mulDepth : ℕ
  output : (evalProof,mulDepth) ∈ proofs ∨ (evalProof = 1 ∧ mulDepth = 0)

variable {R W : Set (FreeGroup X)}

def Cell (R : Set (FreeGroup X)) (x : FreeGroup X) : Prop :=
  ∃ g r, r ∈ R ∧ (x = conjW g r ∨ x = conjW g r⁻¹)

def AreaLE (R : Set (FreeGroup X)) (x : FreeGroup X) (k : ℕ) : Prop :=
  ∃ l : List (FreeGroup X), (∀ a ∈ l, Cell R a) ∧ l.prod = x ∧ l.length ≤ k

variable {x y : FreeGroup X}

theorem AreaLE.mono (h : AreaLE R x n) (h' : n ≤ m) : AreaLE R x m := by
  obtain ⟨l,a,b,c⟩ := h
  exact ⟨l,a,b,c.trans h'⟩

theorem AreaLE.rel (h : x ∈ R) : AreaLE R x 1 :=
  ⟨[x], by simpa using (show Cell R x from ⟨1,x,h,.inl (by simp [conjW])⟩), by simp, by simp⟩

theorem AreaLE.mul (h : AreaLE R x n) (k : AreaLE R y m) : AreaLE R (x*y) (n+m) := by
  obtain ⟨l,a,b,c⟩ := h
  obtain ⟨l',a',b',c'⟩ := k
  exact ⟨l ++ l', fun z hz => (List.mem_append.mp hz).elim (a z) (a' z),
    by simp [b,b'], by simpa using Nat.add_le_add c c'⟩

theorem AreaLE.inv (h : AreaLE R x n) : AreaLE R x⁻¹ n := by
  obtain ⟨l,a,rfl,c⟩ := h
  refine ⟨(l.map (·⁻¹)).reverse, ?_, (List.prod_inv_reverse _).symm, by simpa⟩
  intro z hz
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hz)
  obtain ⟨g,r,hr,hz|hz⟩ := a w hw
  · exact ⟨g,r,hr,.inr (by simp [hz,conjW,mul_assoc])⟩
  · exact ⟨g,r,hr,.inl (by simp [hz,conjW,mul_assoc])⟩

theorem AreaLE.shift (g : FreeGroup X) (h : AreaLE R x n) : AreaLE R (conjW g x) n := by
  obtain ⟨l,a,rfl,c⟩ := h
  refine ⟨l.map (conjW g), ?_, ?_, by simpa⟩
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
    obtain ⟨k,r,hr,hz|hz⟩ := a w hw
    · exact ⟨g*k,r,hr,.inl (by simp [hz,conjW,mul_assoc])⟩
    · exact ⟨g*k,r,hr,.inr (by simp [hz,conjW,mul_assoc])⟩
  · exact map_list_prod (MulAut.conj g) l |>.symm

private theorem runArea {B : Bank X} (p : Run (ProofOp R W) ∅ n B) :
    ∀ a ∈ B, AreaLE R a.1 (2^a.2) ∧ a.2 < n := by
  induction p with
  | nil => simp
  | @snoc n T a _ h ih =>
    rintro b (rfl|hb)
    · cases h with
      | rel hr => exact ⟨.rel hr, Nat.succ_pos _⟩
      | inv hx => exact ⟨(ih _ hx).1.inv, Nat.lt_succ_of_lt (ih _ hx).2⟩
      | shift _ hx => exact ⟨(ih _ hx).1.shift _, Nat.lt_succ_of_lt (ih _ hx).2⟩
      | @mul u v d e hx hy =>
        obtain ⟨p,l⟩ := ih _ hx
        obtain ⟨q,r⟩ := ih _ hy
        refine ⟨(p.mul q).mono ?_, Nat.succ_lt_succ (max_lt l r)⟩
        change 2^d + 2^e ≤ 2^(max d e + 1)
        rw [pow_succ, Nat.mul_two]
        exact Nat.add_le_add (Nat.pow_le_pow_right (by decide) (le_max_left ..))
          (Nat.pow_le_pow_right (by decide) (le_max_right ..))
    · exact ⟨(ih _ hb).1, Nat.lt_succ_of_lt (ih _ hb).2⟩

theorem proofDag_vanKampen_area_le_two_pow_mulDepth (P : ProofDag X R) :
    AreaLE R P.evalProof (2^P.mulDepth) ∧ 2^P.mulDepth ≤ 2^(P.proofSize - 1) := by
  rcases P.output with h|⟨h,k⟩
  · obtain ⟨a,b⟩ := runArea P.proofCode _ h
    exact ⟨a,Nat.pow_le_pow_right (by decide) (Nat.le_sub_one_of_lt b)⟩
  · exact ⟨⟨[],by simp,by simp [h],by simp⟩,Nat.pow_le_pow_right (by decide) (by simp [k])⟩


/-- Simulation permits a register to disappear or alias an existing one. -/
private theorem simulate {B : Type} {op' : Set B → B → Prop} (p : Run op ∅ n T)
    (I : A → Set B → Prop) (S₀ : Set B)
    (mono : ∀ {a V V'}, V ⊆ V' → I a V → I a V')
    (step : ∀ {D V a}, op D a → S₀ ⊆ V → (∀ b ∈ D, I b V) →
      I a V ∨ ∃ b, op' V b ∧ I a (insert b V)) :
    ∃ k U, k ≤ n ∧ Run op' S₀ k U ∧ ∀ b ∈ T, I b U := by
  induction p with
  | nil => exact ⟨0,_,le_rfl,.nil,by simp⟩
  | snoc _ h ih =>
    obtain ⟨k,V,hk,r,f⟩ := ih
    rcases step h r.weaken f with e|⟨b,hb,e⟩
    · exact ⟨k,V,Nat.le_succ_of_le hk,r,by rintro _ (rfl|hx); exact e; exact f _ hx⟩
    · refine ⟨k+1,_,Nat.succ_le_succ hk,r.snoc hb,?_⟩
      rintro _ (rfl|hx)
      · exact e
      · exact mono (Set.subset_insert ..) (f _ hx)

private theorem translateWords {V : Set (FreeGroup Y)} (p : Run WordOp ∅ n V)
    (ψ : FreeGroup Y →* FreeGroup X) (W : Set (FreeGroup X))
    (base : ∀ y, (∃ x, ψ (of y) = of x) ∨ ψ (of y) ∈ W) :
    ∃ k U, k ≤ n ∧ Run WordOp W k U ∧ ∀ b ∈ V, ψ b ∈ U := by
  refine simulate p (fun a B => ψ a ∈ B) W (fun h t => h t) ?_
  intro D B a op' sub ih
  cases op' with
  | gen y =>
    rcases base y with ⟨x,hx⟩|h
    · exact .inr ⟨_,.gen x,by simp [hx]⟩
    · exact .inl (sub h)
  | neg y =>
    rcases base y with ⟨x,hx⟩|h
    · exact .inr ⟨_,.neg x,by simp [hx]⟩
    · exact .inr ⟨_,.inv (sub h),by simp⟩
  | inv h => exact .inr ⟨_,.inv (ih _ h),by simp⟩
  | cat h h' => exact .inr ⟨_,.cat (ih _ h) (ih _ h'),by simp⟩


variable {s : ℕ}
abbrev Definitions (X : Type) (s : ℕ) := ∀ j : Fin s, WordDag (X ⊕ Fin j.val)

def earlier (j : Fin s) (i : Fin j.val) : Fin s := ⟨i.val, i.isLt.trans j.isLt⟩

def expand (D : Definitions X s) (j : Fin s) : FreeGroup X :=
  lift (Sum.elim of fun i => expand D (earlier j i)) (D j).evalWord
termination_by j.val
decreasing_by exact i.isLt

def retractHom (D : Definitions X s) := lift (Sum.elim of (expand D))

def defRel (D : Definitions X s) (j : Fin s) :=
  of (Sum.inr j) * (FreeGroup.map (Sum.map id (earlier j)) (D j).evalWord)⁻¹

def extRelators (R : Set (FreeGroup X)) (D : Definitions X s) :=
  FreeGroup.map Sum.inl '' R ∪ Set.range (defRel D)

theorem retract_inl (D : Definitions X s) (w : FreeGroup X) :
    retractHom D (FreeGroup.map Sum.inl w) = w := by
  have h : (retractHom D).comp (FreeGroup.map Sum.inl) = MonoidHom.id _ := by
    ext; simp [retractHom]
  exact DFunLike.congr_fun h w

theorem retract_def (D : Definitions X s) (j : Fin s) : retractHom D (defRel D j) = 1 := by
  have h : (retractHom D).comp (FreeGroup.map (Sum.map id (earlier j))) =
      lift (Sum.elim of (fun i => expand D (earlier j i))) := by
    ext a
    cases a <;> simp [retractHom]
  rw [defRel,map_mul,map_inv,← MonoidHom.comp_apply,h, retractHom,lift_apply_of,
    Sum.elim_inr,expand,mul_inv_cancel]

def defCost (D : Definitions X s) (n : ℕ) :=
  ∑ i ∈ Finset.range n, if h : i < s then (D ⟨i,h⟩).wordSize else 0

def extDefSize (D : Definitions X s) := defCost D s

private theorem compileDefs (D : Definitions X s) (n : ℕ) (hn : n ≤ s) :
    ∃ k U, k ≤ defCost D n ∧ Run WordOp ∅ k U ∧ ∀ j : Fin s, j.val < n → expand D j ∈ U := by
  induction n with
  | zero => exact ⟨0,_,Nat.zero_le _,.nil,by simp⟩
  | succ n ih =>
    let j : Fin s := ⟨n,hn⟩
    obtain ⟨k,U,hk,r,h⟩ := ih (Nat.le_of_succ_le hn)
    obtain ⟨l,V,hl,q,g⟩ := translateWords (D j).build
      (lift (Sum.elim of (fun i => expand D (earlier j i)))) U (by
        rintro (x|i)
        · exact .inl ⟨x,by simp⟩
        · right; simpa using h (earlier j i) i.isLt)
    refine ⟨_,_,?_,r.join q,?_⟩
    · rw [defCost,Finset.sum_range_succ,dite_eq_left (show n < s from hn)]
      exact Nat.add_le_add hk hl
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with t|t
    · exact q.weaken (h i t)
    · rw [show i = j from Fin.ext t,expand]
      exact g _ (D j).output

def Has (B : Bank X) (x : FreeGroup X) := ∃ d, (x,d) ∈ B

theorem Has.mono {B C : Bank X} (h : Has B x) (s : B ⊆ C) : Has C x :=
  h.imp fun _ hx => s hx

private theorem translateProofs {R' V : Set (FreeGroup Y)} {B : Bank Y}
    (p : Run (ProofOp R' V) ∅ n B) (ψ : FreeGroup Y →* FreeGroup X)
    (words : ∀ g ∈ V, ψ g ∈ W) (rels : ∀ r ∈ R', ψ r = 1 ∨ ψ r ∈ R) :
    ∃ k U, k ≤ n ∧ Run (ProofOp R W) ∅ k U ∧ ∀ b ∈ B, ψ b.1 = 1 ∨ Has U (ψ b.1) := by
  refine simulate p (fun a T => ψ a.1 = 1 ∨ Has T (ψ a.1)) ∅
    (fun h t => t.imp_right (fun z => z.mono h)) ?_
  intro D T a op' _ ih
  cases op' with
  | rel h =>
    rcases rels _ h with e|e
    · exact .inl (.inl e)
    · exact .inr ⟨_,.rel e,.inr ⟨_,Set.mem_insert ..⟩⟩
  | inv h =>
    simp only [map_inv]
    rcases ih _ h with e|⟨d,e⟩
    · exact .inl (.inl (by simp [e]))
    · exact .inr ⟨_,.inv e,.inr ⟨_,Set.mem_insert ..⟩⟩
  | shift hg h =>
    simp only [conjW,map_mul,map_inv]
    rcases ih _ h with e|⟨d,e⟩
    · exact .inl (.inl (by simp [e]))
    · exact .inr ⟨_,.shift (words _ hg) e,.inr ⟨_,Set.mem_insert ..⟩⟩
  | mul h h' =>
    simp only [map_mul]
    rcases ih _ h with e|⟨d,e⟩
    · exact .inl (by simpa [e] using ih _ h')
    rcases ih _ h' with f|⟨l,f⟩
    · exact .inl (.inr (by simpa [f] using (show Has T _ from ⟨d,e⟩)))
    · exact .inr ⟨_,.mul e f,.inr ⟨_,Set.mem_insert ..⟩⟩

variable (D : Definitions X s) (P : ProofDag (X ⊕ Fin s) (extRelators R D))

theorem slpDehn_ext_retraction_invariance :
    ∃ Q : ProofDag X R, Q.evalProof = retractHom D P.evalProof ∧
      Q.proofSize ≤ P.proofSize ∧ Q.wordSize ≤ P.wordSize + extDefSize D := by
  obtain ⟨k,U,hk,r,h⟩ := compileDefs D s le_rfl
  obtain ⟨l,V,hl,q,g⟩ := translateWords P.wordCode (retractHom D) U (by
    rintro (x|i)
    · exact .inl ⟨x,by simp [retractHom]⟩
    · right; simpa [retractHom] using h i i.isLt)
  obtain ⟨m,B,hm,b,t⟩ := translateProofs (R := R) P.proofCode _ g (by
    rintro _ (⟨w,hw,rfl⟩|⟨j,rfl⟩)
    · right; rwa [retract_inl]
    · exact .inl (retract_def D j))
  have out : retractHom D P.evalProof = 1 ∨ Has B (retractHom D P.evalProof) := by
    rcases P.output with e|⟨e,_⟩
    · exact t _ e
    · simp [e]
  have hw : k+l ≤ P.wordSize + extDefSize D := (Nat.add_comm k l) ▸ Nat.add_le_add hl hk
  rcases out with e|⟨d,e⟩
  · exact ⟨⟨_,_,r.join q,_,_,b,_,0,.inr ⟨e,rfl⟩⟩,rfl,hm,hw⟩
  · exact ⟨⟨_,_,r.join q,_,_,b,_,d,.inl e⟩,rfl,hm,hw⟩

def retractProof := (slpDehn_ext_retraction_invariance D P).choose

theorem retractProof_sound : (retractProof D P).evalProof = retractHom D P.evalProof :=
  (slpDehn_ext_retraction_invariance D P).choose_spec.1

theorem retractProof_size_le : (retractProof D P).proofSize ≤ P.proofSize :=
  (slpDehn_ext_retraction_invariance D P).choose_spec.2.1

theorem wordSize_retract : (retractProof D P).wordSize ≤ P.wordSize + extDefSize D :=
  (slpDehn_ext_retraction_invariance D P).choose_spec.2.2


section Heisenberg

def dx (x : FreeGroup X) (i : ℕ) := x ^ (2^i)
theorem dx_zero (x : FreeGroup X) : dx x 0 = x := by simp [dx]
theorem dx_next (x : FreeGroup X) (i : ℕ) : dx x (i+1) = dx x i * dx x i := by
  simp [dx,pow_succ,pow_mul]
theorem dx_add (x : FreeGroup X) (i j : ℕ) : dx x (i+j) = dx (dx x i) j := by
  simp [dx,pow_add,pow_mul]

private theorem allWords (S : Set (FreeGroup X)) (f : ℕ → FreeGroup X) (c n : ℕ)
    (step : ∀ i < n, ∀ T, S ⊆ T → (∀ j < i, f j ∈ T) →
      ∃ U, Run WordOp T c U ∧ f i ∈ U) :
    ∃ T, Run WordOp S (c*n) T ∧ ∀ i < n, f i ∈ T := by
  induction n with
  | zero => exact ⟨_,.nil,by simp⟩
  | succ n ih =>
    obtain ⟨T,r,h⟩ := ih (fun i hi => step i (by omega))
    obtain ⟨U,q,t⟩ := step n (by omega) T r.weaken h
    rw [Nat.mul_succ]
    refine ⟨_,r.join q,fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with a|rfl
    · exact q.weaken (h i a)
    · exact t

private theorem powers (S : Set (FreeGroup X)) (a : X) (n : ℕ) :
    ∃ T, Run WordOp S (n+1) T ∧ ∀ i ≤ n, dx (of a) i ∈ T := by
  rw [← Nat.one_mul (n+1)]
  suffices h : ∃ T, Run WordOp S (1*(n+1)) T ∧ ∀ i < n+1, dx (of a) i ∈ T by
    simpa only [Nat.lt_succ_iff] using h
  apply allWords
  intro i _ T _ h
  cases i with
  | zero => exact ⟨_,.snoc .nil (.gen a),by simp [dx_zero]⟩
  | succ i => exact ⟨_,.snoc .nil (.cat (h i (by omega)) (h i (by omega))),by simp [dx_next]⟩

variable {B C : Bank X} {g z : FreeGroup X}
abbrev PR (R W : Set (FreeGroup X)) := Run (ProofOp R W)

private theorem pShift (h : Has B x) (hg : g ∈ W) :
    ∃ C, PR R W B 1 C ∧ Has C (conjW g x) := by
  obtain ⟨_,a⟩ := h
  exact ⟨_,.snoc .nil (.shift hg a),_,Set.mem_insert ..⟩

private theorem pMul (h : Has B x) (k : Has B y) :
    ∃ C, PR R W B 1 C ∧ Has C (x*y) := by
  obtain ⟨_,a⟩ := h
  obtain ⟨_,b⟩ := k
  exact ⟨_,.snoc .nil (.mul a b),_,Set.mem_insert ..⟩

private theorem pInv (h : Has B x) : ∃ C, PR R W B 1 C ∧ Has C x⁻¹ := by
  obtain ⟨_,a⟩ := h
  exact ⟨_,.snoc .nil (.inv a),_,Set.mem_insert ..⟩

private theorem series (R W : Set (FreeGroup X)) (B : Bank X) (f : ℕ → FreeGroup X) (c n : ℕ)
    (base : Has B (f 0))
    (step : ∀ i < n, ∀ T, B ⊆ T → Has T (f i) → ∃ U, PR R W T c U ∧ Has U (f (i+1))) :
    ∃ T, PR R W B (c*n) T ∧ ∀ i ≤ n, Has T (f i) := by
  induction n with
  | zero => exact ⟨_,.nil,by simpa⟩
  | succ n ih =>
    obtain ⟨T,r,h⟩ := ih (fun i hi => step i (by omega))
    obtain ⟨U,q,t⟩ := step n (by omega) T r.weaken (h n le_rfl)
    rw [Nat.mul_succ]
    refine ⟨_,r.join q,fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le hi with a|rfl
    · exact (h i (by omega)).mono q.weaken
    · exact t

private theorem dblL (p : Has B (commW x y)) (h : x ∈ W) :
    ∃ C, PR R W B 2 C ∧ Has C (commW (x*x) y) := by
  obtain ⟨_,r,a⟩ := pShift (R := R) p h
  obtain ⟨_,q,b⟩ := pMul (R := R) (W := W) a (p.mono r.weaken)
  exact ⟨_,r.join q,by convert b using 1; unfold commW conjW; group⟩

private theorem dblR (p : Has B (commW x y)) (h : y ∈ W) :
    ∃ C, PR R W B 2 C ∧ Has C (commW x (y*y)) := by
  obtain ⟨_,r,a⟩ := pShift (R := R) p h
  obtain ⟨_,q,b⟩ := pMul (R := R) (W := W) (p.mono r.weaken) a
  exact ⟨_,r.join q,by convert b using 1; unfold commW conjW; group⟩

private theorem diag (R : Set (FreeGroup X)) (p : Has B (commW x z)) (n : ℕ)
    (hx : ∀ i < n, dx x i ∈ W) (hz : ∀ i < n, dx z i ∈ W) :
    ∃ C, PR R W B (4*n) C ∧ ∀ i ≤ n, Has C (commW (dx x i) (dx z i)) := by
  refine series R W B (fun i => commW (dx x i) (dx z i)) 4 n (by simpa [dx_zero]) ?_
  intro i hi T _ h
  obtain ⟨_,r,a⟩ := dblL (R := R) h (hx i hi)
  obtain ⟨_,q,b⟩ := dblR (R := R) a (hz i hi)
  exact ⟨_,r.join q,by simpa only [dx_next]⟩

def defect (x y z : FreeGroup X) := commW x y * z⁻¹

private theorem bumpL (R : Set (FreeGroup X)) (p : Has B (defect x y z))
    (k : Has B (commW x z)) (h : x ∈ W) (j : conjW x z ∈ W) :
    ∃ C, PR R W B 4 C ∧ Has C (defect (x*x) y (z*z)) := by
  obtain ⟨_,a,t⟩ := pShift (R := R) p h
  obtain ⟨_,b,u⟩ := pShift (R := R) (p.mono a.weaken) j
  obtain ⟨_,c,v⟩ := pMul (R := R) (W := W) (t.mono b.weaken) u
  obtain ⟨_,d,w⟩ := pMul (R := R) (W := W) v (k.mono ((a.join b).join c).weaken)
  exact ⟨_,((a.join b).join c).join d,by convert w using 1; unfold defect commW conjW; group⟩

private theorem bumpR (R : Set (FreeGroup X)) (p : Has B (defect x y z))
    (k : Has B (commW y z)) (h : z*y ∈ W) (j : z ∈ W) :
    ∃ C, PR R W B 4 C ∧ Has C (defect x (y*y) (z*z)) := by
  obtain ⟨_,a,t⟩ := pShift (R := R) p h
  obtain ⟨_,b,u⟩ := pShift (R := R) (k.mono a.weaken) j
  obtain ⟨_,c,v⟩ := pMul (R := R) (W := W) (p.mono (a.join b).weaken) (t.mono b.weaken)
  obtain ⟨_,d,w⟩ := pMul (R := R) (W := W) v (u.mono c.weaken)
  exact ⟨_,((a.join b).join c).join d,by convert w using 1; unfold defect commW conjW; group⟩

private theorem finishLoop (R : Set (FreeGroup X)) (p : Has B (defect x y z))
    (k : Has B (commW x z)) (h : x ∈ W) :
    ∃ C, PR R W B 5 C ∧ Has C (commW (commW x y) x) := by
  obtain ⟨_,a,t⟩ := pInv (R := R) (W := W) k
  obtain ⟨_,b,u⟩ := pInv (R := R) (W := W) (p.mono a.weaken)
  obtain ⟨_,c,v⟩ := pShift (R := R) u h
  obtain ⟨_,d,w⟩ := pMul (R := R) (W := W) (p.mono ((a.join b).join c).weaken)
    (t.mono (b.join c).weaken)
  obtain ⟨_,e,l⟩ := pMul (R := R) (W := W) w (v.mono d.weaken)
  exact ⟨_,(((a.join b).join c).join d).join e,
    by convert l using 1; unfold defect commW conjW; group⟩


private structure Supplies (W : Set (FreeGroup X)) (x y z : FreeGroup X) (m : ℕ) : Prop where
  xx : ∀ i ≤ m, dx x i ∈ W
  yy : ∀ i ≤ m, dx y i ∈ W
  zz : ∀ i ≤ 2*m, dx z i ∈ W
  cx : ∀ i < m, conjW (dx x i) (dx z i) ∈ W
  cy : ∀ i < m, dx (dx z m) i * dx y i ∈ W

private theorem prep (a b c : X) (m : ℕ) :
    ∃ W, Run WordOp ∅ (8*m+4) W ∧ Supplies W (of a) (of b) (of c) m := by
  obtain ⟨P,p,hx⟩ := powers ∅ a m
  obtain ⟨Q,q,hy⟩ := powers P b m
  obtain ⟨U,r,hz⟩ := powers Q c (2*m)
  have pq := p.join q
  have pqr := pq.join r
  obtain ⟨V,t,h⟩ := allWords U (fun i => (dx (of a) i)⁻¹) 1 (m+1) (by
    intro i hi T sub _
    exact ⟨_,.snoc .nil (.inv (sub ((q.join r).weaken (hx i (by omega))))),by simp⟩)
  obtain ⟨L,u,j⟩ := allWords V (fun i => conjW (dx (of a) i) (dx (of c) i)) 2 m (by
    intro i hi T sub _
    have e := sub (t.weaken ((q.join r).weaken (hx i (by omega))))
    have f := sub (t.weaken (hz i (by omega)))
    have k := sub (h i (by omega))
    exact ⟨_,.snoc (.snoc .nil (.cat e f)) (.cat (Set.mem_insert ..)
      (Set.mem_insert_of_mem _ k)),by simp [conjW]⟩)
  obtain ⟨_,v,k⟩ := allWords L (fun i => dx (dx (of c) m) i * dx (of b) i) 1 m (by
    intro i hi T sub _
    have e := sub ((t.join u).weaken (hz (m+i) (by omega)))
    rw [dx_add] at e
    have f := sub (((r.join t).join u).weaken (hy i (by omega)))
    exact ⟨_,.snoc .nil (.cat e f),by simp⟩)
  have code := ((pqr.join t).join u).join v
  rw [show m+1+(m+1)+(2*m+1)+1*(m+1)+2*m+1*m = 8*m+4 by omega] at code
  have e := ((t.join u).join v).weaken
  exact ⟨_,code,fun i hi => e ((q.join r).weaken (hx i hi)),fun i hi => e (r.weaken (hy i hi)),
    fun i hi => e (hz i hi),fun i hi => v.weaken (j i hi),k⟩

private theorem phaseX (R : Set (FreeGroup X)) (w : Supplies W x y z m) (hm : 1 ≤ m)
    (p : Has B (defect x y z)) (h : Has B (commW x z)) :
    ∃ C, PR R W B (4*(m-1)+4*m) C ∧ Has C (defect (dx x m) y (dx z m)) := by
  obtain ⟨T,r,a⟩ := diag R h (m-1) (fun i hi => w.xx i (by omega)) (fun i hi => w.zz i (by omega))
  obtain ⟨_,q,b⟩ := series R W T (fun i => defect (dx x i) y (dx z i)) 4 m
    (by simpa [dx_zero] using p.mono r.weaken) (by
      intro i hi U sub t
      rw [dx_next,dx_next]
      exact bumpL R t ((a i (by omega)).mono sub) (w.xx i hi.le) (w.cx i hi))
  exact ⟨_,r.join q,b m le_rfl⟩

private theorem phaseY (R : Set (FreeGroup X)) (w : Supplies W x y z m) (hm : 1 ≤ m)
    (p : Has B (defect (dx x m) y (dx z m))) (h : Has B (commW y (dx z m))) :
    ∃ C, PR R W B (4*(m-1)+4*m) C ∧
      Has C (defect (dx x m) (dx y m) (dx z (2*m))) := by
  have f : ∀ i < m, dx (dx z m) i ∈ W := fun i hi => by
    rw [← dx_add]; exact w.zz _ (by omega)
  obtain ⟨T,r,a⟩ := diag R h (m-1) (fun i hi => w.yy i (by omega)) (fun i hi => f i (by omega))
  obtain ⟨_,q,b⟩ := series R W T (fun i => defect (dx x m) (dx y i) (dx (dx z m) i)) 4 m
    (by simpa [dx_zero] using p.mono r.weaken) (by
      intro i hi U sub t
      rw [dx_next,dx_next]
      exact bumpR R t ((a i (by omega)).mono sub) (w.cy i hi) (f i hi))
  exact ⟨_,r.join q,by rw [two_mul,dx_add]; exact b m le_rfl⟩

def heisR (x y z : FreeGroup X) := ({defect x y z,commW x z,commW y z} : Set _)
def heisLoop (x y : FreeGroup X) (r : ℕ) := commW (commW (x^r) (y^r)) (x^r)

private theorem startH (x y z : FreeGroup X) (W : Set (FreeGroup X)) :
    ∃ B, PR (heisR x y z) W ∅ 3 B ∧ Has B (defect x y z) ∧
      Has B (commW x z) ∧ Has B (commW y z) := by
  refine ⟨_,.snoc (.snoc (.snoc .nil (.rel (r := defect x y z) (by simp [heisR])))
    (.rel (r := commW x z) (by simp [heisR]))) (.rel (r := commW y z) (by simp [heisR])),
    ⟨0,by simp⟩,⟨0,by simp⟩,⟨0,by simp⟩⟩

private theorem assemble (w : Supplies W x y z m) (hm : 1 ≤ m) :
    ∃ B, PR (heisR x y z) W ∅ (26*m) B ∧ Has B (heisLoop x y (2^m)) := by
  let R := heisR x y z
  obtain ⟨B,a,hf,hx,hy⟩ := startH x y z W
  obtain ⟨C,b,i⟩ := series R W B (fun k => commW (dx x k) z) 2 m
    (by simpa [dx_zero]) (by
      intro j hj _ _ h
      rw [dx_next]; exact dblL h (w.xx j hj.le))
  obtain ⟨D,c,j⟩ := series R W C (fun k => commW (dx x m) (dx z k)) 2 (2*m)
    (by simpa [dx_zero] using i m le_rfl) (by
      intro k hk _ _ h
      rw [dx_next]; exact dblR h (w.zz k hk.le))
  obtain ⟨_,d,k⟩ := series R W D (fun k => commW y (dx z k)) 2 (2*m)
    (by simpa [dx_zero] using hy.mono (b.join c).weaken) (by
      intro l hl _ _ h
      rw [dx_next]; exact dblR h (w.zz l hl.le))
  have sub := ((b.join c).join d).weaken
  obtain ⟨_,e,l⟩ := phaseX R w hm (hf.mono sub) (hx.mono sub)
  obtain ⟨_,f,o⟩ := phaseY R w hm l ((k m (by omega)).mono e.weaken)
  obtain ⟨_,g,t⟩ := finishLoop R o ((j _ le_rfl).mono ((d.join e).join f).weaken) (w.xx m le_rfl)
  refine ⟨_,?_,t⟩
  convert (((((a.join b).join c).join d).join e).join f).join g using 1
  omega

theorem heisenberg_loop_log_slp_dehn (a b c : X) (m : ℕ) (hm : 1 ≤ m) :
    ∃ P : ProofDag X (heisR (of a) (of b) (of c)),
      P.evalProof = heisLoop (of a) (of b) (2^m) ∧ P.proofSize = 26*m ∧ P.wordSize = 8*m+4 := by
  obtain ⟨_,r,w⟩ := prep a b c m
  obtain ⟨_,q,_,h⟩ := assemble w hm
  exact ⟨⟨_,_,r,_,_,q,_,_,.inl h⟩,rfl,rfl,rfl⟩

end Heisenberg

/- Completeness: a vanishing word has an actual finite program. -/
private theorem buildWord [Nonempty X] (w : FreeGroup X) (S : Set (FreeGroup X)) :
    ∃ k U, Run WordOp S k U ∧ w ∈ U := by
  induction w using FreeGroup.induction_on generalizing S with
  | one =>
    obtain ⟨a⟩ := ‹Nonempty X›
    refine ⟨_,_,.snoc (.snoc (.snoc .nil (.gen a)) (.neg a))
      (.cat (Set.mem_insert ..) (Set.mem_insert_of_mem _ (Set.mem_insert ..))),?_⟩
    simp
  | of a => exact ⟨_,_,.snoc .nil (.gen a),Set.mem_insert ..⟩
  | inv_of a _ => exact ⟨_,_,.snoc .nil (.neg a),Set.mem_insert ..⟩
  | mul _ _ i j =>
    obtain ⟨_,T,r,h⟩ := i S
    obtain ⟨_,_,q,k⟩ := j T
    exact ⟨_,_,.snoc (r.join q) (.cat (q.weaken h) k),Set.mem_insert ..⟩

private theorem widen {S T : Set (FreeGroup X)} {B C : Bank X} (s : S ⊆ T)
    (p : PR R S B n C) : PR R T B n C := by
  induction p with
  | nil => exact .nil
  | snoc _ op ih =>
    apply Run.snoc ih
    cases op with
    | rel h => exact .rel h
    | inv h => exact .inv h
    | shift g h => exact .shift (s g) h
    | mul h k => exact .mul h k

private def producible (R : Set (FreeGroup X)) : Subgroup (FreeGroup X) where
  carrier := {w | ∀ (S : Set (FreeGroup X)) (B : Bank X),
    ∃ p q W C, Run WordOp S p W ∧ PR R W B q C ∧ (w = 1 ∨ Has C w)}
  one_mem' S B := ⟨_,_,_,_,.nil,.nil,.inl rfl⟩
  inv_mem' := by
    intro x h S B
    obtain ⟨_,_,W,_,a,b,t|t⟩ := h S B
    · exact ⟨_,_,_,_,a,b,.inl (by simp [t])⟩
    obtain ⟨_,c,k⟩ := pInv (R := R) (W := W) t
    exact ⟨_,_,_,_,a,b.join c,.inr k⟩
  mul_mem' := by
    intro x y h t S B
    obtain ⟨_,_,W,C,a,b,u⟩ := h S B
    obtain ⟨_,_,V,_,c,d,v⟩ := t W C
    have q := (widen c.weaken b).join d
    rcases u with u|u
    · exact ⟨_,_,_,_,a.join c,q,by simpa [u]⟩
    rcases v with v|v
    · exact ⟨_,_,_,_,a.join c,q,.inr (by simpa [v] using u.mono d.weaken)⟩
    obtain ⟨_,e,k⟩ := pMul (R := R) (W := V) (u.mono d.weaken) v
    exact ⟨_,_,_,_,a.join c,q.join e,.inr k⟩

private theorem producibleNormal [Nonempty X] : (producible R).Normal := by
  constructor
  intro x h g S B
  obtain ⟨_,T,a,k⟩ := buildWord g S
  obtain ⟨_,_,_,_,b,c,u|u⟩ := h T B
  · exact ⟨_,_,_,_,a.join b,c,.inl (by simp [u])⟩
  obtain ⟨_,d,t⟩ := pShift (R := R) u (b.weaken k)
  exact ⟨_,_,_,_,a.join b,c.join d,.inr t⟩

theorem proofDag_complete [Nonempty X] (w : FreeGroup X) (h : PresentedGroup.mk R w = 1) :
    ∃ P : ProofDag X R, P.evalProof = w := by
  let _ : (producible R).Normal := producibleNormal
  have sub : R ⊆ producible R := by
    intro r hr S B
    exact ⟨_,_,_,_,.nil,.snoc .nil (.rel hr),.inr ⟨_,Set.mem_insert ..⟩⟩
  have t := Subgroup.normalClosure_le_normal sub (PresentedGroup.mk_eq_one_iff.mp h)
  obtain ⟨_,_,_,_,a,b,e|⟨d,e⟩⟩ := t ∅ ∅
  · exact ⟨⟨_,_,a,_,_,b,w,0,.inr ⟨e,rfl⟩⟩,rfl⟩
  · exact ⟨⟨_,_,a,_,_,b,w,d,.inl e⟩,rfl⟩

theorem extension_proof_exists [Nonempty X] (D : Definitions X s) (w : FreeGroup X)
    (h : PresentedGroup.mk R w = 1) :
    ∃ P : ProofDag (X ⊕ Fin s) (extRelators R D), P.evalProof = FreeGroup.map Sum.inl w := by
  let f := (PresentedGroup.mk (extRelators R D)).comp (FreeGroup.map Sum.inl)
  have sub : R ⊆ f.ker := by
    intro r hr
    exact PresentedGroup.one_of_mem (.inl ⟨r,hr,rfl⟩)
  exact proofDag_complete _ (Subgroup.normalClosure_le_normal sub (PresentedGroup.mk_eq_one_iff.mp h))


/-- A right action with an integral edge weight. -/
@[ext] structure Move (A : Type) where
  act : Equiv.Perm A
  fee : A → ℤ

instance : Group (Move A) where
  one := ⟨Equiv.refl _,fun _ => 0⟩
  mul a b := ⟨a.act.trans b.act,fun g => a.fee g + b.fee (a.act g)⟩
  inv a := ⟨a.act.symm,fun g => -a.fee (a.act.symm g)⟩
  mul_assoc a b c := by
    apply Move.ext
    · rfl
    · funext g; exact add_assoc _ _ _
  one_mul a := by
    apply Move.ext
    · rfl
    · funext g; exact zero_add _
  mul_one a := by
    apply Move.ext
    · rfl
    · funext g; exact add_zero _
  inv_mul_cancel a := by
    apply Move.ext
    · ext g; exact a.act.apply_symm_apply g
    · funext g; exact neg_add_cancel _

@[simp] theorem Move.one_act (g : A) : (1 : Move A).act g = g := rfl
@[simp] theorem Move.one_fee (g : A) : (1 : Move A).fee g = 0 := rfl
@[simp] theorem Move.mul_act (a b : Move A) (g : A) : (a*b).act g = b.act (a.act g) := rfl
@[simp] theorem Move.mul_fee (a b : Move A) (g : A) :
    (a*b).fee g = a.fee g + b.fee (a.act g) := rfl
@[simp] theorem Move.inv_fee (a : Move A) (g : A) :
    (a⁻¹).fee g = -a.fee ((a⁻¹).act g) := rfl
@[simp] theorem Move.cancel (a : Move A) (g : A) : (a⁻¹).act (a.act g) = g := a.act.symm_apply_apply g
@[simp] theorem Move.cancel' (a : Move A) (g : A) : a.act ((a⁻¹).act g) = g := a.act.apply_symm_apply g

def Closed (R : Set (FreeGroup X)) (ρ : FreeGroup X →* Move A) :=
  ∀ r ∈ R, ∀ g, (ρ r).act g = g

/-- Signed translated cells, with equality of boundaries tested against all
integral edge functions on all actions of the presented group. -/
def HomFill (R : Set (FreeGroup X)) (w : FreeGroup X) (l : List (FreeGroup X)) :=
  (∀ a ∈ l, Cell R a) ∧ ∀ (A : Type) (ρ : FreeGroup X →* Move A), Closed R ρ →
    ∀ g, (ρ w).fee g = (l.map (fun a => (ρ a).fee g)).sum

private theorem cellEval {ρ : FreeGroup X →* Move A} (cl : Closed R ρ) (hx : Cell R x) (g : A) :
    (ρ x).act g = g ∧ ∃ r ∈ R, ∃ u, |(ρ x).fee g| = |(ρ r).fee u| := by
  obtain ⟨k,r,hr,h|h⟩ := hx
  · refine ⟨?_,r,hr,(ρ k).act g,?_⟩ <;> simp [h,conjW,cl r hr]
  · have e (a : A) : ((ρ r)⁻¹).act a = a := by
      rw [← cl r hr a, Move.cancel, cl r hr]
    refine ⟨?_,r,hr,(ρ k).act g,?_⟩ <;> simp [h,conjW,e]

theorem AreaLE.hom (h : AreaLE R x n) :
    ∃ l, HomFill R x l ∧ l.length ≤ n := by
  obtain ⟨l,a,rfl,c⟩ := h
  refine ⟨l,⟨a,?_⟩,c⟩
  intro A ρ cl g
  clear c
  induction l with
  | nil => simp
  | cons u l ih =>
    simp [ih (fun z hz => a z (by simp [hz])),(cellEval cl (a u (by simp)) g).1]

theorem gersten_bound {ρ : FreeGroup X →* Move A} (cl : Closed R ρ)
    (bd : ∀ r ∈ R, ∀ g, |(ρ r).fee g| ≤ 1) (g : A)
    {l : List (FreeGroup X)} (h : HomFill R x l) :
    |(ρ x).fee g| ≤ (l.length : ℤ) := by
  rw [h.2 A ρ cl g]
  have t := h.1
  clear h
  induction l with
  | nil => simp
  | cons u l ih =>
    obtain ⟨r,hr,v,e⟩ := (cellEval cl (t u (by simp)) g).2
    rw [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_succ,add_comm (l.length : ℤ)]
    exact (abs_add_le ..).trans (add_le_add (e.le.trans (bd r hr v))
      (ih fun z hz => t z (by simp [hz])))

abbrev HState := ℤ × ℤ × ℤ

def hxMove : Move HState :=
  ⟨⟨fun (x,y,u) => (x+1,y,u-y),fun (x,y,u) => (x-1,y,u+y),
    by rintro ⟨x,y,u⟩; simp,by rintro ⟨x,y,u⟩; simp⟩,fun p => p.2.2⟩
def hyMove : Move HState :=
  ⟨⟨fun (x,y,u) => (x,y+1,u),fun (x,y,u) => (x,y-1,u),
    by rintro ⟨x,y,u⟩; simp,by rintro ⟨x,y,u⟩; simp⟩,fun _ => 0⟩
def hzMove : Move HState :=
  ⟨⟨fun (x,y,u) => (x,y,u+1),fun (x,y,u) => (x,y,u-1),
    by rintro ⟨x,y,u⟩; simp,by rintro ⟨x,y,u⟩; simp⟩,fun _ => 0⟩

def heisAction : FreeGroup (Fin 3) →* Move HState :=
  lift (fun i => if i = 0 then hxMove else if i = 1 then hyMove else hzMove)

private theorem heisCells :
    let R := heisR (of (0 : Fin 3)) (of 1) (of 2)
    ∀ r ∈ R, ∀ g, (heisAction r).act g = g ∧ |(heisAction r).fee g| ≤ 1 := by
  dsimp only [heisR]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  rintro r (rfl|rfl|rfl) ⟨x,y,u⟩ <;>
    norm_num [defect,commW,conjW,heisAction,show ∀ a : Move HState, (a⁻¹).act = a.act.symm from
      fun _ => rfl,hxMove,hyMove,hzMove,abs_le] <;> omega

private theorem hxPow (n : ℕ) (x y u : ℤ) :
    (hxMove^n).act (x,y,u) = (x+n,y,u-n*y) ∧
    2*(hxMove^n).fee (x,y,u) = 2*n*u-n*(n-1)*y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Move.mul_act,Move.mul_fee,ih.1]
    constructor
    · simp [hxMove]; constructor <;> ring
    · change 2*((hxMove^n).fee (x,y,u) + (u-n*y)) = _
      rw [mul_add,ih.2,Int.natCast_succ]; ring

private theorem hyPow (n : ℕ) (x y u : ℤ) :
    (hyMove^n).act (x,y,u) = (x,y+n,u) ∧ (hyMove^n).fee (x,y,u) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Move.mul_act,Move.mul_fee,ih.1,ih.2]
    simp [hyMove,add_assoc]


theorem moveDifference (a b : Move A) (p q : A) (e : a.act p = b.act q) :
    (a*b⁻¹).act p = q ∧ (a*b⁻¹).fee p = a.fee p - b.fee q := by
  simp [e,sub_eq_add_neg]

theorem moveComm (a b : Move A) (p q : A) (e : b.act (a.act p) = a.act (b.act q)) :
    (commW a b).act p = q ∧ (commW a b).fee p =
      a.fee p + b.fee (a.act p) - (b.fee q + a.fee (b.act q)) := by
  simpa only [commW,conjW,mul_inv_rev,mul_assoc] using! moveDifference (a*b) (b*a) p q e

private theorem hInner (n : ℕ) (x y u : ℤ) :
    let k := commW (hxMove^n) (hyMove^n)
    k.act (x,y,u) = (x,y,u+(n:ℤ)^2) ∧
      2*k.fee (x,y,u) = -2*(n:ℤ)^3+n*(n-1)*n := by
  obtain ⟨a,b⟩ := moveComm (hxMove^n) (hyMove^n) (x,y,u) (x,y,u+(n:ℤ)^2) (by
    rw [(hxPow ..).1,(hyPow ..).1,(hyPow ..).1,(hxPow ..).1]
    congr 2; ring)
  refine ⟨a,?_⟩
  rw [b,(hxPow ..).1,(hyPow ..).1,(hyPow ..).2,(hyPow ..).2,add_zero,zero_add,
    mul_sub,(hxPow ..).2,(hxPow ..).2]
  ring

private theorem hOuter (n : ℕ) :
    (commW (commW (hxMove^n) (hyMove^n)) (hxMove^n)).fee (0,0,0) = (n:ℤ)^3 := by
  have b := (moveComm (commW (hxMove^n) (hyMove^n)) (hxMove^n)
    (0,0,0) (0,0,0) (by rw [(hInner ..).1,(hxPow ..).1,(hxPow ..).1,(hInner ..).1]; simp)).2
  apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
  rw [b,(hInner ..).1,(hxPow ..).1,mul_sub,mul_add,mul_add,(hInner ..).2,
    (hInner ..).2,(hxPow ..).2,(hxPow ..).2]
  ring

theorem heisenberg_homological_floor (m : ℕ) {l}
    (h : HomFill (heisR (of (0 : Fin 3)) (of 1) (of 2))
      (heisLoop (of 0) (of 1) (2^m)) l) : 8^m ≤ l.length := by
  have b := gersten_bound (ρ := heisAction) (fun r hr g => (heisCells r hr g).1)
    (fun r hr g => (heisCells r hr g).2) (0,0,0) h
  have e (n : ℕ) : heisAction (heisLoop (of 0) (of 1) n) =
      commW (commW (hxMove^n) (hyMove^n)) (hxMove^n) := by
    norm_num [heisAction,heisLoop,commW,conjW]
  rw [e,hOuter,abs_of_nonneg (by positivity)] at b
  rw [show (8:ℕ)^m = (2^m)^3 by rw [← pow_mul,mul_comm,pow_mul]; rfl]
  exact_mod_cast b

abbrev BSState := ℚ × ℤ

def evenShift (s : ℚ) : Prop := ∃ k : ℤ, s = 2*k

open scoped Classical in
def paritySign (s : ℚ) : ℤ :=
  if evenShift s then 1 else if evenShift (s-1) then -1 else 0

def gamma_both (s : ℚ) (t : ℤ) : ℤ := paritySign s * (2^t.toNat-1)

private theorem evenTranslate (s : ℚ) (k : ℤ) :
    evenShift (s+2*k) ↔ evenShift s := by
  constructor
  · rintro ⟨l,h⟩; exact ⟨l-k,by push_cast; linarith⟩
  · rintro ⟨l,h⟩; exact ⟨l+k,by push_cast; linarith⟩

private theorem parityTranslate (s : ℚ) (k : ℤ) : paritySign (s+2*k) = paritySign s := by
  unfold paritySign
  rw [evenTranslate,show s+2*k-1 = s-1+2*k by ring,evenTranslate]

private theorem dbound (s : ℚ) (t : ℤ) :
    |gamma_both s (t+1) - (gamma_both s t + gamma_both (s+2^t) t)| ≤ 1 := by
  have b : |paritySign s| ≤ 1 := by unfold paritySign; split_ifs <;> decide
  rcases lt_trichotomy t 0 with h|h|h
  · simp [gamma_both,show (t+1).toNat = 0 by omega,show t.toNat = 0 by omega]
  · simpa [h,gamma_both] using b
  · have p : paritySign (s+2^t) = paritySign s := by
      have e : (2:ℚ)^t = 2*((2^((t-1).toNat) : ℤ) : ℚ) := by
        push_cast
        rw [← pow_succ',← zpow_natCast,show (((t-1).toNat+1:ℕ) : ℤ) = t by omega]
      rw [e,parityTranslate]
    unfold gamma_both
    rw [p,show (t+1).toNat = t.toNat+1 by omega,pow_succ]
    convert b using 2
    ring

def baMove : Move BSState :=
  ⟨⟨fun (s,t) => (s+2^t,t),fun (s,t) => (s-2^t,t),
    by rintro ⟨s,t⟩; simp,by rintro ⟨s,t⟩; simp⟩,fun p => gamma_both p.1 p.2⟩

def bbMove : Move BSState :=
  ⟨⟨fun (s,t) => (s,t+1),fun (s,t) => (s,t-1),
    by rintro ⟨s,t⟩; simp,by rintro ⟨s,t⟩; simp⟩,fun _ => 0⟩

def bsAction : FreeGroup Bool →* Move BSState := lift (fun b => if b then bbMove else baMove)
def bsRel := conjW (of true) (of false) * (of false * of false)⁻¹
def bsLoop (n : ℕ) := commW (conjW (of true ^ n) (of false)) (of false)

private theorem bsCell (s : ℚ) (t : ℤ) :
    (bsAction bsRel).act (s,t) = (s,t) ∧ |(bsAction bsRel).fee (s,t)| ≤ 1 := by
  have e : bsAction bsRel = (bbMove*baMove) * (baMove*baMove*bbMove)⁻¹ := by
    simp [bsAction,bsRel,conjW,mul_assoc]
  rw [e]
  obtain ⟨a,b⟩ := moveDifference (bbMove*baMove) (baMove*baMove*bbMove) (s,t) (s,t)
    (by simp [baMove,bbMove,zpow_add₀ (show (2:ℚ) ≠ 0 by decide)]; ring)
  exact ⟨a,by rw [b]; simpa [baMove,bbMove] using dbound s t⟩

private theorem bbPow (n : ℕ) (s : ℚ) (t : ℤ) :
    (bbMove^n).act (s,t) = (s,t+n) ∧ (bbMove^n).fee (s,t) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Move.mul_act,Move.mul_fee,ih.1,ih.2]
    simp [bbMove,add_assoc]

private theorem bsHigh (n : ℕ) (s : ℚ) :
    (conjW (bbMove^n) baMove).act (s,0) = (s+2^n,0) ∧
    (conjW (bbMove^n) baMove).fee (s,0) = gamma_both s n := by
  have h := moveDifference (bbMove^n*baMove) (bbMove^n) (s,0) (s+2^n,0)
    (by rw [Move.mul_act,(bbPow ..).1,(bbPow ..).1]; simp [baMove])
  rw [Move.mul_fee (bbMove^n) baMove,(bbPow ..).1,(bbPow ..).2,(bbPow ..).2] at h
  simpa [conjW,show baMove.fee = (fun p => gamma_both p.1 p.2) from rfl] using h

theorem bs12_two_adic_gersten_cochain (n : ℕ) :
    (∀ g, (bsAction bsRel).act g = g ∧ |(bsAction bsRel).fee g| ≤ 1) ∧
    (bsAction (bsLoop n)).fee (0,0) = 2*((2:ℤ)^n-1) := by
  refine ⟨fun g => bsCell g.1 g.2,?_⟩
  have e : bsAction (bsLoop n) = commW (conjW (bbMove^n) baMove) baMove := by
    simp [bsAction,bsLoop,commW,conjW]
  have t : ∀ s : ℚ, baMove.act (s,0) = (s+1,0) := by simp [baMove]
  have z : ∀ s : ℚ, baMove.fee (s,0) = 0 := by simp [baMove,gamma_both]
  have a : evenShift 0 := ⟨0,by simp⟩
  have b : ¬ evenShift 1 := by
    rintro ⟨k,h⟩
    have h' : (1:ℤ) = 2*k := by exact_mod_cast h
    omega
  have h := (moveComm (conjW (bbMove^n) baMove) baMove (0,0) (0,0) (by
    rw [(bsHigh ..).1,t,t,(bsHigh ..).1]; simp [add_comm])).2
  rw [e,h,(bsHigh ..).1,t,z,z,(bsHigh ..).2,(bsHigh ..).2]
  simp [gamma_both,paritySign,a,b]
  ring


private theorem bsSheet (n : ℕ) :
    AreaLE {bsRel} (conjW (of true ^ n) (of false) * (of false^(2^n))⁻¹) (2^n-1) := by
  induction n with
  | zero => exact ⟨[],by simp,by simp [conjW],by simp⟩
  | succ n ih =>
    have q := ((AreaLE.rel (Set.mem_singleton bsRel)).shift (of true ^ n)).mul
      (ih.mul (ih.shift (of false^(2^n))))
    rw [show (2:ℕ)^(n+1) = 2^n*2 by rw [pow_succ],pow_mul,sq,pow_succ]
    convert q using 1
    · unfold bsRel conjW; group
    · have : 0 < (2:ℕ)^n := by positivity
      omega

theorem bs12_homological_area_exact (n : ℕ) :
    AreaLE {bsRel} (bsLoop n) (2*(2^n-1)) ∧
    ∀ l, HomFill {bsRel} (bsLoop n) l → 2*(2^n-1) ≤ l.length := by
  constructor
  · rw [two_mul]
    convert (bsSheet n).mul ((bsSheet n).inv.shift (of false)) using 1
    unfold bsLoop commW conjW
    have c := (Commute.refl (of false)).pow_right (2^n)
    simp only [mul_inv_rev,inv_inv,mul_assoc]
    rw [← mul_assoc (of false) ((of false)^(2^n)),c.eq]
    group
  · intro l h
    obtain ⟨a,b⟩ := bs12_two_adic_gersten_cochain n
    have k := gersten_bound (ρ := bsAction) (by rintro _ (rfl : _ = bsRel) g; exact (a g).1)
      (by rintro _ (rfl : _ = bsRel) g; exact (a g).2) (0,0) h
    rw [b] at k
    have e := (le_abs_self _).trans k
    have z : 1 ≤ (2:ℕ)^n := by exact Nat.one_le_pow _ _ (by decide)
    have t : (2:ℤ)*(↑((2:ℕ)^n)-1) ≤ l.length := by simpa using e
    omega

end
end RhoFloor.Track56
