module

public import RhoFloor.Secp256k1
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Tauto

/-! # Resolution on finite propositional formulas

Traces are stored newest first. Membership in the tail of a line permits arbitrary
reuse, including reuse of the same line by several subsequent inferences.
Weakening is an explicit one-parent rule. Unfolding a tree into a trace preserves
its node count and maximum width exactly.

* `bsw_tree_size_lower` and `bsw_dag_size_width` are the tree and general-DAG
  size–width tradeoffs of Ben-Sasson and Wigderson (2001). The DAG recursion
  counts occurrences of wide lines and inducts on the remaining trace support.
* `resWidth_ge_of_adversary` is the lower-bound direction of the partial-assignment
  width game. For unary PHP the matching strategy yields width at least m.
  A separate branch-counting argument gives at least 2^(m−1) tree nodes.
* General-DAG bounds for two compact address encodings appear in
  `binaryPHP_dag_size_lower` and `thresholdPHP_dag_size_lower`.
  The latter uses only clauses of width at most eight.
* `grid_cut_product` counts ordered vertex pairs across a torus cut by routing
  in coordinate order. Least supports for parity implications give a width
  bound, then `grid_dag_size_lower` gives 2^(m/7776) lines for side length m.
* `curveChecks_iff` identifies the degree-six parity relation with a local
  sum of small multiples of the secp256k1 generator. Eliminating the local
  pair counts gives exactly the same CNF.
-/

@[expose] public section

namespace RhoFloor.ResolutionProofFloor

abbrev Lit (n : ℕ) := Fin n × Bool
abbrev Clause (n : ℕ) := Finset (Lit n)
abbrev CNF (n : ℕ) := Finset (Clause n)

variable {n : ℕ} {F : CNF n} {C A B : Clause n}

def initWidth (F : CNF n) := F.sup Finset.card
def evalLit (a : Fin n → Bool) (l : Lit n) := a l.1 = l.2
def evalClause (a : Fin n → Bool) (C : Clause n) := ∃ l ∈ C, evalLit a l
def evalCNF (a : Fin n → Bool) (F : CNF n) := ∀ C ∈ F, evalClause a C
def Unsat (F : CNF n) := ∀ a, ¬ evalCNF a F

def IsResolvent (A B C : Clause n) :=
  ∃ v : Fin n, (v, true) ∈ A ∧ (v, false) ∈ B ∧
    C = A.erase (v, true) ∪ B.erase (v, false)

inductive Rule (F : CNF n) (s : List (Clause n)) : Clause n → Prop
  | input {C : Clause n} : C ∈ F → Rule F s C
  | weaken {A C : Clause n} : A ∈ s → A ⊆ C → Rule F s C
  | resolve {A B C : Clause n} : A ∈ s → B ∈ s → IsResolvent A B C → Rule F s C

inductive Trace (F : CNF n) : List (Clause n) → Prop
  | nil : Trace F []
  | cons {s C} : Trace F s → Rule F s C → Trace F (C :: s)

structure ResProof (F : CNF n) where
  steps : List (Clause n)
  valid : Trace F steps
  ends : steps.head? = some ∅

def traceWidth (s : List (Clause n)) := s.foldr (fun C w => max C.card w) 0
def ResProof.size (p : ResProof F) := p.steps.length
def ResProof.width (p : ResProof F) := traceWidth p.steps
def HasResWidth (F : CNF n) (w : ℕ) := ∃ p : ResProof F, p.width ≤ w
noncomputable def minResWidth (F : CNF n) : ℕ := by
  classical
  exact if h : ∃ w, HasResWidth F w then Nat.find h else 0

theorem minResWidth_le {w : ℕ} (h : HasResWidth F w) : minResWidth F ≤ w := by
  classical
  simpa [minResWidth, show ∃ u, HasResWidth F u from ⟨w,h⟩] using
    (Nat.find_min' (show ∃ u, HasResWidth F u from ⟨w,h⟩) h)

theorem minResWidth_attained (p : ResProof F) : HasResWidth F (minResWidth F) := by
  classical
  have h : ∃ w, HasResWidth F w := ⟨p.width,p,le_rfl⟩
  simpa [minResWidth,h] using Nat.find_spec h

inductive Tree (F : CNF n) : Clause n → Type
  | input {C : Clause n} : C ∈ F → Tree F C
  | weaken {A C : Clause n} : Tree F A → A ⊆ C → Tree F C
  | resolve {A B C : Clause n} : Tree F A → Tree F B → IsResolvent A B C → Tree F C

abbrev TreeResProof (F : CNF n) := Tree F ∅

def Tree.treeSize : {C : Clause n} → Tree F C → ℕ
  | _, .input _ => 1
  | _, .weaken t _ => t.treeSize + 1
  | _, .resolve t u _ => t.treeSize + u.treeSize + 1

def Tree.treeWidth : {C : Clause n} → Tree F C → ℕ
  | C, .input _ => C.card
  | C, .weaken t _ => max C.card t.treeWidth
  | C, .resolve t u _ => max C.card (max t.treeWidth u.treeWidth)

theorem Rule.mono {s t : List (Clause n)} (h : Rule F s C)
    (f : ∀ D ∈ s, D ∈ t) : Rule F t C := by
  cases h with
  | input h => exact .input h
  | weaken h sub => exact .weaken (f _ h) sub
  | resolve h j r => exact .resolve (f _ h) (f _ j) r

theorem traceAppend {s t : List (Clause n)} (h : Trace F s) (j : Trace F t) :
    Trace F (s ++ t) := by
  induction h with
  | nil => exact j
  | cons _ rule ih => exact .cons ih (rule.mono (by simp_all))

def Tree.lines : {C : Clause n} → Tree F C → List (Clause n)
  | C, .input _ => [C]
  | C, .weaken t _ => C :: t.lines
  | C, .resolve t u _ => C :: (t.lines ++ u.lines)

theorem rootMem (t : Tree F C) : C ∈ t.lines := by cases t <;> simp [Tree.lines]
theorem linesValid (t : Tree F C) : Trace F t.lines := by
  induction t with
  | input h => exact .cons .nil (.input h)
  | weaken t h ih => exact .cons ih (.weaken (rootMem t) h)
  | resolve t u h ih jh =>
    exact .cons (traceAppend ih jh) (.resolve (List.mem_append_left _ (rootMem t))
      (List.mem_append_right _ (rootMem u)) h)

def treeToDAG (t : TreeResProof F) : ResProof F :=
  ⟨t.lines, linesValid t, by cases t <;> rfl⟩

theorem treeToDAG_size (t : TreeResProof F) : (treeToDAG t).size = t.treeSize := by
  suffices ∀ {D}, (u : Tree F D) → u.lines.length = u.treeSize from this t
  intro D u
  induction u <;> simp_all [Tree.lines, Tree.treeSize]

theorem widthAppend (s t : List (Clause n)) :
    traceWidth (s ++ t) = max (traceWidth s) (traceWidth t) := by
  induction s with
  | nil => simp [traceWidth]
  | cons a s ih => change max _ (traceWidth (s ++ t)) = max (max _ _) _; rw [ih, max_assoc]; rfl

theorem treeToDAG_width (t : TreeResProof F) : (treeToDAG t).width = t.treeWidth := by
  suffices ∀ {D}, (u : Tree F D) → traceWidth u.lines = u.treeWidth from this t
  intro D u
  induction u <;> simp_all [Tree.lines, Tree.treeWidth, show ∀ (E : Clause n) s,
    traceWidth (E :: s) = max E.card (traceWidth s) from fun _ _ => rfl, widthAppend,
    show traceWidth ([] : List (Clause n)) = 0 from rfl]

theorem resolveSound {a : Fin n → Bool} (r : IsResolvent A B C)
    (ha : evalClause a A) (hb : evalClause a B) : evalClause a C := by
  obtain ⟨v,_,_,rfl⟩ := r
  obtain ⟨l,hl,el⟩ := ha
  obtain ⟨j,hj,ej⟩ := hb
  by_cases h : l = (v,true)
  · subst l
    have ne : j ≠ (v,false) := by rintro rfl; simp_all [evalLit]
    exact ⟨j, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨ne,hj⟩), ej⟩
  · exact ⟨l, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h,hl⟩), el⟩

theorem headMem {s : List (Clause n)} (h : s.head? = some C) : C ∈ s := by
  cases s <;> simp_all

theorem resProof_sound (p : ResProof F) : Unsat F := by
  intro a ha
  have aux {s} (hs : Trace F s) : ∀ D ∈ s, evalClause a D := by
    induction hs with
    | nil => simp
    | cons _ rule ih =>
      intro D hd
      rcases List.mem_cons.mp hd with rfl | h
      · cases rule with
        | input h => exact ha _ h
        | weaken h sub => obtain ⟨l,hl,el⟩ := ih _ h; exact ⟨l,sub hl,el⟩
        | resolve h j r => exact resolveSound r (ih _ h) (ih _ j)
      · exact ih _ h
  simpa [evalClause] using aux p.valid _ (headMem p.ends)

theorem treeResProof_sound (p : TreeResProof F) : Unsat F := resProof_sound (treeToDAG p)

def restrictCNF (F : CNF n) (v : Fin n) (b : Bool) : CNF n :=
  (F.filter fun D => (v,b) ∉ D).image fun D => D.erase (v,!b)

def restrictLines (s : List (Clause n)) (v : Fin n) (b : Bool) :=
  (s.filter fun D => decide ((v,b) ∉ D)).map fun D => D.erase (v,!b)

def wideCount (p : ResProof F) (d : ℕ) := (p.steps.filter fun D => decide (d < D.card)).length

private theorem restrictRule {s : List (Clause n)} (r : Rule F s C)
    (v : Fin n) (b : Bool) (hc : (v,b) ∉ C) :
    Rule (restrictCNF F v b) (restrictLines s v b) (C.erase (v,!b)) := by
  have mem {D : Clause n} (hd : D ∈ s) (hn : (v,b) ∉ D) :
      D.erase (v,!b) ∈ restrictLines s v b :=
    List.mem_map.mpr ⟨D, by simp [hd, hn], rfl⟩
  cases r with
  | input h =>
    exact .input (Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨h,hc⟩, rfl⟩)
  | weaken h sub => exact .weaken (mem h (fun e => hc (sub e))) (Finset.erase_subset_erase _ sub)
  | @resolve A B _ ha hb r =>
    obtain ⟨u, hu, hf, rfl⟩ := r
    simp only [Finset.mem_union, Finset.mem_erase, not_or] at hc
    by_cases huv : u = v
    · subst u
      cases b with
      | true =>
        apply Rule.weaken (mem hb (by simpa using hc.2))
        intro l hl
        simp only [Bool.not_true, Finset.mem_erase, Finset.mem_union] at hl ⊢
        exact ⟨hl.1, Or.inr hl⟩
      | false =>
        apply Rule.weaken (mem ha (by simpa using hc.1))
        intro l hl
        simp only [Bool.not_false, Finset.mem_erase, Finset.mem_union] at hl ⊢
        exact ⟨hl.1, Or.inl hl⟩
    · have hp : (v,b) ≠ (u,true) := by grind
      have hn : (v,b) ≠ (u,false) := by grind
      apply Rule.resolve (mem ha (fun h => hc.1 ⟨hp,h⟩)) (mem hb (fun h => hc.2 ⟨hn,h⟩))
      refine ⟨u, Finset.mem_erase.mpr ⟨by grind,hu⟩, Finset.mem_erase.mpr ⟨by grind,hf⟩, ?_⟩
      ext l
      simp only [Finset.mem_union, Finset.mem_erase]
      tauto

theorem restrictTrace {s : List (Clause n)} (h : Trace F s) (v : Fin n) (b : Bool) :
    Trace (restrictCNF F v b) (restrictLines s v b) := by
  induction h with
  | nil => exact .nil
  | @cons s C _ r ih =>
    by_cases hc : (v,b) ∈ C
    · simpa [restrictLines, hc] using ih
    · simpa [restrictLines, hc] using Trace.cons ih (restrictRule r v b hc)

def restrict_resProof (p : ResProof F) (v : Fin n) (b : Bool) : ResProof (restrictCNF F v b) :=
  ⟨restrictLines p.steps v b, restrictTrace p.valid v b, by
    obtain ⟨s,h⟩ := List.head?_eq_some_iff.mp p.ends
    simp [h,restrictLines]⟩

theorem restrict_resProof_mem (p : ResProof F) (v : Fin n) (b : Bool) (D : Clause n) :
    D ∈ (restrict_resProof p v b).steps ↔
      ∃ C ∈ p.steps, (v,b) ∉ C ∧ C.erase (v,!b) = D := by
  simp [restrict_resProof,restrictLines,List.mem_map,List.mem_filter,and_assoc]

theorem restrict_resProof_no_pivot (p : ResProof F) (v : Fin n) (b c : Bool) (D : Clause n)
    (hD : D ∈ (restrict_resProof p v b).steps) : (v,c) ∉ D := by
  obtain ⟨C,_,hn,rfl⟩ := (restrict_resProof_mem p v b D).mp hD
  cases b <;> cases c <;> simp_all

theorem restrict_size (p : ResProof F) (v : Fin n) (b : Bool) :
    (restrict_resProof p v b).size ≤ p.size := by
  simp [ResProof.size, restrict_resProof, restrictLines, List.length_filter_le]

theorem width_le_iff {s : List (Clause n)} {w : ℕ} :
    traceWidth s ≤ w ↔ ∀ C ∈ s, C.card ≤ w := by
  induction s with
  | nil => simp [traceWidth]
  | cons C s ih => change max C.card (traceWidth s) ≤ w ↔ _; simp [ih]

theorem restrict_width (p : ResProof F) (v : Fin n) (b : Bool) :
    (restrict_resProof p v b).width ≤ p.width := by
  apply width_le_iff.mpr
  intro D h
  change D ∈ (p.steps.filter _).map (fun E => E.erase (v,!b)) at h
  obtain ⟨C,hC,rfl⟩ := List.mem_map.mp h
  exact (Finset.card_le_card (Finset.erase_subset _ _)).trans
    (width_le_iff.mp (le_refl p.width) _ (List.mem_filter.mp hC).1)

/-- A partial assignment is a finite set of variable/value pairs with unique values. -/
def Consistent (r : Finset (Lit n)) := ∀ v b, (v,b) ∈ r → (v,!b) ∉ r
def flip (l : Lit n) : Lit n := (l.1,!l.2)
def falsifies (r : Finset (Lit n)) (D : Clause n) := ∀ l ∈ D, flip l ∈ r

structure WidthAdversary (F : CNF n) (k : ℕ) where
  family : Set (Finset (Lit n))
  nonempty : family.Nonempty
  consistent : ∀ r ∈ family, Consistent r
  bounded : ∀ r ∈ family, r.card ≤ k
  downward : ∀ r ∈ family, ∀ s ⊆ r, s ∈ family
  safe : ∀ r ∈ family, ∀ D ∈ F, ¬ falsifies r D
  extend : ∀ r ∈ family, r.card < k → ∀ v, ∃ b, insert (v,b) r ∈ family

theorem resWidth_ge_of_adversary {k : ℕ} (H : WidthAdversary F k) (p : ResProof F) :
    k ≤ p.width := by
  by_contra! hw
  have aux {s} (hs : Trace F s) (hwidth : traceWidth s < k) :
      ∀ D ∈ s, ∀ r ∈ H.family, ¬ falsifies r D := by
    induction hs with
    | nil => simp
    | @cons s C _ rule ih =>
      change max C.card (traceWidth s) < k at hwidth
      obtain ⟨hc,hs⟩ := max_lt_iff.mp hwidth
      intro D hd r hr hf
      rcases List.mem_cons.mp hd with rfl | h
      · cases rule with
        | input h => exact H.safe _ hr _ h hf
        | weaken h hsub => exact ih hs _ h _ hr (fun l hl => hf l (hsub hl))
        | @resolve A B _ ha hb res =>
          obtain ⟨v,_,_,eq⟩ := res
          let q := D.image flip
          have hq : q ∈ H.family :=
            H.downward _ hr _ (by intro l hl; obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hl; exact hf _ hj)
          obtain ⟨b,he⟩ := H.extend _ hq (lt_of_le_of_lt Finset.card_image_le hc) v
          have mem {l} (h : l ∈ D) : flip l ∈ insert (v,b) q :=
            Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h)
          cases b
          · apply ih hs _ ha _ he
            intro l hl
            by_cases hp : l = (v,true)
            · simp [hp,flip]
            · apply mem; rw [eq]; exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hp,hl⟩)
          · apply ih hs _ hb _ he
            intro l hl
            by_cases hp : l = (v,false)
            · simp [hp,flip]
            · apply mem; rw [eq]; exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hp,hl⟩)
      · exact ih hs _ h _ hr hf
  obtain ⟨r,hr⟩ := H.nonempty
  exact aux p.valid hw _ (headMem p.ends) _ hr (by simp [falsifies])

theorem restrictTree {D : Clause n} (t : Tree F D) (v : Fin n) (b : Bool)
    (hd : (v,b) ∉ D) : ∃ u : Tree (restrictCNF F v b) (D.erase (v,!b)),
      u.treeSize ≤ t.treeSize ∧ u.treeWidth ≤ t.treeWidth := by
  have card (E : Clause n) : (E.erase (v,!b)).card ≤ E.card := Finset.card_le_card (Finset.erase_subset ..)
  induction t with
  | input h =>
    exact ⟨.input (Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨h,hd⟩,rfl⟩), le_rfl, card _⟩
  | @weaken A D t sub ih =>
    obtain ⟨u,hs,hw⟩ := ih (fun h => hd (sub h))
    exact ⟨.weaken u (Finset.erase_subset_erase _ sub), by simpa [Tree.treeSize],
      max_le_max (card _) hw⟩
  | @resolve A B D t s res ih jh =>
    obtain ⟨x,hx,hy,rfl⟩ := res
    simp only [Finset.mem_union, Finset.mem_erase, not_or] at hd
    by_cases e : x = v
    · subst x
      cases b with
      | true =>
        obtain ⟨u,hs,hw⟩ := jh (by simpa using hd.2)
        have sub : B.erase (v,false) ⊆ (A.erase (v,true) ∪ B.erase (v,false)).erase (v,false) := by
          intro l hl
          simp only [Finset.mem_erase, Finset.mem_union] at hl ⊢
          exact ⟨hl.1, Or.inr hl⟩
        refine ⟨u.weaken sub, ?_, ?_⟩
        · simp only [Tree.treeSize]; omega
        · simp only [Tree.treeWidth]; exact max_le_max (card _) (le_max_of_le_right hw)
      | false =>
        obtain ⟨u,hs,hw⟩ := ih (by simpa using hd.1)
        have sub : A.erase (v,true) ⊆ (A.erase (v,true) ∪ B.erase (v,false)).erase (v,true) := by
          intro l hl
          simp only [Finset.mem_erase, Finset.mem_union] at hl ⊢
          exact ⟨hl.1, Or.inl hl⟩
        refine ⟨u.weaken sub, ?_, ?_⟩
        · simp only [Tree.treeSize]; omega
        · simp only [Tree.treeWidth]; exact max_le_max (card _) (le_max_of_le_left hw)
    · obtain ⟨u,us,uw⟩ := ih (fun h => hd.1 ⟨by grind,h⟩)
      obtain ⟨w,ws,ww⟩ := jh (fun h => hd.2 ⟨by grind,h⟩)
      have r : IsResolvent (A.erase (v,!b)) (B.erase (v,!b))
          ((A.erase (x,true) ∪ B.erase (x,false)).erase (v,!b)) := by
        refine ⟨x,Finset.mem_erase.mpr ⟨by grind,hx⟩, Finset.mem_erase.mpr ⟨by grind,hy⟩,?_⟩
        ext l
        simp only [Finset.mem_union, Finset.mem_erase]
        tauto
      refine ⟨u.resolve w r, ?_, ?_⟩
      · simp only [Tree.treeSize]; omega
      · simp only [Tree.treeWidth]; exact max_le_max (card _) (max_le_max uw ww)

theorem restrict_treeRefutation (p : TreeResProof F) (v : Fin n) (b : Bool) :
    ∃ q : TreeResProof (restrictCNF F v b),
      q.treeSize ≤ p.treeSize ∧ q.treeWidth ≤ p.treeWidth := by
  simpa only [Finset.erase_empty] using restrictTree p v b (by simp)

theorem restrict_initWidth (F : CNF n) (v : Fin n) (b : Bool) :
    initWidth (restrictCNF F v b) ≤ initWidth F := by
  apply Finset.sup_le
  intro C hc
  obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp hc
  exact (Finset.card_le_card (Finset.erase_subset ..)).trans (Finset.le_sup (Finset.mem_filter.mp ha).1)

/-- Bounded derivability of an arbitrary clause. -/
def Derives (F : CNF n) (w : ℕ) (C : Clause n) := ∃ t : Tree F C, t.treeWidth ≤ w

theorem Derives.mono {w z : ℕ} (h : Derives F w C) (hw : w ≤ z) : Derives F z C :=
  h.imp fun _ ht => ht.trans hw

theorem Derives.input {w : ℕ} (h : C ∈ F) (hw : C.card ≤ w) : Derives F w C :=
  ⟨.input h,hw⟩

theorem Derives.weaken {w : ℕ} (h : Derives F w A) (hs : A ⊆ C) (hw : C.card ≤ w) :
    Derives F w C := by
  obtain ⟨t,ht⟩ := h
  exact ⟨.weaken t hs,max_le hw ht⟩

theorem Derives.resolve {w : ℕ} (h : Derives F w A) (j : Derives F w B)
    (r : IsResolvent A B C) (hw : C.card ≤ w) : Derives F w C := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨u,hu⟩ := j
  exact ⟨.resolve t u r,max_le hw (max_le ht hu)⟩

private theorem treeMap {G : CNF n} {w z : ℕ} (f : Clause n → Clause n)
    (hi : ∀ A ∈ G, A.card ≤ w → Derives F z (f A))
    (hm : ∀ {A B}, A ⊆ B → f A ⊆ f B)
    (hr : ∀ {A B C}, IsResolvent A B C → IsResolvent (f A) (f B) (f C))
    (hc : ∀ A, A.card ≤ w → (f A).card ≤ z)
    (t : Tree G C) (ht : t.treeWidth ≤ w) : Derives F z (f C) := by
  induction t with
  | input h => exact hi _ h ht
  | weaken t sub ih =>
    obtain ⟨h1,h2⟩ := max_le_iff.mp ht
    exact (ih h2).weaken (hm sub) (hc _ h1)
  | resolve t u r ih jh =>
    obtain ⟨h1,h2⟩ := max_le_iff.mp ht
    obtain ⟨h3,h4⟩ := max_le_iff.mp h2
    exact (ih h3).resolve (jh h4) (hr r) (hc _ h1)

private theorem liftUnit {w z : ℕ} (v : Fin n) (b : Bool) (hz : initWidth F ≤ z)
    (hw : w + 1 ≤ z) (h : Derives (restrictCNF F v b) w ∅) :
    Derives F z {(v,!b)} := by
  obtain ⟨t,ht⟩ := h
  let f := fun (C : Clause n) => insert (v,!b) C
  have card (D : Clause n) (hd : D.card ≤ w) : (f D).card ≤ z :=
    (Finset.card_insert_le ..).trans (by omega)
  apply treeMap f _ (fun sub => Finset.insert_subset_insert _ sub) _ card t ht
  · intro A ha hA
    obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp ha
    apply (Derives.input (Finset.mem_filter.mp hD).1 ((Finset.le_sup (Finset.mem_filter.mp hD).1).trans hz)).weaken _ (card _ hA)
    intro l hl
    simp [f]
    tauto
  · intro A B C r
    obtain ⟨x,hx,hy,rfl⟩ := r
    refine ⟨x,Finset.mem_insert_of_mem hx,Finset.mem_insert_of_mem hy,?_⟩
    ext l
    simp only [f,Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
    grind

private theorem runWithUnit {w : ℕ} (v : Fin n) (b : Bool) (hz : initWidth F ≤ w)
    (unit : Derives F w {(v,b)}) (h : Derives (restrictCNF F v b) w ∅) :
    Derives F w ∅ := by
  obtain ⟨t,ht⟩ := h
  apply treeMap id _ (fun h => h) (fun h => h) (fun _ h => h) t ht
  intro A ha hA
  obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp ha
  have base := Derives.input (Finset.mem_filter.mp hD).1 ((Finset.le_sup (Finset.mem_filter.mp hD).1).trans hz)
  by_cases he : (v,!b) ∈ D
  · cases b
    · apply base.resolve unit _ hA
      exact ⟨v,he,by simp,by simp⟩
    · apply unit.resolve base _ hA
      exact ⟨v,by simp,he,by simp⟩
  · simpa [Finset.erase_eq_of_notMem he] using base

theorem combineBranches {w z : ℕ} (v : Fin n) (b : Bool) (hz : initWidth F ≤ z)
    (hw : w + 1 ≤ z) (small : Derives (restrictCNF F v b) w ∅)
    (large : Derives (restrictCNF F v (!b)) z ∅) : Derives F z ∅ :=
  runWithUnit v (!b) hz (liftUnit v b hz hw small) large

private theorem treeSize_pos (t : Tree F C) : 0 < t.treeSize := by
  cases t <;> simp [Tree.treeSize]

private theorem restrictUnitTree (v : Fin n) (b : Bool) (t : Tree F {(v,!b)}) :
    ∃ u : TreeResProof (restrictCNF F v b), u.treeSize ≤ t.treeSize := by
  obtain ⟨u,hs,_⟩ := restrictTree t v b (by cases b <;> simp)
  have transport {E : Clause n} (eq : E = ∅) (q : Tree (restrictCNF F v b) E)
      (hq : q.treeSize ≤ t.treeSize) : ∃ w : TreeResProof (restrictCNF F v b), w.treeSize ≤ t.treeSize := by
    subst E
    exact ⟨q,hq⟩
  exact transport (by simp) u hs

private theorem treeBoundAux (N : ℕ) : ∀ {F : CNF n} (t : TreeResProof F) (b : ℕ),
    t.treeSize = N → t.treeSize < 2 ^ (b+1) → Derives F (initWidth F + b) ∅ := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro F t b hN hsize
    cases t with
    | input h => exact .input h (by simp)
    | @weaken A _ t h =>
      have eq : A = ∅ := Finset.subset_empty.mp h
      subst A
      simp only [Tree.treeSize] at hN hsize
      exact ih _ (by omega) t b rfl (by omega)
    | @resolve A B _ t u res =>
      obtain ⟨v,ha,hb,he⟩ := res
      have hA : A = {(v,true)} := by
        ext l
        simp only [Finset.mem_singleton]
        constructor
        · intro hl
          by_contra h
          have := Finset.mem_union_left (B.erase (v,false)) (Finset.mem_erase.mpr ⟨h,hl⟩)
          simp [← he] at this
        · rintro rfl; exact ha
      have hB : B = {(v,false)} := by
        ext l
        simp only [Finset.mem_singleton]
        constructor
        · intro hl
          by_contra h
          have := Finset.mem_union_right (A.erase (v,true)) (Finset.mem_erase.mpr ⟨h,hl⟩)
          simp [← he] at this
        · rintro rfl; exact hb
      subst A; subst B
      simp only [Tree.treeSize] at hN hsize
      obtain ⟨x,hx⟩ := restrictUnitTree v false t
      obtain ⟨y,hy⟩ := restrictUnitTree v true u
      have tx := treeSize_pos t
      have uy := treeSize_pos u
      cases b with
      | zero => simp at hsize; omega
      | succ b =>
        have branch {c : Bool} (q : TreeResProof (restrictCNF F v c)) (j : ℕ)
            (hs : q.treeSize < N) (hp : q.treeSize < 2^(j+1)) :
            Derives (restrictCNF F v c) (initWidth F + j) ∅ :=
          (ih _ hs q j rfl hp).mono (Nat.add_le_add_right (restrict_initWidth F v c) _)
        have total : t.treeSize + u.treeSize + 1 < 2^(b+1) * 2 := by
          simpa only [pow_succ (2 : ℕ) (b+1)] using hsize
        by_cases small : t.treeSize < 2^(b+1)
        · exact combineBranches v false (by omega) (by omega : initWidth F + b + 1 ≤ _)
            (branch x b (by omega) (by omega)) (branch y (b+1) (by omega) (by omega))
        · exact combineBranches v true (by omega) (by omega : initWidth F + b + 1 ≤ _)
            (branch y b (by omega) (by omega)) (branch x (b+1) (by omega) (by omega))

theorem bsw_tree_size_width (p : TreeResProof F) {b : ℕ} (hs : p.treeSize < 2^b) :
    HasResWidth F (initWidth F + b) := by
  cases b with
  | zero => have := treeSize_pos p; simp at hs; omega
  | succ b =>
    obtain ⟨t,ht⟩ := treeBoundAux _ p b rfl hs
    exact ⟨treeToDAG t, by rw [treeToDAG_width]; omega⟩

theorem bsw_tree_size_lower (p : TreeResProof F) :
    2^(minResWidth F - initWidth F) ≤ p.treeSize := by
  by_contra! hs
  generalize he : minResWidth F - initWidth F = b at hs
  cases b with
  | zero => have := treeSize_pos p; simp at hs; omega
  | succ b =>
    obtain ⟨t,ht⟩ := treeBoundAux _ p b rfl hs
    have := minResWidth_le (F := F) (w := initWidth F + b)
      ⟨treeToDAG t, by rwa [treeToDAG_width]⟩
    omega

private theorem unpackTrace {s : List (Clause n)} (h : Trace F s) {w : ℕ}
    (hw : traceWidth s ≤ w) : ∀ D ∈ s, Derives F w D := by
  induction h with
  | nil => simp
  | cons _ rule ih =>
    obtain ⟨hc,hs⟩ := max_le_iff.mp hw
    intro D hd
    rcases List.mem_cons.mp hd with rfl | e
    · cases rule with
      | input h => exact .input h hc
      | weaken h sub => exact (ih hs _ h).weaken sub hc
      | resolve h j r => exact (ih hs _ h).resolve (ih hs _ j) r hc
    · exact ih hs _ e

private def wideLines (s : List (Clause n)) (d : ℕ) := s.filter fun C => decide (d < C.card)

private theorem wideCount_eq (p : ResProof F) (d : ℕ) :
    wideCount p d = (wideLines p.steps d).length := rfl

private def hits (s : List (Clause n)) (l : Lit n) := s.countP fun C => decide (l ∈ C)

private theorem hits_total (s : List (Clause n)) (d : ℕ) :
    d * (wideLines s d).length ≤ ∑ l : Lit n, hits (wideLines s d) l := by
  induction s with
  | nil => simp [wideLines,hits]
  | cons C s ih =>
    by_cases h : d < C.card
    · have inc : ∀ l, hits (C :: wideLines s d) l =
          hits (wideLines s d) l + (if l ∈ C then 1 else 0) := by
        intro l; simp [hits,List.countP_cons]
      simp only [wideLines, List.filter_cons, decide_eq_true h, ↓reduceIte, List.length_cons]
      change d * ((wideLines s d).length + 1) ≤ ∑ l : Lit n, hits (C :: wideLines s d) l
      simp only [inc, Finset.sum_add_distrib]
      have eq : (∑ l : Lit n, if l ∈ C then 1 else 0 : ℕ) = C.card := by
        simp
      rw [eq,Nat.mul_add,Nat.mul_one]
      omega
    · simpa [wideLines,h] using ih

private theorem pickLiteral (p : ResProof F) (d : ℕ) (hw : 0 < wideCount p d) (hd : 0 < d) :
    ∃ l : Lit n, d * wideCount p d ≤ (2*n) * hits (wideLines p.steps d) l ∧
      0 < hits (wideLines p.steps d) l := by
  rw [wideCount_eq] at *
  let s := wideLines p.steps d
  have total := hits_total p.steps d
  change d * s.length ≤ ∑ l : Lit n, hits s l at total
  have pos : 0 < d * s.length := Nat.mul_pos hd hw
  by_cases hn : n = 0
  · subst n
    have z : (∑ l : Lit 0, hits s l) = 0 := Finset.sum_of_isEmpty _
    omega
  · have : NeZero n := ⟨hn⟩
    obtain ⟨l,_,hm⟩ := Finset.exists_max_image (Finset.univ : Finset (Lit n)) (hits s) Finset.univ_nonempty
    have bound : d * s.length ≤ (2*n) * hits s l := by
      apply total.trans
      calc
        _ ≤ ∑ _ : Lit n, hits s l := Finset.sum_le_sum hm
        _ = _ := by simp [Lit,Nat.mul_comm]
    refine ⟨l,bound,?_⟩
    change 0 < hits s l
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.mul_zero] at bound
    omega

private theorem restrict_count (s : List (Clause n)) (v : Fin n) (b : Bool) (d : ℕ) :
    (wideLines (restrictLines s v b) d).length + hits (wideLines s d) (v,b) ≤ (wideLines s d).length := by
  induction s with
  | nil => simp [wideLines,restrictLines,hits]
  | cons C s ih =>
    have hc := Finset.card_le_card (Finset.erase_subset (v,!b) C)
    by_cases h : d < C.card <;> by_cases e : (v,b) ∈ C <;>
      by_cases r : d < (C.erase (v,!b)).card <;>
      simp_all [wideLines,restrictLines,hits] <;> omega

private def support (s : List (Clause n)) := (s.toFinset.biUnion id).image Prod.fst

private theorem mem_support {s : List (Clause n)} {v : Fin n} :
    v ∈ support s ↔ ∃ D ∈ s, ∃ b, (v,b) ∈ D := by
  simp [support,Finset.mem_image,Finset.mem_biUnion]
  grind

private theorem support_restrict (s : List (Clause n)) (v : Fin n) (b : Bool) :
    support (restrictLines s v b) ⊆ (support s).erase v := by
  intro x hx
  obtain ⟨D,hD,c,hc⟩ := mem_support.mp hx
  change D ∈ (s.filter _).map (fun E => E.erase (v,!b)) at hD
  obtain ⟨E,hE,rfl⟩ := List.mem_map.mp hD
  obtain ⟨hEs,hEv⟩ := List.mem_filter.mp hE
  simp only [decide_eq_true_eq] at hEv
  obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hc
  apply Finset.mem_erase.mpr
  exact ⟨by rintro rfl; cases b <;> cases c <;> simp_all, mem_support.mpr ⟨E,hEs,c,mem⟩⟩

private theorem support_decreases (p : ResProof F) (v : Fin n) (b : Bool) (hv : v ∈ support p.steps) :
    (support (restrict_resProof p v b).steps).card < (support p.steps).card :=
  lt_of_le_of_lt (Finset.card_le_card (support_restrict ..)) (Finset.card_erase_lt_of_mem hv)

private theorem dagBoundAux {d : ℕ} (hd : 0 < d) (hdn : d ≤ n)
    (N : ℕ) : ∀ {F : CNF n} (p : ResProof F) (b : ℕ), (support p.steps).card = N →
      (wideCount p d : ℝ) < ((2*n : ℝ) / (2*n - d))^b →
      Derives F (max (initWidth F) d + b) ∅ := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro F p b hN hbound
    by_cases hz : wideCount p d = 0
    · have hw : p.width ≤ d := by
        apply width_le_iff.mpr
        intro C hC
        by_contra! hc
        have mem : C ∈ wideLines p.steps d := by simp [wideLines,hC,hc]
        rw [wideCount_eq,List.length_eq_zero_iff] at hz
        simp [hz] at mem
      exact (unpackTrace p.valid hw _ (headMem p.ends)).mono (by omega)
    · cases b with
      | zero => simp only [pow_zero,Nat.cast_lt_one] at hbound; omega
      | succ b =>
        obtain ⟨⟨v,c⟩,hh,hp⟩ := pickLiteral p d (by omega) hd
        have hv : v ∈ support p.steps := by
          unfold hits at hp
          obtain ⟨D,hm,hl⟩ := List.countP_pos_iff.mp hp
          exact mem_support.mpr ⟨D,(List.mem_filter.mp hm).1,c,of_decide_eq_true hl⟩
        have branch (e : Bool) (j : ℕ)
            (hj : (wideCount (restrict_resProof p v e) d : ℝ) < ((2*n : ℝ)/(2*n-d))^j) :
            Derives (restrictCNF F v e) (max (initWidth F) d + j) ∅ :=
          (ih _ (hN ▸ support_decreases p v e hv) _ j rfl hj).mono
            (Nat.add_le_add_right (max_le_max_right d (restrict_initWidth F v e)) j)
        have count (e : Bool) : wideCount (restrict_resProof p v e) d +
            hits (wideLines p.steps d) (v,e) ≤ wideCount p d := restrict_count ..
        have den : 0 < (2*n : ℝ) - d := sub_pos.mpr (by exact_mod_cast (show d < 2*n by omega))
        have nn : (0 : ℝ) < 2*n := by exact_mod_cast (show 0 < 2*n by omega)
        have hp' : (d : ℝ) * wideCount p d ≤ (2*n : ℝ) * hits (wideLines p.steps d) (v,c) := by exact_mod_cast hh
        have cnt : (wideCount (restrict_resProof p v c) d : ℝ) + hits (wideLines p.steps d) (v,c) ≤ wideCount p d := by exact_mod_cast count c
        have hs : (wideCount (restrict_resProof p v c) d : ℝ) < ((2*n : ℝ)/(2*n-d))^b := by
          rw [pow_succ,← mul_div_assoc,lt_div_iff₀ den] at hbound
          nlinarith [mul_le_mul_of_nonneg_left cnt nn.le]
        have hl : (wideCount (restrict_resProof p v (!c)) d : ℝ) < ((2*n : ℝ)/(2*n-d))^(b+1) :=
          lt_of_le_of_lt (by exact_mod_cast (Nat.le_trans (Nat.le_add_right ..) (count (!c)))) hbound
        exact combineBranches v c (by omega) (by omega : max (initWidth F) d + b + 1 ≤ _)
          (branch c b hs) (branch (!c) (b+1) hl)

/-- The potential uses a fixed ambient variable count. Both recursive branches strictly
decrease the number of variables occurring in the trace.

The initial-width term is inside the maximum before adding b. Moving it outside
the addition would in general be false. For example, take three disjoint positive
clauses of size t, and all negative triples choosing one variable per clause.
At width t, every line still contains an input clause: resolving a positive input
against a negative triple on one of its literals retains t−1 positive literals
and the two other negative literals. Weakening a positive input is impossible
within that budget, and resolving two supersets of negative triples preserves
the triple on the positive-pivot side. Yet eliminating the three groups in
order gives a refutation with O(t³) lines. At d=b=t/2 the wide-line threshold
grows as (12/11)^(t/2), eventually exceeding that polynomial. -/
theorem bsw_dag_lemma (p : ResProof F) {d b : ℕ} (hd : 0 < d) (hdn : d ≤ n)
    (hs : (wideCount p d : ℝ) < ((2*n : ℝ)/(2*n-d))^b) :
    HasResWidth F (max (initWidth F) d + b) := by
  obtain ⟨t,ht⟩ := dagBoundAux hd hdn _ p b rfl hs
  exact ⟨treeToDAG t,by rwa [treeToDAG_width]⟩

theorem bsw_dag_size_width (p : ResProof F) (hgap : initWidth F + 2 < minResWidth F) :
    Real.exp (((minResWidth F : ℝ) - initWidth F - 2)^2 / (8*n)) ≤ p.size := by
  have cap : minResWidth F ≤ 2*n := minResWidth_le ⟨p,width_le_iff.mpr (by
    intro D _
    simpa [Lit,Nat.mul_comm] using Finset.card_le_univ D)⟩
  let d := (minResWidth F - initWidth F - 1) / 2
  let b := minResWidth F - initWidth F - 1 - d
  have hd : 0 < d := by dsimp [d]; omega
  have hdn : d ≤ n := by dsimp [d]; omega
  have insufficient : max (initWidth F) d + b < minResWidth F := by dsimp [b,d]; omega
  have wide : ((2*n : ℝ)/(2*n-d))^b ≤ wideCount p d := by
    by_contra! h
    exact insufficient.not_ge (minResWidth_le (bsw_dag_lemma p hd hdn h))
  have den : 0 < (2*n : ℝ) - d := sub_pos.mpr (by exact_mod_cast (show d < 2*n by omega))
  have nn : (0 : ℝ) < 2*n := by exact_mod_cast (show 0 < 2*n by omega)
  have hn : (0 : ℝ) < n := by linarith
  have ratio : Real.exp ((d : ℝ)/(2*n)) ≤ (2*n : ℝ)/(2*n-d) := by
    have e := Real.add_one_le_exp (-((d : ℝ)/(2*n)))
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at e
    apply (le_div_iff₀ den).2
    have eq : (-((d : ℝ)/(2*n)) + 1)*(2*n) = 2*n-d := by field_simp [ne_of_gt hn]; ring
    rw [← eq]
    nlinarith [mul_le_mul_of_nonneg_right e nn.le]
  have gap_pos : (0 : ℝ) ≤ minResWidth F - (initWidth F : ℝ) - 2 := by
    have : (initWidth F : ℝ) + 2 < minResWidth F := by exact_mod_cast hgap
    linarith
  have lo (j : ℕ) (hj : minResWidth F ≤ initWidth F + 2 + 2*j) :
      (minResWidth F : ℝ) - initWidth F - 2 ≤ 2*j := by
    have : (minResWidth F : ℝ) ≤ initWidth F + 2 + 2*(j : ℝ) := by exact_mod_cast hj
    linarith
  have sq := mul_le_mul (lo d (by dsimp [d]; omega)) (lo b (by dsimp [b,d]; omega))
    gap_pos (by positivity)
  calc
    _ ≤ Real.exp ((b : ℝ)*((d : ℝ)/(2*n))) := by
      apply Real.exp_le_exp.mpr
      field_simp [hn]
      nlinarith
    _ = (Real.exp ((d : ℝ)/(2*n)))^b := Real.exp_nat_mul _ _
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le ratio _
    _ ≤ _ := wide
    _ ≤ _ := by exact_mod_cast (List.length_filter_le (l := p.steps) _)

section Pigeonhole

variable {m : ℕ}
abbrev Pair (m : ℕ) := Fin (m+1) × Fin m

def phpPigeon (i : Fin (m+1)) : Clause ((m+1)*m) :=
  Finset.univ.image fun j : Fin m => (finProdFinEquiv (i,j),true)

def phpHole (i k : Fin (m+1)) (j : Fin m) : Clause ((m+1)*m) :=
  {(finProdFinEquiv (i,j),false),(finProdFinEquiv (k,j),false)}

def PHP (m : ℕ) : CNF ((m+1)*m) :=
  (Finset.univ.image phpPigeon) ∪
  (((Finset.univ : Finset (Fin (m+1) × Fin (m+1) × Fin m)).filter
    fun x => x.1 ≠ x.2.1).image fun x => phpHole x.1 x.2.1 x.2.2)

def Matching (M : Finset (Pair m)) :=
  Set.InjOn Prod.fst (M : Set (Pair m)) ∧ Set.InjOn Prod.snd (M : Set (Pair m))

def rows (M : Finset (Pair m)) := M.image Prod.fst
def holes (M : Finset (Pair m)) := M.image Prod.snd

private theorem matchInsert {M : Finset (Pair m)} (h : Matching M) {i : Fin (m+1)} {j : Fin m}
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

/-- A matching witnesses local queries about a pigeon's chosen hole. -/
def answers {r : ℕ} (read : Fin m → Fin r → Bool) (M : Finset (Pair m))
    (s : Finset (Lit ((m+1)*r))) :=
  ∀ l ∈ s, ∃ j, ((finProdFinEquiv.symm l.1).1,j) ∈ M ∧
    l.2 = read j (finProdFinEquiv.symm l.1).2

private theorem freshHole {M : Finset (Pair m)} (h : M.card < m) :
    ∃ j : Fin m, j ∉ holes M := by
  by_contra! hn
  have eq : holes M = Finset.univ := Finset.eq_univ_of_forall hn
  have bound : (holes M).card ≤ M.card := Finset.card_image_le
  simp [eq] at bound
  omega

private theorem trimMatch {r : ℕ} {read : Fin m → Fin r → Bool} {M : Finset (Pair m)}
    {s : Finset (Lit ((m+1)*r))} (hm : Matching M) (hr : answers read M s) :
    ∃ N : Finset (Pair m), Matching N ∧ answers read N s ∧ N.card ≤ s.card := by
  let S := s.image fun l => (finProdFinEquiv.symm l.1 : Fin (m+1) × Fin r).1
  let N := M.filter fun p => p.1 ∈ S
  have sub : N ⊆ M := Finset.filter_subset ..
  have matchN : Matching N := ⟨hm.1.mono sub,hm.2.mono sub⟩
  refine ⟨N, matchN, ?_, ?_⟩
  · intro l hl
    obtain ⟨j,hj,val⟩ := hr l hl
    exact ⟨j,Finset.mem_filter.mpr ⟨hj,Finset.mem_image_of_mem _ hl⟩,val⟩
  · calc
      N.card = (N.image Prod.fst).card := (Finset.card_image_of_injOn matchN.1).symm
      _ ≤ S.card := Finset.card_le_card (by
        intro i hi; obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi; exact (Finset.mem_filter.mp hp).2)
      _ ≤ s.card := Finset.card_image_le

def matchingAdversary {r : ℕ} (read : Fin m → Fin r → Bool) (F : CNF ((m+1)*r))
    (safe : ∀ M : Finset (Pair m), Matching M → ∀ s, answers read M s →
      ∀ C ∈ F, ¬ falsifies s C) : WidthAdversary F m where
  family := { s | s.card ≤ m ∧ ∃ M : Finset (Pair m), Matching M ∧ answers read M s }
  nonempty := ⟨∅,by simp,∅,by simp [Matching],by simp [answers]⟩
  consistent := by
    intro s hs v b hb hn
    obtain ⟨_,M,hm,hM⟩ := hs
    obtain ⟨j,hj,bj⟩ := hM _ hb
    obtain ⟨k,hk,bk⟩ := hM _ hn
    have eq := congrArg Prod.snd (hm.1 hj hk rfl)
    change j = k at eq
    subst k
    cases b <;> simp_all
  bounded := fun _ hs => hs.1
  downward := by
    intro s hs t hsub
    obtain ⟨hc,M,hm,hv⟩ := hs
    exact ⟨(Finset.card_le_card hsub).trans hc,M,hm,fun l hl => hv l (hsub hl)⟩
  safe := by
    intro s hs
    obtain ⟨_,M,hm,hv⟩ := hs
    exact safe M hm s hv
  extend := by
    intro s hs hsize v
    obtain ⟨_,M,hm,hv⟩ := hs
    obtain ⟨N,hn,ha,small⟩ := trimMatch hm hv
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective v
    have finish (P : Finset (Pair m)) (hp : Matching P) (sub : N ⊆ P) (k : Fin m) (mem : (i,k) ∈ P) :
        ∃ b, (insert (finProdFinEquiv (i,j),b) s).card ≤ m ∧
        ∃ Q : Finset (Pair m), Matching Q ∧ answers read Q (insert (finProdFinEquiv (i,j),b) s) := by
      refine ⟨read k j,(Finset.card_insert_le ..).trans (by omega),P,hp,?_⟩
      intro l hl
      rcases Finset.mem_insert.mp hl with rfl | e
      · exact ⟨k,by simpa using mem,by simp⟩
      · obtain ⟨k,hk,val⟩ := ha _ e; exact ⟨k,sub hk,val⟩
    by_cases row : i ∈ rows N
    · obtain ⟨⟨i,k⟩,mem,rfl⟩ := Finset.mem_image.mp row
      exact finish N hn Finset.Subset.rfl k mem
    · obtain ⟨k,hk⟩ := freshHole (lt_of_le_of_lt small hsize)
      exact finish (insert (i,k) N) (matchInsert hn row hk) (Finset.subset_insert ..) k
        (Finset.mem_insert_self ..)

def phpAdversary (m : ℕ) (hmpos : 0 < m) : WidthAdversary (PHP m) m := by
  apply matchingAdversary (fun j k => decide (j = k))
  intro M hm s hv C hC hf
  rcases Finset.mem_union.mp hC with h | h
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    have bit (j : Fin m) := hv _ (hf _ (Finset.mem_image_of_mem (fun j : Fin m =>
      (finProdFinEquiv (i,j),true)) (Finset.mem_univ j)))
    simp only [flip,Equiv.symm_apply_apply,Bool.not_true] at bit
    obtain ⟨k,hk,_⟩ := bit ⟨0,hmpos⟩
    obtain ⟨a,ha,fail⟩ := bit k
    have eq : a = k := congrArg Prod.snd (hm.1 ha hk rfl)
    simp [eq] at fail
  · obtain ⟨⟨i,k,j⟩,hidx,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨a,ha,ea⟩ := hv _ (hf (finProdFinEquiv (i,j),false) (by simp [phpHole]))
    obtain ⟨b,hb,eb⟩ := hv _ (hf (finProdFinEquiv (k,j),false) (by simp [phpHole]))
    simp only [flip,Equiv.symm_apply_apply,Bool.not_false] at ha hb ea eb
    have h1 : a = j := of_decide_eq_true ea.symm
    have h2 : b = j := of_decide_eq_true eb.symm
    subst a; subst b
    exact (Finset.mem_filter.mp hidx).2 (congrArg Prod.fst (hm.2 ha hb rfl))

theorem php_width_ge (p : ResProof (PHP m)) : m ≤ p.width := by
  by_cases h : 0 < m
  · exact resWidth_ge_of_adversary (phpAdversary m h) p
  · omega

private def forces (M : Finset (Pair m)) (q : Pair m) (b : Bool) : Prop :=
  match b with
  | true => q ∈ M
  | false => ∃ a ∈ M, a ≠ q ∧ (a.1 = q.1 ∨ a.2 = q.2)

private def killed (M : Finset (Pair m)) (C : Clause ((m+1)*m)) :=
  ∀ l ∈ C, forces M (finProdFinEquiv.symm l.1) (!l.2)

private theorem forcesMono {M N : Finset (Pair m)} (sub : M ⊆ N) {q : Pair m} {b : Bool}
    (h : forces M q b) : forces N q b := by
  cases b with
  | true => exact sub h
  | false => obtain ⟨a,ha,he,hr⟩ := h; exact ⟨a,sub ha,he,hr⟩

private theorem phpInputSurvives {M : Finset (Pair m)} (hm : Matching M) (hs : M.card < m)
    {C : Clause ((m+1)*m)} (hC : C ∈ PHP m) : ¬ killed M C := by
  intro hf
  rcases Finset.mem_union.mp hC with h | h
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    have row (j : Fin m) : forces M (i,j) false := by
      have e := hf _ (Finset.mem_image_of_mem (fun j : Fin m => (finProdFinEquiv (i,j),true)) (Finset.mem_univ j))
      simpa only [Equiv.symm_apply_apply,Bool.not_true] using e
    by_cases hr : i ∈ rows M
    · obtain ⟨⟨a,j⟩,hj,rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨e,he,ne,hr | hh⟩ := row j
      · exact ne (hm.1 he hj hr)
      · exact ne (hm.2 he hj hh)
    · obtain ⟨j,hj⟩ := freshHole hs
      obtain ⟨e,he,_,hr' | hh⟩ := row j
      · exact hr (Finset.mem_image.mpr ⟨e,he,hr'⟩)
      · exact hj (Finset.mem_image.mpr ⟨e,he,hh⟩)
  · obtain ⟨⟨i,k,j⟩,hk,rfl⟩ := Finset.mem_image.mp h
    have h1 := hf (finProdFinEquiv (i,j),false) (by simp [phpHole])
    have h2 := hf (finProdFinEquiv (k,j),false) (by simp [phpHole])
    simp only [Bool.not_false,Equiv.symm_apply_apply,forces] at h1 h2
    exact (Finset.mem_filter.mp hk).2 (congrArg Prod.fst (hm.2 h1 h2 rfl))

private theorem phpTreeBound {C : Clause ((m+1)*m)} (t : Tree (PHP m) C)
    (M : Finset (Pair m)) (hm : Matching M) (hf : killed M C) :
    2^(m - M.card - 1) ≤ t.treeSize := by
  induction t generalizing M with
  | input h =>
    by_cases hs : M.card < m
    · exact False.elim (phpInputSurvives hm hs h hf)
    · simp [show m - M.card = 0 by omega,Tree.treeSize]
  | weaken t sub ih =>
    exact (ih M hm (fun l hl => hf l (sub hl))).trans (Nat.le_succ _)
  | @resolve A B C t u res ih jh =>
    obtain ⟨v,hv,hn,eq⟩ := res
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective v
    let q : Pair m := (i,j)
    have left {N : Finset (Pair m)} (sub : M ⊆ N) (hN : Matching N) (hp : forces N q false) :
        2^(m-N.card-1) ≤ t.treeSize := by
      apply ih N hN
      intro l hl
      by_cases h : l = (finProdFinEquiv (i,j),true)
      · simpa only [h,Bool.not_true,Equiv.symm_apply_apply] using hp
      · apply forcesMono sub
        apply hf; rw [eq]; exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h,hl⟩)
    have right {N : Finset (Pair m)} (sub : M ⊆ N) (hN : Matching N) (hp : forces N q true) :
        2^(m-N.card-1) ≤ u.treeSize := by
      apply jh N hN
      intro l hl
      by_cases h : l = (finProdFinEquiv (i,j),false)
      · simpa only [h,Bool.not_false,Equiv.symm_apply_apply] using hp
      · apply forcesMono sub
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
    · simp [show m-M.card-1 = 0 by omega]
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
    have l := left (Finset.subset_insert (i,k) M) (matchInsert hm row hk.2)
      ⟨(i,k), Finset.mem_insert_self .., by simpa [q] using hk.1, Or.inl rfl⟩
    have r := right (Finset.subset_insert q M) (matchInsert hm row hole) (Finset.mem_insert_self ..)
    rw [Finset.card_insert_of_notMem neat] at l
    rw [Finset.card_insert_of_notMem hq] at r
    rw [show m-M.card-1 = (m-(M.card+1)-1)+1 by omega,pow_succ]
    omega

theorem php_tree_size_lower (t : TreeResProof (PHP m)) : 2^(m-1) ≤ t.treeSize := by
  simpa using phpTreeBound t ∅ (by simp [Matching]) (by simp [killed])

end Pigeonhole

section Parity

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A parity equation at a vertex reads the incident, non-loop edge bits. -/
structure ParitySystem (V : Type) (n : ℕ) where
  incident : V → Finset (Fin n)
  charge : V → ZMod 2

variable (G : ParitySystem V n)

def Checks (x : Fin n → ZMod 2) (v : V) := ∑ e ∈ G.incident v, x e = G.charge v

def bit (a : ZMod 2) : Bool := decide (a = 1)

def forbidden (v : V) (a : Fin n → ZMod 2) : Clause n :=
  (G.incident v).image fun e => (e,!bit (a e))

noncomputable def tseitinCNF : CNF n := by
  classical
  exact Finset.univ.biUnion fun v =>
    ((Finset.univ : Finset (Fin n → ZMod 2)).filter fun a => ¬ Checks G a v).image (forbidden G v)

private theorem bit_injective : Function.Injective bit := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | contradiction

private def entails (S : Finset V) (C : Clause n) :=
  ∀ x : Fin n → ZMod 2, (∀ v ∈ S, Checks G x v) → evalClause (fun e => bit (x e)) C

omit [Fintype V] [DecidableEq V] in
private theorem entails_mono {S T : Finset V} (h : entails G S C) (hs : S ⊆ T) :
    entails G T C := fun x hx => h x fun v hv => hx v (hs hv)

omit [DecidableEq V] in
private theorem local_entails {C : Clause n} (hC : C ∈ tseitinCNF G) :
    ∃ v, entails G {v} C := by
  classical
  obtain ⟨v,_,h⟩ := Finset.mem_biUnion.mp hC
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
  refine ⟨v,?_⟩
  intro x hx
  have bad := (Finset.mem_filter.mp ha).2
  by_contra hf
  apply bad
  have eq : ∀ e ∈ G.incident v, a e = x e := by
    intro e he
    apply bit_injective
    by_contra h
    apply hf
    exact ⟨(e,!bit (a e)),Finset.mem_image_of_mem _ he,by change bit (x e) = !bit (a e); cases h₁ : bit (x e) <;> cases h₂ : bit (a e) <;> simp_all⟩
  exact (Finset.sum_congr rfl eq).trans (hx v (by simp))

omit [DecidableEq V] in
theorem tseitin_initWidth {k : ℕ} (hk : ∀ v, (G.incident v).card ≤ k) :
    initWidth (tseitinCNF G) ≤ k := by
  apply Finset.sup_le
  intro C hc
  obtain ⟨v,_,hm⟩ := Finset.mem_biUnion.mp hc
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hm
  exact Finset.card_image_le.trans (hk v)

/-- Edges incident to exactly one vertex inside the chosen set. -/
noncomputable def boundary (S : Finset V) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun e => ∃ v ∈ S, e ∈ G.incident v ∧
    ∀ u ∈ S, e ∈ G.incident u → u = v

private theorem minimal_boundary {C : Clause n} {S : Finset V} (hs : entails G S C)
    (minimal : ∀ T, entails G T C → S.card ≤ T.card) :
    boundary G S ⊆ C.image Prod.fst := by
  classical
  intro e he
  obtain ⟨v,hv,hev,unique⟩ := (Finset.mem_filter.mp he).2
  by_contra hn
  have less := Finset.card_erase_lt_of_mem hv
  apply less.not_ge (minimal (S.erase v) ?_)
  intro x hx
  let y := Function.update x e (G.charge v - ∑ j ∈ (G.incident v).erase e, x j)
  have diff {j : Fin n} (hj : j ≠ e) : y j = x j := Function.update_of_ne hj ..
  have hy : ∀ u ∈ S, Checks G y u := by
    intro u hu
    by_cases eq : u = v
    · subst u
      unfold Checks
      rw [← Finset.sum_erase_add _ _ hev]
      rw [Finset.sum_congr rfl (g := x) (fun j hj => diff (Finset.ne_of_mem_erase hj))]
      simp [y]
    · exact (Finset.sum_congr rfl (g := x) (fun j hj =>
        diff (by rintro rfl; exact eq (unique u hu hj)))).trans
          (hx u (Finset.mem_erase.mpr ⟨eq,hu⟩))
  obtain ⟨l,hl,ok⟩ := hs y hy
  refine ⟨l,hl,?_⟩
  change bit (y l.1) = l.2 at ok
  rw [diff (by rintro e'; exact hn (e' ▸ Finset.mem_image_of_mem Prod.fst hl))] at ok
  exact ok

omit [DecidableEq V] in
private theorem leastSupport {C : Clause n} (h : entails G Finset.univ C) :
    ∃ S, entails G S C ∧ ∀ T, entails G T C → S.card ≤ T.card := by
  classical
  let good := (Finset.univ : Finset (Finset V)).filter fun S => entails G S C
  obtain ⟨S,hs,small⟩ := Finset.exists_min_image good Finset.card ⟨Finset.univ,by simp [good,h]⟩
  exact ⟨S,(Finset.mem_filter.mp hs).2,fun T hT => small T (by simp [good,hT])⟩

/-- Any small-width line has a small supporting vertex set until a balanced
support is reached. Each boundary edge of a least support occurs in the clause. -/
theorem tseitin_width_of_boundary (p : ResProof (tseitinCNF G)) {a k : ℕ}
    (ha : 1 ≤ a) (hv : a < Fintype.card V)
    (connected : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → (boundary G S).Nonempty)
    (expands : ∀ S : Finset V, a < S.card → S.card ≤ 2*a → k ≤ (boundary G S).card) :
    k ≤ p.width := by
  classical
  by_contra! hw
  have small {s : List (Clause n)} (hs : Trace (tseitinCNF G) s) (hwidth : traceWidth s < k) :
      ∀ C ∈ s, ∃ S, entails G S C ∧ S.card ≤ a := by
    induction hs with
    | nil => simp
    | @cons s D trace rule ih =>
      obtain ⟨hd,ht⟩ := max_lt_iff.mp hwidth
      intro C hc
      rcases List.mem_cons.mp hc with rfl | mem
      · cases rule with
        | input h => obtain ⟨v,e⟩ := local_entails G h; exact ⟨{v},e,by simpa⟩
        | weaken h sub =>
          obtain ⟨S,e,sz⟩ := ih ht _ h
          exact ⟨S,fun x hx => by obtain ⟨l,hl,ok⟩ := e x hx; exact ⟨l,sub hl,ok⟩,sz⟩
        | resolve h j r =>
          obtain ⟨S,e,sz⟩ := ih ht _ h
          obtain ⟨T,f,tz⟩ := ih ht _ j
          have u : entails G (S ∪ T) C := fun x hx =>
            resolveSound r (e x fun v hv => hx v (Finset.mem_union_left _ hv))
              (f x fun v hv => hx v (Finset.mem_union_right _ hv))
          obtain ⟨W,hW,minW⟩ := leastSupport G (entails_mono G u (Finset.subset_univ _))
          refine ⟨W,hW,?_⟩
          by_contra! big
          have lim := (minW _ u).trans (Finset.card_union_le ..)
          have wide := expands W big (by omega)
          have bound := (Finset.card_le_card (minimal_boundary G hW minW)).trans Finset.card_image_le
          omega
      · exact ih ht _ mem
  obtain ⟨S,hs,sz⟩ := small p.valid hw _ (headMem p.ends)
  obtain ⟨W,hW,minW⟩ := leastSupport G (entails_mono G hs (Finset.subset_univ _))
  have ne : W.Nonempty := by
    by_contra! he
    have := hW (fun _ => 0) (by simp [he])
    simp [evalClause] at this
  have proper : W ≠ Finset.univ := by
    intro eq; have := minW S hs; simp [eq] at this; omega
  obtain ⟨e,he⟩ := connected W ne proper
  have := minimal_boundary G hW minW he
  simp at this

end Parity

section Grid

abbrev GridV (m : ℕ) := Fin m × Fin m × Fin m
abbrev gridVars (m : ℕ) := 3*(m*(m*m))

def gridEquiv (m : ℕ) : (Fin 3 × GridV m) ≃ Fin (gridVars m) :=
  (Equiv.prodCongr (Equiv.refl _) ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans
    finProdFinEquiv)).trans finProdFinEquiv

variable {m : ℕ} [NeZero m]

def step (d : Fin 3) : GridV m :=
  match d with
  | 0 => (1,0,0)
  | 1 => (0,1,0)
  | _ => (0,0,1)

def gridParity (m : ℕ) [NeZero m] : ParitySystem (GridV m) (gridVars m) where
  incident v :=
    (Finset.univ.image fun d => gridEquiv m (d,v)) ∪
    (Finset.univ.image fun d => gridEquiv m (d,v-step d))
  charge v := if v = 0 then 1 else 0

private theorem grid_mem (u v : GridV m) (d : Fin 3) :
    gridEquiv m (d,u) ∈ (gridParity m).incident v ↔ v = u ∨ v = u+step d := by
  simp only [gridParity,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and,
    Equiv.apply_eq_iff_eq,Prod.mk.injEq,exists_eq_left]
  grind [sub_eq_iff_eq_add]

theorem grid_initWidth (m : ℕ) [NeZero m] : initWidth (tseitinCNF (gridParity m)) ≤ 6 := by
  apply tseitin_initWidth
  intro v
  apply (Finset.card_union_le ..).trans
  exact (Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans (by decide)

private def lineV (d : Fin 3) (i p q : Fin m) : GridV m :=
  match d with
  | 0 => (i,p,q)
  | 1 => (p,i,q)
  | _ => (p,q,i)

private theorem line_add_one (d : Fin 3) (i p q : Fin m) :
    lineV d (i+1) p q = lineV d i p q + step d := by
  fin_cases d <;> simp [lineV,step]

private theorem line_cross (S : Finset (GridV m)) (d : Fin 3) (i j p q : Fin m)
    (diff : ¬ (lineV d i p q ∈ S ↔ lineV d j p q ∈ S)) :
    ∃ t, gridEquiv m (d,lineV d t p q) ∈ boundary (gridParity m) S := by
  classical
  by_contra! no
  have same (t : Fin m) : lineV d t p q ∈ S ↔ lineV d (t+1) p q ∈ S := by
    let u := lineV d t p q
    have split (v : GridV m) : gridEquiv m (d,u) ∈ (gridParity m).incident v ↔
        v = u ∨ v = lineV d (t+1) p q := by rw [grid_mem,line_add_one]
    by_contra different
    apply no t
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    change ¬ (u ∈ S ↔ _) at different
    by_cases hu : u ∈ S
    · exact ⟨u,hu,(split _).2 (Or.inl rfl),fun v hv he => by
        rcases (split _).1 he with h | rfl
        · exact h
        · exact False.elim (different (iff_of_true hu hv))⟩
    · have ht : lineV d (t+1) p q ∈ S := by tauto
      exact ⟨_,ht,(split _).2 (Or.inr rfl),fun v hv he => by
        rcases (split _).1 he with rfl | h
        · contradiction
        · exact h⟩
  have all (k : ℕ) (hk : k < m) : lineV d ⟨k,hk⟩ p q ∈ S ↔ lineV d 0 p q ∈ S := by
    induction k with
    | zero => rfl
    | succ k ih =>
      let a : Fin m := ⟨k,by omega⟩
      have hstep : (⟨k+1,hk⟩ : Fin m) = a+1 := by
        apply Fin.ext
        simp [Fin.val_add, Nat.mod_eq_of_lt (show 1 < m by omega),a,Nat.mod_eq_of_lt hk]
      rw [hstep]
      exact (same a).symm.trans (ih (by omega))
  exact diff ((all i.val i.isLt).trans (all j.val j.isLt).symm)

private abbrev Four (m : ℕ) := Fin m × Fin m × Fin m × Fin m

private def decodePath (z : Fin (gridVars m) × Four m) : GridV m × GridV m :=
  let (d,u) := (gridEquiv m).symm z.1
  let (a,b,c,e) := z.2
  match d with
  | 0 => ((a,u.2.1,u.2.2),(b,c,e))
  | 1 => ((a,b,u.2.2),(u.1,c,e))
  | _ => ((a,b,c),(u.1,u.2.1,e))

/-- Routing pairs in coordinate order bounds congestion by four free coordinates. -/
theorem grid_cut_product (S : Finset (GridV m)) :
    S.card * Sᶜ.card ≤ (boundary (gridParity m) S).card * m^4 := by
  classical
  have cover : Set.SurjOn (decodePath (m := m))
      (↑((boundary (gridParity m) S) ×ˢ (Finset.univ : Finset (Four m))) : Set _)
      (↑(S ×ˢ Sᶜ) : Set _) := by
    rintro ⟨⟨x,y,z⟩,⟨u,v,w⟩⟩ h
    obtain ⟨hin,hout⟩ := Finset.mem_product.mp h
    simp only [Finset.mem_compl] at hout
    by_cases h₁ : (u,y,z) ∈ S
    · by_cases h₂ : (u,v,z) ∈ S
      · obtain ⟨t,ht⟩ := line_cross S 2 z w u v (fun e => hout (e.mp h₂))
        exact ⟨(_,x,y,z,w),Finset.mem_product.mpr ⟨ht,Finset.mem_univ _⟩,
          by simp [decodePath,lineV]⟩
      · obtain ⟨t,ht⟩ := line_cross S 1 y v u z (fun e => h₂ (e.mp h₁))
        exact ⟨(_,x,y,v,w),Finset.mem_product.mpr ⟨ht,Finset.mem_univ _⟩,
          by simp [decodePath,lineV]⟩
    · obtain ⟨t,ht⟩ := line_cross S 0 x u y z (fun e => h₁ (e.mp hin))
      exact ⟨(_,x,u,v,w),Finset.mem_product.mpr ⟨ht,Finset.mem_univ _⟩,
        by simp [decodePath,lineV]⟩
  simpa [Four,pow_succ,Nat.mul_assoc] using Finset.card_le_card_of_surjOn decodePath cover

omit [NeZero m] in
private theorem grid_cards (S : Finset (GridV m)) : S.card + Sᶜ.card = m^3 := by
  simp [GridV,pow_succ,Nat.mul_assoc]

theorem grid_balanced_boundary (S : Finset (GridV m)) (h₁ : m^3 ≤ 3*S.card)
    (h₂ : m^3 ≤ 3*Sᶜ.card) : m^2 ≤ 9*(boundary (gridParity m) S).card := by
  have h := Nat.mul_le_mul h₁ h₂
  have b := grid_cut_product S
  have hm := NeZero.pos m
  apply Nat.le_of_mul_le_mul_right (c := m^4) _ (by positivity)
  nlinarith only [h,Nat.mul_le_mul_left 9 b]

theorem grid_connected (S : Finset (GridV m)) (hne : S.Nonempty) (hp : S ≠ Finset.univ) :
    (boundary (gridParity m) S).Nonempty := by
  have h := grid_cut_product S
  have hcomp : Sᶜ.Nonempty := by
    by_contra! he; apply hp; simpa using congrArg (fun T : Finset (GridV m) => Tᶜ) he
  have := Nat.mul_pos (Finset.card_pos.mpr hne) (Finset.card_pos.mpr hcomp)
  by_contra! he
  rw [he,Finset.card_empty,Nat.zero_mul] at h
  omega

theorem grid_width_lower (hm : 2 ≤ m) (p : ResProof (tseitinCNF (gridParity m))) :
    m^2 ≤ 9*p.width := by
  let a := m^3/3
  have vol : Fintype.card (GridV m) = m^3 := by simp [GridV,pow_succ,Nat.mul_assoc]
  have va : 8 ≤ m^3 := by simpa using Nat.pow_le_pow_left hm 3
  have h := tseitin_width_of_boundary (gridParity m) p (a := a) (k := (m^2+8)/9)
    (by dsimp [a]; omega) (by rw [vol]; dsimp [a]; omega) grid_connected (by
      intro S hs ht
      have volS := grid_cards S
      dsimp [a] at hs ht
      have := grid_balanced_boundary S (by omega) (by omega)
      omega)
  omega

theorem grid_dag_size_lower (hm : 12 ≤ m) (p : ResProof (tseitinCNF (gridParity m))) :
    2^(m/7776) ≤ p.size := by
  let F := tseitinCNF (gridParity m)
  obtain ⟨q,hq⟩ := minResWidth_attained p
  have wid : m^2 ≤ 9*minResWidth F :=
    (grid_width_lower (by omega) q).trans (Nat.mul_le_mul_left _ hq)
  have init : initWidth F ≤ 6 := grid_initWidth _
  have larg : 144 ≤ m^2 := by simpa using Nat.pow_le_pow_left hm 2
  have gap : initWidth F + 2 < minResWidth F := by omega
  have sz := bsw_dag_size_width p gap
  change Real.exp (((minResWidth F : ℝ) - initWidth F - 2)^2 / (8*(gridVars m : ℝ))) ≤ p.size at sz
  have lo : (m : ℝ)^2 ≤ 18*((minResWidth F : ℝ) - initWidth F - 2) := by
    have w : (m : ℝ)^2 ≤ 9*(minResWidth F : ℝ) := by exact_mod_cast wid
    have i : (initWidth F : ℝ) ≤ 6 := by exact_mod_cast init
    have v : (144 : ℝ) ≤ (m : ℝ)^2 := by exact_mod_cast larg
    linarith
  have expbound : (m : ℝ)/7776 ≤ ((minResWidth F : ℝ) - initWidth F - 2)^2 /
      (8*(gridVars m : ℝ)) := by
    have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    simp only [gridVars,Nat.cast_mul,Nat.cast_ofNat]
    apply (le_div_iff₀ (by positivity)).2
    have g : 0 ≤ (minResWidth F : ℝ) - initWidth F - 2 := by nlinarith
    nlinarith only [mul_self_le_mul_self (sq_nonneg (m : ℝ)) lo]
  have base : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have div : ((m/7776 : ℕ) : ℝ) ≤ (m : ℝ)/7776 := by
    apply (le_div_iff₀ (by norm_num)).2
    exact_mod_cast Nat.div_mul_le_self m 7776
  have final : (2 : ℝ)^(m/7776) ≤ p.size := calc
    _ ≤ (Real.exp 1)^(m/7776) := pow_le_pow_left₀ (by norm_num) base _
    _ = Real.exp ((m/7776 : ℕ) : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ _ := Real.exp_le_exp.mpr (div.trans expbound)
    _ ≤ _ := sz
  exact_mod_cast final

theorem grid_unsat (hm : 2 ≤ m) : Unsat (tseitinCNF (gridParity m)) := by
  classical
  intro a ha
  let x := fun e => (if a e then 1 else 0 : ZMod 2)
  have bits (e) : bit (x e) = a e := by cases h : a e <;> simp [bit,x,h]
  have checkAll (v : GridV m) : Checks (gridParity m) x v := by
    by_contra bad
    have hc : forbidden (gridParity m) v x ∈ tseitinCNF (gridParity m) :=
      Finset.mem_biUnion.mpr ⟨v,Finset.mem_univ _,Finset.mem_image.mpr
        ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,bad⟩,rfl⟩⟩
    obtain ⟨l,hl,ok⟩ := ha _ hc
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hl
    simp [evalLit,bits] at ok
  have contribution (e : Fin (gridVars m)) :
      (∑ v : GridV m, if e ∈ (gridParity m).incident v then x e else 0) = 0 := by
    obtain ⟨⟨d,u⟩,rfl⟩ := (gridEquiv m).surjective e
    have one : (1 : Fin m) ≠ 0 := by
      intro eq; have := congrArg Fin.val eq
      simp [Nat.mod_eq_of_lt (show 1 < m by omega)] at this
    have ne : u ≠ u+step d := by
      intro eq
      have he : (step d : GridV m) = 0 := by grind
      fin_cases d <;> simp_all [step,Prod.ext_iff]
    simp_rw [grid_mem]
    rw [show (∑ v : GridV m, if v = u ∨ v = u+step d then x (gridEquiv m (d,u)) else 0) =
        ∑ v : GridV m, ((if v = u then x (gridEquiv m (d,u)) else 0) +
          (if v = u+step d then x (gridEquiv m (d,u)) else 0)) from
      Finset.sum_congr rfl (by intro v _; split_ifs <;> simp_all)]
    rw [Finset.sum_add_distrib]; simp [← two_mul,show (2 : ZMod 2) = 0 by decide]
  have sums := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ => checkAll v)
  have e (v : GridV m) : ∑ j ∈ (gridParity m).incident v, x j =
      ∑ j, if j ∈ (gridParity m).incident v then x j else 0 := by
    conv_rhs => rw [← Finset.sum_filter]
    congr 1; ext; simp
  simp_rw [e] at sums
  rw [Finset.sum_comm] at sums
  simp only [contribution,Finset.sum_const_zero] at sums
  simp [gridParity] at sums

end Grid

theorem php_unsat (m : ℕ) : Unsat (PHP m) := by
  classical
  intro a ha
  have rowsat (i : Fin (m+1)) : ∃ j : Fin m, a (finProdFinEquiv (i,j)) = true := by
    obtain ⟨l,hl,ok⟩ := ha (phpPigeon i) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hl
    exact ⟨j,ok⟩
  choose f hf using rowsat
  have inj : Function.Injective f := by
    intro i k eq
    by_contra ne
    have mem : phpHole i k (f i) ∈ PHP m := Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(i,k,f i), Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩,rfl⟩)
    obtain ⟨l,hl,ok⟩ := ha _ mem
    simp only [phpHole, Finset.mem_insert,Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · simp [evalLit,hf] at ok
    · simp [evalLit,eq,hf] at ok
  simpa using Fintype.card_le_of_injective f inj

/-- Decision-tree completeness, retaining exactly the complements of the current
partial assignment on the path to each node. -/
theorem resolution_complete (hF : Unsat F) : Nonempty (TreeResProof F) := by
  classical
  let block (S : Finset (Fin n)) (a : Fin n → Bool) := S.image fun v => (v,!a v)
  have aux (T : Finset (Fin n)) (a : Fin n → Bool) : Nonempty (Tree F (block Tᶜ a)) := by
    induction T using Finset.induction_on generalizing a with
    | empty =>
      have bad := hF a
      unfold evalCNF at bad
      push Not at bad
      obtain ⟨C,hC,hfalse⟩ := bad
      refine ⟨(Tree.input hC).weaken ?_⟩
      intro l hl
      apply Finset.mem_image.mpr
      refine ⟨l.1,by simp,?_⟩
      have ne : a l.1 ≠ l.2 := fun e => hfalse ⟨l,hl,e⟩
      rcases l with ⟨v,b⟩
      cases h : a v <;> cases b <;> simp_all
    | @insert v T hv ih =>
      obtain ⟨p⟩ := ih (Function.update a v false)
      obtain ⟨q⟩ := ih (Function.update a v true)
      refine ⟨.resolve p q ⟨v,?_,?_,?_⟩⟩
      · exact Finset.mem_image.mpr ⟨v,by simpa,by simp⟩
      · exact Finset.mem_image.mpr ⟨v,by simpa,by simp⟩
      · ext l
        rcases l with ⟨j,b⟩
        by_cases he : j = v
        · subst j; cases b <;> simp [block,Finset.mem_image,Prod.mk.injEq]
        · simp [block,Finset.mem_image,Prod.mk.injEq,he,Function.update_of_ne]
  simpa [block] using aux Finset.univ (fun _ => false)

theorem resProof_exists_iff : Nonempty (ResProof F) ↔ Unsat F :=
  ⟨fun ⟨p⟩ => resProof_sound p, fun h => (resolution_complete h).map treeToDAG⟩

section Curve

variable {m : ℕ} [NeZero m]

/-- Each active incident edge contributes the curve generator. At vertex v the
sum must equal the charge contribution plus at most three pairs of generators.
The pair count is existentially eliminated locally, with no additional CNF bits. -/
def curveChecks (x : Fin (gridVars m) → ZMod 2) (v : GridV m) :=
  ∃ k : ℕ, k ≤ 3 ∧
    ∑ e ∈ (gridParity m).incident v, (x e).val • Secp256k1.gen =
      (2*k + ((gridParity m).charge v).val) • Secp256k1.gen

theorem curveChecks_iff (x : Fin (gridVars m) → ZMod 2) (v : GridV m) :
    curveChecks x v ↔ Checks (gridParity m) x v := by
  let E := (gridParity m).incident v
  let t := ∑ e ∈ E, (x e).val
  let c := ((gridParity m).charge v).val
  have hc : c < 2 := ZMod.val_lt _
  have hE : E.card ≤ 6 :=
    (Finset.card_union_le ..).trans ((Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans (by decide))
  have ht : t ≤ 6 := by
    apply le_trans _ hE
    calc
      t ≤ ∑ _ ∈ E, 1 := Finset.sum_le_sum fun i _ => by have := (x i).val_lt; omega
      _ = _ := by simp
  have parity : Checks (gridParity m) x v ↔ t % 2 = c := by
    have cast : (t : ZMod 2) = ∑ e ∈ E, x e := by simp [t,Nat.cast_sum]
    change (∑ e ∈ E, x e) = (gridParity m).charge v ↔ _
    rw [← cast, ← ZMod.natCast_zmod_val ((gridParity m).charge v),ZMod.natCast_eq_natCast_iff']
    exact_mod_cast (by simp only [c,Nat.mod_eq_of_lt hc] : t % 2 = c % 2 ↔ t % 2 = c)
  rw [parity]
  change (∃ k : ℕ, k ≤ 3 ∧ (∑ e ∈ E, (x e).val • Secp256k1.gen) = (2*k+c) • _) ↔ _
  rw [← Finset.sum_smul]
  change (∃ k : ℕ, k ≤ 3 ∧ t • Secp256k1.gen = (2*k+c) • _) ↔ _
  constructor
  · rintro ⟨k,hk,eq⟩
    have order : 7 < Secp256k1.n := by decide
    have eq' : (t : ZMod Secp256k1.n) • Secp256k1.gen =
        ((2*k+c : ℕ) : ZMod Secp256k1.n) • Secp256k1.gen := by
      simpa only [Nat.cast_smul_eq_nsmul] using eq
    have z := Secp256k1.smul_gen_bijective.1 eq'
    have nat := (ZMod.natCast_eq_natCast_iff' ..).1 z
    rw [Nat.mod_eq_of_lt (by omega : t < Secp256k1.n),
      Nat.mod_eq_of_lt (by omega : 2*k+c < Secp256k1.n)] at nat
    omega
  · intro h
    exact ⟨t/2,by omega,by rw [show 2*(t/2)+c = t by omega]⟩

noncomputable def secp256k1GridCNF (m : ℕ) [NeZero m] : CNF (gridVars m) := by
  classical
  exact Finset.univ.biUnion fun v =>
    ((Finset.univ : Finset (Fin (gridVars m) → ZMod 2)).filter fun a => ¬ curveChecks a v).image
      (forbidden (gridParity m) v)

theorem secp256k1GridCNF_eq : secp256k1GridCNF m = tseitinCNF (gridParity m) := by
  classical
  simp only [secp256k1GridCNF,tseitinCNF,curveChecks_iff]

theorem secp256k1GridCNF_unsat (hm : 2 ≤ m) : Unsat (secp256k1GridCNF m) :=
  secp256k1GridCNF_eq (m := m) ▸ grid_unsat hm

theorem secp256k1_grid_dag_size_lower (hm : 12 ≤ m) (p : ResProof (secp256k1GridCNF m)) :
    2^(m/7776) ≤ p.size := by
  generalize he : secp256k1GridCNF m = F at p
  rw [secp256k1GridCNF_eq] at he
  subst F
  exact grid_dag_size_lower hm p

end Curve

section BinaryPigeonhole

variable {r : ℕ}

def binRow (i : Fin (2^r+1)) (h : Fin r → Bool) : Clause ((2^r+1)*r) :=
  Finset.univ.image fun j : Fin r => (finProdFinEquiv (i,j),!h j)

/-- In the binary encoding each pigeon holds an r-bit address. Each input
clause bans one common address for two different pigeons. -/
noncomputable def binaryPHP (r : ℕ) : CNF ((2^r+1)*r) := by
  classical
  exact ((Finset.univ : Finset (Fin (2^r+1) × Fin (2^r+1) × (Fin r → Bool))).filter
    fun t => t.1 ≠ t.2.1).image fun t => binRow t.1 t.2.2 ∪ binRow t.2.1 t.2.2

theorem binaryPHP_initWidth (r : ℕ) : initWidth (binaryPHP r) ≤ 2*r := by
  apply Finset.sup_le
  intro C hc
  obtain ⟨⟨i,k,h⟩,_,rfl⟩ := Finset.mem_image.mp hc
  have row (j : Fin (2^r+1)) : (binRow j h).card ≤ r := by
    simpa only [Finset.card_univ,Fintype.card_fin,binRow] using (Finset.card_image_le : (binRow j h).card ≤ (Finset.univ : Finset (Fin r)).card)
  exact (Finset.card_union_le ..).trans ((Nat.add_le_add (row i) (row k)).trans (by omega))

theorem binaryPHP_unsat (r : ℕ) : Unsat (binaryPHP r) := by
  classical
  intro a ha
  let f := fun (i : Fin (2^r+1)) (j : Fin r) => a (finProdFinEquiv (i,j))
  have inj : Function.Injective f := by
    intro i k eq
    by_contra ne
    obtain ⟨l,hl,hv⟩ := ha _ (Finset.mem_image.mpr
      ⟨(i,k,f i), Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩,rfl⟩)
    rcases Finset.mem_union.mp hl with hi | hk
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
      change f i j = !f i j at hv
      simp at hv
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hk
      change f k j = !f i j at hv
      simp [eq] at hv
  simpa using Fintype.card_le_of_injective f inj

noncomputable def binaryPHP_adversary (hr : 0 < r) : WidthAdversary (binaryPHP r) (2^r) := by
  classical
  let addr : (Fin r → Bool) ≃ Fin (2^r) := Fintype.equivFinOfCardEq (by simp)
  apply matchingAdversary fun h j => addr.symm h j
  intro M hm s hs C hc hf
  obtain ⟨⟨i,k,h⟩,hne,rfl⟩ := Finset.mem_image.mp hc
  have row (a : Fin (2^r+1)) (sub : binRow a h ⊆ binRow i h ∪ binRow k h) :
      (a,addr h) ∈ M := by
    have bits (j : Fin r) := hs _ (hf _ (sub (Finset.mem_image_of_mem
      (fun j : Fin r => (finProdFinEquiv (a,j),!h j)) (Finset.mem_univ j))))
    simp only [flip,Equiv.symm_apply_apply,Bool.not_not] at bits
    obtain ⟨z,hz,_⟩ := bits ⟨0,hr⟩
    have eq : h = addr.symm z := by
      funext j
      obtain ⟨w,hw,he⟩ := bits j
      have e : w = z := congrArg Prod.snd (hm.1 hw hz rfl)
      simpa [e] using he
    simpa [eq] using hz
  exact (Finset.mem_filter.mp hne).2 (congrArg Prod.fst (hm.2 (row i Finset.subset_union_left)
    (row k Finset.subset_union_right) rfl))

theorem binaryPHP_width_lower (hr : 0 < r) (p : ResProof (binaryPHP r)) : 2^r ≤ p.width :=
  resWidth_ge_of_adversary (binaryPHP_adversary hr) p

theorem binaryPHP_dag_size_lower (hr : 6 ≤ r) (p : ResProof (binaryPHP r)) :
    2^(2^r/(64*r)) ≤ p.size := by
  let H : ℕ := 2^r
  have growth (j : ℕ) (hj : 6 ≤ j) : 4*j+4 ≤ 2^j := by
    induction j,hj using Nat.le_induction with
    | base => decide
    | succ k _ ih => rw [pow_succ]; omega
  have big : 4*r+4 ≤ H := growth r hr
  obtain ⟨q,hq⟩ := minResWidth_attained p
  let w := minResWidth (binaryPHP r)
  let i := initWidth (binaryPHP r)
  have hw : H ≤ w := (binaryPHP_width_lower (by omega) q).trans hq
  have hi : i ≤ 2*r := binaryPHP_initWidth r
  have gap : i+2 < w := by omega
  have size := bsw_dag_size_width p gap
  change Real.exp (((w : ℝ)-i-2)^2 / (8*(((H+1)*r : ℕ) : ℝ))) ≤ p.size at size
  have half : (H : ℝ) ≤ 2*((w : ℝ)-i-2) := by
    have : (H : ℝ)+2*i+4 ≤ 2*w := by exact_mod_cast (show H+2*i+4 ≤ 2*w by omega)
    linarith
  have posH : (1 : ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
  have posR : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have expo : (H : ℝ)/(64*r) ≤ ((w : ℝ)-i-2)^2 / (8*(((H+1)*r : ℕ) : ℝ)) := by
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h : (H : ℝ)*(8*(H+1)) ≤ ((w : ℝ)-i-2)^2*64 := by
      nlinarith only [mul_self_le_mul_self (by positivity : (0:ℝ) ≤ H) half,
      mul_nonneg (by linarith : (0:ℝ) ≤ H-1) (by positivity : (0:ℝ) ≤ H)]
    nlinarith only [mul_le_mul_of_nonneg_right h posR.le]
  have bound : ((H/(64*r) : ℕ) : ℝ) ≤ (H : ℝ)/(64*r) := by
    apply (le_div_iff₀ (by positivity)).2
    exact_mod_cast Nat.div_mul_le_self H (64*r)
  have final : (2 : ℝ)^(H/(64*r)) ≤ p.size := calc
    _ ≤ (Real.exp 1)^(H/(64*r)) := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1:ℝ)]) _
    _ = Real.exp ((H/(64*r) : ℕ) : ℝ) := by rw [← Real.exp_nat_mul,mul_one]
    _ ≤ _ := Real.exp_le_exp.mpr (bound.trans expo)
    _ ≤ _ := size
  exact_mod_cast final

end BinaryPigeonhole

section ThresholdPigeonhole

/-! The holes are pairs of coordinates. A pigeon selects one of s values on each
axis by a falling transition in s+1 threshold bits. Endpoints ensure a transition
exists. A collision clause forbids a shared pair of transitions. -/

abbrev thresholdCols (s : ℕ) := 2*(s+1)
abbrev thresholdVars (s : ℕ) := (s*s+1)*thresholdCols s

variable {s : ℕ}

def thresholdVar (i : Fin (s*s+1)) (d : Fin 2) (j : Fin (s+1)) : Fin (thresholdVars s) :=
  finProdFinEquiv (i,finProdFinEquiv (d,j))

def transition (i : Fin (s*s+1)) (d : Fin 2) (j : Fin s) : Clause (thresholdVars s) :=
  {(thresholdVar i d j.castSucc,false),(thresholdVar i d j.succ,true)}

def missHole (i : Fin (s*s+1)) (h : Fin s × Fin s) : Clause (thresholdVars s) :=
  transition i 0 h.1 ∪ transition i 1 h.2

def endpoint (i : Fin (s*s+1)) (d : Fin 2) (b : Bool) : Clause (thresholdVars s) :=
  {(thresholdVar i d (if b then 0 else Fin.last s),b)}

def thresholdPHP (s : ℕ) : CNF (thresholdVars s) :=
  ((Finset.univ : Finset (Fin (s*s+1) × Fin 2 × Bool)).image fun t => endpoint t.1 t.2.1 t.2.2) ∪
  (((Finset.univ : Finset (Fin (s*s+1) × Fin (s*s+1) × Fin s × Fin s)).filter
    fun t => t.1 ≠ t.2.1).image fun t => missHole t.1 t.2.2 ∪ missHole t.2.1 t.2.2)

theorem thresholdPHP_initWidth (s : ℕ) : initWidth (thresholdPHP s) ≤ 8 := by
  apply Finset.sup_le
  intro C hc
  rcases Finset.mem_union.mp hc with h | h
  · obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp h; simp [endpoint]
  · obtain ⟨⟨i,k,j⟩,_,rfl⟩ := Finset.mem_image.mp h
    have ts (p : Fin (s*s+1)) (d : Fin 2) (a : Fin s) : (transition p d a).card ≤ 2 :=
      (Finset.card_insert_le ..).trans (by simp)
    have mh (p : Fin (s*s+1)) : (missHole p j).card ≤ 4 :=
      (Finset.card_union_le ..).trans (Nat.add_le_add (ts p 0 j.1) (ts p 1 j.2))
    exact (Finset.card_union_le ..).trans (Nat.add_le_add (mh i) (mh k))

def thresholdRead (h : Fin (s*s)) (c : Fin (thresholdCols s)) : Bool :=
  let (x,y) := (finProdFinEquiv.symm h : Fin s × Fin s)
  let (d,j) := (finProdFinEquiv.symm c : Fin 2 × Fin (s+1))
  decide (j.val ≤ if d = 0 then x.val else y.val)

def thresholdPHP_adversary (s : ℕ) : WidthAdversary (thresholdPHP s) (s*s) := by
  apply matchingAdversary (thresholdRead (s := s))
  intro M hm r ans C hC hf
  have val {i : Fin (s*s+1)} {d : Fin 2} {j : Fin (s+1)} {b : Bool}
      (q : (thresholdVar i d j,b) ∈ r) :
      ∃ z : Fin (s*s), (i,z) ∈ M ∧ b = thresholdRead z (finProdFinEquiv (d,j)) := by
    simpa only [thresholdVar,Equiv.symm_apply_apply] using ans _ q
  rcases Finset.mem_union.mp hC with h | h
  · obtain ⟨⟨i,d,b⟩,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨z,_,eq⟩ := val (hf _ (Finset.mem_singleton_self _))
    obtain ⟨⟨x,y⟩,rfl⟩ := finProdFinEquiv.surjective z
    cases b <;> fin_cases d <;> simp [thresholdRead] at eq
    all_goals omega
  · obtain ⟨⟨i,k,j⟩,hne,rfl⟩ := Finset.mem_image.mp h
    have row (p : Fin (s*s+1)) (sub : missHole p j ⊆ missHole i j ∪ missHole k j) :
        (p,finProdFinEquiv j) ∈ M := by
      have axis (d : Fin 2) (t : Fin s) (hd : transition p d t ⊆ missHole p j) :
          ∃ z, (p,z) ∈ M ∧
            (if d = 0 then (finProdFinEquiv.symm z : Fin s × Fin s).1 else (finProdFinEquiv.symm z).2) = t := by
        obtain ⟨z,hz,lo⟩ := val (hf _ (sub (hd (Finset.mem_insert_self ..))))
        obtain ⟨w,hw,hi⟩ := val (hf _ (sub (hd (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
        have eq : w = z := congrArg Prod.snd (hm.1 hw hz rfl)
        subst w
        obtain ⟨⟨x,y⟩,rfl⟩ := finProdFinEquiv.surjective z
        refine ⟨_,hz,?_⟩
        fin_cases d <;> simp [thresholdRead] at lo hi ⊢ <;> apply Fin.ext <;> omega
      obtain ⟨z,hz,ex⟩ := axis 0 j.1 Finset.subset_union_left
      obtain ⟨w,hw,ey⟩ := axis 1 j.2 Finset.subset_union_right
      have eq : w = z := congrArg Prod.snd (hm.1 hw hz rfl)
      subst w
      have e : finProdFinEquiv.symm z = j := Prod.ext (by simpa using ex) (by simpa using ey)
      simpa only [← e,Equiv.apply_symm_apply] using hz
    exact (Finset.mem_filter.mp hne).2 (congrArg Prod.fst (hm.2 (row i Finset.subset_union_left)
      (row k Finset.subset_union_right) rfl))

theorem thresholdPHP_width_lower (p : ResProof (thresholdPHP s)) : s*s ≤ p.width :=
  resWidth_ge_of_adversary (thresholdPHP_adversary s) p

theorem thresholdPHP_unsat (s : ℕ) : Unsat (thresholdPHP s) := by
  classical
  intro a ha
  have ends (i : Fin (s*s+1)) (d : Fin 2) (b : Bool) :
      a (thresholdVar i d (if b then 0 else Fin.last s)) = b := by
    obtain ⟨l,hl,ok⟩ := ha _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i,d,b))))
    replace hl := Finset.mem_singleton.mp hl
    subst l
    exact ok
  have transAt (i : Fin (s*s+1)) (d : Fin 2) :
      ∃ t : Fin s, ¬ evalClause a (transition i d t) := by
    by_contra! all
    have yes (k : ℕ) (hk : k ≤ s) : a (thresholdVar i d ⟨k,by omega⟩) = true := by
      induction k with
      | zero => exact ends i d true
      | succ k ih =>
        let t : Fin s := ⟨k,by omega⟩
        obtain ⟨l,hl,ok⟩ := all t
        rcases Finset.mem_insert.mp hl with rfl | e
        · have base := ih (by omega)
          change a (thresholdVar i d t.castSucc) = false at ok
          change a (thresholdVar i d t.castSucc) = true at base
          simp_all
        · obtain rfl := Finset.mem_singleton.mp e
          exact ok
    have no := ends i d false
    have y := yes s le_rfl
    change a (thresholdVar i d (Fin.last s)) = true at y
    simp_all
  choose f hf using transAt
  let addr (i : Fin (s*s+1)) := (f i 0,f i 1)
  have miss (i : Fin (s*s+1)) : ¬ evalClause a (missHole i (addr i)) := by
    rintro ⟨l,hl,ok⟩
    rcases Finset.mem_union.mp hl with h | h
    · exact hf i 0 ⟨l,h,ok⟩
    · exact hf i 1 ⟨l,h,ok⟩
  have inj : Function.Injective addr := by
    intro i k eq
    by_contra ne
    obtain ⟨l,hl,ok⟩ := ha _ (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(i,k,addr i),Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩,rfl⟩))
    rcases Finset.mem_union.mp hl with h | h
    · exact miss i ⟨l,h,ok⟩
    · exact miss k ⟨l,eq ▸ h,ok⟩
  simpa using Fintype.card_le_of_injective addr inj

/-- A width-eight encoding of s²+1 pigeons into s² holes. -/
theorem thresholdPHP_dag_size_lower (hs : 5 ≤ s) (p : ResProof (thresholdPHP s)) :
    2^(s/256) ≤ p.size := by
  let F := thresholdPHP s
  obtain ⟨q,hq⟩ := minResWidth_attained p
  have hw : s*s ≤ minResWidth F := (thresholdPHP_width_lower q).trans hq
  have hi : initWidth F ≤ 8 := thresholdPHP_initWidth s
  have h25 : 25 ≤ s*s := Nat.mul_le_mul hs hs
  have gap : initWidth F + 2 < minResWidth F := by omega
  have half : (s : ℝ)^2 ≤ 2*((minResWidth F : ℝ)-initWidth F-2) := by
    have : (s : ℝ)*s + 2*initWidth F + 4 ≤ 2*minResWidth F := by
      exact_mod_cast (show s*s+2*initWidth F+4 ≤ 2*minResWidth F by omega)
    linarith [sq (s : ℝ)]
  have positive : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have sz := bsw_dag_size_width p gap
  have vars : (thresholdVars s : ℝ) ≤ 8*(s : ℝ)^3 := by
    simp only [thresholdVars,thresholdCols,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    have one : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
    calc
      _ ≤ (2*((s : ℝ)*s))*(2*(2*(s : ℝ))) := by
        gcongr <;> nlinarith
      _ = _ := by ring
  have expBound : (s : ℝ)/256 ≤ ((minResWidth F : ℝ)-initWidth F-2)^2 /
      (8*(thresholdVars s : ℝ)) := by
    apply (le_div_iff₀ (by unfold thresholdVars thresholdCols; positivity)).2
    nlinarith only [mul_le_mul_of_nonneg_left vars positive.le,
      mul_self_le_mul_self (sq_nonneg (s : ℝ)) half]
  have bound : ((s/256 : ℕ) : ℝ) ≤ (s : ℝ)/256 := by
    apply (le_div_iff₀ (by norm_num)).2
    exact_mod_cast Nat.div_mul_le_self s 256
  have final : (2 : ℝ)^(s/256) ≤ p.size := calc
    _ ≤ (Real.exp 1)^(s/256) := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1:ℝ)]) _
    _ = Real.exp ((s/256 : ℕ) : ℝ) := by rw [← Real.exp_nat_mul,mul_one]
    _ ≤ _ := Real.exp_le_exp.mpr (bound.trans expBound)
    _ ≤ _ := sz
  exact_mod_cast final

end ThresholdPigeonhole

end RhoFloor.ResolutionProofFloor
