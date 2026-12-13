module

public import RhoFloor.ResolutionProofFloor
public import RhoFloor.ResKAndFregeFloor
public import Mathlib.Data.Nat.Log

/-!
# Exponential Separation of Extended Frege Over General-DAG Resolution

This module establishes an unconditional exponential separation between Extended Frege
(`EFProof`) and **general-DAG** Resolution (`ResProof`) on the binary pigeonhole principle
`binaryPHP r`, upgrading the tree-like Resolution separation `ef_exponentially_stronger_than_treeRes`.

## Reduction Architecture
For `r ≥ 1`, `binaryPHP r` has `(2^r + 1) * r` variables encoding an `r`-bit hole address
for each of `2^r + 1` pigeons, and `(2^r + 1) * 2^(2*r - 1)` clauses forbidding any two
distinct pigeons from sharing an `r`-bit address.

1. **Binary Prefix-Tree Extension (`binTreeExt r`):**
   For each pigeon `i : Fin (2^r + 1)`, introduce a complete binary prefix tree of
   `2^(r + 1)` extension variables in heap order (`u = 1` is root `⊤`; for `2 ≤ u < 2^(r+1)`,
   node `u` is `node(u / 2) ∧ lit(i, ⌊log₂ u⌋ - 1, u % 2 = 1)`). The `2^r` leaves
   `u = 2^r + j` serve as unary pigeonhole indicators `e_{i, j}` in `O(2^(2*r))` fresh variables.
2. **Totality (`phpPigeon i`):**
   Bottom-up induction from the leaves (`k = r`) to the root (`k = 0`) derives
   `node(i, u) → T_i` in constant Frege lines per internal node (`O(2^r)` per pigeon,
   `O(2^(2*r))` total), yielding all `2^r + 1` row clauses of `PHP (2^r)`.
3. **Injectivity (`phpHole i i' j`):**
   An `8 * r + 1`-line upward walk unpacks each leaf `e_{i, j}` into all `r` bit literals
   matching its address `holeAddr r j` (`O(r * 2^(2*r))` total across all `(i, j)` pairs).
   Each collision clause of `binaryPHP r` then yields `¬e_{i, j} ∨ ¬e_{i', j}` in `O(r)`
   lines (`O(r * 2^(3*r))` total).
4. **Composition with Cook's Polynomial `EF` Refutation:**
   Composing the prefix-tree extension and derivation with `php_ef_poly_size (2^r)` yields
   an `EFProof (cnfForm (binaryPHP r))` of size `≤ 12200 * (2^r + 1)^4` (and
   `≤ 24400 * ((binaryPHP r).card + 1)^2`), while `binaryPHP_dag_size_lower` forces every
   general-DAG Resolution refutation to have size `≥ 2^(2^r / (64 * r))` for all `r ≥ 6`.
   Extended Frege is strictly smaller for every `r ≥ 17` and super-polynomially smaller
   for every degree `d : ℕ`.
-/

@[expose] public section

namespace RhoFloor.EFCookDagSeparation

open RhoFloor.ResolutionProofFloor
open RhoFloor.ResKAndFregeFloor

/-! ## Local Frege, Hilbert, and Extension-Composition Utilities -/

section Helpers

private theorem mem_of_head {α : Type} {s : List α} {a : α}
    (h : s.head? = some a) : a ∈ s := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp h
  exact List.mem_cons_self

private theorem fregeRule_mono {n : ℕ} {I : Set (PropForm n)} {s t : List (PropForm n)}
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

private def Emit {n : ℕ} {I : Set (PropForm n)} (s : List (PropForm n))
    (a : PropForm n) (c : ℕ) : Prop :=
  ∀ t, s ⊆ t → FregeTrace I t →
    ∃ u, FregeTrace I u ∧ t ⊆ u ∧ a ∈ u ∧ u.length ≤ t.length + c

private theorem emit_keep {n : ℕ} {I : Set (PropForm n)} {s : List (PropForm n)}
    {a : PropForm n} (ha : a ∈ s) : Emit (I := I) s a 0 :=
  fun t sub ht => ⟨t, ht, (fun _ h => h), sub ha, by simp⟩

private theorem emit_rule {n : ℕ} {I : Set (PropForm n)} {s : List (PropForm n)}
    {a : PropForm n} (r : FregeRule I s a) : Emit (I := I) s a 1 := by
  intro t sub ht
  exact ⟨a :: t, .cons ht (fregeRule_mono r sub), fun _ h => List.mem_cons_of_mem _ h,
    List.mem_cons_self, by simp⟩

private theorem Emit.budget {n : ℕ} {I : Set (PropForm n)} {s : List (PropForm n)}
    {a : PropForm n} {c d : ℕ} (e : Emit (I := I) s a c) (h : c ≤ d) :
    Emit (I := I) s a d := by
  intro t sub ht
  obtain ⟨u, hu, hs, ha, hl⟩ := e t sub ht
  exact ⟨u, hu, hs, ha, by omega⟩

private theorem Emit.mono {n : ℕ} {I : Set (PropForm n)} {s t : List (PropForm n)}
    {a : PropForm n} {c : ℕ} (e : Emit (I := I) s a c) (h : s ⊆ t) :
    Emit (I := I) t a c :=
  fun u htu hu => e u (fun _ hx => htu (h hx)) hu

private theorem Emit.one {n : ℕ} {I : Set (PropForm n)} {s : List (PropForm n)}
    {a b : PropForm n} {i : ℕ} (e : Emit (I := I) s a i)
    (r : ∀ t, s ⊆ t → a ∈ t → FregeRule I t b) : Emit (I := I) s b (i + 1) := by
  intro t sub ht
  obtain ⟨u, hu, htu, ha, hlen⟩ := e t sub ht
  exact ⟨b :: u, .cons hu (r u (fun _ h => htu (sub h)) ha),
    fun _ h => List.mem_cons_of_mem _ (htu h), List.mem_cons_self, by simp; omega⟩

private theorem Emit.two {n : ℕ} {I : Set (PropForm n)} {s : List (PropForm n)}
    {a b c : PropForm n} {i j : ℕ} (e : Emit (I := I) s a i) (f : Emit (I := I) s b j)
    (r : ∀ t, s ⊆ t → a ∈ t → b ∈ t → FregeRule I t c) :
    Emit (I := I) s c (i + j + 1) := by
  intro t sub ht
  obtain ⟨u, hu, htu, ha, hl⟩ := e t sub ht
  obtain ⟨v, hv, huv, hb, hm⟩ := f u (fun _ h => htu (sub h)) hu
  have rule := r v (fun _ h => huv (htu (sub h))) (huv ha) hb
  exact ⟨c :: v, .cons hv rule, fun _ h => List.mem_cons_of_mem _ (huv (htu h)),
    List.mem_cons_self, by simp; omega⟩

private theorem emit_then {n : ℕ} {I : Set (PropForm n)} {s : List (PropForm n)}
    {a b : PropForm n} {i j : ℕ} (e : Emit (I := I) s a i)
    (f : ∀ t, s ⊆ t → a ∈ t → Emit (I := I) t b j) : Emit (I := I) s b (i + j) := by
  intro t sub ht
  obtain ⟨u, hu, htu, ha, hulen⟩ := e t sub ht
  obtain ⟨v, hv, huv, hb, hvlen⟩ := f u (fun _ h => htu (sub h)) ha u (fun _ h => h) hu
  exact ⟨v, hv, fun _ h => huv (htu h), hb, by omega⟩

private theorem emit_batch {n : ℕ} {I : Set (PropForm n)} {s : List (PropForm n)}
    {α : Type} (L : List α) (f : α → PropForm n) (c : ℕ)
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

private theorem emit_mem_disjoin {n : ℕ} {I : Set (PropForm n)} {s : List (PropForm n)}
    {a : PropForm n} {L : List (PropForm n)} (ha : a ∈ L) :
    Emit (I := I) s (.imp a (disjoin L)) (2 * L.length + 1) := by
  induction L with
  | nil => simp at ha
  | cons b L ih =>
    rcases List.mem_cons.mp ha with rfl | h
    · exact (emit_rule (.schema (.orLeft a (disjoin L)))).budget (by simp)
    · have step : Emit (I := I) s (.imp (disjoin L) (.or b (disjoin L))) 1 :=
        emit_rule (.schema (.orRight b (disjoin L)))
      exact ((ih h).two step (fun _ _ => FregeRule.compose)).budget (by simp; omega)

private theorem emit_imp_disjoin {n : ℕ} {I : Set (PropForm n)} {s : List (PropForm n)}
    (L : List (PropForm n)) (b : PropForm n) (c : ℕ)
    (point : ∀ a ∈ L, Emit (I := I) s (.imp a b) c) :
    Emit (I := I) s (.imp (disjoin L) b) ((c + 1) * L.length + 1) := by
  induction L with
  | nil => exact emit_rule (.schema (.explosion b))
  | cons a L ih =>
    have e := point a List.mem_cons_self
    have f := ih (fun a h => point a (List.mem_cons_of_mem _ h))
    exact (e.two f (fun _ _ => FregeRule.casesOr)).budget (by
      simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
      omega)

private theorem emit_access {n : ℕ} {I : Set (PropForm n)} {s : List (PropForm n)}
    (L : List (PropForm n)) (b : PropForm n)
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

private theorem emit_hole_write {n : ℕ} {I : Set (PropForm n)} {s : List (PropForm n)}
    {L : List (PropForm n)} {a b : PropForm n}
    (hL : L.length ≤ 2) (ha : a ∈ L) (hb : b ∈ L)
    {c : ℕ} (e : Emit (I := I) s (.or a b) c) :
    Emit (I := I) s (disjoin L) (c + 12) := by
  have h := (emit_mem_disjoin (I := I) (s := s) ha).two
    (emit_mem_disjoin hb) (fun _ _ => FregeRule.casesOr)
  exact (e.two h (fun _ _ => FregeRule.mp)).budget (by omega)

/-- Fixed-size local Hilbert derivation tree for constant-length propositional steps. -/
private inductive LocalHilbert {n : ℕ} (Γ : List (PropForm n)) : PropForm n → ℕ → Prop
  | hyp {a : PropForm n} : a ∈ Γ → LocalHilbert Γ a 1
  | sch {a : PropForm n} : FregeSchema a → LocalHilbert Γ a 1
  | mp {a b : PropForm n} {i j : ℕ} :
      LocalHilbert Γ a i → LocalHilbert Γ (.imp a b) j → LocalHilbert Γ b (i + j + 1)
  | budget {a : PropForm n} {i j : ℕ} :
      LocalHilbert Γ a i → i ≤ j → LocalHilbert Γ a j

private theorem LocalHilbert.deduct {n : ℕ} {Γ : List (PropForm n)}
    {a b : PropForm n} {c : ℕ} (d : LocalHilbert (a :: Γ) b c) :
    LocalHilbert Γ (.imp a b) (3 * c) := by
  induction d with
  | hyp h =>
    rcases List.mem_cons.mp h with rfl | h
    · exact (LocalHilbert.sch (Γ := Γ) (.id _)).budget (by omega)
    · exact .mp (.hyp h) (.sch (.K _ _))
  | sch h => exact .mp (.sch h) (.sch (.K _ _))
  | mp _ _ hi hj =>
    exact (LocalHilbert.mp hi (.mp hj (.sch (.S _ _ _)))).budget (by omega)
  | budget _ h ih => exact ih.budget (by omega)

private theorem LocalHilbert.emit {n : ℕ} {I : Set (PropForm n)} {s : List (PropForm n)}
    {Γ : List (PropForm n)} {a : PropForm n} {c : ℕ}
    (d : LocalHilbert Γ a c) (hΓ : Γ ⊆ s) : Emit (I := I) s a c := by
  induction d with
  | hyp h => exact (emit_keep (hΓ h)).budget (by decide)
  | sch h => exact emit_rule (.schema h)
  | mp _ _ ih jh => exact ih.two jh (fun _ _ => FregeRule.mp)
  | budget _ h ih => exact ih.budget h

private theorem lh_and_intro {n : ℕ} {Γ : List (PropForm n)} {a b : PropForm n} {i j : ℕ}
    (h : LocalHilbert Γ a i) (g : LocalHilbert Γ b j) :
    LocalHilbert Γ (.and a b) (j + (i + 2) + 1) :=
  .mp g (.mp h (.sch (.andIntro _ _)))

private theorem lh_or_left {n : ℕ} {Γ : List (PropForm n)} {a b : PropForm n} {i : ℕ}
    (h : LocalHilbert Γ a i) : LocalHilbert Γ (.or a b) (i + 2) :=
  .mp h (.sch (.orLeft _ _))

private theorem lh_or_right {n : ℕ} {Γ : List (PropForm n)} {a b : PropForm n} {i : ℕ}
    (h : LocalHilbert Γ b i) : LocalHilbert Γ (.or a b) (i + 2) :=
  .mp h (.sch (.orRight _ _))

private theorem lh_explode {n : ℕ} {Γ : List (PropForm n)} {a : PropForm n} {i : ℕ}
    (h : LocalHilbert Γ .bot i) : LocalHilbert Γ a (i + 2) :=
  .mp h (.sch (.explosion _))

local macro "lh_mem" : tactic =>
  `(tactic| (simp (config := { zetaDelta := true }) only [List.mem_cons, List.not_mem_nil]; tauto))
local macro "lh_hyp " a:term:max : term => `(LocalHilbert.hyp (a := $a) (by lh_mem))

/-- From `P ∧ ¬v → T` and `P ∧ v → T`, classical excluded middle yields `P → T` in 321 lines. -/
private theorem emit_merge_split_core {n : ℕ} {I : Set (PropForm n)} {s : List (PropForm n)}
    {P v T : PropForm n}
    (hf0 : PropForm.imp (.and P v.neg) T ∈ s)
    (hf1 : PropForm.imp (.and P v) T ∈ s) :
    Emit (I := I) s (.imp P T) 330 := by
  let F0 := PropForm.imp (.and P v.neg) T
  let F1 := PropForm.imp (.and P v) T
  have dv : LocalHilbert [v, T.neg, P, F0, F1] .bot _ :=
    .mp (.mp (lh_and_intro (lh_hyp P) (lh_hyp v)) (lh_hyp F1)) (lh_hyp T.neg)
  have dnv : LocalHilbert [T.neg, P, F0, F1] v.neg _ := dv.deduct
  have dbot : LocalHilbert [T.neg, P, F0, F1] .bot _ :=
    .mp (.mp (lh_and_intro (lh_hyp P) dnv) (lh_hyp F0)) (lh_hyp T.neg)
  have dT : LocalHilbert [P, F0, F1] T _ :=
    .mp dbot.deduct (.sch (.dne T))
  exact (dT.deduct.emit (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption)).budget (by decide)

/-- From `L ↔ (P ∧ ¬v)`, `R ↔ (P ∧ v)`, `L → T`, and `R → T`, derive `P → T` in 340 lines. -/
private theorem emit_merge_children {n : ℕ} {I : Set (PropForm n)} {s : List (PropForm n)}
    {P L R v T : PropForm n}
    (heqL : PropForm.iffForm L (.and P v.neg) ∈ I)
    (heqR : PropForm.iffForm R (.and P v) ∈ I)
    (hL : PropForm.imp L T ∈ s)
    (hR : PropForm.imp R T ∈ s) :
    Emit (I := I) s (.imp P T) 340 := by
  have f0 : Emit (I := I) s (.imp (.and P v.neg) T) 4 := by
    have e1 := (emit_rule (I := I) (s := s) (.input heqL)).two
      (emit_rule (.schema (.andRight (.imp L (.and P v.neg)) (.imp (.and P v.neg) L))))
      (fun _ _ => FregeRule.mp)
    exact e1.one (fun _ sub h => FregeRule.compose h (sub hL))
  have f1 : Emit (I := I) s (.imp (.and P v) T) 4 := by
    have e1 := (emit_rule (I := I) (s := s) (.input heqR)).two
      (emit_rule (.schema (.andRight (.imp R (.and P v)) (.imp (.and P v) R))))
      (fun _ _ => FregeRule.mp)
    exact e1.one (fun _ sub h => FregeRule.compose h (sub hR))
  exact (emit_then f0 (fun _ sub₁ h0 =>
    emit_then (f1.mono sub₁)
      (fun _ sub₂ h1 => emit_merge_split_core (sub₂ h0) h1))).budget (by decide)

/-- From `A → ¬B`, derive `¬A ∨ ¬B` classically in 120 lines. -/
private theorem emit_imp_neg_to_or_neg {n : ℕ} {I : Set (PropForm n)} {s : List (PropForm n)}
    {A B : PropForm n} (h : PropForm.imp A B.neg ∈ s) :
    Emit (I := I) s (.or A.neg B.neg) 120 := by
  let U := PropForm.imp A B.neg
  let T := PropForm.or A.neg B.neg
  have h₁ : LocalHilbert [T.neg, U] A _ :=
    .mp ((LocalHilbert.mp (lh_or_left (lh_hyp A.neg)) (lh_hyp T.neg)).deduct) (.sch (.dne A))
  have h₂ : LocalHilbert [T.neg, U] B _ :=
    .mp ((LocalHilbert.mp (lh_or_right (lh_hyp B.neg)) (lh_hyp T.neg)).deduct) (.sch (.dne B))
  have finish : LocalHilbert [U] T _ :=
    .mp ((LocalHilbert.mp h₂ (.mp h₁ (lh_hyp U))).deduct) (.sch (.dne T))
  exact (finish.emit (by simpa [U] using h)).budget (by decide)

/-- From `A → v`, derive `¬v → (A → ¬B)` in 70 lines. -/
private theorem emit_clash_left_true {n : ℕ} {I : Set (PropForm n)} {s : List (PropForm n)}
    {A B v : PropForm n} (hA : PropForm.imp A v ∈ s) :
    Emit (I := I) s (.imp v.neg (.imp A B.neg)) 70 := by
  let H := PropForm.imp A v
  have d : LocalHilbert [A, v.neg, H] B.neg _ :=
    lh_explode (.mp (.mp (lh_hyp A) (lh_hyp H)) (lh_hyp v.neg))
  exact (d.deduct.deduct.emit (by simpa [H] using hA)).budget (by decide)

/-- From `A → ¬v`, derive `v → (A → ¬B)` in 70 lines. -/
private theorem emit_clash_left_false {n : ℕ} {I : Set (PropForm n)} {s : List (PropForm n)}
    {A B v : PropForm n} (hA : PropForm.imp A v.neg ∈ s) :
    Emit (I := I) s (.imp v (.imp A B.neg)) 70 := by
  let H := PropForm.imp A v.neg
  have d : LocalHilbert [A, v, H] B.neg _ :=
    lh_explode (.mp (lh_hyp v) (.mp (lh_hyp A) (lh_hyp H)))
  exact (d.deduct.deduct.emit (by simpa [H] using hA)).budget (by decide)

/-- From `B → v`, derive `¬v → (A → ¬B)` in 70 lines. -/
private theorem emit_clash_right_true {n : ℕ} {I : Set (PropForm n)} {s : List (PropForm n)}
    {A B v : PropForm n} (hB : PropForm.imp B v ∈ s) :
    Emit (I := I) s (.imp v.neg (.imp A B.neg)) 70 := by
  let H := PropForm.imp B v
  have d : LocalHilbert [B, v.neg, H] .bot _ :=
    .mp (.mp (lh_hyp B) (lh_hyp H)) (lh_hyp v.neg)
  have d2 : LocalHilbert [v.neg, H] (.imp A B.neg) _ :=
    .mp d.deduct (.sch (.K B.neg A))
  exact (d2.deduct.emit (by simpa [H] using hB)).budget (by decide)

/-- From `B → ¬v`, derive `v → (A → ¬B)` in 70 lines. -/
private theorem emit_clash_right_false {n : ℕ} {I : Set (PropForm n)} {s : List (PropForm n)}
    {A B v : PropForm n} (hB : PropForm.imp B v.neg ∈ s) :
    Emit (I := I) s (.imp v (.imp A B.neg)) 70 := by
  let H := PropForm.imp B v.neg
  have d : LocalHilbert [B, v, H] .bot _ :=
    .mp (lh_hyp v) (.mp (lh_hyp B) (lh_hyp H))
  have d2 : LocalHilbert [v, H] (.imp A B.neg) _ :=
    .mp d.deduct (.sch (.K B.neg A))
  exact (d2.deduct.emit (by simpa [H] using hB)).budget (by decide)

/-! ### Formula Renaming, Replay, and General `EFProof` Composition -/

private theorem rename_comp {n m k : ℕ} (a : PropForm n) (f : Fin n → Fin m) (g : Fin m → Fin k) :
    (a.rename f).rename g = a.rename (g ∘ f) := by
  induction a <;> simp_all [PropForm.rename, Function.comp_def]

private theorem rename_congr {n m : ℕ} {f g : Fin n → Fin m} (h : ∀ v, f v = g v)
    (a : PropForm n) : a.rename f = a.rename g := by
  induction a <;> simp_all [PropForm.rename]

private theorem rename_disjoin {n m : ℕ} (f : Fin n → Fin m) (L : List (PropForm n)) :
    (disjoin L).rename f = disjoin (L.map (PropForm.rename f)) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    change PropForm.or (a.rename f) ((disjoin L).rename f) =
      PropForm.or (a.rename f) (disjoin (L.map _))
    rw [ih]

private noncomputable def renamedLits {n m : ℕ} (f : Fin n → Fin m) (C : Clause n) :
    List (PropForm m) := C.toList.map fun l => (litForm l).rename f

private theorem rename_clauseForm {n m : ℕ} (f : Fin n → Fin m) (C : Clause n) :
    (clauseForm C).rename f = disjoin (renamedLits f C) := by
  rw [clauseForm, rename_disjoin, List.map_map]
  rfl

private theorem rename_schema {n m : ℕ} (f : Fin n → Fin m)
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

private theorem replay_trace {n m : ℕ} (f : Fin n → Fin m)
    {I : Set (PropForm n)} {J : Set (PropForm m)} {s : List (PropForm n)} {t : List (PropForm m)}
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
    | schema h => exact add (.schema (rename_schema f h))
    | mp h j => exact add (.mp (derived _ h) (derived _ j))
    | compose h j => exact add (.compose (derived _ h) (derived _ j))
    | casesOr h j => exact add (.casesOr (derived _ h) (derived _ j))
    | resolveOr h j h₁ h₂ =>
      exact add (.resolveOr (derived _ h) (derived _ j) (derived _ h₁) (derived _ h₂))
    | pairConsequents h j => exact add (.pairConsequents (derived _ h) (derived _ j))
    | clash h j => exact add (.clash (derived _ h) (derived _ j))
    | combineOr h j h₁ h₂ h₃ =>
      exact add (.combineOr (derived _ h) (derived _ j) (derived _ h₁) (derived _ h₂) (derived _ h₃))

private def widenFin (n t u : ℕ) : Fin (n + t) → Fin (n + (t + u)) :=
  Fin.castLE (by omega)

private def liftFin {n m t u : ℕ} (g : Fin m → Fin (n + t)) :
    Fin (m + u) → Fin (n + (t + u)) := fun v =>
  if hv : v.val < m then
    ⟨(g ⟨v.val, hv⟩).val, by have := (g ⟨v.val, hv⟩).isLt; omega⟩
  else
    ⟨n + t + (v.val - m), by have := v.isLt; omega⟩

/-- Append an extension `D` whose base variables are routed through `g : Fin m → Fin (n + t)`. -/
private def appendExt {n m t u : ℕ} (E : Extension n t) (g : Fin m → Fin (n + t))
    (D : Extension m u) : Extension n (t + u) := fun i =>
  if h : i.val < t then E ⟨i.val, h⟩
  else
    let j : Fin u := ⟨i.val - t, by omega⟩
    (D j).rename fun v =>
      if hv : v.val < m then
        ⟨(g ⟨v.val, hv⟩).val, by have := (g ⟨v.val, hv⟩).isLt; omega⟩
      else
        ⟨n + t + (v.val - m), by have hvlt := v.isLt; simp only [j] at hvlt; omega⟩

private theorem appendExt_left {n m t u : ℕ} (E : Extension n t) (g : Fin m → Fin (n + t))
    (D : Extension m u) (i : Fin t) :
    (appendExt E g D).equation (Fin.castLE (Nat.le_add_right t u) i) =
      (E.equation i).rename (widenFin n t u) := by
  unfold Extension.equation PropForm.iffForm
  simp only [PropForm.rename, appendExt, Fin.val_castLE, i.isLt, dite_true, rename_comp]
  have hvar : (⟨n + i.val, by omega⟩ : Fin (n + (t + u))) =
      widenFin n t u ⟨n + i.val, by omega⟩ := rfl
  have hrhs : (E i).rename (Fin.castLE (by omega)) =
      (E i).rename (widenFin n t u ∘ Fin.castLE (by omega)) :=
    rename_congr (fun v => Fin.ext rfl) (E i)
  rw [hvar, hrhs]

private theorem appendExt_right {n m t u : ℕ} (E : Extension n t) (g : Fin m → Fin (n + t))
    (D : Extension m u) (j : Fin u) :
    (appendExt E g D).equation ⟨t + j.val, by omega⟩ =
      (D.equation j).rename (liftFin g) := by
  unfold Extension.equation PropForm.iffForm
  simp only [PropForm.rename]
  have hnot : ¬ (t + j.val < t) := by omega
  have hvar : (⟨n + (t + j.val), by omega⟩ : Fin (n + (t + u))) =
      liftFin g ⟨m + j.val, by omega⟩ := by
    apply Fin.ext
    simp [liftFin]
    omega
  have hrhs : ((appendExt E g D) ⟨t + j.val, by omega⟩).rename
      (Fin.castLE (m := n + (t + u)) (by dsimp; omega)) =
      (D j).rename (liftFin g ∘ Fin.castLE (m := m + u) (by omega)) := by
    simp only [appendExt, hnot, dite_false, rename_comp]
    let lift (k : Fin u) : PropForm (n + (t + u)) :=
      (D k).rename (liftFin g ∘ Fin.castLE (m := m + u) (by omega))
    have hcongr :
        (D ⟨t + j.val - t, by omega⟩).rename
          (Fin.castLE (n := n + (t + j.val)) (m := n + (t + u)) (by omega) ∘
            fun v : Fin (m + (t + j.val - t)) =>
              if hv : v.val < m then
                ⟨(g ⟨v.val, hv⟩).val, by have := (g ⟨v.val, hv⟩).isLt; omega⟩
              else
                ⟨n + t + (v.val - m), by have hvlt : v.val < m + j.val := (by simpa using v.isLt); omega⟩) =
        lift ⟨t + j.val - t, by omega⟩ := by
      apply rename_congr
      intro v
      dsimp only [Function.comp_def, Fin.castLE, liftFin]
      split_ifs with hv <;> apply Fin.ext <;> simp
    rw [hcongr]
    have hj : (⟨t + j.val - t, by omega⟩ : Fin u) = j := Fin.ext (by simp)
    exact congrArg lift hj
  rw [rename_comp, hvar, hrhs]

private theorem lift_efInputs_left {n m t u : ℕ} {I : Set (PropForm n)}
    (E : Extension n t) (g : Fin m → Fin (n + t)) (D : Extension m u)
    {a : PropForm (n + t)} (h : a ∈ efInputs I E) :
    a.rename (widenFin n t u) ∈ efInputs I (appendExt E g D) := by
  rcases h with ⟨b, hb, rfl⟩ | ⟨i, rfl⟩
  · exact Or.inl ⟨b, hb, by rw [rename_comp]; exact rename_congr (fun _ => Fin.ext rfl) b⟩
  · exact Or.inr ⟨_, appendExt_left E g D i⟩

/-- General Extended Frege reduction composition: if an extension `E` and Frege trace `s`
derive every target premise `a ∈ J` renamed through `g`, any `EFProof J` composes into an
`EFProof I` with purely additive size overhead `t + s.length + 2`. -/
theorem ef_compose_reduction {n m t : ℕ} {I : Set (PropForm n)} {J : Set (PropForm m)}
    (E : Extension n t) (g : Fin m → Fin (n + t))
    (s : List (PropForm (n + t)))
    (hs : FregeTrace (efInputs I E) s)
    (hcover : ∀ a ∈ J, a.rename g ∈ s)
    (p : EFProof J) :
    ∃ q : EFProof I, q.size ≤ t + s.length + p.size + 2 := by
  let D := p.extension
  let K := efInputs I (appendExt E g D)
  obtain ⟨t₁, ht₁, _, hcarry, ht₁len⟩ := replay_trace (widenFin n t p.fresh) hs
    (FregeTrace.nil (I := K)) (fun _ h => Or.inl (lift_efInputs_left E g D h))
  have hnext (a : PropForm (m + p.fresh)) (ha : a ∈ efInputs J D) :
      a.rename (liftFin g) ∈ K ∨ a.rename (liftFin g) ∈ t₁ := by
    rcases ha with ⟨b, hb, rfl⟩ | ⟨j, rfl⟩
    · right
      have h := hcarry _ (hcover b hb)
      rw [rename_comp] at h ⊢
      have heq : b.rename (liftFin g ∘ Fin.castLE (Nat.le_add_right m p.fresh)) =
          b.rename (widenFin n t p.fresh ∘ g) := by
        apply rename_congr
        intro v
        dsimp only [Function.comp_def, Fin.castLE, liftFin, widenFin]
        rw [dite_eq_left v.isLt]
      rwa [heq]
    · exact Or.inl (Or.inr ⟨_, appendExt_right E g D j⟩)
  obtain ⟨u, hu, _, hbot, hulen⟩ := replay_trace (liftFin g) p.proof.valid ht₁ hnext
  have hb : PropForm.bot ∈ u := hbot _ (mem_of_head p.proof.ends)
  have h₁ : FregeTrace K (.imp .bot .bot :: u) := .cons hu (.schema (.id .bot))
  have h₂ : FregeTrace K (.bot :: .imp .bot .bot :: u) :=
    .cons h₁ (.mp (List.mem_cons_of_mem _ hb) List.mem_cons_self)
  refine ⟨⟨t + p.fresh, appendExt E g D, ⟨_, h₂, rfl⟩⟩, ?_⟩
  simp only [EFProof.size, FregeProof.size, List.length_cons, List.length_nil, Nat.zero_add] at ht₁len hulen ⊢
  omega

end Helpers

/-! ## Binary Prefix-Tree Reduction from `binaryPHP r` to `PHP (2 ^ r)` -/

section PrefixTree

abbrev binVars (r : ℕ) : ℕ := (2 ^ r + 1) * r
abbrev treeWidth (r : ℕ) : ℕ := 2 ^ (r + 1)
abbrev treeFresh (r : ℕ) : ℕ := (2 ^ r + 1) * treeWidth r

private theorem treeWidth_pos (r : ℕ) : 0 < treeWidth r :=
  Nat.pos_of_ne_zero (by positivity)

private theorem two_le_treeWidth (r : ℕ) : 2 ≤ treeWidth r := by
  unfold treeWidth
  rw [pow_succ']
  have : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
  omega

def nodeFin (r : ℕ) (i : Fin (2 ^ r + 1)) (u : Fin (treeWidth r)) :
    Fin (treeFresh r) :=
  ⟨i.val * treeWidth r + u.val, by
    unfold treeFresh
    have h1 : (i.val + 1) * treeWidth r ≤ (2 ^ r + 1) * treeWidth r :=
      Nat.mul_le_mul_right _ i.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1
    have h2 : u.val < treeWidth r := u.isLt
    omega⟩

private def nodeVar (r : ℕ) (i : Fin (2 ^ r + 1)) (u : Fin (treeWidth r)) :
    PropForm (binVars r + treeFresh r) :=
  .var ⟨binVars r + (nodeFin r i u).val, by have := (nodeFin r i u).isLt; omega⟩

def leafFin (r : ℕ) (j : Fin (2 ^ r)) : Fin (treeWidth r) :=
  ⟨2 ^ r + j.val, by
    unfold treeWidth
    rw [pow_succ']
    have := j.isLt
    omega⟩

private def leafVar (r : ℕ) (i : Fin (2 ^ r + 1)) (j : Fin (2 ^ r)) :
    PropForm (binVars r + treeFresh r) :=
  nodeVar r i (leafFin r j)

private def origVar (r : ℕ) (i : Fin (2 ^ r + 1)) (b : Fin r) :
    PropForm (binVars r + treeFresh r) :=
  .var ⟨(finProdFinEquiv (i, b)).val, by
    have := (finProdFinEquiv (i, b)).isLt
    unfold binVars
    omega⟩

private def branchForm (r : ℕ) (i : Fin (2 ^ r + 1)) (b : Fin r) (val : Bool) :
    PropForm (binVars r + treeFresh r) :=
  if val then origVar r i b else (origVar r i b).neg

/-- Heap-indexed binary prefix-tree extension for all `2^r + 1` pigeons. -/
def binTreeExt (r : ℕ) : Extension (binVars r) (treeFresh r) := fun idx =>
  let B := treeWidth r
  let i := idx.val / B
  let u := idx.val % B
  if hu : 2 ≤ u then
    have hBpos : 0 < B := Nat.pos_of_ne_zero (by dsimp [B, treeWidth]; positivity)
    have huLt : u < B := Nat.mod_lt idx.val hBpos
    have hiLt : i < 2 ^ r + 1 := Nat.div_lt_of_lt_mul (by
      have := idx.isLt
      unfold treeFresh at this
      rwa [Nat.mul_comm])
    have hlogLt : Nat.log 2 u < r + 1 := Nat.log_lt_of_lt_pow (by omega) huLt
    have hlogGe : 1 ≤ Nat.log 2 u := Nat.le_log_of_pow_le (by decide) (by simpa using hu)
    have hbLt : Nat.log 2 u - 1 < r := by omega
    have hparentLt : i * B + u / 2 < idx.val := by
      have hdiv := Nat.div_add_mod idx.val B
      have hhalf : u / 2 < u := Nat.div_lt_self (by omega) (by decide)
      have hcomm : i * B + u = idx.val := by
        dsimp only [i, u]
        rw [Nat.mul_comm]
        exact hdiv
      omega
    let parentVar : Fin (binVars r + idx.val) := ⟨binVars r + (i * B + u / 2), by omega⟩
    let origIdx : Fin (binVars r) := finProdFinEquiv (⟨i, hiLt⟩, ⟨Nat.log 2 u - 1, hbLt⟩)
    let bitVar : Fin (binVars r + idx.val) := ⟨origIdx.val, by have := origIdx.isLt; omega⟩
    let branchLit : PropForm (binVars r + idx.val) :=
      if u % 2 = 1 then PropForm.var bitVar else (PropForm.var bitVar).neg
    PropForm.and (PropForm.var parentVar) branchLit
  else
    PropForm.imp PropForm.bot PropForm.bot

private theorem binTreeExt_root (r : ℕ) (i : Fin (2 ^ r + 1)) :
    let u₁ : Fin (treeWidth r) := ⟨1, by have := two_le_treeWidth r; omega⟩
    (binTreeExt r).equation (nodeFin r i u₁) =
      PropForm.iffForm (nodeVar r i u₁) (.imp .bot .bot) := by
  intro u₁
  unfold Extension.equation binTreeExt
  have hmod : (nodeFin r i u₁).val % treeWidth r = 1 := by
    simp only [nodeFin, u₁]
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := two_le_treeWidth r; omega)]
  have hnot : ¬ (2 ≤ (nodeFin r i u₁).val % treeWidth r) := by omega
  simp only [hnot, dite_false]
  rfl

private theorem binTreeExt_branch (r : ℕ) (i : Fin (2 ^ r + 1)) (u : Fin (treeWidth r))
    (hu : 2 ≤ u.val) (b : Fin r) (hb : b.val = Nat.log 2 u.val - 1) :
    (binTreeExt r).equation (nodeFin r i u) =
      PropForm.iffForm (nodeVar r i u)
        (.and (nodeVar r i ⟨u.val / 2, by have := u.isLt; omega⟩)
          (branchForm r i b (decide (u.val % 2 = 1)))) := by
  have hBpos : 0 < treeWidth r := treeWidth_pos r
  have hdiv : (nodeFin r i u).val / treeWidth r = i.val := by
    simp only [nodeFin]
    rw [Nat.mul_comm, Nat.mul_add_div hBpos, Nat.div_eq_of_lt u.isLt, Nat.add_zero]
  have hmod : (nodeFin r i u).val % treeWidth r = u.val := by
    simp only [nodeFin]
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt u.isLt]
  have hu' : 2 ≤ (nodeFin r i u).val % treeWidth r := by omega
  unfold Extension.equation binTreeExt
  simp only [hu', dite_true]
  let i' : Fin (2 ^ r + 1) := ⟨(nodeFin r i u).val / treeWidth r, by
    have := (nodeFin r i u).isLt
    unfold treeFresh at this
    exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
  let b' : Fin r := ⟨Nat.log 2 ((nodeFin r i u).val % treeWidth r) - 1, by
    have huLt : (nodeFin r i u).val % treeWidth r < treeWidth r := Nat.mod_lt _ hBpos
    have hlogLt : Nat.log 2 ((nodeFin r i u).val % treeWidth r) < r + 1 :=
      Nat.log_lt_of_lt_pow (by omega) huLt
    have hlogGe : 1 ≤ Nat.log 2 ((nodeFin r i u).val % treeWidth r) :=
      Nat.le_log_of_pow_le (by decide) (by simpa using hu')
    omega⟩
  have hiEq : i' = i := Fin.ext hdiv
  have hbEq : b' = b := Fin.ext (by simp [b', hmod, hb])
  have hparVal : (nodeFin r i u).val / treeWidth r * treeWidth r +
      (nodeFin r i u).val % treeWidth r / 2 =
      (nodeFin r i ⟨u.val / 2, by have := u.isLt; omega⟩).val := by
    rw [hdiv, hmod]; rfl
  have hpar : (⟨binVars r + ((nodeFin r i u).val / treeWidth r * treeWidth r +
      (nodeFin r i u).val % treeWidth r / 2), by
        rw [hparVal]; have := (nodeFin r i ⟨u.val / 2, by have := u.isLt; omega⟩).isLt; omega⟩ :
        Fin (binVars r + treeFresh r)) =
      ⟨binVars r + (nodeFin r i ⟨u.val / 2, by have := u.isLt; omega⟩).val,
        by have := (nodeFin r i ⟨u.val / 2, by have := u.isLt; omega⟩).isLt; omega⟩ := by
    apply Fin.ext
    dsimp only
    rw [hparVal]
  have horig : (⟨(finProdFinEquiv (i', b')).val, by
        have := (finProdFinEquiv (i', b')).isLt; unfold binVars; omega⟩ :
        Fin (binVars r + treeFresh r)) =
      ⟨(finProdFinEquiv (i, b)).val, by
        have := (finProdFinEquiv (i, b)).isLt; unfold binVars; omega⟩ := by
    apply Fin.ext
    exact congrArg (fun x : Fin (2 ^ r + 1) × Fin r => (finProdFinEquiv x).val)
      (Prod.ext hiEq hbEq)
  by_cases hodd : u.val % 2 = 1
  · have hodd' : (nodeFin r i u).val % treeWidth r % 2 = 1 := by omega
    simp only [hodd', hodd, ite_true, decide_true, branchForm, PropForm.rename, Fin.castLE,
      nodeVar, origVar]
    rw [hpar, horig]
  · have hodd' : ¬ ((nodeFin r i u).val % treeWidth r % 2 = 1) := by omega
    simp only [hodd', hodd, ite_false, decide_false, Bool.false_eq_true, branchForm,
      PropForm.rename, PropForm.neg, Fin.castLE, nodeVar, origVar]
    rw [hpar, horig]

private theorem log2_eq_of_bounds {k w : ℕ} (hlo : 2 ^ k ≤ w) (hhi : w < 2 ^ (k + 1)) :
    Nat.log 2 w = k := by
  have hge : k ≤ Nat.log 2 w := Nat.le_log_of_pow_le (by decide) hlo
  have hlt : Nat.log 2 w < k + 1 := Nat.log_lt_of_lt_pow (by
    have := Nat.one_le_pow k 2 (by decide); omega) hhi
  omega

private theorem level_node_lt {r t q : ℕ} (ht : t ≤ r) (hq : q < 2 ^ t) :
    2 ^ t + q < treeWidth r := by
  unfold treeWidth
  have h1 : 2 ^ (t + 1) ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ'] at h1
  omega

private theorem left_child_lt {r k q : ℕ} (hk : k < r) (hq : q < 2 ^ k) :
    2 * (2 ^ k + q) < treeWidth r := by
  unfold treeWidth
  have h1 : 2 ^ (k + 2) ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ', pow_succ'] at h1
  omega

private theorem right_child_lt {r k q : ℕ} (hk : k < r) (hq : q < 2 ^ k) :
    2 * (2 ^ k + q) + 1 < treeWidth r := by
  unfold treeWidth
  have h1 : 2 ^ (k + 2) ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ', pow_succ'] at h1
  omega

private theorem binTreeExt_left_child (r : ℕ) (i : Fin (2 ^ r + 1)) (k : Fin r)
    (q : ℕ) (hq : q < 2 ^ k.val) :
    PropForm.iffForm (nodeVar r i ⟨2 * (2 ^ k.val + q), left_child_lt k.isLt hq⟩)
      (.and (nodeVar r i ⟨2 ^ k.val + q, level_node_lt (by omega) hq⟩) (origVar r i k).neg) ∈
      efInputs (cnfForm (binaryPHP r)) (binTreeExt r) := by
  have hlo : 2 ^ (k.val + 1) ≤ 2 * (2 ^ k.val + q) := by rw [pow_succ']; omega
  have hhi : 2 * (2 ^ k.val + q) < 2 ^ (k.val + 1 + 1) := by rw [pow_succ', pow_succ']; omega
  have hlog : Nat.log 2 (2 * (2 ^ k.val + q)) = k.val + 1 := log2_eq_of_bounds hlo hhi
  have hge2 : 2 ≤ 2 * (2 ^ k.val + q) := by
    have : 1 ≤ 2 ^ k.val := Nat.one_le_pow k.val 2 (by decide); omega
  have h := binTreeExt_branch r i ⟨2 * (2 ^ k.val + q), left_child_lt k.isLt hq⟩ hge2 k
    (by dsimp; omega)
  have hdiv : (⟨2 * (2 ^ k.val + q) / 2, by
      have := left_child_lt k.isLt hq; omega⟩ : Fin (treeWidth r)) =
      ⟨2 ^ k.val + q, level_node_lt (by omega) hq⟩ := Fin.ext (by simp)
  have hmod : decide (2 * (2 ^ k.val + q) % 2 = 1) = false := by
    simp [Nat.mul_mod_right]
  rw [hdiv, hmod] at h
  exact Or.inr ⟨_, h⟩

private theorem binTreeExt_right_child (r : ℕ) (i : Fin (2 ^ r + 1)) (k : Fin r)
    (q : ℕ) (hq : q < 2 ^ k.val) :
    PropForm.iffForm (nodeVar r i ⟨2 * (2 ^ k.val + q) + 1, right_child_lt k.isLt hq⟩)
      (.and (nodeVar r i ⟨2 ^ k.val + q, level_node_lt (by omega) hq⟩) (origVar r i k)) ∈
      efInputs (cnfForm (binaryPHP r)) (binTreeExt r) := by
  have hlo : 2 ^ (k.val + 1) ≤ 2 * (2 ^ k.val + q) + 1 := by rw [pow_succ']; omega
  have hhi : 2 * (2 ^ k.val + q) + 1 < 2 ^ (k.val + 1 + 1) := by rw [pow_succ', pow_succ']; omega
  have hlog : Nat.log 2 (2 * (2 ^ k.val + q) + 1) = k.val + 1 := log2_eq_of_bounds hlo hhi
  have hge2 : 2 ≤ 2 * (2 ^ k.val + q) + 1 := by
    have : 1 ≤ 2 ^ k.val := Nat.one_le_pow k.val 2 (by decide); omega
  have h := binTreeExt_branch r i ⟨2 * (2 ^ k.val + q) + 1, right_child_lt k.isLt hq⟩ hge2 k
    (by dsimp; omega)
  have hdiv : (⟨(2 * (2 ^ k.val + q) + 1) / 2, by
      have := right_child_lt k.isLt hq; omega⟩ : Fin (treeWidth r)) =
      ⟨2 ^ k.val + q, level_node_lt (by omega) hq⟩ := Fin.ext (by dsimp; omega)
  have hmod : decide ((2 * (2 ^ k.val + q) + 1) % 2 = 1) = true := by
    simp [Nat.add_mod, Nat.mul_mod_right]
  rw [hdiv, hmod] at h
  exact Or.inr ⟨_, h⟩

/-- Ancestor heap index of leaf `2^r + j` at level `t ≤ r`. -/
private def anc (r : ℕ) (j : Fin (2 ^ r)) (t : ℕ) : ℕ :=
  (2 ^ r + j.val) / 2 ^ (r - t)

private theorem anc_bounds {r : ℕ} (j : Fin (2 ^ r)) {t : ℕ} (ht : t ≤ r) :
    2 ^ t ≤ anc r j t ∧ anc r j t < 2 ^ (t + 1) := by
  unfold anc
  have hpos : 0 < 2 ^ (r - t) := Nat.pos_of_ne_zero (by positivity)
  have hpow : 2 ^ t * 2 ^ (r - t) = 2 ^ r := by rw [← pow_add, Nat.add_sub_cancel' ht]
  have hpow1 : 2 ^ (t + 1) * 2 ^ (r - t) = 2 ^ (r + 1) := by
    rw [← pow_add, show t + 1 + (r - t) = r + 1 by omega]
  constructor
  · exact (Nat.le_div_iff_mul_le hpos).mpr (by rw [hpow]; omega)
  · exact (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [hpow1, pow_succ']; have := j.isLt; omega)

private theorem anc_lt_treeWidth {r : ℕ} (j : Fin (2 ^ r)) {t : ℕ} (ht : t ≤ r) :
    anc r j t < treeWidth r := by
  have h := (anc_bounds j ht).2
  have hle : 2 ^ (t + 1) ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  exact lt_of_lt_of_le h hle

private theorem anc_div_two {r : ℕ} (j : Fin (2 ^ r)) {k : ℕ} (hk : k < r) :
    anc r j (k + 1) / 2 = anc r j k := by
  unfold anc
  rw [Nat.div_div_eq_div_mul, ← pow_succ]
  congr 2
  omega

private theorem anc_top {r : ℕ} (j : Fin (2 ^ r)) : anc r j r = 2 ^ r + j.val := by
  simp [anc]

/-- The `r`-bit address corresponding to leaf `j : Fin (2 ^ r)`. -/
private def holeAddr (r : ℕ) (j : Fin (2 ^ r)) (b : Fin r) : Bool :=
  decide (anc r j (b.val + 1) % 2 = 1)

private theorem binTreeExt_anc (r : ℕ) (i : Fin (2 ^ r + 1)) (j : Fin (2 ^ r)) (k : Fin r) :
    PropForm.iffForm
      (nodeVar r i ⟨anc r j (k.val + 1), anc_lt_treeWidth j (by omega)⟩)
      (.and (nodeVar r i ⟨anc r j k.val, anc_lt_treeWidth j (by omega)⟩)
        (branchForm r i k (holeAddr r j k))) ∈
      efInputs (cnfForm (binaryPHP r)) (binTreeExt r) := by
  have hk1 : k.val + 1 ≤ r := by omega
  have hb := anc_bounds j hk1
  have hlog : Nat.log 2 (anc r j (k.val + 1)) = k.val + 1 := log2_eq_of_bounds hb.1 hb.2
  have hge2 : 2 ≤ anc r j (k.val + 1) := by
    have : 2 ≤ 2 ^ (k.val + 1) := by
      rw [pow_succ']; have := Nat.one_le_pow k.val 2 (by decide); omega
    omega
  have h := binTreeExt_branch r i ⟨anc r j (k.val + 1), anc_lt_treeWidth j hk1⟩ hge2 k
    (by dsimp; omega)
  have hdiv : (⟨anc r j (k.val + 1) / 2, by
      have := anc_lt_treeWidth j hk1; omega⟩ : Fin (treeWidth r)) =
      ⟨anc r j k.val, anc_lt_treeWidth j (by omega)⟩ := Fin.ext (anc_div_two j k.isLt)
  rw [hdiv] at h
  exact Or.inr ⟨_, h⟩

/-- Mapping from unary `PHP (2 ^ r)` variables into the leaf variables of `binTreeExt r`. -/
def leafMap (r : ℕ) : Fin ((2 ^ r + 1) * 2 ^ r) → Fin (binVars r + treeFresh r) :=
  fun v =>
    let (i, j) := finProdFinEquiv.symm v
    ⟨binVars r + (nodeFin r i (leafFin r j)).val,
      by have := (nodeFin r i (leafFin r j)).isLt; omega⟩

private theorem leafMap_var (r : ℕ) (i : Fin (2 ^ r + 1)) (j : Fin (2 ^ r)) :
    (PropForm.var (finProdFinEquiv (i, j))).rename (leafMap r) = leafVar r i j := by
  simp [PropForm.rename, leafMap, leafVar, nodeVar]

private theorem leaf_mem_row_lits (r : ℕ) (i : Fin (2 ^ r + 1)) (j : Fin (2 ^ r)) :
    leafVar r i j ∈ renamedLits (leafMap r) (phpPigeon i) := by
  rw [renamedLits, List.mem_map]
  refine ⟨(finProdFinEquiv (i, j), true), Finset.mem_toList.mpr ?_, ?_⟩
  · exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  · simpa [litForm] using leafMap_var r i j

private theorem row_lits_length (r : ℕ) (i : Fin (2 ^ r + 1)) :
    (renamedLits (leafMap r) (phpPigeon i)).length ≤ 2 ^ r := by
  simp only [renamedLits, List.length_map, Finset.length_toList, phpPigeon]
  exact Finset.card_image_le.trans (by simp)

private theorem hole_lits_mem (r : ℕ) (i i' : Fin (2 ^ r + 1)) (j : Fin (2 ^ r)) :
    (leafVar r i j).neg ∈ renamedLits (leafMap r) (phpHole i i' j) ∧
    (leafVar r i' j).neg ∈ renamedLits (leafMap r) (phpHole i i' j) := by
  constructor
  · rw [renamedLits, List.mem_map]
    refine ⟨(finProdFinEquiv (i, j), false), Finset.mem_toList.mpr (by simp [phpHole]), ?_⟩
    simpa [litForm, PropForm.neg, PropForm.rename] using congrArg PropForm.neg (leafMap_var r i j)
  · rw [renamedLits, List.mem_map]
    refine ⟨(finProdFinEquiv (i', j), false), Finset.mem_toList.mpr (by simp [phpHole]), ?_⟩
    simpa [litForm, PropForm.neg, PropForm.rename] using congrArg PropForm.neg (leafMap_var r i' j)

private theorem hole_lits_length (r : ℕ) (i i' : Fin (2 ^ r + 1)) (j : Fin (2 ^ r)) :
    (renamedLits (leafMap r) (phpHole i i' j)).length ≤ 2 := by
  simp only [renamedLits, List.length_map, Finset.length_toList, phpHole]
  exact (Finset.card_insert_le ..).trans (by simp)

/-! ### Phase 1: Bottom-Up Totality Derivation (`phpPigeon i`) -/

private theorem emit_pigeon_row (r : ℕ) (i : Fin (2 ^ r + 1))
    (s : List (PropForm (binVars r + treeFresh r))) :
    Emit (I := efInputs (cnfForm (binaryPHP r)) (binTreeExt r)) s
      ((clauseForm (phpPigeon i)).rename (leafMap r)) (345 * 2 ^ r + 10) := by
  let I := efInputs (cnfForm (binaryPHP r)) (binTreeExt r)
  let L := renamedLits (leafMap r) (phpPigeon i)
  let T := disjoin L
  rw [rename_clauseForm]
  intro t₀ _ ht₀
  -- Step 1: derive `a → T` for all leaves `a ∈ L` in `4 * 2^r + 1` lines.
  obtain ⟨t₁, ht₁, h01, hId, hlen₁⟩ :=
    emit_rule (I := I) (s := t₀) (.schema (.id T)) t₀ (fun _ h => h) ht₀
  obtain ⟨t₂, ht₂, h12, hAcc, hlen₂⟩ := emit_access L T hId ht₁
  -- Step 2: climb `d` levels from leaves (`r - d = r`) up to root (`r - d = 0`).
  have climb : ∀ d : ℕ, d ≤ r →
      ∃ u, FregeTrace I u ∧ t₂ ⊆ u ∧
        (∀ q : Fin (2 ^ (r - d)),
          PropForm.imp (nodeVar r i ⟨2 ^ (r - d) + q.val, level_node_lt (by omega) q.isLt⟩) T ∈ u) ∧
        u.length ≤ t₂.length + 340 * (2 ^ r - 2 ^ (r - d)) := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨t₂, ht₂, (fun _ h => h), ?_, by simp⟩
      intro q
      simpa [leafVar, leafFin] using hAcc _ (leaf_mem_row_lits r i q)
    | succ d ih =>
      intro hd
      obtain ⟨u, hu, h2u, hprev, hulen⟩ := ih (by omega)
      let k : Fin r := ⟨r - (d + 1), by omega⟩
      have hk1 : r - d = k.val + 1 := by dsimp [k]; omega
      let qs := List.finRange (2 ^ k.val)
      let mkNode (q : Fin (2 ^ k.val)) : PropForm (binVars r + treeFresh r) :=
        PropForm.imp (nodeVar r i ⟨2 ^ k.val + q.val, level_node_lt (by omega) q.isLt⟩) T
      have stepOne (q : Fin (2 ^ k.val)) (_ : q ∈ qs) : Emit (I := I) u (mkNode q) 340 := by
        have h2q : 2 * q.val < 2 ^ (r - d) := by
          rw [hk1, pow_succ']; have := q.isLt; omega
        have h2q1 : 2 * q.val + 1 < 2 ^ (r - d) := by
          rw [hk1, pow_succ']; have := q.isLt; omega
        have hL0 := hprev ⟨2 * q.val, h2q⟩
        have hR0 := hprev ⟨2 * q.val + 1, h2q1⟩
        have hL_eq : (⟨2 ^ (r - d) + (⟨2 * q.val, h2q⟩ : Fin (2 ^ (r - d))).val,
            level_node_lt (by omega) h2q⟩ : Fin (treeWidth r)) =
            ⟨2 * (2 ^ k.val + q.val), left_child_lt k.isLt q.isLt⟩ := by
          apply Fin.ext
          dsimp only
          rw [hk1, pow_succ']
          omega
        have hR_eq : (⟨2 ^ (r - d) + (⟨2 * q.val + 1, h2q1⟩ : Fin (2 ^ (r - d))).val,
            level_node_lt (by omega) h2q1⟩ : Fin (treeWidth r)) =
            ⟨2 * (2 ^ k.val + q.val) + 1, right_child_lt k.isLt q.isLt⟩ := by
          apply Fin.ext
          dsimp only
          rw [hk1, pow_succ']
          omega
        rw [hL_eq] at hL0
        rw [hR_eq] at hR0
        exact emit_merge_children
          (binTreeExt_left_child r i k q.val q.isLt)
          (binTreeExt_right_child r i k q.val q.isLt)
          hL0 hR0
      obtain ⟨v, hv, huv, hcov, hvlen⟩ := emit_batch qs mkNode 340 stepOne hu
      refine ⟨v, hv, (fun _ h => huv (h2u h)), ?_, ?_⟩
      · intro q
        exact hcov q (List.mem_finRange q)
      · have hqlen : qs.length = 2 ^ k.val := List.length_finRange
        have hpow : 2 ^ (r - d) = 2 * 2 ^ k.val := by rw [hk1, pow_succ']
        have hle : 2 ^ (r - d) ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
        have hsub : 2 ^ r - 2 ^ k.val = (2 ^ r - 2 ^ (r - d)) + 2 ^ k.val := by omega
        rw [hqlen] at hvlen
        change v.length ≤ t₂.length + 340 * (2 ^ r - 2 ^ k.val)
        rw [hsub, Nat.mul_add]
        omega
  -- Step 3: evaluate at root `u = 1` (`d = r`, `q = 0`) and detach `T`.
  obtain ⟨t₃, ht₃, h23, hrootAll, hlen₃⟩ := climb r le_rfl
  have hrootImp : PropForm.imp (nodeVar r i ⟨1, by have := two_le_treeWidth r; omega⟩) T ∈ t₃ := by
    have h0 := hrootAll ⟨0, by simp⟩
    have h1 : (⟨2 ^ (r - r) + (⟨0, by simp⟩ : Fin (2 ^ (r - r))).val,
        level_node_lt (by omega) (by simp)⟩ : Fin (treeWidth r)) =
        ⟨1, by have := two_le_treeWidth r; omega⟩ := by
      apply Fin.ext; simp
    simpa [h1] using h0
  let u₁ : Fin (treeWidth r) := ⟨1, by have := two_le_treeWidth r; omega⟩
  have heqRoot : PropForm.iffForm (nodeVar r i u₁) (.imp .bot .bot) ∈ I :=
    Or.inr ⟨_, binTreeExt_root r i⟩
  have deriveRoot : Emit (I := I) t₃ (nodeVar r i u₁) 5 := by
    have e1 := (emit_rule (I := I) (s := t₃) (.input heqRoot)).two
      (emit_rule (.schema (.andRight (.imp (nodeVar r i u₁) (.imp .bot .bot))
        (.imp (.imp .bot .bot) (nodeVar r i u₁)))))
      (fun _ _ => FregeRule.mp)
    exact (emit_rule (.schema (.id .bot))).two e1 (fun _ _ => FregeRule.mp)
  obtain ⟨t₄, ht₄, h34, hDone, hlen₄⟩ :=
    (deriveRoot.one (fun _ sub h => FregeRule.mp h (sub hrootImp))) t₃ (fun _ h => h) ht₃
  have hLlen : L.length ≤ 2 ^ r := row_lits_length r i
  have hrr : 2 ^ (r - r) = 1 := by simp
  refine ⟨t₄, ht₄, (fun _ h => h34 (h23 (h12 (h01 h)))), hDone, ?_⟩
  omega

/-! ### Phase 2: Unpacking Leaf Indicators Into All `r` Bit Literals -/

private theorem emit_unpack_leaf (r : ℕ) (i : Fin (2 ^ r + 1)) (j : Fin (2 ^ r))
    (s : List (PropForm (binVars r + treeFresh r)))
    (hs : FregeTrace (efInputs (cnfForm (binaryPHP r)) (binTreeExt r)) s) :
    ∃ t, FregeTrace (efInputs (cnfForm (binaryPHP r)) (binTreeExt r)) t ∧
      s ⊆ t ∧
      (∀ b : Fin r, PropForm.imp (leafVar r i j) (branchForm r i b (holeAddr r j b)) ∈ t) ∧
      t.length ≤ s.length + 8 * r + 1 := by
  let I := efInputs (cnfForm (binaryPHP r)) (binTreeExt r)
  have walk : ∀ d : ℕ, d ≤ r →
      ∃ t, FregeTrace I t ∧ s ⊆ t ∧
        PropForm.imp (leafVar r i j)
          (nodeVar r i ⟨anc r j (r - d), anc_lt_treeWidth j (by omega)⟩) ∈ t ∧
        (∀ b : Fin r, r - d ≤ b.val →
          PropForm.imp (leafVar r i j) (branchForm r i b (holeAddr r j b)) ∈ t) ∧
        t.length ≤ s.length + 8 * d + 1 := by
    intro d
    induction d with
    | zero =>
      intro _
      have htop : (⟨anc r j (r - 0), anc_lt_treeWidth j (by omega)⟩ : Fin (treeWidth r)) =
          leafFin r j := Fin.ext (by simp [anc_top, leafFin])
      refine ⟨PropForm.imp (leafVar r i j) (leafVar r i j) :: s,
        .cons hs (.schema (.id _)), fun _ h => List.mem_cons_of_mem _ h, ?_, ?_, by simp⟩
      · rw [htop]; exact List.mem_cons_self
      · intro b hb; have := b.isLt; omega
    | succ d ih =>
      intro hd
      obtain ⟨t, ht, hst, hanc, hbits, htlen⟩ := ih (by omega)
      let k : Fin r := ⟨r - (d + 1), by omega⟩
      have hk1 : r - d = k.val + 1 := by dsimp [k]; omega
      have hanc' : PropForm.imp (leafVar r i j)
          (nodeVar r i ⟨anc r j (k.val + 1), anc_lt_treeWidth j (by omega)⟩) ∈ t := by
        have heq : (⟨anc r j (r - d), anc_lt_treeWidth j (by omega)⟩ : Fin (treeWidth r)) =
            ⟨anc r j (k.val + 1), anc_lt_treeWidth j (by omega)⟩ := by
          apply Fin.ext
          dsimp only
          rw [hk1]
        rwa [← heq]
      let P := nodeVar r i ⟨anc r j (k.val + 1), anc_lt_treeWidth j (by omega)⟩
      let Q := nodeVar r i ⟨anc r j k.val, anc_lt_treeWidth j (by omega)⟩
      let B := branchForm r i k (holeAddr r j k)
      let A := leafVar r i j
      have heq : PropForm.iffForm P (.and Q B) ∈ I := binTreeExt_anc r i j k
      let t1 := PropForm.iffForm P (.and Q B) :: t
      have ht1 : FregeTrace I t1 := .cons ht (.input heq)
      let t2 := PropForm.imp (PropForm.iffForm P (.and Q B)) (.imp P (.and Q B)) :: t1
      have ht2 : FregeTrace I t2 := .cons ht1 (.schema (.andLeft _ _))
      let t3 := PropForm.imp P (.and Q B) :: t2
      have ht3 : FregeTrace I t3 := .cons ht2 (.mp (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
      let t4 := PropForm.imp A (.and Q B) :: t3
      have ht4 : FregeTrace I t4 := .cons ht3
        (.compose (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hanc')))
          List.mem_cons_self)
      let t5 := PropForm.imp (.and Q B) Q :: t4
      have ht5 : FregeTrace I t5 := .cons ht4 (.schema (.andLeft Q B))
      let t6 := PropForm.imp A Q :: t5
      have ht6 : FregeTrace I t6 := .cons ht5
        (.compose (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
      let t7 := PropForm.imp (.and Q B) B :: t6
      have ht7 : FregeTrace I t7 := .cons ht6 (.schema (.andRight Q B))
      let t8 := PropForm.imp A B :: t7
      have ht8 : FregeTrace I t8 := .cons ht7
        (.compose (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          List.mem_cons_self)
      have hsub : t ⊆ t8 := fun _ hx =>
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))))))
      refine ⟨t8, ht8, (fun _ h => hsub (hst h)), ?_, ?_, ?_⟩
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · intro b hb
        by_cases hbk : b.val = k.val
        · have hbEq : b = k := Fin.ext hbk
          rw [hbEq]
          exact List.mem_cons_self
        · exact hsub (hbits b (by omega))
      · simp only [t8, t7, t6, t5, t4, t3, t2, t1, List.length_cons]
        omega
  obtain ⟨t, ht, hst, _, hbits, htlen⟩ := walk r le_rfl
  exact ⟨t, ht, hst, fun b => hbits b (by omega), htlen⟩

private theorem unpack_all_leaves (r : ℕ)
    (s : List (PropForm (binVars r + treeFresh r)))
    (hs : FregeTrace (efInputs (cnfForm (binaryPHP r)) (binTreeExt r)) s) :
    ∃ t, FregeTrace (efInputs (cnfForm (binaryPHP r)) (binTreeExt r)) t ∧
      s ⊆ t ∧
      (∀ (i : Fin (2 ^ r + 1)) (j : Fin (2 ^ r)) (b : Fin r),
        PropForm.imp (leafVar r i j) (branchForm r i b (holeAddr r j b)) ∈ t) ∧
      t.length ≤ s.length + (8 * r + 1) * ((2 ^ r + 1) * 2 ^ r) := by
  let I := efInputs (cnfForm (binaryPHP r)) (binTreeExt r)
  let pairs := (Finset.univ : Finset (Fin (2 ^ r + 1) × Fin (2 ^ r))).toList
  have aux : ∀ L : List (Fin (2 ^ r + 1) × Fin (2 ^ r)),
      ∃ t, FregeTrace I t ∧ s ⊆ t ∧
        (∀ p ∈ L, ∀ b : Fin r,
          PropForm.imp (leafVar r p.1 p.2) (branchForm r p.1 b (holeAddr r p.2 b)) ∈ t) ∧
        t.length ≤ s.length + (8 * r + 1) * L.length := by
    intro L
    induction L with
    | nil => exact ⟨s, hs, (fun _ h => h), by simp, by simp⟩
    | cons p L ih =>
      obtain ⟨t, ht, hst, hcov, htlen⟩ := ih
      obtain ⟨u, hu, htu, hp, hulen⟩ := emit_unpack_leaf r p.1 p.2 t ht
      refine ⟨u, hu, (fun _ h => htu (hst h)), ?_, ?_⟩
      · intro q hq b
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hp b
        · exact htu (hcov q hq b)
      · simp only [List.length_cons, Nat.mul_succ]
        omega
  obtain ⟨t, ht, hst, hcov, htlen⟩ := aux pairs
  refine ⟨t, ht, hst, fun i j b => hcov (i, j) (Finset.mem_toList.mpr (Finset.mem_univ _)) b, ?_⟩
  have hplen : pairs.length = (2 ^ r + 1) * 2 ^ r := by
    simp [pairs, Fintype.card_prod]
  rwa [hplen] at htlen

/-! ### Phase 3: Injectivity Derivation (`phpHole i i' j`) -/

private theorem emit_hole_clause (r : ℕ)
    {s : List (PropForm (binVars r + treeFresh r))}
    (hunpack : ∀ (i : Fin (2 ^ r + 1)) (j : Fin (2 ^ r)) (b : Fin r),
      PropForm.imp (leafVar r i j) (branchForm r i b (holeAddr r j b)) ∈ s)
    {i i' : Fin (2 ^ r + 1)} (hne : i ≠ i') (j : Fin (2 ^ r)) :
    Emit (I := efInputs (cnfForm (binaryPHP r)) (binTreeExt r)) s
      ((clauseForm (phpHole i i' j)).rename (leafMap r)) (142 * r + 136) := by
  let I := efInputs (cnfForm (binaryPHP r)) (binTreeExt r)
  let A := leafVar r i j
  let B := leafVar r i' j
  let h := holeAddr r j
  let C : Clause (binVars r) := binRow i h ∪ binRow i' h
  let fOrig : Fin (binVars r) → Fin (binVars r + treeFresh r) :=
    Fin.castLE (Nat.le_add_right (binVars r) (treeFresh r))
  have hCmem : C ∈ binaryPHP r := by
    classical
    exact Finset.mem_image.mpr ⟨(i, i', h), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩
  have hCin : (clauseForm C).rename fOrig ∈ I := Or.inl ⟨clauseForm C, ⟨C, hCmem, rfl⟩, rfl⟩
  have hCcard : C.card ≤ 2 * r := by
    have row (u : Fin (2 ^ r + 1)) : (binRow u h).card ≤ r := by
      simpa only [Finset.card_univ, Fintype.card_fin, binRow] using
        (Finset.card_image_le : (binRow u h).card ≤ (Finset.univ : Finset (Fin r)).card)
    exact (Finset.card_union_le ..).trans (by have := row i; have := row i'; omega)
  let L := renamedLits fOrig C
  have hLlen : L.length ≤ 2 * r := by
    simpa [L, renamedLits] using hCcard
  have eachLit (x : PropForm (binVars r + treeFresh r)) (hx : x ∈ L) :
      Emit (I := I) s (.imp x (.imp A B.neg)) 70 := by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
    have hl' : l ∈ binRow i h ∪ binRow i' h := Finset.mem_toList.mp hl
    rcases Finset.mem_union.mp hl' with hi | hi'
    · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hi
      have hA := hunpack i j b
      cases hb : h b
      · have hxEq : (litForm (finProdFinEquiv (i, b), !false)).rename fOrig = origVar r i b := by
          simp [litForm, PropForm.rename, origVar, fOrig, Fin.castLE]
        have hA' : PropForm.imp A (origVar r i b).neg ∈ s := by
          simpa [branchForm, h, hb] using hA
        rw [hxEq]
        exact emit_clash_left_false hA'
      · have hxEq : (litForm (finProdFinEquiv (i, b), !true)).rename fOrig = (origVar r i b).neg := by
          simp [litForm, PropForm.rename, PropForm.neg, origVar, fOrig, Fin.castLE]
        have hA' : PropForm.imp A (origVar r i b) ∈ s := by
          simpa [branchForm, h, hb] using hA
        rw [hxEq]
        exact emit_clash_left_true hA'
    · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hi'
      have hB := hunpack i' j b
      cases hb : h b
      · have hxEq : (litForm (finProdFinEquiv (i', b), !false)).rename fOrig = origVar r i' b := by
          simp [litForm, PropForm.rename, origVar, fOrig, Fin.castLE]
        have hB' : PropForm.imp B (origVar r i' b).neg ∈ s := by
          simpa [branchForm, h, hb] using hB
        rw [hxEq]
        exact emit_clash_right_false hB'
      · have hxEq : (litForm (finProdFinEquiv (i', b), !true)).rename fOrig = (origVar r i' b).neg := by
          simp [litForm, PropForm.rename, PropForm.neg, origVar, fOrig, Fin.castLE]
        have hB' : PropForm.imp B (origVar r i' b) ∈ s := by
          simpa [branchForm, h, hb] using hB
        rw [hxEq]
        exact emit_clash_right_true hB'
  have hImpC : Emit (I := I) s (.imp (disjoin L) (.imp A B.neg)) (142 * r + 1) :=
    (emit_imp_disjoin L (.imp A B.neg) 70 eachLit).budget (by omega)
  have hInput : Emit (I := I) s (disjoin L) 1 := by
    rw [← rename_clauseForm]
    exact emit_rule (.input hCin)
  have hAB : Emit (I := I) s (.imp A B.neg) (142 * r + 3) :=
    (hInput.two hImpC (fun _ _ => FregeRule.mp)).budget (by omega)
  have hOr : Emit (I := I) s (.or A.neg B.neg) (142 * r + 123) :=
    (emit_then hAB (fun _ _ h => emit_imp_neg_to_or_neg h)).budget (by omega)
  rw [rename_clauseForm]
  have hmem := hole_lits_mem r i i' j
  exact (emit_hole_write (hole_lits_length r i i' j) hmem.1 hmem.2 hOr).budget (by omega)

/-- Derive all renamed clauses of `PHP (2 ^ r)` inside `efInputs (cnfForm (binaryPHP r)) (binTreeExt r)`. -/
theorem binaryPHP_to_unaryPHP_ef_step (r : ℕ) :
    ∃ s, FregeTrace (efInputs (cnfForm (binaryPHP r)) (binTreeExt r)) s ∧
      (∀ a ∈ cnfForm (PHP (2 ^ r)), a.rename (leafMap r) ∈ s) ∧
      s.length ≤
        (8 * r + 1) * ((2 ^ r + 1) * 2 ^ r) +
        (345 * 2 ^ r + 10) * (2 ^ r + 1) +
        (142 * r + 136) * ((2 ^ r + 1) ^ 2 * 2 ^ r) := by
  classical
  let I := efInputs (cnfForm (binaryPHP r)) (binTreeExt r)
  obtain ⟨s₁, hs₁, _, hunpack, hlen₁⟩ := unpack_all_leaves r [] (FregeTrace.nil (I := I))
  let rows := (Finset.univ : Finset (Fin (2 ^ r + 1))).toList
  obtain ⟨s₂, hs₂, h12, hrows, hlen₂⟩ := emit_batch rows
    (fun i => (clauseForm (phpPigeon i)).rename (leafMap r)) (345 * 2 ^ r + 10)
    (fun i _ => emit_pigeon_row r i s₁) hs₁
  let triples := (Finset.univ : Finset (Fin (2 ^ r + 1) × Fin (2 ^ r + 1) × Fin (2 ^ r))).filter
    fun x => x.1 ≠ x.2.1
  obtain ⟨s₃, hs₃, h23, hholes, hlen₃⟩ := emit_batch triples.toList
    (fun x => (clauseForm (phpHole x.1 x.2.1 x.2.2)).rename (leafMap r)) (142 * r + 136)
    (fun x hx => emit_hole_clause r (fun i j b => h12 (hunpack i j b))
      (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2 x.2.2) hs₂
  refine ⟨s₃, hs₃, ?_, ?_⟩
  · rintro a ⟨C, hC, rfl⟩
    rcases Finset.mem_union.mp hC with h | h
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact h23 (hrows i (by simp [rows]))
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
      exact hholes x (Finset.mem_toList.mpr hx)
  · have hrowLen : rows.length = 2 ^ r + 1 := by simp [rows]
    have htriLen : triples.toList.length ≤ (2 ^ r + 1) ^ 2 * 2 ^ r := by
      rw [Finset.length_toList]
      refine (Finset.card_filter_le ..).trans ?_
      simp [Fintype.card_prod, pow_two, Nat.mul_assoc]
    simp only [List.length_nil, Nat.zero_add] at hlen₁
    rw [hrowLen] at hlen₂
    have htriMul := Nat.mul_le_mul_left (142 * r + 136) htriLen
    omega

end PrefixTree

/-! ## Headline Polynomial Extended Frege Upper Bounds for `binaryPHP r` -/

/-- At `r = 0`, `binaryPHP 0` directly contains the empty clause, yielding a 1-line `EFProof`. -/
theorem binaryPHP_zero_ef : ∃ p : EFProof (cnfForm (binaryPHP 0)), p.size = 1 := by
  have hempty : (∅ : Clause ((2 ^ 0 + 1) * 0)) ∈ binaryPHP 0 := by
    classical
    refine Finset.mem_image.mpr
      ⟨(⟨0, by decide⟩, ⟨1, by decide⟩, Fin.elim0),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩, ?_⟩
    ext l
    simp [binRow]
  have hbot : PropForm.bot ∈ cnfForm (binaryPHP 0) :=
    ⟨∅, hempty, by simp [clauseForm, disjoin]⟩
  let fp : FregeProof (cnfForm (binaryPHP 0)) :=
    ⟨[.bot], .cons .nil (.input hbot), rfl⟩
  obtain ⟨p, hp⟩ := fregeProof_to_efProof fp
  exact ⟨p, by simpa [fp, FregeProof.size] using hp⟩

private theorem reduction_overhead_le (r : ℕ) :
    (2 ^ r + 1) * 2 ^ (r + 1) +
      ((8 * r + 1) * ((2 ^ r + 1) * 2 ^ r) +
        (345 * 2 ^ r + 10) * (2 ^ r + 1) +
        (142 * r + 136) * ((2 ^ r + 1) ^ 2 * 2 ^ r)) + 2 ≤
      200 * (2 ^ r + 1) ^ 4 := by
  let m := 2 ^ r
  have hrm : r ≤ m := Nat.le_of_lt Nat.lt_two_pow_self
  have h1 : (m + 1) * 2 ^ (r + 1) = 2 * (m + 1) * m := by
    dsimp [m]; rw [pow_succ']; ring
  change (m + 1) * 2 ^ (r + 1) +
    ((8 * r + 1) * ((m + 1) * m) +
      (345 * m + 10) * (m + 1) +
      (142 * r + 136) * ((m + 1) ^ 2 * m)) + 2 ≤ 200 * (m + 1) ^ 4
  rw [h1]
  have t1 : (8 * r + 1) * ((m + 1) * m) ≤ (8 * m + 1) * ((m + 1) * m) :=
    Nat.mul_le_mul_right _ (by omega)
  have t2 : (142 * r + 136) * ((m + 1) ^ 2 * m) ≤ (142 * m + 136) * ((m + 1) ^ 2 * m) :=
    Nat.mul_le_mul_right _ (by omega)
  have hpoly :
      2 * (m + 1) * m + ((8 * m + 1) * ((m + 1) * m) + (345 * m + 10) * (m + 1) +
        (142 * m + 136) * ((m + 1) ^ 2 * m)) + 2 ≤ 200 * (m + 1) ^ 4 := by
    have hdiff : 200 * (m + 1) ^ 4 =
        (2 * (m + 1) * m + ((8 * m + 1) * ((m + 1) * m) + (345 * m + 10) * (m + 1) +
          (142 * m + 136) * ((m + 1) ^ 2 * m)) + 2) +
        (58 * m ^ 4 + 372 * m ^ 3 + 430 * m ^ 2 + 306 * m + 188) := by ring
    omega
  omega

/-- Cook's polynomial-size Extended Frege refutation of `binaryPHP r`, constructed by reducing
`binaryPHP r` to unary `PHP (2 ^ r)` via a binary prefix-tree extension and composing with
`php_ef_poly_size (2 ^ r)`. -/
theorem binaryPHP_ef_poly_size (r : ℕ) :
    ∃ p : EFProof (cnfForm (binaryPHP r)), p.size ≤ 12200 * (2 ^ r + 1) ^ 4 := by
  obtain ⟨s, hs, hcov, hslen⟩ := binaryPHP_to_unaryPHP_ef_step r
  obtain ⟨p_php, hp_php⟩ := php_ef_poly_size (2 ^ r)
  obtain ⟨q, hq⟩ := ef_compose_reduction (binTreeExt r) (leafMap r) s hs hcov p_php
  have hov := reduction_overhead_le r
  refine ⟨q, ?_⟩
  have hsz : q.size ≤ treeFresh r + s.length + p_php.size + 2 := hq
  unfold treeFresh treeWidth at hsz
  omega

/-! ## Exact Clause Count of `binaryPHP r` and Bound in Formula Size -/

/-- At `r = 0`, `binaryPHP 0` consists solely of the empty clause. -/
theorem binaryPHP_card_zero : (binaryPHP 0).card = 1 := by
  classical
  have hEq : binaryPHP 0 = {∅} := by
    ext C
    simp only [Finset.mem_singleton]
    constructor
    · intro hC
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hC
      ext l
      simp [binRow]
    · rintro rfl
      refine Finset.mem_image.mpr
        ⟨(⟨0, by decide⟩, ⟨1, by decide⟩, Fin.elim0),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩, ?_⟩
      ext l
      simp [binRow]
  simp [hEq]

/-- Exact clause cardinality of `binaryPHP r` for `r ≥ 1`: every unordered pair of distinct
pigeons and every `r`-bit address yields a unique clause. -/
theorem binaryPHP_card (r : ℕ) (hr : 1 ≤ r) :
    (binaryPHP r).card = (2 ^ r + 1) * 2 ^ (2 * r - 1) := by
  classical
  let ordered := (Finset.univ : Finset (Fin (2 ^ r + 1) × Fin (2 ^ r + 1) × (Fin r → Bool))).filter
    fun t => t.1 < t.2.1
  let mkC : Fin (2 ^ r + 1) × Fin (2 ^ r + 1) × (Fin r → Bool) → Clause ((2 ^ r + 1) * r) :=
    fun t => binRow t.1 t.2.2 ∪ binRow t.2.1 t.2.2
  have hEq : binaryPHP r = ordered.image mkC := by
    ext C
    simp only [binaryPHP, ordered, mkC, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨⟨i, k, h⟩, hne, rfl⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨(i, k, h), hlt, rfl⟩
      · exact ⟨(k, i, h), hgt, Finset.union_comm ..⟩
    · rintro ⟨⟨i, k, h⟩, hlt, rfl⟩
      exact ⟨(i, k, h), ne_of_lt hlt, rfl⟩
  have hInj : Set.InjOn mkC (ordered : Set _) := by
    rintro ⟨i₁, k₁, h₁⟩ hm₁ ⟨i₂, k₂, h₂⟩ hm₂ hCeq
    have hlt₁ : i₁ < k₁ := (Finset.mem_filter.mp hm₁).2
    have hlt₂ : i₂ < k₂ := (Finset.mem_filter.mp hm₂).2
    have memRow : ∀ {p : Fin (2 ^ r + 1)} {b : Fin r},
        (finProdFinEquiv (p, b), !h₁ b) ∈ binRow i₁ h₁ ∪ binRow k₁ h₁ →
        (p = i₂ ∨ p = k₂) ∧ h₁ b = h₂ b := by
      intro p b hmem
      dsimp only [mkC] at hCeq
      rw [hCeq] at hmem
      rcases Finset.mem_union.mp hmem with hm | hm
      · obtain ⟨b', _, hpair⟩ := Finset.mem_image.mp hm
        have h1 : finProdFinEquiv (i₂, b') = finProdFinEquiv (p, b) := congrArg Prod.fst hpair
        have h2 : (!h₂ b') = (!h₁ b) := congrArg Prod.snd hpair
        have h1' := finProdFinEquiv.injective h1
        have hp : p = i₂ := (congrArg Prod.fst h1').symm
        have hb : b' = b := congrArg Prod.snd h1'
        subst b'
        exact ⟨Or.inl hp, by cases ha : h₁ b <;> cases hc : h₂ b <;> simp_all⟩
      · obtain ⟨b', _, hpair⟩ := Finset.mem_image.mp hm
        have h1 : finProdFinEquiv (k₂, b') = finProdFinEquiv (p, b) := congrArg Prod.fst hpair
        have h2 : (!h₂ b') = (!h₁ b) := congrArg Prod.snd hpair
        have h1' := finProdFinEquiv.injective h1
        have hp : p = k₂ := (congrArg Prod.fst h1').symm
        have hb : b' = b := congrArg Prod.snd h1'
        subst b'
        exact ⟨Or.inr hp, by cases ha : h₁ b <;> cases hc : h₂ b <;> simp_all⟩
    let b₀ : Fin r := ⟨0, hr⟩
    have hi₁ := (memRow (p := i₁) (b := b₀)
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ b₀)))).1
    have hk₁ := (memRow (p := k₁) (b := b₀)
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ b₀)))).1
    have hEqP : i₁ = i₂ ∧ k₁ = k₂ := by
      rcases hi₁ with rfl | rfl <;> rcases hk₁ with rfl | rfl
      · exact (lt_irrefl _ hlt₁).elim
      · exact ⟨rfl, rfl⟩
      · exact (lt_asymm hlt₁ hlt₂).elim
      · exact (lt_irrefl _ hlt₁).elim
    obtain ⟨rfl, rfl⟩ := hEqP
    have hEqH : h₁ = h₂ := by
      funext b
      exact (memRow (p := i₁) (b := b)
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ b)))).2
    subst hEqH
    rfl
  rw [hEq, Finset.card_image_of_injOn hInj]
  let pairs := (Finset.univ : Finset (Fin (2 ^ r + 1) × Fin (2 ^ r + 1))).filter fun p => p.1 < p.2
  have hprod : ordered.card = pairs.card * Fintype.card (Fin r → Bool) := by
    let e : {t : Fin (2 ^ r + 1) × Fin (2 ^ r + 1) × (Fin r → Bool) // t ∈ ordered} ≃
        {p : Fin (2 ^ r + 1) × Fin (2 ^ r + 1) // p ∈ pairs} × (Fin r → Bool) :=
      { toFun := fun t => (⟨(t.val.1, t.val.2.1),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp t.property).2⟩⟩,
            t.val.2.2)
        invFun := fun x => ⟨(x.1.val.1, x.1.val.2, x.2),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp x.1.property).2⟩⟩
        left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl }
    have hcard := Fintype.card_congr e
    simpa only [Fintype.card_coe, Fintype.card_prod] using hcard
  have hpairs : 2 * pairs.card = (2 ^ r + 1) * 2 ^ r := by
    let gtPairs := (Finset.univ : Finset (Fin (2 ^ r + 1) × Fin (2 ^ r + 1))).filter
      fun p => p.2 < p.1
    let diag := (Finset.univ : Finset (Fin (2 ^ r + 1) × Fin (2 ^ r + 1))).filter
      fun p => p.1 = p.2
    have hswap : gtPairs.card = pairs.card := by
      have hgt : gtPairs = pairs.image Prod.swap := by
        ext ⟨a, b⟩
        simp [gtPairs, pairs]
      rw [hgt, Finset.card_image_of_injective _ Prod.swap_injective]
    have hdiag : diag.card = 2 ^ r + 1 := by
      have hd : diag = (Finset.univ : Finset (Fin (2 ^ r + 1))).image fun i => (i, i) := by
        ext ⟨a, b⟩
        simp [diag, eq_comm]
      rw [hd, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h)]
      simp
    have hdisj1 : Disjoint pairs gtPairs := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact lt_asymm (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
    have hdisj2 : Disjoint (pairs ∪ gtPairs) diag := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have heq := (Finset.mem_filter.mp hp2).2
      rcases Finset.mem_union.mp hp1 with h | h
      · exact ne_of_lt (Finset.mem_filter.mp h).2 heq
      · exact ne_of_gt (Finset.mem_filter.mp h).2 heq
    have hunion : pairs ∪ gtPairs ∪ diag = Finset.univ := by
      ext ⟨a, b⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        pairs, gtPairs, diag]
      rcases lt_trichotomy a b with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    have htot := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      hswap, hdiag, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
    have hmul : (2 ^ r + 1) * (2 ^ r + 1) = (2 ^ r + 1) * 2 ^ r + (2 ^ r + 1) := by ring
    omega
  have hpairsEq : pairs.card = (2 ^ r + 1) * 2 ^ (r - 1) := by
    have h2 : (2 ^ r + 1) * 2 ^ r = 2 * ((2 ^ r + 1) * 2 ^ (r - 1)) := by
      have hr' : 2 ^ r = 2 * 2 ^ (r - 1) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
      rw [hr']; ring
    omega
  rw [hprod, hpairsEq]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [Nat.mul_assoc, ← pow_add, show r - 1 + r = 2 * r - 1 by omega]

/-- Extended Frege refutes `binaryPHP r` in size at most quadratic in the clause count
`(binaryPHP r).card` (in fact `O(N^{4/3})`). -/
theorem binaryPHP_ef_poly_in_formula_size (r : ℕ) :
    ∃ p : EFProof (cnfForm (binaryPHP r)),
      p.size ≤ 24400 * ((binaryPHP r).card + 1) ^ 2 := by
  rcases r with _ | r'
  · obtain ⟨p, hp⟩ := binaryPHP_zero_ef
    refine ⟨p, ?_⟩
    rw [hp, binaryPHP_card_zero]
    decide
  · obtain ⟨p, hp⟩ := binaryPHP_ef_poly_size (r' + 1)
    refine ⟨p, hp.trans ?_⟩
    rw [binaryPHP_card (r' + 1) (by omega)]
    rcases r' with _ | r''
    · decide
    · let r := r'' + 2
      have hpow : 2 ^ r + 1 ≤ 2 ^ (2 * r - 1) := by
        have h1 : 2 ^ (r + 1) ≤ 2 ^ (2 * r - 1) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have h2 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
        rw [pow_succ'] at h1
        omega
      have hsq : (2 ^ r + 1) ^ 2 ≤ (2 ^ r + 1) * 2 ^ (2 * r - 1) := by
        rw [pow_two]
        exact Nat.mul_le_mul_left _ hpow
      have h4 : (2 ^ r + 1) ^ 4 ≤ ((2 ^ r + 1) * 2 ^ (2 * r - 1) + 1) ^ 2 := by
        calc
          (2 ^ r + 1) ^ 4 = ((2 ^ r + 1) ^ 2) ^ 2 := by ring
          _ ≤ ((2 ^ r + 1) * 2 ^ (2 * r - 1) + 1) ^ 2 :=
            Nat.pow_le_pow_left (by omega) 2
      change 12200 * (2 ^ r + 1) ^ 4 ≤ 24400 * ((2 ^ r + 1) * 2 ^ (2 * r - 1) + 1) ^ 2
      have hstep := Nat.mul_le_mul_left 12200 h4
      omega

/-! ## Unconditional Exponential & Super-Polynomial Separations Over General-DAG Resolution -/

/-- Non-vacuity witness: general-DAG Resolution refutations of `binaryPHP r` always exist. -/
theorem binaryPHP_dag_resProof_exists (r : ℕ) : Nonempty (ResProof (binaryPHP r)) :=
  resProof_exists_iff.mpr (binaryPHP_unsat r)

/-- Headline exponential separation between Extended Frege and general-DAG Resolution
on `binaryPHP r` for all `r ≥ 6`. -/
theorem ef_exponentially_stronger_than_dagRes (r : ℕ) (hr : 6 ≤ r) :
    (∃ p : EFProof (cnfForm (binaryPHP r)), p.size ≤ 12200 * (2 ^ r + 1) ^ 4) ∧
    (∀ q : ResProof (binaryPHP r), 2 ^ (2 ^ r / (64 * r)) ≤ q.size) :=
  ⟨binaryPHP_ef_poly_size r, fun q => binaryPHP_dag_size_lower hr q⟩

private theorem ef_bound_lt_pow (r : ℕ) :
    12200 * (2 ^ r + 1) ^ 4 < 2 ^ (4 * r + 18) := by
  have h1 : 2 ^ r + 1 ≤ 2 ^ (r + 1) := by
    have : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
    rw [pow_succ']; omega
  have h2 : (2 ^ r + 1) ^ 4 ≤ 2 ^ (4 * r + 4) := by
    calc
      (2 ^ r + 1) ^ 4 ≤ (2 ^ (r + 1)) ^ 4 := Nat.pow_le_pow_left h1 4
      _ = 2 ^ (4 * r + 4) := by rw [← pow_mul]; congr 1; omega
  have h3 : 12200 < 2 ^ 14 := by decide
  calc
    12200 * (2 ^ r + 1) ^ 4 ≤ 12200 * 2 ^ (4 * r + 4) := Nat.mul_le_mul_left _ h2
    _ < 2 ^ 14 * 2 ^ (4 * r + 4) :=
      Nat.mul_lt_mul_of_pos_right h3 (Nat.pos_of_ne_zero (by positivity))
    _ = 2 ^ (4 * r + 18) := by rw [← pow_add]; congr 1; omega

private theorem linear_times_64r_le_two_pow (r : ℕ) (hr : 17 ≤ r) :
    (4 * r + 18) * (64 * r) ≤ 2 ^ r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  induction k with
  | zero => decide
  | succ k ih =>
    have hstep : (4 * (17 + (k + 1)) + 18) * (64 * (17 + (k + 1))) ≤
        2 * ((4 * (17 + k) + 18) * (64 * (17 + k))) := by
      have hd : 2 * ((4 * (17 + k) + 18) * (64 * (17 + k))) =
          (4 * (17 + (k + 1)) + 18) * (64 * (17 + (k + 1))) +
          (256 * k ^ 2 + 9344 * k + 83456) := by ring
      omega
    rw [show 17 + (k + 1) = (17 + k) + 1 by omega, pow_succ']
    exact hstep.trans (Nat.mul_le_mul_left 2 ih)

/-- Concrete separation: for every `r ≥ 17`, the exhibited polynomial-size Extended Frege
refutation of `binaryPHP r` is strictly smaller than EVERY general-DAG Resolution refutation. -/
theorem ef_strictly_smaller_than_dagRes_concrete (r : ℕ) (hr : 17 ≤ r) :
    ∃ p : EFProof (cnfForm (binaryPHP r)),
      ∀ q : ResProof (binaryPHP r), p.size < q.size := by
  obtain ⟨p, hp⟩ := binaryPHP_ef_poly_size r
  refine ⟨p, fun q => ?_⟩
  have hdiv : 4 * r + 18 ≤ 2 ^ r / (64 * r) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (linear_times_64r_le_two_pow r hr)
  calc
    p.size ≤ 12200 * (2 ^ r + 1) ^ 4 := hp
    _ < 2 ^ (4 * r + 18) := ef_bound_lt_pow r
    _ ≤ 2 ^ (2 ^ r / (64 * r)) := Nat.pow_le_pow_right (by decide) hdiv
    _ ≤ q.size := binaryPHP_dag_size_lower (by omega) q

private theorem cube_le_two_pow (r : ℕ) (hr : 10 ≤ r) : r ^ 3 ≤ 2 ^ r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  induction k with
  | zero => decide
  | succ k ih =>
    have hstep : (10 + (k + 1)) ^ 3 ≤ 2 * (10 + k) ^ 3 := by
      have hd : 2 * (10 + k) ^ 3 =
          (10 + (k + 1)) ^ 3 + (k ^ 3 + 27 * k ^ 2 + 237 * k + 669) := by ring
      omega
    rw [show 10 + (k + 1) = (10 + k) + 1 by omega]
    rw [pow_succ' 2 (10 + k)]
    exact hstep.trans (Nat.mul_le_mul_left 2 ih)

/-- Asymptotic super-polynomial separation: for every exponent `d : ℕ`, there is an explicit
threshold `r₀` such that for all `r ≥ r₀`, Extended Frege refutes `binaryPHP r` in size `p.size`
with `p.size ^ d < q.size` against EVERY general-DAG Resolution refutation `q`. -/
theorem ef_superpoly_beats_dagRes (d : ℕ) :
    ∃ r₀, ∀ r ≥ r₀, ∃ p : EFProof (cnfForm (binaryPHP r)),
      ∀ q : ResProof (binaryPHP r), p.size ^ d < q.size := by
  refine ⟨max 10 (64 * (7 * d + 1)), fun r hr => ?_⟩
  have hr10 : 10 ≤ r := le_trans (le_max_left _ _) hr
  have hrd : 64 * (7 * d + 1) ≤ r := le_trans (le_max_right _ _) hr
  obtain ⟨p, hp⟩ := binaryPHP_ef_poly_size r
  refine ⟨p, fun q => ?_⟩
  have hmul : (d * (4 * r + 18) + 1) * (64 * r) ≤ 2 ^ r := by
    have h1 : d * (4 * r + 18) + 1 ≤ (7 * d + 1) * r := by
      have h18 : 4 * r + 18 ≤ 7 * r := by omega
      have hdm : d * (4 * r + 18) ≤ d * (7 * r) := Nat.mul_le_mul_left d h18
      calc
        d * (4 * r + 18) + 1 ≤ d * (7 * r) + r := by omega
        _ = (7 * d + 1) * r := by ring
    calc
      (d * (4 * r + 18) + 1) * (64 * r) ≤ ((7 * d + 1) * r) * (64 * r) :=
        Nat.mul_le_mul_right _ h1
      _ = (64 * (7 * d + 1)) * r ^ 2 := by ring
      _ ≤ r * r ^ 2 := Nat.mul_le_mul_right _ hrd
      _ = r ^ 3 := by ring
      _ ≤ 2 ^ r := cube_le_two_pow r hr10
  have hdiv : d * (4 * r + 18) + 1 ≤ 2 ^ r / (64 * r) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr hmul
  have hlt : p.size < 2 ^ (4 * r + 18) := lt_of_le_of_lt hp (ef_bound_lt_pow r)
  have hpowLt : p.size ^ d < 2 ^ (d * (4 * r + 18) + 1) := by
    rcases d with _ | d'
    · simp
    · calc
        p.size ^ (d' + 1) < (2 ^ (4 * r + 18)) ^ (d' + 1) :=
          Nat.pow_lt_pow_left hlt (by omega)
        _ = 2 ^ ((d' + 1) * (4 * r + 18)) := by rw [← pow_mul, Nat.mul_comm]
        _ ≤ 2 ^ ((d' + 1) * (4 * r + 18) + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  exact hpowLt.trans_le ((Nat.pow_le_pow_right (by decide) hdiv).trans
    (binaryPHP_dag_size_lower (by omega) q))

end RhoFloor.EFCookDagSeparation
