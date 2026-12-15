module
public import RhoFloor.Frontier.Track92History

@[expose] public section
noncomputable section
namespace RhoFloor.Track92
open Track85 Fintype

variable {P : Board} {α : Type} {q : Set α → ℝ}

def collect (f : Site P → Set α) (s : Set (Site P)) : Set α :=
  {x | ∃ j ∈ s, x ∈ f j}

theorem collect_poly (p : Poly q) (f : Site P → Set α) : Poly (q ∘ collect f) where
  zero := by simp [collect,p.zero]
  mono := by
    intro a b hab
    exact p.mono fun _ ⟨j,hj,hx⟩ => ⟨j,hab hj,hx⟩
  sub := by
    intro a b
    apply p.merge
    · rintro x ⟨j,hj|hj,hx⟩
      · exact .inl ⟨j,hj,hx⟩
      · exact .inr ⟨j,hj,hx⟩
    · rintro x ⟨j,hj,hx⟩; exact ⟨j,hj.1,hx⟩
    · rintro x ⟨j,hj,hx⟩; exact ⟨j,hj.2,hx⟩

/-- A gate adds a function of local knowledge. A transmission additionally
copies it into the other endpoint and appends it to the physical edge. -/
inductive Run (P : Board) (q : Set α → ℝ) (init : ℕ → Set α) :
    (ℕ → Set α) → (P.Wire → Set α) → Prop
  | start : Run P q init init (fun _ => ∅)
  | gate {k t} (prev : Run P q init k t) (u : ℕ) (a : Set α)
      (localFD : q (k u ∪ a) ≤ q (k u)) :
      Run P q init (fun v => k v ∪ {x | u = v ∧ x ∈ a}) t
  | send {k t} (prev : Run P q init k t) (e : P.Wire) (u v : ℕ) (a : Set α)
      (dir : P.edges.get e = (u,v) ∨ P.edges.get e = (v,u))
      (known : a ⊆ k u) (past : t e ⊆ k v) :
      Run P q init (fun w => k w ∪ {x | v = w ∧ x ∈ a})
        (fun i => t i ∪ {x | e = i ∧ x ∈ a})

def pool (k : ℕ → Set α) (s : ℕ → Bool) : Set α :=
  {x | ∃ i, s i ∧ x ∈ k i}

def spanCut (P : Board) (t : P.Wire → Set α) (s : ℕ → Bool) : Set α :=
  {x | ∃ e, s (P.edges.get e).1 ≠ s (P.edges.get e).2 ∧ x ∈ t e}

private theorem pool_step (k : ℕ → Set α) (s : ℕ → Bool) (v : ℕ) (a : Set α) :
    pool (fun w => k w ∪ {x | v = w ∧ x ∈ a}) s =
    pool k s ∪ {x | s v ∧ x ∈ a} := by
  ext x
  simp [pool]
  grind

private theorem cut_step (t : P.Wire → Set α) (s : ℕ → Bool) (e : P.Wire) (a : Set α) :
    spanCut P (fun i => t i ∪ {x | e = i ∧ x ∈ a}) s =
    spanCut P t s ∪ {x | s (P.edges.get e).1 ≠ s (P.edges.get e).2 ∧ x ∈ a} := by
  ext x
  simp [spanCut]
  grind

variable {init k : ℕ → Set α} {t : P.Wire → Set α}

theorem binary_account (p : Poly q) (r : Run P q init k t) (s : ℕ → Bool) :
    (∀ e, t e ⊆ k (P.edges.get e).1 ∧ t e ⊆ k (P.edges.get e).2) ∧
    q (pool k s) + q (pool k fun i => !s i) ≤
      q (pool init s) + q (pool init fun i => !s i) + q (spanCut P t s) := by
  induction r with
  | start => simp [spanCut,p.zero]
  | @gate k t _ u a fd ih =>
    refine ⟨fun e => ⟨(ih.1 e).1.trans Set.subset_union_left,
      (ih.1 e).2.trans Set.subset_union_left⟩, ?_⟩
    rw [pool_step,pool_step]
    have aux (b : ℕ → Bool) : q (pool k b ∪ {x | b u ∧ x ∈ a}) ≤ q (pool k b) := by
      by_cases h : b u
      · simp only [h, true_and]
        exact p.attach fd (fun _ hx => ⟨u,h,hx⟩)
      simp [h]
    exact (add_le_add (aux s) (aux _)).trans ih.2
  | @send k t _ e u v a dir known _ ih =>
    constructor
    · intro i
      have aux (w : ℕ) (hw : w = u ∨ w = v) (h : t e ⊆ k w) :
          t e ∪ {x | e = e ∧ x ∈ a} ⊆ k w ∪ {x | v = w ∧ x ∈ a} := by
        rintro x (hx|⟨_,hx⟩)
        · exact .inl (h hx)
        rcases hw with rfl|rfl
        · exact .inl (known hx)
        exact .inr ⟨rfl,hx⟩
      by_cases h : e = i
      · subst i
        exact ⟨aux _ (by rcases dir with h|h <;> rw [h] <;> simp) (ih.1 e).1,
          aux _ (by rcases dir with h|h <;> rw [h] <;> simp) (ih.1 e).2⟩
      simp only [h, false_and, Set.ofPred_false, Set.union_empty]
      exact ⟨(ih.1 i).1.trans Set.subset_union_left,(ih.1 i).2.trans Set.subset_union_left⟩
    rw [pool_step,pool_step,cut_step]
    have aux (b : ℕ → Bool) (hv : b v) (hb : ∀ i j, b i = b j ↔ s i = s j) :
        q (pool k b ∪ a) - q (pool k b) ≤
        q (spanCut P t s ∪ {x | s (P.edges.get e).1 ≠ s (P.edges.get e).2 ∧ x ∈ a}) -
          q (spanCut P t s) := by
      by_cases hu : b u
      · have eq : pool k b ∪ a = pool k b :=
          Set.union_eq_self_of_subset_right fun _ hx => ⟨u,hu,known hx⟩
        rw [eq,sub_self]
        exact sub_nonneg.mpr (p.mono Set.subset_union_left)
      have diff : s (P.edges.get e).1 ≠ s (P.edges.get e).2 := by
        rw [ne_eq,← hb]
        rcases dir with h|h <;> rw [h] <;> simp [hu,hv]
      have eq : {x | s (P.edges.get e).1 ≠ s (P.edges.get e).2 ∧ x ∈ a} = a := by ext; exact and_iff_right diff
      rw [eq]
      apply p.weaken Set.subset_union_left _ (by grind)
      rintro x ⟨i,hi,hx⟩
      rw [ne_eq,← hb] at hi
      by_cases h : b (P.edges.get i).1
      · exact ⟨_,h,(ih.1 i).1 hx⟩
      exact ⟨(P.edges.get i).2,by grind,(ih.1 i).2 hx⟩
    cases hv : s v
    · have := aux (fun i => !s i) (by simp [hv]) (by simp)
      simp only [Bool.false_eq_true,false_and,Set.ofPred_false,Set.union_empty,
        Bool.not_false,true_and]
      linarith! [ih.2]
    · have := aux s hv (by simp)
      simp only [Bool.false_eq_true,false_and,Set.ofPred_false,Set.union_empty,
        Bool.not_true,true_and]
      linarith! [ih.2]

def groupView {n : ℕ} (g : ℕ → Fin n) (k : ℕ → Set α) (j : Fin n) :=
  pool k fun v => decide (g v = j)

def toll (P : Board) {n : ℕ} (g : ℕ → Fin n) (q : Set α → ℝ)
    (t : P.Wire → Set α) :=
  ∑ e, if g (P.edges.get e).1 ≠ g (P.edges.get e).2 then q (t e) else 0

theorem partition_account (p : Poly q) (r : Run P q init k t) {n : ℕ} (g : ℕ → Fin n) :
    (∑ j, q (groupView g k j)) ≤ (∑ j, q (groupView g init j)) + toll P g q t := by
  induction r with
  | start => simp [toll,p.zero]
  | @gate k t _ u a fd ih =>
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) ih
    unfold groupView
    rw [pool_step]
    by_cases h : g u = j
    · simp only [h,decide_true,true_and]
      exact p.attach fd (fun _ hx => ⟨u,by simp [h],hx⟩)
    simp [h]
  | @send k t _ e u v a dir known past ih =>
    let d := if g u = g v then 0 else q (t e ∪ a) - q (t e)
    have step (j : Fin n) :
        q (groupView g (fun w => k w ∪ {x | v = w ∧ x ∈ a}) j) ≤
        q (groupView g k j) + if g v = j then d else 0 := by
      unfold groupView
      rw [pool_step]
      by_cases h : g v = j
      · subst j
        simp only [decide_true,true_and, ite_true]
        by_cases eq : g u = g v
        · have hs : a ⊆ groupView g k (g v) := fun _ hx => ⟨u,by simp [eq],known hx⟩
          unfold groupView at hs
          change q (pool k (fun w => decide (g w = g v)) ∪ a) ≤ _
          rw [Set.union_eq_self_of_subset_right hs]
          simp [d,eq]
        have hs : t e ⊆ groupView g k (g v) := fun _ hx => ⟨v,by simp,past hx⟩
        have hh := p.weaken (b := t e ∪ a) Set.subset_union_left hs
          (show groupView g k (g v) ∪ a ⊆ (t e ∪ a) ∪ groupView g k (g v) by grind)
        simp only [d,eq,ite_false]
        unfold groupView at hh
        linarith!
      simp [h]
    have inc : toll P g q (fun i => t i ∪ {x | e = i ∧ x ∈ a}) = toll P g q t + d := by
      unfold toll
      conv => rhs; rhs; rw [← show (∑ i : P.Wire, if e = i then d else 0) = d by simp]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : e = i
      · subst i
        rcases dir with h|h <;> rw [h] <;> by_cases ee : g u = g v <;>
          simp [d,ee,show (g v = g u) ↔ (g u = g v) from eq_comm]
      simp [h]
    rw [inc]
    have hh := Finset.sum_le_sum (s := Finset.univ) fun j _ => step j
    rw [Finset.sum_add_distrib] at hh
    simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true] at hh
    linarith

/-- Shannon formulation. The initial shares at distinct vertices are independent,
including for split orientations. Each decoded block appears in both final stores. -/
structure Causal (P : Board) (B M : ℝ) (α : Type) where
  entropy : Set α → ℝ
  shannon : Poly entropy
  initial : ℕ → Set α
  finalStore : ℕ → Set α
  labels : Site P → Set α
  history : Run P entropy initial finalStore (fun e => labels (.inl e))
  sources : ∀ {n} (g : ℕ → Fin n),
    (∑ j, entropy (groupView g initial j)) = P.pairs.length * B
  independent : ∀ (p : P.Item → Prop) [DecidablePred p],
    entropy (collect labels (msgs P p)) = (card {i // p i} : ℝ) * B
  decode : ∀ i : P.Item, labels (.inr i) ⊆ finalStore (P.pairs.get i).1 ∧
    labels (.inr i) ⊆ finalStore (P.pairs.get i).2
  capacity : ∀ e, entropy (labels (.inl e)) ≤ M

theorem causal_history {B M : ℝ} (C : Causal P B M α) :
    History P B M (C.entropy ∘ collect C.labels) := by
  let h := C.entropy ∘ collect C.labels
  have p := collect_poly C.shannon C.labels
  have localView (s : ℕ → Bool) : h (zone P s) ≤ C.entropy (pool C.finalStore s) := by
    apply C.shannon.mono
    rintro x ⟨j,hj,hx⟩
    have data : C.labels j ⊆ C.finalStore (ends P j).1 ∧
        C.labels j ⊆ C.finalStore (ends P j).2 := by
      cases j with
      | inl e => exact (binary_account C.shannon C.history s).1 e
      | inr i => exact C.decode i
    rcases Bool.or_eq_true_iff.mp hj with a|a
    · exact ⟨_,a,data.1 hx⟩
    exact ⟨_,a,data.2 hx⟩
  have sing (e : P.Wire) : h {Sum.inl e} = C.entropy (C.labels (.inl e)) := by
    simp [h,collect]
  have account {n : ℕ} (g : ℕ → Fin n) :
      (∑ j, h (block P g j)) ≤ P.pairs.length * B + price P h g := by
    have b := partition_account C.shannon C.history g
    rw [C.sources] at b
    refine (Finset.sum_le_sum (fun j _ => localView (fun i => decide (g i = j)))).trans ?_
    simpa only [price,sing,toll,groupView] using b
  have tot : h Set.univ = P.pairs.length * B := by
    apply le_antisymm
    · have e : block P (fun _ => (0 : Fin 1)) 0 = Set.univ := by
        ext; simp [block,zone,near]
      simpa [price,e] using account (fun _ => (0 : Fin 1))
    have b := p.mono (Set.subset_univ (msgs P (fun _ => True)))
    simpa [Function.comp_def,C.independent,Board.Item,h] using b
  refine { p with total := tot, independent := C.independent, capacity := fun e =>
      (sing e).le.trans (C.capacity e), binary := ?_, partition := ?_ }
  · intro s
    change h _ + h _ ≤ h _ + h _
    rw [tot]
    have aux := C.sources (fun i => if s i then (0 : Fin 2) else 1)
    rw [Fin.sum_univ_two] at aux
    have l : (fun i => decide ((if s i then (0 : Fin 2) else 1) = 0)) = s := by
      funext i; cases s i <;> decide
    have r : (fun i => decide ((if s i then (0 : Fin 2) else 1) = 1)) = fun i => !s i := by
      funext i; cases s i <;> decide
    unfold groupView at aux
    rw [l,r] at aux
    have cut : collect C.labels (border P s) = spanCut P (fun e => C.labels (.inl e)) s := by
      ext x
      constructor
      · rintro ⟨e|i,he,hx⟩
        · exact ⟨e,he,hx⟩
        exact False.elim he
      · rintro ⟨e,he,hx⟩
        exact ⟨.inl e,he,hx⟩
    refine (add_le_add (localView s) (localView _)).trans ?_
    rw [← aux,show h (border P s) = _ from congrArg C.entropy cut]
    exact (binary_account C.shannon C.history s).2
  · intro n g
    change _ ≤ h _ + _
    rw [tot]
    exact account g

end RhoFloor.Track92
