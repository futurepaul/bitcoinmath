module

public import RhoFloor.Frontier.Track85Masks
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RhoFloor.Track92
open Track85 Fintype

abbrev Site (P : Board) := P.Wire ⊕ P.Item
abbrev Table (P : Board) := Set (Site P) → ℝ

def ends (P : Board) : Site P → ℕ × ℕ :=
  Sum.elim P.edges.get P.pairs.get

def near (s : ℕ → Bool) (p : ℕ × ℕ) := s p.1 || s p.2

def zone (P : Board) (s : ℕ → Bool) : Set (Site P) :=
  {j | near s (ends P j)}

def wires (P : Board) (p : P.Wire → Prop) : Set (Site P) :=
  {j | Sum.elim p (fun _ => False) j}

def msgs (P : Board) (p : P.Item → Prop) : Set (Site P) :=
  {j | Sum.elim (fun _ => False) p j}

def border (P : Board) (s : ℕ → Bool) :=
  wires P fun e => s (P.edges.get e).1 ≠ s (P.edges.get e).2

def star (P : Board) (s : ℕ → Bool) :=
  wires P fun e => near s (P.edges.get e)

def view (P : Board) (m : ℕ) := star P m.testBit

def block (P : Board) {k : ℕ} (g : ℕ → Fin k) (j : Fin k) :=
  zone P fun v => decide (g v = j)

def price (P : Board) (h : Table P) {k : ℕ} (g : ℕ → Fin k) :=
  ∑ e : P.Wire, if g (P.edges.get e).1 ≠ g (P.edges.get e).2 then h {Sum.inl e} else 0

structure Poly {α : Type} (h : Set α → ℝ) : Prop where
  zero : h ∅ = 0
  mono : ∀ {a b}, a ⊆ b → h a ≤ h b
  sub : ∀ (a b : Set α), h (a ∪ b) + h (a ∩ b) ≤ h a + h b

variable {α : Type} {q : Set α → ℝ}

theorem Poly.merge (p : Poly q) {a b u i : Set α}
    (hu : u ⊆ a ∪ b) (hi : i ⊆ a) (hj : i ⊆ b) :
    q u + q i ≤ q a + q b :=
  (add_le_add (p.mono hu) (p.mono (Set.subset_inter hi hj))).trans (p.sub a b)

theorem Poly.weaken (p : Poly q) {a b c d : Set α}
    (hab : a ⊆ b) (hac : a ⊆ c) (hd : d ⊆ b ∪ c) :
    q d - q c ≤ q b - q a := by linarith [p.merge hd hab hac]

theorem Poly.attach (p : Poly q) {a b c : Set α} (h : q (a ∪ b) ≤ q a)
    (s : a ⊆ c) : q (c ∪ b) ≤ q c := by
  have := p.weaken (b := a ∪ b) Set.subset_union_left s
    (show c ∪ b ⊆ (a ∪ b) ∪ c by grind)
  linarith

theorem Poly.batch (p : Poly q) {ι : Type} (l : List ι) (a : Set α)
    (b : ι → Set α) (f : ι → ℝ) (s : Set α)
    (cover : ∀ x ∈ s, x ∈ a ∨ ∃ i ∈ l, x ∈ b i)
    (cost : ∀ i ∈ l, q (a ∪ b i) - q a ≤ f i) :
    q s - q a ≤ (l.map f).sum := by
  induction l generalizing s with
  | nil =>
    simpa using sub_nonpos.mpr (p.mono (show s ⊆ a by simpa [Set.subset_def] using cover))
  | cons i l ih =>
    let t := a ∪ {x | ∃ j ∈ l, x ∈ b j}
    have h := ih t (by intro x hx; exact hx) (fun j hj => cost j (by simp [hj]))
    have h' := p.weaken (b := a ∪ b i) Set.subset_union_left (show a ⊆ t from Set.subset_union_left)
      (show s ⊆ (a ∪ b i) ∪ t by
        intro x hx
        rcases cover x hx with ha|⟨j,hj,hx⟩
        · exact .inl (.inl ha)
        rcases List.mem_cons.mp hj with rfl|hj
        · exact .inl (.inr hx)
        exact .inr (.inr ⟨j,hj,hx⟩))
    simp only [List.map_cons, List.sum_cons]
    linarith [cost i (by simp)]

/-- The augmented views retain copies of the messages at both ends. -/
structure History (P : Board) (B M : ℝ) (h : Table P) : Prop extends Poly h where
  total : h Set.univ = P.pairs.length * B
  independent : ∀ (p : P.Item → Prop) [DecidablePred p],
    h (msgs P p) = (card {i // p i} : ℝ) * B
  capacity : ∀ e : P.Wire, h {Sum.inl e} ≤ M
  binary : ∀ s, h (zone P s) + h (zone P fun i => !s i) ≤ h Set.univ + h (border P s)
  partition : ∀ {k} (g : ℕ → Fin k), (∑ j, h (block P g j)) ≤ h Set.univ + price P h g

variable {P : Board} {B M : ℝ} {h : Table P}

theorem cut_recovery (H : History P B M h) (s : ℕ → Bool) {a : Set (Site P)}
    (b : border P s ⊆ a) {d : Set (Site P)} (l : d ⊆ zone P s)
    (r : d ⊆ zone P fun i => !s i) : h (a ∪ d) ≤ h a := by
  have sub : border P s ⊆ zone P s ∩ zone P (fun i => !s i) := by
    rintro (e|i)
    · change s (P.edges.get e).1 ≠ s (P.edges.get e).2 → near s (P.edges.get e) = true ∧ near (fun i => !s i) (P.edges.get e) = true
      unfold near
      grind
    · exact False.elim
  have all : (Set.univ : Set (Site P)) ⊆ zone P s ∪ zone P (fun i => !s i) := by
    intro x _
    simp [zone,near]
    grind
  apply H.toPoly.attach (a := border P s) _ b
  have j := H.toPoly.merge all (Set.union_subset (Set.Subset.trans sub Set.inter_subset_left) l)
    (Set.union_subset (Set.Subset.trans sub Set.inter_subset_right) r)
  linarith [H.binary s]

theorem component_split (H : History P B M h) (s : ℕ → Bool)
    (a : Set (Site P)) (ha : border P s ⊆ a) :
    h (a ∪ zone P s) + h (a ∪ zone P (fun i => !s i)) = h Set.univ + h a := by
  let l := zone P s
  let r := zone P fun i => !s i
  have all : Set.univ ⊆ l ∪ r := by
    intro x _
    simp [l,r,zone,near]
    grind
  have both : border P s ⊆ l ∩ r := by
    rintro (e|i)
    · change s (P.edges.get e).1 ≠ s (P.edges.get e).2 → near s (P.edges.get e) = true ∧ near (fun i => !s i) (P.edges.get e) = true
      unfold near
      grind
    · exact False.elim
  refine le_antisymm ?_ (H.toPoly.merge (all.trans (Set.union_subset_union
    Set.subset_union_right Set.subset_union_right)) Set.subset_union_left Set.subset_union_left)
  have x := H.toPoly.merge (Set.Subset.refl (a ∪ l)) (Set.inter_subset_left (s := a) (t := l))
    Set.inter_subset_right
  have y := H.toPoly.merge (Set.Subset.refl (a ∪ r)) (Set.inter_subset_left (s := a) (t := r))
    Set.inter_subset_right
  have z := H.toPoly.merge (show a ⊆ (a ∩ l) ∪ (a ∩ r) by intro x hx; rcases all (Set.mem_univ x) with h|h; exact .inl ⟨hx,h⟩; exact .inr ⟨hx,h⟩)
    (Set.subset_inter ha (both.trans Set.inter_subset_left))
    (Set.subset_inter ha (both.trans Set.inter_subset_right))
  change h (a ∪ l) + h (a ∪ r) ≤ _
  have t : h l + h r ≤ h Set.univ + h (border P s) := H.binary s
  linarith

theorem replay (H : History P B M h) (s : ℕ → Bool)
    {a : Set (Site P)} (ha : border P s ⊆ a)
    (fixed : ∀ i : P.Item, near s (P.pairs.get i) → Sum.inr i ∈ a)
    {d : Set (Site P)} (hd : d ⊆ zone P s) : h (a ∪ d) ≤ h a := by
  have big : msgs P (fun _ => True) ⊆ a ∪ zone P (fun i => !s i) := by
    rintro (e|i) hi
    · exact False.elim hi
    by_cases hi : near s (P.pairs.get i)
    · exact .inl (fixed i hi)
    right
    change near _ (P.pairs.get i) = true
    simp [near] at *
    grind
  have total : h (msgs P (fun _ => True)) = h Set.univ := by
    rw [H.independent, H.total]
    simp [Board.Item]
  have := H.mono big
  have := H.mono (Set.union_subset_union (Set.Subset.refl a) hd)
  linarith [component_split H s a ha]

end RhoFloor.Track92
