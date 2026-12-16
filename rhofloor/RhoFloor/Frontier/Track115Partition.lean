module
public import RhoFloor.Frontier.Track114

@[expose] public section
namespace RhoFloor.Track115
open Finset Module Track105 Track114
open scoped Classical
noncomputable section

variable {G : Type} [Fintype G]

/-- A use is a gate and a side. Only outgoing edges at a shared gate disappear. -/
def shared (uses : G → Finset (G × Bool)) : Finset G :=
  univ.filter fun x => 2 ≤ (uses x).card

def cut (uses : G → Finset (G × Bool)) (i : G) :=
  if i ∈ shared uses then ∅ else uses i

theorem repeated_slots (uses : G → Finset (G × Bool)) (i j : G)
    (a : (j,false) ∈ uses i) (b : (j,true) ∈ uses i) : i ∈ shared uses := by
  exact mem_filter.mpr ⟨mem_univ _,one_lt_card.mpr ⟨_,a,_,b,by simp⟩⟩

theorem single_slot (uses : G → Finset (G × Bool)) {x : G} {p q : G × Bool}
    (a : p ∈ cut uses x) (b : q ∈ cut uses x) : p = q := by
  by_cases h : x ∈ shared uses
  · simp [cut,h] at a
  simp only [cut,h,ite_false] at a b
  by_contra ne
  exact h (mem_filter.mpr ⟨mem_univ _,one_lt_card.mpr ⟨_,a,_,b,ne⟩⟩)

inductive Walk (edges : G → Finset (G × Bool)) : G → G → Prop where
  | stop (x) : Walk edges x x
  | step {x y z side} : (y,side) ∈ edges x → Walk edges y z → Walk edges x z

def ancestors (u : G → Finset (G × Bool)) :=
  univ.filter fun i => ∃ r ∈ shared u, Walk u i r

def basin (u : G → Finset (G × Bool)) (r : G) :=
  univ.filter fun i => Walk (cut u) i r

theorem first_shared (u : G → Finset (G × Bool)) :
    ancestors u = (shared u).biUnion (basin u) := by
  ext i
  simp only [ancestors,basin,mem_biUnion,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨r,hr,path⟩
    induction path with
    | stop x => exact ⟨_,hr,.stop x⟩
    | @step x y z side h _ ih =>
      by_cases hx : x ∈ shared u
      · exact ⟨x,hx,.stop x⟩
      obtain ⟨b,hb,p⟩ := ih hr
      exact ⟨b,hb,.step (side := side) (by simpa [cut,hx] using h) p⟩
  rintro ⟨r,hr,path⟩
  refine ⟨r,hr,?_⟩
  clear hr
  induction path with
  | stop x => exact .stop x
  | @step x y z side h _ ih =>
    unfold cut at h
    split at h
    · simp at h
    exact .step h ih

theorem first_unique (u : G → Finset (G × Bool)) {x a b : G} (ha : a ∈ shared u)
    (hb : b ∈ shared u) (p : Walk (cut u) x a) (q : Walk (cut u) x b) : a = b := by
  induction p with
  | stop x =>
    cases q with
    | stop => rfl
    | step h _ => simp [cut,ha] at h
  | step h _ ih =>
    cases q with
    | stop => simp [cut,hb] at h
    | step g r =>
      obtain ⟨rfl,_⟩ := Prod.mk.inj (single_slot u h g)
      exact ih ha r

theorem charge_sandwich (u : G → Finset (G × Bool)) (e : G → ℕ)
    (charge : ∀ i ∈ shared u, 1 ≤ e i ∧ e i ≤ (basin u i).card) :
    (shared u).card ≤ ∑ i ∈ shared u, e i ∧
    ∑ i ∈ shared u, e i ≤ (ancestors u).card := by
  constructor
  · simpa using sum_le_sum (s := shared u) (f := fun _ => 1) (g := e)
      (fun i hi => (charge i hi).1)
  rw [first_shared,card_biUnion]
  · exact sum_le_sum fun i hi => (charge i hi).2
  intro a ha b hb ne
  exact disjoint_left.mpr fun _ x y => ne
    (first_unique u ha hb (mem_filter.mp x).2 (mem_filter.mp y).2)

def surcharge (l r : ℕ) := max 1 (max (l-1) (r-1))

theorem recursive_bounds (l r w v : ℕ) :
    1 ≤ surcharge l r ∧ l ≤ surcharge l r + 1 ∧ r ≤ surcharge l r + 1 ∧
    v+r ≤ (1+w+v)+surcharge l r ∧
    (l ≤ 2 → r ≤ 2 → surcharge l r = 1) := by unfold surcharge; omega

def oddSize (K : ℕ) := K+1+K%2

theorem disjoint_odd {I : Type} (S : Finset I) (sets : I → Finset G)
    (distinct : (S : Set I).PairwiseDisjoint sets) (K : ℕ)
    (large : ∀ i ∈ S, K < (sets i).card ∧ (sets i).card % 2 = 1) :
    S.card * oddSize K ≤ Fintype.card G := by
  have h := card_le_univ (S.biUnion sets)
  rw [card_biUnion distinct] at h
  rw [← smul_eq_mul,← sum_const]
  apply le_trans _ h
  apply sum_le_sum
  intro i hi
  have := large i hi
  unfold oddSize
  omega

end
end RhoFloor.Track115
