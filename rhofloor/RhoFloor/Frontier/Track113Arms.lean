module
public import RhoFloor.Frontier.Track113Slices
public import RhoFloor.Frontier.Track113Ranks

@[expose] public section
namespace RhoFloor.Track113

-- A single binary cut CAN carry the specified singleton minor.
def equalityNode (x i j : Bool) : ℕ := if x = i ∧ i = j then 1 else 0

theorem return_counterexample : ∀ x z : Bool,
    (overBit fun i => overBit fun j => equalityNode x i j * equalityNode i j z) =
      if x = z then 1 else 0 := by decide +kernel

theorem triple_cost (g : Bool) (i q : ℕ) (hi : i < 12)
    (cov : Rectangles q (pairViewN g (masks g)[i]!)) : 3 ≤ q := by
  obtain ⟨x,y,h,_⟩ := read_certificate (by decide : 0 < 4)
    (finite_triples g i (List.mem_range.mpr hi))
  exact fooling_bound h cov

def idPair (r c : ℕ) := if r < 4 ∧ c < 4 then (r == c).toNat else 2

theorem distinct_pair_cost (q : ℕ) (cov : Rectangles q idPair) : 4 ≤ q := by
  have t : Fool 4 idPair id id := by unfold Fool; decide +kernel
  exact fooling_bound t cov

def ReturnEvidence (g : Bool) (len : ℕ) (loop parallel : Prop) :=
  match len with
  | 0 => loop
  | 1 => parallel
  | 2 => (∃ i < 12, Rectangles 2 (pairViewN g (masks g)[i]!)) ∨ Rectangles 2 idPair
  | _ => True

theorem no_return (g : Bool) (len : ℕ) (h : len ≤ 2) (loop parallel : Prop)
    (simple : ¬loop ∧ ¬parallel) : ¬ReturnEvidence g len loop parallel := by
  interval_cases len
  · exact simple.1
  · exact simple.2
  · rintro (⟨i,hi,c⟩|c)
    · exact (by decide : ¬3 ≤ 2) (triple_cost g i _ hi c)
    · exact (by decide : ¬4 ≤ 2) (distinct_pair_cost _ c)

-- The two indices of M are the near wire c and the far wire w, in that order.
abbrev Tip := Bool → Bool → Prop

theorem empty_column (M : Tip) (w : Bool) (zero : ∀ c, ¬ M c w) :
    ∀ c v, M c v ↔ M c (!w) ∧ v = !w := by
  intro c v
  cases w <;> cases v <;> simp [zero]

theorem single_near (M : Tip) (active outside : Bool → Prop)
    (fullCol : ∀ w, ∃ c, M c w) (used : ∃ w, outside w)
    (ban : ∀ c w, active c → outside w → ¬ M c w) :
    ∀ c d, active c → active d → c = d := by
  obtain ⟨w,hw⟩ := used
  obtain ⟨k,hk⟩ := fullCol w
  intro c d hc hd
  have a : c ≠ k := fun e => ban k w (e ▸ hc) hw hk
  have b : d ≠ k := fun e => ban k w (e ▸ hd) hw hk
  cases c <;> cases d <;> cases k <;> simp_all

-- Fix i,j,d first. Only prefixes satisfying dom can make a near wire active.
def relay {U : Type} (G : U → Bool → Prop) (M : Tip) (R : Bool → Prop) (u : U) :=
  ∃ c w, G u c ∧ M c w ∧ R w

theorem eliminate_relay {U : Type} (dom : U → Prop) (G : U → Bool → Prop)
    (M₀ M₁ : Tip) (R : Bool → Prop) (fullCol : ∀ w, ∃ c, M₁ c w)
    (ban : ∀ u, dom u → ¬relay G M₁ R u) (u : U) (hu : dom u) :
    relay G M₀ R u ↔ (∃ c, G u c) ∧ ∃ v, dom v ∧ relay G M₀ R v := by
  constructor
  · rintro ⟨c,w,h,g,r⟩
    exact ⟨⟨c,h⟩,u,hu,c,w,h,g,r⟩
  rintro ⟨⟨c,h⟩,v,hv,d,w,k,m,r⟩
  have unique := single_near M₁ (fun i => ∃ a, dom a ∧ G a i) R fullCol ⟨w,r⟩
    (by rintro i j ⟨a,ha,g⟩ s t; exact ban a ha ⟨i,j,g,t,s⟩)
  have e := unique c d ⟨u,hu,h⟩ ⟨v,hv,k⟩
  exact ⟨d,w,e ▸ h,m,r⟩

-- Private columns in a four by four relation exhaust the output ports.
theorem forced_permutation (R : Fin 4 → Fin 4 → Prop)
    (pin : ∀ i, ∃ j, ∀ k, R k j ↔ k = i) :
    ∃ p : Equiv.Perm (Fin 4), ∀ i j, R i j ↔ j = p i := by
  choose f hf using pin
  have inj : Function.Injective f := by
    intro i j e
    exact (hf j i).mp (by rw [← e]; exact (hf i i).mpr rfl)
  let p := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  refine ⟨p,fun i j => ?_⟩
  obtain ⟨k,rfl⟩ := p.surjective j
  change R i (f k) ↔ f k = f i
  rw [hf,inj.eq_iff,eq_comm]

-- A packed map p stores (s,z) at the digit 2*a+b. A color is a choice
-- of middle-wire bit witnessing each of the four nonzero cells.
def digit4 (p i : ℕ) := (p >>> (2*i)) % 4
def perm4 (p : ℕ) := ((List.range 4).map (digit4 p)).eraseDups.length == 4
def middle (p color : ℕ) := (List.range 4).all fun i => (List.range 4).all fun j =>
  color.testBit i != color.testBit j ||
    digit4 p (2*(i/2)+j%2) == 2*(digit4 p i/2)+digit4 p j%2
def feasible (p : ℕ) := perm4 p && (List.range 16).any (middle p)

theorem arm_permutations :
    ((List.range 256).filter perm4).length = 24 ∧
    ((List.range 256).filter feasible).length = 12 ∧
    ∀ p ∈ List.range 256, feasible p = true → ∀ z ∈ List.range 2, ∃ φ ∈ List.range 4,
      ∀ a ∈ List.range 2, ∀ b ∈ List.range 2,
        (digit4 p (2*a+b)%2 = z ↔ b = (φ.testBit a).toNat) := by decide +kernel

theorem mixed_arm (g : Bool) (i j p : ℕ) (hi : i < 12) (hj : j < 12)
    (small : p < 256) (ok : feasible p) (z : ℕ) (hz : z < 2) :
    ∃ φ < 4, (∀ a ∈ List.range 2, ∀ b ∈ List.range 2,
      digit4 p (2*a+b)%2 = z ↔ b = (φ.testBit a).toNat) ∧
      ¬Rectangles 4 (slice g (masks g)[i]! (masks g)[j]! φ) := by
  obtain ⟨φ,hφ,h⟩ := arm_permutations.2.2 p (List.mem_range.mpr small) ok z (List.mem_range.mpr hz)
  exact ⟨φ,List.mem_range.mp hφ,h,no_two_wire_slice g _ _ _ hi hj (List.mem_range.mp hφ)⟩

end RhoFloor.Track113
