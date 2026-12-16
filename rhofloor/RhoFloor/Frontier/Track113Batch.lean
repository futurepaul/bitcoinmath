module
public import RhoFloor.Frontier.Track113Arms

@[expose] public section
namespace RhoFloor.Track113

open Finset

-- Tensoring with a fully specified identity is valid even for a partial
-- matrix. At a zero cross corner the other factor is always defined.
def withId (m : ℕ) (T : ℕ → ℕ → ℕ) (r c : ℕ) :=
  joint (T (r/m) (c/m)) (if r%m = c%m then 1 else 0)

theorem identity_product (m k : ℕ) (hm : m = 2 ∨ m = 4) {T : ℕ → ℕ → ℕ}
    {x y : ℕ → ℕ} (h : Fool k T x y) :
    Fool (k*m) (withId m T) (fun i => x (i/m)*m+i%m) (fun i => y (i/m)*m+i%m) := by
  have div (z i : ℕ) : (z*m+i%m)/m = z := by rcases hm with rfl|rfl <;> omega
  have rem (z i : ℕ) : (z*m+i%m)%m = i%m := by rcases hm with rfl|rfl <;> omega
  have less (i : ℕ) (hi : i < k*m) : i/m < k := by rcases hm with rfl|rfl <;> omega
  have on (i) (hi : i < k*m) := h.1 (i/m) (List.mem_range.mpr (less _ hi))
  simp only [Fool,withId,List.mem_range,div,rem]
  refine ⟨fun i hi => by rw [on i hi]; rfl,?_⟩
  intro i hi j hj
  rcases lt_or_eq_of_le (Nat.div_le_div_right hj.le : j/m ≤ i/m) with s|s
  · rcases h.2 _ (List.mem_range.mpr (less _ hi)) _ (List.mem_range.mpr s) with u|u
    · left; rw [u]; split <;> decide
    · right; rw [u]; split <;> decide
  have ne : i%m ≠ j%m := by rcases hm with rfl|rfl <;> omega
  left
  rw [s,on i hi,ite_eq_right ne]
  rfl

def MixedBoundary (g : Bool) (m q : ℕ) :=
  (∃ i < 12, Rectangles q (withId m (pairViewN g (masks g)[i]!))) ∨
  Rectangles q (withId m idPair)

theorem mixed_cost (g : Bool) (m q : ℕ) (hm : m = 2 ∨ m = 4)
    (h : MixedBoundary g m q) : 3*m ≤ q := by
  rcases h with ⟨i,hi,e⟩|e
  · obtain ⟨x,y,u,_⟩ := read_certificate (by decide : 0 < 4)
      (finite_triples g i (List.mem_range.mpr hi))
    exact fooling_bound (identity_product _ _ hm u) e
  have u : Fool 4 idPair id id := by unfold Fool; decide +kernel
  exact (Nat.mul_le_mul_right m (by decide : 3 ≤ 4)).trans
    (fooling_bound (identity_product _ _ hm u) e)

def ColorRule (a b c e : ℕ) := (b = c ∧ c = e) ∨ (a = b ∧ c = e)
def MixedLong (g : Bool) :=
  ∃ i < 12, ∃ j < 12, ∃ p < 256, feasible p ∧ ∀ φ < 4,
    (∀ a ∈ List.range 2, ∀ b ∈ List.range 2,
      digit4 p (2*a+b)%2 = 0 ↔ b = (φ.testBit a).toNat) →
    Rectangles 4 (slice g (masks g)[i]! (masks g)[j]! φ)

-- Classify the three possible foreign tips and the two mixed double
-- arms by the location of the equal colors. Three distinct colors give
-- a pair and two singletons, or four singletons.
def PrefixCuts (g : Bool) (a b c e : ℕ) :=
  ((a = b ∧ b = c ∧ c ≠ e ∨ a = b ∧ b = e ∧ e ≠ c ∨ a = c ∧ c = e ∧ e ≠ b) →
    ∃ f, Tested f ∧ HasCycle f) ∧
  ((a ≠ b ∧ (a = c ∧ b = e ∨ a = e ∧ b = c)) → MixedLong g) ∧
  ((a ≠ b ∧ a ≠ c ∧ b ≠ c ∨ a ≠ b ∧ a ≠ e ∧ b ≠ e ∨
    a ≠ c ∧ a ≠ e ∧ c ≠ e ∨ b ≠ c ∧ b ≠ e ∧ c ≠ e) → MixedBoundary g 4 8)

theorem local_obstructions (g : Bool) (a b c e : ℕ)
    (h : PrefixCuts g a b c e) : ColorRule a b c e := by
  obtain ⟨tip,arm,many⟩ := h
  have u := mt tip (by rintro ⟨f,hf,h⟩; exact all_orders _ hf h)
  have v := mt arm (by
    rintro ⟨i,hi,j,hj,p,hp,perm,cut⟩
    obtain ⟨φ,hφ,eq,bad⟩ := mixed_arm g i j p hi hj hp perm 0 (by decide)
    exact bad (cut _ hφ eq))
  have w := mt many (fun t => (by decide : ¬3*4 ≤ 8) (mixed_cost _ _ _ (.inr rfl) t))
  unfold ColorRule
  grind

theorem five_colors (a b c d e : ℕ)
    (left : ColorRule a b c e) (right : ColorRule c d a e) :
    a = e ∧ b = e ∧ c = e ∧ d = e := by
  rcases left with ⟨l,r⟩|⟨l,r⟩ <;> rcases right with ⟨u,v⟩|⟨u,v⟩ <;>
    exact ⟨v,by omega,r,by omega⟩

-- Sort each center's three arms longest first. Consecutive triples
-- either close a cycle or put a mixed minor behind two wires.
def Center (g : Bool) (cost : ℕ) :=
  ∃ x y z : ℕ, cost = x+y+z ∧ z ≤ y ∧ y ≤ x ∧
    (3 ≤ x → (∃ f, Tested f ∧ HasCycle f) ∨ MixedBoundary g 2 4) ∧
    (x = 2 → y = 2 → 0 < z → ∃ a b c d e : ℕ,
      ¬(a = e ∧ b = e ∧ c = e ∧ d = e) ∧
      PrefixCuts g a b c e ∧ PrefixCuts g c d a e)

theorem center_limit (g : Bool) (n : ℕ) (h : Center g n) : n ≤ 4 := by
  obtain ⟨x,y,z,rfl,hz,hy,trip,arm⟩ := h
  have hx : x ≤ 2 := by
    by_contra! a
    rcases trip a with ⟨f,hf,H⟩|u
    · exact all_orders f hf H
    · exact (by decide : ¬3*2 ≤ 4) (mixed_cost _ _ _ (.inl rfl) u)
  by_contra! big
  obtain ⟨a,b,c,d,e,ne,p,q⟩ := arm (by omega) (by omega) (by omega)
  exact ne (five_colors _ _ _ _ _ (local_obstructions _ _ _ _ _ p)
    (local_obstructions _ _ _ _ _ q))

-- Two charges per site, including chains whose two centers have other chains in common.
def Incidence (g : Bool) (t b : ℕ) := ∃ cost : Fin b → ℕ,
  (∀ i, Center g (cost i)) ∧ ∑ i, cost i = 2*(4*t)

theorem center_account (g : Bool) (t b : ℕ) (h : Incidence g t b) :
    8*t ≤ 4*b ∧ 17*t ≤ 12*t + 5*b/2 := by
  obtain ⟨cost,hc,he⟩ := h
  have up := sum_le_sum (s := univ) fun i _ => center_limit _ _ (hc i)
  simp only [he,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at up
  omega

theorem sharp_incidence (g : Bool) (t : ℕ) : Incidence g t (2*t) := by
  refine ⟨fun _ => 4,fun _ => ⟨2,2,0,rfl,by decide,by decide,by omega,?_⟩,?_⟩
  · intro _ _ h; omega
  · simp; omega

-- The connected-component relaxation keeps the two handshake inequalities.
def Components (t v m : ℕ) :=
  ∃ c ≤ t, v ≤ m+c ∧ 2*m + 4*t ≤ 3*v

theorem connected_floor (t v m : ℕ) (h : Components t v m) :
    7*t ≤ volume v m (4*t) := by
  obtain ⟨c,hc,hv,he⟩ := h
  unfold volume
  omega

-- Quotient partition minimization adapted from Track 109.
open scoped Classical
/- The graph is described through partitions of its sites. A block degree
counts every leg plus every wire leaving it, with parallel wires separate.
Tracing a loop never increases this degree. -/
def Fits {V : Type} (d : Finset V → ℕ) (s : Finset (Finset V)) :=
  (∀ x : V, ∃ p ∈ s, x ∈ p) ∧
  (∀ p ∈ s, ∀ q ∈ s, ∀ x ∈ p, x ∈ q → p = q) ∧
  ∀ p ∈ s, d p ≤ 3

theorem coarsen {V : Type} [DecidableEq V] {d : Finset V → ℕ} {s : Finset (Finset V)}
    (h : Fits d s) {p q : Finset V} (hp : p ∈ s) (hq : q ∈ s) (hne : p ≠ q)
    (small : d (p ∪ q) ≤ 3) : ∃ r, Fits d r ∧ #r < #s := by
  let a := (s.erase p).erase q
  have ha (u : Finset V) : u ∈ a ↔ u ≠ q ∧ u ≠ p ∧ u ∈ s := by simp [a]
  have avoid (u) (hu : u ∈ a) (x) (hx : x ∈ u) : x ∉ p ∪ q := by
    obtain ⟨h1,h2,h3⟩ := (ha u).mp hu
    intro e
    rcases mem_union.mp e with e|e
    · exact h2 (h.2.1 _ h3 _ hp x hx e)
    · exact h1 (h.2.1 _ h3 _ hq x hx e)
  refine ⟨insert (p ∪ q) a,⟨?_,?_,?_⟩,?_⟩
  · intro x
    obtain ⟨u,hu,hx⟩ := h.1 x
    by_cases eq : u = p ∨ u = q
    · exact ⟨_,mem_insert_self ..,mem_union.mpr (by rcases eq with rfl|rfl <;> tauto)⟩
    exact ⟨u,mem_insert_of_mem ((ha _).mpr ⟨fun e => eq (.inr e),fun e => eq (.inl e),hu⟩),hx⟩
  · intro u hu v hv x hx hy
    rcases mem_insert.mp hu with rfl|hu <;> rcases mem_insert.mp hv with rfl|hv
    · rfl
    · exact (avoid _ hv x hy hx).elim
    · exact (avoid _ hu x hx hy).elim
    · exact h.2.1 _ ((ha _).mp hu).2.2 _ ((ha _).mp hv).2.2 x hx hy
  · intro u hu
    rcases mem_insert.mp hu with rfl|hu
    · exact small
    exact h.2.2 _ ((ha _).mp hu).2.2
  · have hq' : q ∈ s.erase p := mem_erase.mpr ⟨hne.symm,hq⟩
    apply (card_insert_le ..).trans_lt
    unfold a
    rw [card_erase_of_mem hq',card_erase_of_mem hp]
    have := card_pos.mpr ⟨q,hq'⟩
    rw [card_erase_of_mem hp] at this
    omega

def LegEvidence (g pos : Bool) (d e : ℕ) :=
  (e = 1 ∨ e = 3 → 2 ≤ 2^(d-e)) ∧
  (e = 2 → if pos then
     (∃ i < 12, Rectangles (2^(d-e)) (pairViewN g (masks g)[i]!)) ∨ Rectangles (2^(d-e)) idPair
   else PairCut ℂ (d-e))

theorem leg_limit (g pos : Bool) (d e : ℕ) (hd : d ≤ 3) (he : e ≤ d)
    (h : LegEvidence g pos d e) : e ≤ 1 ∧ (e ≠ 0 → e < d) := by
  by_cases h2 : e = 2
  · have u := h.2 h2
    have le : (2:ℕ)^(d-e) ≤ 2 := Nat.pow_le_pow_right (by decide) (show d-e ≤ 1 by omega)
    split at u
    · rcases u with ⟨i,hi,c⟩|c
      · have := triple_cost g i _ hi c; omega
      · have := distinct_pair_cost _ c; omega
    have := bridge_exclusion ℂ _ u
    omega
  by_cases h1 : e = 1 ∨ e = 3
  · have lt : e < d := by
      by_contra! u
      have := h.1 h1
      rw [Nat.sub_eq_zero_of_le u] at this
      norm_num at this
    omega
  omega

-- Extraction interface. No lower bounds on vertex or wire counts are fields.
def Diagrams (g pos : Bool) (t n m : ℕ) :=
  ∃ d e : Finset (Fin n) → ℕ, ∃ w : Finset (Fin n) → Finset (Fin n) → ℕ,
    (∀ x, d {x} ≤ 3) ∧ (∀ p, w p p = 0) ∧
    ∀ s, Fits d s →
      (∑ p ∈ s, e p) = 4*t ∧
      (∃ a ≤ m, (∑ p ∈ s, ∑ q ∈ s, w p q) = 2*a) ∧
      (∀ p ∈ s, e p + ∑ q ∈ s, w p q = d p) ∧
      (∀ p ∈ s, ∀ q ∈ s, p ≠ q → d (p ∪ q) + 2*w p q ≤ d p + d q) ∧
      (∀ p ∈ s, LegEvidence g pos (d p) (e p)) ∧
      (pos → (∀ p ∈ s, d p = 3) → (∀ p ∈ s, ∀ q ∈ s, p ≠ q → w p q ≤ 1) →
        Incidence g t (#s-4*t))

theorem reduce_diagram {t n m : ℕ} {g pos : Bool} (ht : 0 < t) (h : Diagrams g pos t n m) :
    ∃ b, 2*(12*t) + 5*b ≤ 2*volume n m (4*t) ∧ (pos → Incidence g t b) := by
  obtain ⟨d,e,w,start,diag,ok⟩ := h
  let init := (univ : Finset (Fin n)).image (fun x => ({x} : Finset (Fin n)))
  have z : Fits d init := by
    refine ⟨fun x => ⟨{x},mem_image.mpr ⟨x,mem_univ _,rfl⟩,mem_singleton_self x⟩,?_,?_⟩
    · intro p hp q hq x hx hy
      obtain ⟨a,_,rfl⟩ := mem_image.mp hp
      obtain ⟨b,_,rfl⟩ := mem_image.mp hq
      simp_all only [mem_singleton]
    · intro p hp
      obtain ⟨a,_,rfl⟩ := mem_image.mp hp
      exact start a
  let pool := univ.filter (Fits d)
  have inside (r) (hr : Fits d r) : r ∈ pool := mem_filter.mpr ⟨mem_univ _,hr⟩
  obtain ⟨s,hs,minimal⟩ := exists_min_image pool card ⟨_,inside _ z⟩
  have fits := (mem_filter.mp hs).2
  have cnt : #s ≤ n := (minimal init (inside _ z)).trans (card_image_le.trans (by simp))
  obtain ⟨total,⟨a,am,edges⟩,rows,merge,cuts,inc⟩ := ok s fits
  have leg (p) (hp : p ∈ s) := leg_limit g pos _ _ (fits.2.2 p hp)
    (show e p ≤ d p by have := rows p hp; omega) (cuts _ hp)
  have trivalent (p) (hp : p ∈ s) : d p = 3 := by
    have hd := fits.2.2 p hp
    by_contra! ne
    have small (q) (hq : q ∈ s) (neq : p ≠ q)
        (u : d p = 0 ∨ 0 < w p q) : False := by
      have a1 := merge p hp q hq neq
      have a2 := fits.2.2 q hq
      obtain ⟨r,hr,lt⟩ := coarsen fits hp hq neq (by omega)
      exact (minimal _ (inside r hr)).not_gt lt
    have empty : ∑ q ∈ s, w p q = 0 := by
      apply sum_eq_zero
      intro q hq
      by_cases pq : p = q
      · rw [pq,diag]
      exact Nat.eq_zero_of_not_pos fun a1 => small q hq pq (.inr a1)
    have a1 := rows p hp
    have a2 := (leg p hp).2
    have dp : d p = 0 := by omega
    rw [sum_eq_single_of_mem p hp (fun q hq ne' =>
      (small q hq ne'.symm (.inl dp)).elim)] at total
    omega
  have handshake := sum_congr (s₁ := s) (s₂ := s) rfl rows
  rw [sum_add_distrib,total,edges] at handshake
  have h3 : (∑ p ∈ s, d p) = #s*3 := by
    rw [sum_congr rfl trivalent]; simp
  rw [h3] at handshake
  have h1 : 4*t ≤ #s := by
    rw [← total]
    simpa using sum_le_card_nsmul s e 1 (fun p hp => (leg p hp).1)
  refine ⟨#s-4*t,by unfold volume; omega,fun hp => inc hp trivalent ?_⟩
  intro p hp q hq ne
  by_contra! bad
  have := merge p hp q hq ne
  have := trivalent p hp
  have := trivalent q hq
  obtain ⟨r,hr,lt⟩ := coarsen fits hp hq ne (by omega)
  exact (minimal _ (inside r hr)).not_gt lt

def Charge (g pos : Bool) (t V : ℕ) :=
  if g && !pos then ∃ v m, Components t v m ∧ volume v m (4*t) ≤ V
  else ∃ b, 2*(12*t)+5*b ≤ 2*V ∧ (pos → Incidence g t b)

def price (g pos : Bool) (t : ℕ) := (if pos then 17 else if g then 7 else 12)*t

theorem batch_minimum (g pos : Bool) (t : ℕ) :
    IsLeast {V | Charge g pos t V} (price g pos t) := by
  constructor
  · change Charge _ _ _ _
    cases pos <;> cases g <;> simp only [Charge,price,Bool.not_false,Bool.not_true,
      Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_true,ite_false]
    · exact ⟨0,by omega,by simp⟩
    · exact ⟨2*t,t,⟨t,by omega,by omega,by omega⟩,by unfold volume; omega⟩
    · exact ⟨2*t,by omega,fun _ => sharp_incidence _ _⟩
    · exact ⟨2*t,by omega,fun _ => sharp_incidence _ _⟩
  · intro V h
    change Charge g pos t V at h
    unfold Charge at h
    split at h
    next z =>
      obtain ⟨v,m,c,k⟩ := h
      have := (connected_floor _ _ _ c).trans k
      simp at z
      simp [price,z]
      assumption
    next z =>
      obtain ⟨b,hb,k⟩ := h
      cases pos
      · have : g = false := by simpa using z
        simp [price,this]; omega
      · have := (center_account _ _ _ (k rfl)).1
        simp [price]; omega

theorem exact_direct_sums (t : ℕ) (ht : 0 < t) :
    (∀ v m, Components t v m → 7*t ≤ volume v m (4*t)) ∧
    (∀ v m, Diagrams false false t v m → 12*t ≤ volume v m (4*t)) ∧
    (∀ g v m, Diagrams g true t v m → 17*t ≤ volume v m (4*t)) ∧
    (17*(t:ℚ))/(7*t) = 17/7 ∧ (17*(t:ℚ))/(12*t) = 17/12 ∧
    (type_of% @batch_g) ∧ (type_of% @tensor_witness) := by
  refine ⟨connected_floor _,?_,?_,by field_simp,by field_simp,batch_g,tensor_witness⟩
  · intro v m h
    exact (batch_minimum false false t).2 (show Charge false false t _ from reduce_diagram ht h)
  · intro g v m h
    have H : Charge g true t (volume v m (4*t)) := by
      simp only [Charge,Bool.not_true,Bool.and_false,Bool.false_eq_true,ite_false]
      simpa using reduce_diagram ht h
    exact (batch_minimum g true t).2 H

-- Tile a simple trivalent block. The value 4 marks a block that cannot
-- occur in an arity-three partition. Only singletons survive in these tiles.
theorem tile_diagram (g pos : Bool) (t k m : ℕ) (leg : Fin k → ℕ)
    (edge : Fin k → Fin k → ℕ)
    (legs : ∑ i, leg i = 4) (small : ∀ i, leg i ≤ 1)
    (diag : ∀ i, edge i i = 0) (simple : ∀ i j, edge i j ≤ 1)
    (rows : ∀ i, leg i + ∑ j, edge i j = 3)
    (wires : (∑ i, ∑ j, edge i j) = 2*m)
    (six : pos → k = 6) : Diagrams g pos t (k*t) (m*t) := by
  let F := Fin (k*t)
  let E : F ≃ Fin k × Fin t := Fintype.equivOfCardEq (by simp [F])
  let d := fun p : Finset F => if #p = 1 then 3 else 4
  let e := fun p : Finset F => ∑ i ∈ p, leg (E i).1
  let adj := fun i j : F => if (E i).2 = (E j).2 then edge (E i).1 (E j).1 else 0
  let w := fun p q : Finset F => if p = q then 0 else ∑ i ∈ p, ∑ j ∈ q, adj i j
  have one (i j : F) : w {i} {j} = adj i j := by
    by_cases h : i = j
    · subst j; simp [w,adj,diag]
    simp [w,h]
  have total (i : F) : ∑ j, adj i j = ∑ j, edge (E i).1 j := by
    rw [← Equiv.sum_comp E.symm (adj i),Fintype.sum_prod_type]
    simp [adj]
  refine ⟨d,e,w,fun i => by simp [d],fun p => by simp [w],?_⟩
  intro s h
  have singleton (p) (hp : p ∈ s) : ∃ i, p = {i} := by
    apply card_eq_one.mp
    have c := h.2.2 p hp
    unfold d at c
    split at c <;> omega
  have eq : s = univ.image (fun i : F => ({i} : Finset F)) := by
    ext p
    simp only [mem_image,mem_univ,true_and]
    constructor
    · intro hp
      obtain ⟨i,rfl⟩ := singleton p hp
      exact ⟨i,rfl⟩
    rintro ⟨i,rfl⟩
    obtain ⟨p,hp,hi⟩ := h.1 i
    obtain ⟨j,rfl⟩ := singleton p hp
    rwa [mem_singleton.mp hi]
  have inj : Function.Injective (fun i : F => ({i} : Finset F)) := by intro i j e; simpa using e
  have expand (f : Finset F → ℕ) : ∑ x ∈ s, f x = ∑ i, f {i} := by
    rw [eq,sum_image inj.injOn]
  refine ⟨?_,⟨m*t,le_rfl,?_⟩,?_,?_,?_,?_⟩
  · rw [expand,← Equiv.sum_comp E.symm,Fintype.sum_prod_type]
    simp [e,← mul_sum,legs,mul_comm]
  · rw [expand]
    simp_rw [expand,one,total]
    rw [← Equiv.sum_comp E.symm,Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply,sum_const,card_univ,Fintype.card_fin,
      smul_eq_mul,← mul_sum,wires]
    ring
  · intro p hp
    obtain ⟨i,rfl⟩ := singleton _ hp
    rw [expand]
    simp only [one,total]
    simpa [d,e] using rows (E i).1
  · intro p hp q hq _
    obtain ⟨i,rfl⟩ := singleton _ hp
    obtain ⟨j,rfl⟩ := singleton _ hq
    have a : adj i j ≤ 1 := by unfold adj; split; apply simple; decide
    have b : d ({i} ∪ {j}) ≤ 4 := by unfold d; split <;> decide
    rw [one]
    have c (i : F) : d {i} = 3 := by simp [d]
    rw [c,c]; omega
  · intro p hp
    obtain ⟨i,rfl⟩ := singleton _ hp
    have h1 : e {i} ≤ 1 := by simpa [e] using small (E i).1
    have h2 : d {i} = 3 := by simp [d]
    refine ⟨fun h3 => ?_,fun h3 => by omega⟩
    rw [h2,show e {i} = 1 by omega]
    decide
  · intro hpos _ _
    rw [eq,card_image_of_injective _ inj,card_univ]
    have size : Fintype.card F - 4*t = 2*t := by
      rw [show Fintype.card F = k*t by simp [F],six hpos]; omega
    rw [size]
    exact sharp_incidence g t

def rim (k : ℕ) (i j : Fin k) : ℕ :=
  if (i.val+1)%k = j.val ∨ (j.val+1)%k = i.val then 1 else 0

def sixEdge (i j : Fin 6) : ℕ :=
  if (i.val = 0 ∧ j.val = 3) ∨ (j.val = 0 ∧ i.val = 3) then 1 else rim 6 i j

def sixLeg (i : Fin 6) : ℕ := if i.val = 0 ∨ i.val = 3 then 0 else 1

theorem tiled_witnesses (t : ℕ) :
    Diagrams false false t (4*t) (4*t) ∧ (∀ g, Diagrams g true t (6*t) (7*t)) := by
  constructor
  · apply tile_diagram false false t 4 4 (fun _ => 1) (rim 4) <;>
      decide +kernel
  intro g
  apply tile_diagram g true t 6 7 sixLeg sixEdge <;>
    decide +kernel

def Prices (t : ℕ) (condition : ℕ → ℕ → Prop) : Set ℕ :=
  {V | ∃ n m, condition n m ∧ V = volume n m (4*t)}

theorem diagram_minima (t : ℕ) (ht : 0 < t) :
    IsLeast (Prices t (Components t)) (7*t) ∧
    IsLeast (Prices t (Diagrams false false t)) (12*t) ∧
    ∀ g, IsLeast (Prices t (Diagrams g true t)) (17*t) := by
  obtain ⟨a,b,c,_⟩ := exact_direct_sums t ht
  obtain ⟨s,p⟩ := tiled_witnesses t
  refine ⟨⟨⟨2*t,t,⟨t,le_rfl,by omega,by omega⟩,by unfold volume; omega⟩,?_⟩,
    ⟨⟨4*t,4*t,s,by unfold volume; omega⟩,?_⟩,
    fun g => ⟨⟨6*t,7*t,p g,by unfold volume; omega⟩,?_⟩⟩
  · rintro _ ⟨n,m,h,rfl⟩; exact a _ _ h
  · rintro _ ⟨n,m,h,rfl⟩; exact b _ _ h
  rintro _ ⟨n,m,h,rfl⟩; exact c _ _ _ h

end RhoFloor.Track113
