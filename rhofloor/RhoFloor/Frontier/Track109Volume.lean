module
public import RhoFloor.Frontier.Track109Ranks

@[expose] public section
noncomputable section
namespace RhoFloor.Track109

open Finset Matrix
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

def Pin (t : ℕ) :=
  ∃ f ∈ orders, ∃ A B C : Weight, ∃ D : (Fin t → Bool) → Weight,
    (∀ z x i j, 0 ≤ A x i j ∧ 0 ≤ B x i j ∧ 0 ≤ C x i j ∧ 0 ≤ D z x i j) ∧
    ∀ z a b c d, (∑ i, ∑ j, ∑ u, ∑ v, A a i u * B b u v * C c v j * D z d j i) =
       ((f a b c d).toNat : ℝ) * ∏ r, ((target (z r) false false false).toNat : ℝ)

-- Choose 0000 in each other copy. The fourth exterior bit stays free.
theorem pin_fourth (t : ℕ) : ¬ Pin t := by
  rintro ⟨f,hf,A,B,C,D,P,H⟩
  apply all_orders f hf
  refine ⟨A,B,C,D (fun _ => false),P _,?_⟩
  intro a b c d
  rw [H,show target false false false false = true by decide]
  simp

variable {K : Type} [Field K] [CharZero K]

def LocalCuts (F : Type) [Field F] (t : ℕ) (positive : Prop)
    {U : Type} (s : Finset U) (d e : U → ℕ) (w : U → U → ℕ) :=
  (∀ p ∈ s, e p = 1 ∨ e p = 3 → ∃ i, Factors F (d p - e p) (singleMinor F i)) ∧
  (∀ p ∈ s, e p = 2 → PairCut F (d p - 2)) ∧
  (∀ p ∈ s, ∀ q ∈ s, p ≠ q → e p = 1 → e q = 1 → PairCut F (4 - 2*w p q)) ∧
  (positive → ∀ p ∈ s, ∀ q ∈ s, ∀ r ∈ s, q ≠ r →
    e p = 1 → e q = 1 → e r = 1 → 0 < w p q → 0 < w p r →
    MixedCut F 2 ∨ Pin (t-1))

theorem leg_limit {U : Type} {s : Finset U} {d e : U → ℕ} {w : U → U → ℕ}
    {t : ℕ} {P : Prop} (h : LocalCuts K t P s d e w)
    {p : U} (hp : p ∈ s) (hd : d p ≤ 3) (he : e p ≤ d p) :
    e p ≤ 1 ∧ (e p ≠ 0 → e p < d p) := by
  by_cases two : e p = 2
  · have := bridge_exclusion K _ (h.2.1 _ hp two)
    omega
  by_cases one : e p = 1 ∨ e p = 3
  · obtain ⟨i,hi⟩ := h.1 p hp one
    have m := cut_rank K hi
    rw [rank_of_det_ne_zero (single_det K i),Fintype.card_fin] at m
    have : e p < d p := by
      by_contra! u
      rw [Nat.sub_eq_zero_of_le u] at m
      norm_num at m
    omega
  omega

theorem chain_count {U : Type} {s : Finset U} {d e : U → ℕ} {w : U → U → ℕ}
    {t : ℕ} (h : LocalCuts K t True s d e w)
    (symm : ∀ p q, w p q = w q p) (diag : ∀ p, w p p = 0)
    (row : ∀ p ∈ s, e p + ∑ q ∈ s, w p q = 3)
    (legs : ∀ p ∈ s, e p ≤ 1) (total : ∑ p ∈ s, e p = 4*t) :
    4*t ≤ 3*(#s - 4*t) := by
  let b := s.filter (fun p => e p = 0)
  have m (p) (hp : p ∈ s) : e p ≤ ∑ q ∈ b, w p q := by
    by_cases ez : e p = 0
    · simp [ez]
    have ep : e p = 1 := by have := legs p hp; omega
    have links : ∑ q ∈ s, w p q = 2 := by have := row p hp; omega
    by_contra! hu
    have other (q) (hq : q ∈ s) (edge : 0 < w p q) : e q = 1 := by
      have el := legs q hq
      by_contra! ne
      have hb : q ∈ b := mem_filter.mpr ⟨hq,by omega⟩
      have := single_le_sum (f := w p) (fun _ _ => Nat.zero_le _) hb
      omega
    obtain ⟨q,hq,hpq⟩ := (sum_pos_iff_of_nonneg (s := s) (f := w p)
      (fun _ _ => Nat.zero_le _)).mp (by omega)
    have neq : p ≠ q := by rintro rfl; simp [diag] at hpq
    have eq := other _ hq hpq
    have low := bridge_exclusion K _ (h.2.2.1 p hp q hq neq ep eq)
    have f (r) (hr : r ∈ s) (ne : r ≠ q) : w p r = 0 := by
      by_contra! hrp
      have edge := Nat.pos_of_ne_zero hrp
      rcases h.2.2.2 trivial p hp q hq r hr ne.symm ep eq (other _ hr edge) hpq edge with u|u
      · have := mixed_exclusion K _ u
        omega
      exact pin_fourth _ u
    rw [sum_eq_single_of_mem _ hq f] at links
    omega
  have cross := sum_le_sum m
  rw [total,sum_comm] at cross
  have hb : #b + 4*t = #s := by
    rw [← total]
    have he : #b = ∑ p ∈ s, if e p = 0 then 1 else 0 := by
      rw [← sum_filter]; simp [b]
    rw [he,← sum_add_distrib]
    convert sum_congr (s₁ := s) (s₂ := s) (g := fun _ => 1) rfl
      (fun p hp => show (if e p = 0 then 1 else 0) + e p = 1 by have := legs p hp; split <;> omega) using 1
    simp
  have bound := sum_le_card_nsmul b (fun q => ∑ p ∈ s, w p q) 3 (by
    intro q hq
    simp_rw [fun p => symm p q]
    have := row q (mem_filter.mp hq).1
    omega)
  simp only [smul_eq_mul] at bound
  omega


/-- Quotient data of a network, before minimization. For every trivalent
partition, w records inter-block wire multiplicities. Cuts are supplied as
factorizations of the restricted matrices, without rank assumptions. -/
def Diagrams (F : Type) [Field F] (t n m : ℕ) (positive : Prop) :=
  ∃ d e : Finset (Fin n) → ℕ, ∃ w : Finset (Fin n) → Finset (Fin n) → ℕ,
    (∀ x, d {x} ≤ 3) ∧ (∀ p q, w p q = w q p) ∧ (∀ p, w p p = 0) ∧
    ∀ s, Fits d s →
      (∑ p ∈ s, e p) = 4*t ∧
      (∃ a ≤ m, (∑ p ∈ s, ∑ q ∈ s, w p q) = 2*a) ∧
      (∀ p ∈ s, e p + ∑ q ∈ s, w p q = d p) ∧
      (∀ p ∈ s, ∀ q ∈ s, p ≠ q → d (p ∪ q) + 2*w p q ≤ d p + d q) ∧
      LocalCuts F t positive s d e w

theorem reduce_diagram {t n m : ℕ} {P : Prop} (ht : 0 < t) (h : Diagrams K t n m P) :
    ∃ b, 12*t + 5*b ≤ volume n m (4*t) ∧ (P → 4*t ≤ 6*b) := by
  obtain ⟨d,e,w,start,symm,diag,ok⟩ := h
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
  obtain ⟨total,⟨a,am,edges⟩,rows,merge,cuts⟩ := ok s fits
  have leg (p) (hp : p ∈ s) := leg_limit cuts hp (fits.2.2 p hp)
    (show e p ≤ d p by have := rows p hp; omega)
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
  refine ⟨(#s-4*t)/2,?_,?_⟩
  · unfold volume
    omega
  intro pos
  have strong : LocalCuts K t True s d e w :=
    ⟨cuts.1,cuts.2.1,cuts.2.2.1,fun _ => cuts.2.2.2 pos⟩
  have chains := chain_count strong symm diag (fun p hp => (rows p hp).trans (trivalent p hp))
    (fun p hp => (leg p hp).1) total
  omega

def lower (t : ℕ) := 12*t + 5*((2*t+2)/3)

theorem volume_bounds {t n m : ℕ} (ht : 0 < t) (h : Diagrams K t n m False) :
    12*t ≤ volume n m (4*t) := by
  obtain ⟨b,hb,_⟩ := reduce_diagram ht h
  omega

theorem positive_volume {t n m : ℕ} (ht : 0 < t) (h : Diagrams ℝ t n m True) :
    lower t ≤ volume n m (4*t) ∧ 23*(12*t) ≤ 18*volume n m (4*t) := by
  obtain ⟨b,hb,hc⟩ := reduce_diagram ht h
  specialize hc trivial
  unfold lower
  omega

theorem residue_cases (k : ℕ) :
    lower (3*k) = 46*k ∧ lower (3*k+1) = 46*k+17 ∧ lower (3*k+2) = 46*k+34 := by
  unfold lower
  omega

theorem exact_gap :
    (∀ n m, Diagrams ℂ 1 n m False → 12 ≤ volume n m 4) ∧
    (∀ n m, Diagrams ℝ 1 n m True → 17 ≤ volume n m 4) ∧
    (∀ n m, Diagrams ℝ 2 n m True → 34 ≤ volume n m 8) ∧
    (type_of% @signed_witness) ∧ (type_of% @positive_witness) :=
  ⟨fun _ _ h => volume_bounds (by decide) h,fun _ _ h => (positive_volume (by decide) h).1,
    fun _ _ h => (positive_volume (by decide) h).1,signed_witness,positive_witness⟩

end RhoFloor.Track109
