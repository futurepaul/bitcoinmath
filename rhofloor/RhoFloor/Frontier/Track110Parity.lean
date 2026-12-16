module
public import RhoFloor.Frontier.Track110Isolation
public import RhoFloor.Frontier.Track110Splice

@[expose] public section
namespace RhoFloor.Track110
open Finset Module Track105
open scoped Classical
noncomputable section

variable {n B k : ℕ}

theorem critical_bijection {J : Type} (C : J → Finset (Fin n)) (p : J → Fin n → Bool)
    (T : Finset J) (h : T.card ≤ n) (x : Table n)
    (crit : ∀ i, ∃ c ∈ T, critical (C c) (p c) x i) :
    T.card = n ∧ ∀ c ∈ T, ∃ i, critical (C c) (p c) x i := by
  choose f hf he using crit
  have inj : Function.Injective f := by
    intro i j eq
    have e := he i
    rw [eq] at e
    exact ((he j).2 _ e.1).mp ((e.2 _ e.1).mpr rfl)
  have sub : univ.image f ⊆ T := image_subset_iff.mpr fun i _ => hf i
  have eq := eq_of_subset_of_card_le sub (by rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]; exact h)
  rw [← eq]
  refine ⟨by simp [card_image_of_injective _ inj],?_⟩
  intro c hc
  obtain ⟨i,_,rfl⟩ := mem_image.mp hc
  exact ⟨i,he _⟩

/-- At density one the possible flip sets are closed under difference.
This replaces the enumeration of directed cycles. -/
theorem flip_subtract (C : Finset (Fin n)) (p x y z : Table n)
    (base : ∃ i, critical C p x i) (other : ∃ i, critical C p z i)
    (sat : ∃ j ∈ C, y j = p j) :
    (∃ j ∈ C, (if z j = x j then y j else x j) = p j) ∧
    changes x (fun j => if z j = x j then y j else x j) = changes x y \ changes x z := by
  constructor
  · obtain ⟨i,hi,hx⟩ := base
    have e := (hx _ hi).mpr rfl
    by_cases h : z i = x i
    · obtain ⟨l,_,hz⟩ := other
      obtain rfl := (hz _ hi).mp (h.trans e)
      obtain ⟨j,hj,hy⟩ := sat
      have eq : z j = x j :=
        (show ∀ a b c : Bool, (a = c ↔ b = c) → a = b by decide) _ _ _
          ((hz _ hj).trans (hx _ hj).symm)
      exact ⟨j,hj,by rw [ite_eq_left eq,hy]⟩
    exact ⟨i,hi,by rw [ite_eq_right h,e]⟩
  ext j
  simp only [changes,mem_filter,mem_univ,true_and,mem_sdiff]
  split <;> grind

def places (block : Fin n → Fin B) (V : Finset (Fin n)) :=
  ∑ b, (#{i ∈ V | block i = b}/2)

theorem remove_even (block : Fin n → Fin B) (V D : Finset (Fin n)) (sub : D ⊆ V)
    (nonempty : D.Nonempty) (even : ∀ b, Even #{i ∈ D | block i = b}) :
    places block (V \ D) < places block V := by
  apply sum_lt_sum
  · exact fun b _ => Nat.div_le_div_right (card_le_card (filter_subset_filter _
      (sdiff_subset : V \ D ⊆ V)))
  obtain ⟨i,hi⟩ := nonempty
  refine ⟨block i,mem_univ _,?_⟩
  have h := card_pos.mpr (show (D.filter (fun j => block j = block i)).Nonempty from
    ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩)
  obtain ⟨a,ha⟩ := even (block i)
  have eq : (V \ D).filter (fun j => block j = block i) =
      (V.filter (fun j => block j = block i)) \ (D.filter (fun j => block j = block i)) := by
    ext j
    simp only [mem_filter,mem_sdiff]; tauto
  rw [eq,card_sdiff_of_subset (filter_subset_filter _ sub)]
  have := card_le_card (filter_subset_filter (fun j => block j = block i) sub)
  omega

theorem flip_bound (block : Fin n → Fin B) (V : Finset (Fin n)) (F : Finset (Finset (Fin n)))
    (inside : ∀ D ∈ F, D ⊆ V)
    (closed : ∀ D ∈ F, ∀ E ∈ F, D \ E ∈ F)
    (even : ∀ D ∈ F, ∀ b, Even #{i ∈ D | block i = b}) :
    F.card ≤ 2^places block V := by
  induction V using Finset.strongInductionOn generalizing F with
  | _ V ih =>
    let G := F.filter Finset.Nonempty
    rcases G.eq_empty_or_nonempty with e|hne
    · have sub : F ⊆ {∅} := by
        intro D hd
        rw [mem_singleton]
        exact (D.eq_empty_or_nonempty).resolve_right fun h =>
          by have : D ∈ G := mem_filter.mpr ⟨hd,h⟩; simp [e] at this
      exact (card_le_card sub).trans (by simp; exact Nat.one_le_two_pow)
    obtain ⟨D,hD,minimal⟩ := exists_min_image G card hne
    obtain ⟨hd,ne⟩ := mem_filter.mp hD
    let R := F.filter (fun E => E ⊆ V \ D)
    have drop := remove_even block V D (inside _ hd) ne (even _ hd)
    have lt : V \ D ⊂ V := ssubset_iff_of_subset sdiff_subset |>.mpr (by
      obtain ⟨i,hi⟩ := ne
      exact ⟨i,inside D hd hi,fun h => (mem_sdiff.mp h).2 hi⟩)
    have b := ih _ lt R (fun _ h => (mem_filter.mp h).2)
      (fun _ h _ g => mem_filter.mpr ⟨closed _ (mem_filter.mp h).1 _ (mem_filter.mp g).1,
        sdiff_subset.trans (mem_filter.mp h).2⟩) (fun _ h => even _ (mem_filter.mp h).1)
    have sub : F ⊆ R ∪ R.image (fun E => E ∪ D) := by
      intro E he
      have hr : E \ D ∈ R := mem_filter.mpr
        ⟨closed E he D hd,sdiff_subset_sdiff (inside _ he) (Subset.refl _)⟩
      rcases (D \ E).eq_empty_or_nonempty with e|h
      · have a := sdiff_eq_empty_iff_subset.mp e
        exact mem_union_right _ (mem_image.mpr ⟨_,hr,sdiff_union_of_subset a⟩)
      have eq := eq_of_subset_of_card_le sdiff_subset (minimal _ (mem_filter.mpr ⟨closed D hd E he,h⟩))
      have dis : E \ D = E := by
        ext i
        rw [mem_sdiff]
        have f := Finset.ext_iff.mp eq i
        rw [mem_sdiff] at f
        tauto
      rw [dis] at hr
      exact mem_union_left _ hr
    apply (card_le_card sub).trans
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add b (card_image_le.trans b)).trans
    rw [← mul_two,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) drop

theorem parity_minimum (k B pieces : ℕ) (hk : 2 ≤ k)
    (cover : 2^((k-1)*B) ≤ pieces * 2^((k/2)*B)) :
    2^(((k+1)/2-1)*B) ≤ pieces ∧
    2^(((k+1)/2-1)*B) * 2^((k/2)*B) = (2:ℕ)^((k-1)*B) := by
  have e : 2^(((k+1)/2-1)*B) * 2^((k/2)*B) = (2:ℕ)^((k-1)*B) := by
    rw [← pow_add,← add_mul,show (k+1)/2-1+k/2 = k-1 by omega]
  exact ⟨Nat.le_of_mul_le_mul_right (e.le.trans cover) (by positivity),e⟩

theorem pair_clauses : ∀ x y t : Bool, ((x ^^ y) = t ↔
    ((x || !(y ^^ t)) && (!x || (y ^^ t))) = true) := by decide

theorem parity_labels (b m : ℕ) :
    Fintype.card (Fin b → Cube m) = 2^(m*b) ∧
    ∀ y : Cube m, ∃! t : Bit, (∑ i, y i)+t = 0 := by
  refine ⟨by simp [Cube,Bit,ZMod.card,pow_mul],fun y => ⟨_,bit_cancel _,?_⟩⟩
  exact fun _ h => add_left_cancel (h.trans (bit_cancel _).symm)

end
end RhoFloor.Track110
