module
public import RhoFloor.Frontier.Track112Wires

@[expose] public section
noncomputable section
namespace RhoFloor.Track112
open Finset Track105
open scoped Classical

variable {X Y : Type}

def retag (first : X → ℕ) (fallback : ℕ → X) (x : X) (i : ℕ) :=
  if first x = i then x else fallback i

theorem first_one (M : ℕ) (first : X → ℕ) (bound : ∀ x, first x ≤ M)
    (fallback : ℕ → X) (valid : ∀ i, first (fallback i) = min i M) :
    (∀ x i, first (retag first fallback x i) = min i M) ∧
    ∀ x, retag first fallback x (first x) = x := by
  constructor
  · intro x i
    unfold retag
    split
    · subst i; exact (min_eq_left (bound x)).symm
    exact valid i
  simp [retag]

theorem retag_count (M l b d : ℕ) (le : l ≤ M) :
    #(((range (2*M)).filter fun i => l ≤ min i M) ×ˢ range (2^(b-d-1))) =
      (2*M-l)*2^(b-d-1) := by
  have h : ((range (2*M)).filter fun i => l ≤ min i M) = Ico l (2*M) := by
    ext i; simp [le,and_comm]
  rw [h,card_product,Nat.card_Ico,card_range]

def switchUnit (h L N m : ℕ) := (2^h-1)*2^(L-N-m)

theorem switched_count (N h L m : ℕ) (F : Row N → Row m → Bool) (code : Row N)
    (core : Finset (Row L)) :
    let hits := (univ : Finset (Row N × Row m)).filter fun p => p.1 = code ∧ F p.1 p.2
    let switched := hits ×ˢ (range (2^h-1) ×ˢ range (2^(L-N-m)))
    #switched + #core = #{x | F code x}*switchUnit h L N m + #core ∧ #core ≤ 2^L := by
  intro hits switched
  have eq : hits = ({code} : Finset _) ×ˢ univ.filter (fun x => F code x) := by
    ext ⟨a,b⟩
    simp [hits]
    grind
  exact ⟨by simp [switched,eq,switchUnit],by simpa [Row] using card_le_univ core⟩

theorem exact_recovery (Z R U L : ℕ) (core : R ≤ 2^L) (gap : 2^L < U) :
    (Z*U+R)/U = Z := by
  rw [mul_comm,Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega),add_zero]

theorem switch_threshold (Z R U L r : ℕ) (core : R ≤ 2^L) (pos : 0 < r)
    (gap : (2^ (L+(r+1)/2))^100 * 2^(49*r) < U^100) :
    (Z = 0 → (Z*U+R)^100 * 2^(49*r) < (2^(L+(r+1)/2))^100) ∧
    (0 < Z → (2^(L+(r+1)/2))^100 * 2^(49*r) < (Z*U+R)^100) := by
  constructor
  · rintro rfl
    rw [zero_mul,zero_add]
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left core _))
    rw [← pow_mul,← pow_add,← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  intro h
  exact gap.trans_le (Nat.pow_le_pow_left ((Nat.le_mul_of_pos_left U h).trans
    (Nat.le_add_right _ _)) _)

theorem switch_gap (h L N m r : ℕ) (fit : N+m ≤ L) (spare : N+m+2*r+2 ≤ h) :
    (2^ (L+(r+1)/2))^100 * 2^(49*r) < (switchUnit h L N m)^100 := by
  have le : 2^(h-1) ≤ 2^h-1 := by
    have e : 2^h = 2^(h-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    have : 0 < 2^(h-1) := by positivity
    omega
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ le) 100)
  rw [← pow_mul,← pow_add,← pow_add,← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem approximate_decision (count threshold : ℕ) (F estimate : ℝ)
    (pos : 0 < F) (lower : (count:ℝ) ≤ F*estimate) (upper : estimate ≤ F*count) :
    (F*count < threshold → estimate < threshold) ∧
    (F*threshold < count → threshold < estimate) :=
  ⟨fun h => upper.trans_lt h,fun h => lt_of_mul_lt_mul_left (h.trans_le lower) pos.le⟩

-- S excludes the distinguished first formula. In the injective case discard
-- the first. Otherwise either representative of the collision can be dropped.
theorem sparse_prune (first : Prop) (S : Finset X) (sat : X → Prop) (yes : Finset Y)
    (reduce : X → Y) (spec : ∀ x ∈ S, reduce x ∈ yes ↔ first ∨ sat x)
    (large : #yes < #S) :
    (Set.InjOn reduce S ∧ ¬first) ∨
    ∃ x ∈ S, ∃ w ∈ S, x ≠ w ∧ reduce x = reduce w ∧ ((first ∨ ∃ y ∈ S, sat y) ↔ (first ∨ ∃ y ∈ S.erase x, sat y)) := by
  by_cases inj : Set.InjOn reduce S
  · refine Or.inl ⟨inj,?_⟩
    intro h
    have sub : S.image reduce ⊆ yes := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (spec x hx).mpr (Or.inl h)
    have h' := card_le_card sub
    rw [card_image_of_injOn inj] at h'
    omega
  right
  unfold Set.InjOn at inj
  push Not at inj
  obtain ⟨x,hx,y,hy,eq,ne⟩ := inj
  refine ⟨x,hx,y,hy,ne,eq,?_,?_⟩
  · rintro (ok|⟨z,hz,h⟩)
    · exact Or.inl ok
    by_cases e : z = x
    · subst z
      have a := (spec x hx).mpr (Or.inr h)
      rw [eq] at a
      exact ((spec y hy).mp a).imp_right fun h' => ⟨y,mem_erase.mpr ⟨ne.symm,hy⟩,h'⟩
    exact Or.inr ⟨z,mem_erase.mpr ⟨e,hz⟩,h⟩
  exact Or.imp_right fun ⟨y,hy,h⟩ => ⟨y,(mem_erase.mp hy).2,h⟩

end RhoFloor.Track112
