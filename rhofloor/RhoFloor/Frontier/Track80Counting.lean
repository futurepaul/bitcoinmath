module

public import RhoFloor.Frontier.Track80Waist

/-! Finite counting form of the random-function separation. -/

@[expose] public section
noncomputable section
namespace RhoFloor.Track80.Counting
open RhoFloor.Track67 Module Submodule Finset
open scoped Classical Pointwise

variable {n k : ℕ} {V : Bank n} {f : Signal n}

def words (V : Bank n) : Finset (Signal n) := univ.filter (· ∈ V)
@[simp] theorem mem_words : f ∈ words V ↔ f ∈ V := by simp [words]

theorem count_words (V : Bank n) : (words V).card = 2^dim V := by
  have e := Fintype.card_ofFinset (p := (V : Set (Signal n))) (words V)
    (fun _ => mem_words)
  rw [← e]
  change Fintype.card V = _
  rw [Module.card_eq_pow_finrank (K := B),show Fintype.card B = 2 from ZMod.card _]

theorem quad_dim (n : ℕ) : dim (Q n) ≤ (n+1)^2 := by
  let b := Module.finBasis B (A n)
  let v := (A n).subtype ∘ b
  have e : span B (Set.range v) = A n := by
    unfold v
    rw [Set.range_comp,← map_span,b.span_eq,map_subtype_top]
  have eq : Q n = lin (fun i => v i.1 * v i.2 : Fin (dim (A n)) × Fin (dim (A n)) → Signal n) := by
    rw [Q,sq]
    conv_lhs => rw [← e,span_mul_span]
    exact congrArg (span B) (Set.image2_range (· * ·) v v)
  rw [eq]
  apply (lin_dim _).trans
  simp [dim_A,sq]

def pool (V : Bank n) := words (flat V (Q n))

theorem pool_step (V : Bank n) (a : Signal n) :
    (pool (plus V a)).card ≤ (pool V).card ^ 2 := by
  let m := fun p : Signal n × Signal n => p.1+a*p.2
  have sub : pool (plus V a) ⊆ ((pool V) ×ˢ (pool V)).image m := by
    intro f hf
    obtain ⟨p,hp,q,hq,eq⟩ := split_flat (a := a) (V := V) (S := Q n) (mem_words.mp hf)
    exact mem_image.mpr ⟨(p,q),mem_product.mpr ⟨mem_words.mpr hp,mem_words.mpr hq⟩,eq.symm⟩
  exact (card_le_card sub).trans (card_image_le.trans (by rw [card_product,sq]))

theorem pool_bound (h : Tests .tri k V) : (pool V).card ≤ 2^((n+1)^2 * 2^k) := by
  induction h with
  | start =>
    rw [pool,flat_one,count_words,pow_zero,mul_one]
    exact Nat.pow_le_pow_right (by decide) (quad_dim _)
  | @step j U a _ _ ih =>
    refine (pool_step U a).trans ((Nat.pow_le_pow_left ih 2).trans ?_)
    rw [← pow_mul,pow_succ 2 j,mul_assoc]

def reach (n : ℕ) : ℕ → Finset (Bank n)
  | 0 => {1}
  | k+1 => (reach n k).biUnion fun U => (pool U).image (plus U)

theorem reachable : V ∈ reach n k ↔ Tests .tri k V := by
  induction k generalizing V with
  | zero =>
    rw [reach,mem_singleton]
    exact ⟨fun e => e.symm ▸ Tests.start,fun h => by cases h; rfl⟩
  | succ k ih =>
    rw [reach,mem_biUnion]
    constructor
    · rintro ⟨U,hU,h⟩
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      exact .step (ih.mp hU) (mem_words.mp ha)
    intro h
    cases h with | @step _ U a hU ha =>
      exact ⟨U,ih.mpr hU,mem_image.mpr ⟨a,mem_words.mpr ha,rfl⟩⟩

theorem reach_bound (n k : ℕ) : (reach n k).card ≤ 2^((n+1)^2 * (2^k-1)) := by
  induction k with
  | zero => simp [reach]
  | succ k ih =>
    rw [reach]
    apply (card_biUnion_le_card_mul _ _ (2^((n+1)^2*2^k))
      (fun _ hu => card_image_le.trans (pool_bound (reachable.mp hu)))).trans
    apply (Nat.mul_le_mul_right _ ih).trans
    rw [← pow_add,← Nat.left_distrib,show 2^k-1+2^k = 2^(k+1)-1 by
      rw [pow_succ]; have := Nat.two_pow_pos k; omega]

private theorem pad (h : waist_tri f ≤ k) : Fits .tri f k := by
  induction h with
  | refl => exact waist_spec _ _
  | step _ ih =>
    obtain ⟨U,hU,hf⟩ := ih
    exact ⟨_,hU.step (a := 0) (zero_mem _),refine_flat le_sup_left hf⟩

def small (n k : ℕ) := univ.filter fun f : Signal n => waist_tri f ≤ k

theorem triangular_count (n k : ℕ) :
    (small n k).card ≤ 2^((n+1)^2 * (2^(k+1)-1)) := by
  have sub : small n k ⊆ (reach n k).biUnion pool := by
    intro f hf
    obtain ⟨V,hv,h⟩ := pad (mem_filter.mp hf).2
    exact mem_biUnion.mpr ⟨_,reachable.mpr hv,mem_words.mpr h⟩
  apply (card_le_card sub).trans
  apply (card_biUnion_le_card_mul _ _ (2^((n+1)^2 * 2^k))
    (fun _ hu => pool_bound (reachable.mp hu))).trans
  apply (Nat.mul_le_mul_right _ (reach_bound n k)).trans
  rw [← pow_add,← Nat.left_distrib,show 2^k-1+2^k = 2^(k+1)-1 by
    rw [pow_succ]; have := Nat.two_pow_pos k; omega]

theorem random_tail (n k b : ℕ) (h : (n+1)^2*(2^(k+1)-1)+b ≤ 2^n) :
    (small n k).card * 2^b ≤ Fintype.card (Signal n) := by
  apply (Nat.mul_le_mul_right _ (triangular_count n k)).trans
  rw [← pow_add,show Fintype.card (Signal n) = 2^(2^n) by simp [Signal,Word,Cube,B,ZMod.card]]
  exact Nat.pow_le_pow_right (by decide) h

end RhoFloor.Track80.Counting
