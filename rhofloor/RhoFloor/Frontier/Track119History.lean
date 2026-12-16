module
public import RhoFloor.Frontier.Track119Rates

@[expose] public section
namespace RhoFloor.Track119
open Finset Module Track105 Track114 Track115
open scoped Classical
noncomputable section

open Filter

def charge (s f u b : ℝ) := u+(1-ε₀)*(s-u)+ν₀*f-save₀*b

def price (s : ℝ) (f u b : ℕ) := (2:ℝ)^min (high s f u) (charge s f u b)

theorem visibility {I V : Type} [Fintype I] [AddCommGroup V] [Module Bit V]
    (active : Finset I) (left right : I → V) (seen : I → Submodule Bit V)
    (final : Submodule Bit V) (grows : ∀ i, seen i ≤ final)
    (s f u : ℝ) :
    let early := active.filter (fun i => left i ∈ seen i ∧ right i ∈ seen i)
    let lateSet := active.filter (fun i => left i ∈ final ∧ right i ∈ final)
    early ⊆ lateSet ∧ charge s f u lateSet.card ≤ charge s f u early.card ∧
    min (high s f u) (charge s f u lateSet.card) ≤ min (high s f u) (charge s f u early.card) := by
  intro early lateSet
  have sub : early ⊆ lateSet := by
    intro i hi
    obtain ⟨a,b,c⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨a,grows i b,grows i c⟩
  have mono : charge s f u lateSet.card ≤ charge s f u early.card := by
    have h : (early.card:ℝ) ≤ lateSet.card := by exact_mod_cast card_le_card sub
    unfold charge save₀ ε₀
    linarith
  exact ⟨sub,mono,min_le_min_left _ mono⟩

theorem either_route {X : Type} (S : Finset X) (truth fixed reverse : X → ℤ)
    (select : X → Bool) (h : ∀ x ∈ S, fixed x = truth x) (l : ∀ x ∈ S, reverse x = truth x) :
    (∑ x ∈ S, if select x then fixed x else reverse x) = ∑ x ∈ S, truth x := by
  exact sum_congr rfl fun x hx => by rw [h x hx,l x hx,ite_self]

theorem bills_nonnegative (s f u b : ℕ) (dim : f+u ≤ s) (rows : b+u ≤ s) :
    0 ≤ min (high s f u) (charge s f u b) := by
  have d : (f:ℝ)+u ≤ s := by exact_mod_cast dim
  have r : (b:ℝ)+u ≤ s := by exact_mod_cast rows
  unfold high charge delta save₀ ε₀ ν₀
  rw [le_min_iff]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) u,Nat.cast_nonneg (α := ℝ) b,
    Nat.cast_nonneg (α := ℝ) f]

def potential (s : ℝ) (f u b : ℕ) := (2:ℝ)^(γ₀*s)*(B₀/2)^f*Z₀^u*T₀^b

theorem leaf_budget (s : ℝ) (f u b : ℕ) : price s f u b ≤ potential s f u b := by
  unfold price potential B₀ Z₀ T₀
  rw [show (2:ℝ)^((1+ν₀)*μ₀)/2 = 2^((1+ν₀)*μ₀-1) by
    rw [Real.rpow_sub (by norm_num),Real.rpow_one]]
  simp only [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have a := min_le_left (high s f u) (charge s f u b)
  have c := min_le_right (high s f u) (charge s f u b)
  unfold γ₀ high charge μ₀ at *
  linarith

theorem all_histories (s : ℕ) (tree : HistoryTree) :
    total (price s) tree 0 0 0 ≤ (2:ℝ)^(999699348429/10^12*(s:ℝ)) := by
  have bp : 0 < B₀ := by unfold B₀; positivity
  have zp : 0 < Z₀ := by unfold Z₀; positivity
  have tp : 0 < T₀ := by unfold T₀; positivity
  have pos (f u b) : 0 ≤ potential s f u b := by unfold potential; positivity
  have h (f u b) : total (price s) tree f u b ≤ potential s f u b := by
    induction tree generalizing f u b with
    | leaf => exact leaf_budget ..
    | known _ ih => exact ih ..
    | idle _ ih =>
      apply (ih f (u+1) b).trans
      convert mul_le_of_le_one_right (pos f u b) contraction.1.le using 1
      unfold potential
      ring
    | one _ _ ia ib =>
      apply (add_le_add (ia (f+1) u b) (ib (f+1) (u+1) b)).trans
      convert mul_le_of_le_one_right (pos f u b) contraction.2.1.le using 1
      unfold potential
      ring
    | two _ _ _ ia ib ic =>
      apply (add_le_add (add_le_add (ia (f+1) u b) (ib (f+2) u (b+1))) (ic (f+2) (u+1) b)).trans
      convert mul_le_of_le_one_right (pos f u b) contraction.2.2.le using 1
      unfold potential
      ring
  simpa only [potential,pow_zero,mul_one,rate_identity.1] using h 0 0 0

theorem affine_case : total (price 0) .leaf 0 0 0 = 1 := by simp [total,price,high,charge]

def fastEnough (c : ℝ) := ∃ δ : ℝ, 0 < δ ∧ ∀ n s : ℕ, s ≤ ⌊c*n⌋₊ →
  max (23210*(s:ℝ)/28371) (γ₀*s) ≤ (1-δ)*n

theorem clock_gap (c : ℝ) (hc : 0 ≤ c) (cutoff : c < 10^12/999699348429) : fastEnough c := by
  refine ⟨1-γ₀*c,by rw [rate_identity.1]; linarith,fun n s h => ?_⟩
  have v := (show (s:ℝ) ≤ ⌊c*n⌋₊ by exact_mod_cast h).trans (Nat.floor_le (by positivity))
  rw [max_le_iff,rate_identity.1]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) s]

theorem williams_transfer (C : ℕ → Type) (size : ∀ n, C n → ℕ)
    (eval : ∀ n, C n → Cube n → Bit) (ENP : Set Language) (W : Language)
    (canonical : W ∈ ENP) (N : ℕ → ℕ) (pad : Tendsto N atTop atTop)
    (yes : ℕ → Prop) (score : ∀ m, (Cube (N m) → Bit) → ℝ)
    (gap : ∀ᶠ m in atTop, (yes m → score m (W (N m)) = 0) ∧
      (¬yes m → ∀ word, 1/2 ≤ score m word))
    (fast : Set (ℕ → Prop))
    (simulation : ∀ q : ℚ, 0 ≤ q → fastEnough q → accepts C size eval N score q ∈ fast)
    (hierarchy : ∀ L ∈ fast, ¬ ∀ᶠ m in atTop, yes m ↔ L m)
    (c : ℝ) (nonneg : 0 ≤ c) (cutoff : c < 10^12/999699348429) :
    ¬ ENP ⊆ {V | MCAt C size eval c V} := by
  intro inclusion
  obtain ⟨q,lo,hi⟩ := exists_rat_btwn cutoff
  have qpos := nonneg.trans lo.le
  apply hierarchy _ (simulation q (by exact_mod_cast qpos) (clock_gap q qpos hi))
  have h : MCAt C size eval c W := inclusion canonical
  filter_upwards [pad.eventually h,gap] with m short sound
  constructor
  · intro y
    obtain ⟨d,b,r⟩ := short
    refine ⟨d,b.trans (Nat.floor_mono (mul_le_mul_of_nonneg_right lo.le (by positivity))),?_⟩
    rw [r,sound.1 y]
    norm_num
  rintro ⟨d,_,pass⟩
  by_contra no
  linarith [sound.2 no (eval (N m) d)]

end
end RhoFloor.Track119
