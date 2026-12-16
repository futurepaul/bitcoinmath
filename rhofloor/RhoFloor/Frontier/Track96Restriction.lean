module

public import RhoFloor.Frontier.Track96Centroid

@[expose] public section
namespace RhoFloor.Track96

open Finset Track73
variable {I D X : Type} [Fintype I] [DecidableEq I]

private theorem initial_set (w : I → ℕ) (r : ℕ) (hr : r ≤ Fintype.card I) :
    ∃ s : Finset I, s.card = r ∧ ∀ i ∈ s, ∀ j ∉ s, w i ≤ w j := by
  induction r with
  | zero => exact ⟨∅,by simp⟩
  | succ r ih =>
    obtain ⟨s,hs,h⟩ := ih (by omega)
    have ne : (univ \ s).Nonempty := sdiff_nonempty.mpr (fun sub => by
      have := card_le_card sub
      rw [card_univ] at this
      omega)
    obtain ⟨i,hi,hm⟩ := exists_min_image _ w ne
    have hi' := (mem_sdiff.mp hi).2
    refine ⟨insert i s,by rw [card_insert_of_notMem hi',hs],?_⟩
    intro a ha b hb
    simp only [mem_insert,not_or] at ha hb
    rcases ha with rfl|ha
    · exact hm b (mem_sdiff.mpr ⟨mem_univ _,hb.2⟩)
    exact h a ha b hb.2

theorem least_frequent (w : I → ℕ) (r : ℕ) (hr : r ≤ Fintype.card I) :
    ∃ s : Finset I, s.card = r ∧ (∑ i ∈ s, w i)*Fintype.card I ≤ (∑ i, w i)*r := by
  obtain ⟨s,hs,h⟩ := initial_set w r hr
  let t := univ \ s
  have he : (∑ i ∈ s, w i)*t.card ≤ (∑ i ∈ t, w i)*s.card := by
    rw [sum_mul,mul_comm (∑ i ∈ t, w i),← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    rw [mul_comm,← smul_eq_mul,← sum_const]
    exact sum_le_sum (fun j hj => h i hi j (mem_sdiff.mp hj).2)
  refine ⟨s,hs,?_⟩
  rw [← hs,← card_univ,← card_sdiff_add_card_eq_card (subset_univ s),
    ← sum_sdiff (f := w) (subset_univ s),mul_add,add_mul]
  exact Nat.add_le_add_right he _

def Family (n : ℕ) (A : D → X → Bool) :=
  (n = 0 → ∀ d, ∃ b, ∀ x, A d x = b) ∧
  (0 < n → ∃ S : Finset (X → Bool), S.card ≤ 2^(4*n-2) ∧
    ∀ d (k : Bool → Bool), (fun x => k (A d x)) ∈ S)

private theorem merge {m n : ℕ} {A B : D → X → Bool} (ha : Family m A)
    (hb : Family n B) (g : Bool → Bool → Bool) :
    Family (m+n) (fun d x => g (A d x) (B d x)) := by
  classical
  constructor
  · intro h d
    obtain ⟨a,ea⟩ := ha.1 (by omega) d
    obtain ⟨b,eb⟩ := hb.1 (by omega) d
    exact ⟨g a b,by simp [ea,eb]⟩
  intro h
  by_cases hm : m = 0
  · obtain ⟨S,hs,hS⟩ := hb.2 (by omega)
    refine ⟨S,by simpa [hm],fun d k => ?_⟩
    obtain ⟨a,ea⟩ := ha.1 hm d
    simpa only [ea] using hS d (fun b => k (g a b))
  by_cases hn : n = 0
  · obtain ⟨S,hs,hS⟩ := ha.2 (by omega)
    refine ⟨S,by simpa [hn],fun d k => ?_⟩
    obtain ⟨b,eb⟩ := hb.1 hn d
    simpa only [eb] using hS d (fun a => k (g a b))
  obtain ⟨S,hs,hS⟩ := ha.2 (by omega)
  obtain ⟨T,ht,hT⟩ := hb.2 (by omega)
  let P := (univ : Finset (Bool → Bool)) ×ˢ S ×ˢ T
  refine ⟨P.image (fun p x => p.1 (g (p.2.1 x) (p.2.2 x))),?_,fun d k => ?_⟩
  · apply card_image_le.trans
    simp only [P,card_product,card_univ,Fintype.card_fun,Fintype.card_bool]
    rw [show 4*(m+n)-2 = 2+((4*m-2)+(4*n-2)) by omega,pow_add,pow_add]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hs ht)
  exact mem_image.mpr ⟨(k,A d,B d),mem_product.mpr ⟨mem_univ _,
    mem_product.mpr ⟨hS d id,hT d id⟩⟩,rfl⟩

variable {w : I → ℕ} {F : Eval I D}

omit [Fintype I] in
theorem contracted (h : Formula w F) (s : Finset I) (ρ : D → X → I → Bool)
    (live : ∀ i ∈ s, ∃ f : X → Bool, ∀ d x, ρ d x i = f x)
    (fixed : ∀ i ∉ s, ∀ d, ∃ b, ∀ x, ρ d x i = b) :
    Family (∑ i ∈ s, w i) (fun d x => F d (ρ d x)) := by
  classical
  refine h (fun u A => Family (∑ i ∈ s, u i) (fun d x => A d (ρ d x))) ?_ ?_ ?_
  · intro i
    by_cases hi : i ∈ s
    · obtain ⟨f,hf⟩ := live i hi
      simp only [Pi.single_apply,sum_ite_eq',hi,ite_true]
      refine ⟨by simp,fun _ => ⟨univ.image (fun k : Bool → Bool => k ∘ f),?_,?_⟩⟩
      · exact card_image_le.trans (by simp)
      exact fun d k => mem_image.mpr ⟨k,mem_univ _,by simp [hf,Function.comp_def]⟩
    simp [Pi.single_apply,hi,Family,fixed i hi]
  · intro c
    exact ⟨fun _ d => ⟨c d,fun _ => rfl⟩,by simp⟩
  intro u v A B g ha hb
  simp only [Pi.add_apply,sum_add_distrib]
  exact merge ha hb g

omit [Fintype I] in
theorem restriction_words (h : Formula w F) (s : Finset I) (ρ : D → X → I → Bool)
    (live : ∀ i ∈ s, ∃ f : X → Bool, ∀ d x, ρ d x i = f x)
    (fixed : ∀ i ∉ s, ∀ d, ∃ b, ∀ x, ρ d x i = b) :
    ∃ S : Finset (X → Bool), S.card ≤ 2^(4*(∑ i ∈ s, w i)+1) ∧
      ∀ d, (fun x => F d (ρ d x)) ∈ S := by
  classical
  have ha := contracted h s ρ live fixed
  rcases Nat.eq_zero_or_pos (∑ i ∈ s, w i) with hn|hn
  · refine ⟨univ.image (fun b : Bool => fun _ : X => b),card_image_le.trans (by simp [hn]),fun d => ?_⟩
    obtain ⟨b,hb⟩ := ha.1 hn d
    exact mem_image.mpr ⟨b,mem_univ _,(funext hb).symm⟩
  obtain ⟨S,hS,hs⟩ := ha.2 hn
  exact ⟨S,hS.trans (Nat.pow_le_pow_right (by decide) (by omega)),fun d => hs d id⟩

omit [DecidableEq I] [Fintype I] in
theorem small_hole [Fintype X] (A : D → X → Bool) (S : Finset (X → Bool))
    (hs : S.card < 2^Fintype.card X) (h : ∀ d, A d ∈ S) : Avoid A := by
  classical
  obtain ⟨y,hy⟩ := sdiff_nonempty.mpr (show ¬ univ ⊆ S from fun sub => hs.not_ge
    (by simpa [Fintype.card_fun] using card_le_card sub))
  exact ⟨y,fun d e => (mem_sdiff.mp hy).2 (e ▸ h d)⟩

theorem direct_restriction (h : Formula w F) [Nonempty I] (r : ℕ)
    (hr : r ≤ Fintype.card I)
    (hb : 4*(∑ i, w i)*r+Fintype.card I < 2^r*Fintype.card I) : Avoid F := by
  obtain ⟨s,hs,hw⟩ := least_frequent w r hr
  let X := ↥s → Bool
  let ρ := fun (x : X) (i : I) => if hi : i ∈ s then x ⟨i,hi⟩ else false
  obtain ⟨S,hS,hm⟩ := restriction_words h s (fun _ => ρ)
    (fun i hi => ⟨fun x => x ⟨i,hi⟩,by simp [ρ,hi]⟩)
    (fun i hi _ => ⟨false,by simp [ρ,hi]⟩)
  have hk : 4*(∑ i ∈ s, w i)+1 < Fintype.card X := by
    simp only [X,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,hs]
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (Fintype.card I))
    linarith only [hw,hb]
  obtain ⟨y,hy⟩ := small_hole _ S (hS.trans_lt (pow_lt_pow_right₀ (by decide) hk)) hm
  exact ⟨fun x => y (fun i => x i),fun d e => hy d (by
    funext x
    have k := congrFun e (ρ x)
    simpa [ρ] using k)⟩


theorem logarithmic_cut (h : Formula w F) [Nonempty I] (c C : ℕ)
    (hc : 8*c+2 < 2^C)
    (hC : C ≤ Nat.clog 2 (Fintype.card I))
    (hr : Nat.clog 2 (Fintype.card I)+C ≤ Fintype.card I)
    (hp : (∑ i, w i)*Nat.clog 2 (Fintype.card I) ≤ c*(Fintype.card I)^2) : Avoid F := by
  apply direct_restriction h _ hr
  let n := Fintype.card I
  have hn : 0 < n := Fintype.card_pos
  have hn' : n ≤ n^2 := by nlinarith
  rw [pow_add]
  have h₁ := Nat.mul_le_mul_right (2^C*n) (Nat.le_pow_clog (by decide : 1 < 2) n)
  have h₂ := Nat.mul_lt_mul_of_pos_right hc (show 0 < n^2 by positivity)
  have h₃ := Nat.mul_le_mul_left (∑ i, w i) hC
  unfold n at *
  linarith only [hn',hp,h₁,h₂,h₃]

omit [Fintype I] in
theorem subfunction_floor [Fintype X] (h : Formula w F) (s : Finset I) (ρ : D → X → I → Bool)
    (live : ∀ i ∈ s, ∃ f : X → Bool, ∀ d x, ρ d x i = f x)
    (fixed : ∀ i ∉ s, ∀ d, ∃ b, ∀ x, ρ d x i = b)
    (onto : ∀ y : X → Bool, ∃ d, ∀ x, F d (ρ d x) = y x) :
    Fintype.card X ≤ 4*(∑ i ∈ s, w i)+1 := by
  obtain ⟨S,hS,hm⟩ := restriction_words h s ρ live fixed
  by_contra! hn
  obtain ⟨y,hy⟩ := small_hole _ S (hS.trans_lt (pow_lt_pow_right₀ (by decide) hn)) hm
  obtain ⟨d,hd⟩ := onto y
  exact hy d (funext hd)

theorem block_floor {B : Type} [Fintype B] [Fintype X] (h : Formula w F)
    (s : B → Finset I) (dis : (Set.univ : Set B).PairwiseDisjoint s)
    (ρ : B → D → X → I → Bool)
    (live : ∀ j i, i ∈ s j → ∃ f : X → Bool, ∀ d x, ρ j d x i = f x)
    (fixed : ∀ j i, i ∉ s j → ∀ d, ∃ b, ∀ x, ρ j d x i = b)
    (onto : ∀ j (y : X → Bool), ∃ d, ∀ x, F d (ρ j d x) = y x) :
    Fintype.card B * (Fintype.card X - 1) ≤ 4*(∑ i, w i) := by
  have le (j) : Fintype.card X-1 ≤ 4*(∑ i ∈ s j, w i) := by
    have := subfunction_floor h (s j) (ρ j) (live j) (fixed j) (onto j)
    omega
  have ht := sum_le_sum (s := univ) (fun j _ => le j)
  rw [sum_const,card_univ,smul_eq_mul,← mul_sum,← sum_biUnion (by simpa using dis)] at ht
  exact ht.trans (Nat.mul_le_mul_left 4 (sum_le_sum_of_subset (subset_univ _)))

/-- One selector bit per block and one address bit per truth-table entry. -/
abbrev Address (B A : Type) := (B × A) ⊕ B ⊕ (A → Bool)

def lookup {B A : Type} [Fintype B] (x : Address B A → Bool) :=
  decide (∃ j, x (.inr (.inl j)) = true ∧ x (.inr (.inr (fun i => x (.inl (j,i))))) = true)

theorem addressed {B A : Type} [Fintype B] [Fintype A] [DecidableEq B] [DecidableEq A]
    (w : Address B A → ℕ)
    (h : Formula w (fun (_ : (A → Bool) → Bool) => lookup)) :
    Fintype.card B * (2^Fintype.card A-1) ≤ 4*(∑ i, w i) := by
  let s (j : B) := univ.image (fun i : A => (Sum.inl (j,i) : Address B A))
  let ρ (j : B) (d : (A → Bool) → Bool) (x : A → Bool) : Address B A → Bool :=
    Sum.elim (fun p => if p.1 = j then x p.2 else false) (Sum.elim (fun k => decide (k=j)) d)
  have hd : (Set.univ : Set B).PairwiseDisjoint s := by
    intro j _ k _ hj
    rw [Function.onFun,disjoint_left]
    intro i hi hk
    simp [s] at hi hk
    obtain ⟨a,rfl⟩ := hi
    simp [hj.symm] at hk
  rw [← Fintype.card_bool,← Fintype.card_fun]
  refine block_floor h s hd ρ ?_ ?_ ?_
  · intro j i hi
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    exact ⟨fun x => x a,by simp [ρ]⟩
  · rintro j (⟨k,i⟩|i) hi d
    · have ne : k ≠ j := by rintro rfl; exact hi (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
      exact ⟨false,by simp [ρ,ne]⟩
    exact ⟨ρ j d (fun _ => false) (.inr i),fun _ => rfl⟩
  exact fun j y => ⟨y,by intro x; simp [lookup,ρ]⟩
