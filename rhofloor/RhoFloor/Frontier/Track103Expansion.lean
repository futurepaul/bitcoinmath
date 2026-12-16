module
public import RhoFloor.Frontier.Track103Coarea
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section
noncomputable section
namespace RhoFloor.Track103
open Finset Real Filter Topology

abbrev Draw (V : Type) := Fin 16 → Equiv.Perm V

def hits {V : Type} [Fintype V] [DecidableEq V] (s : Finset V) (r : Finset (Fin 16 × V)) :
    Finset (Draw V) := univ.filter fun σ => ∀ a ∈ r, σ a.1 a.2 ∈ s

-- Exchange the image of the new request with any vertex, recording
-- the old image. This counts hits without replacement in each row.
theorem next_hit {V : Type} [Fintype V] [DecidableEq V]
    (s : Finset V) (r : Finset (Fin 16 × V)) (i : Fin 16) (v : V) (fresh : (i,v) ∉ r) :
    (hits s (insert (i,v) r)).card * Fintype.card V ≤ (hits s r).card * s.card := by
  let swap (σ : Draw V) (x y : V) := fun j => if j = i then Equiv.swap x y * σ j else σ j
  let send := fun a : Draw V × V => (swap a.1 (a.1 i v) a.2, a.1 i v)
  let undo := fun a : Draw V × V => (swap a.1 a.2 (a.1 i v), a.1 i v)
  have inv : Function.LeftInverse undo send := by
    rintro ⟨σ,y⟩
    have e : swap σ (σ i v) y i v = y := by simp [swap]
    change (swap (swap σ (σ i v) y) (σ i v) (swap σ (σ i v) y i v),swap σ (σ i v) y i v) = _
    rw [e]
    refine Prod.ext (funext fun j => ?_) rfl
    by_cases h : j = i
    · simp [h,swap,← mul_assoc]
    simp [h,swap]
  rw [← card_univ,← card_product,← card_product]
  apply card_le_card_of_injOn send _ inv.injective.injOn
  rintro ⟨σ,y⟩ h
  obtain ⟨hσ,_⟩ := mem_product.mp h
  have all := (mem_filter.mp hσ).2
  refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,all _ (mem_insert_self ..)⟩
  rintro ⟨j,x⟩ hx
  have old : σ j x ∈ s := all _ (mem_insert_of_mem hx)
  change swap σ (σ i v) y j x ∈ s
  by_cases h : j = i
  · subst j
    have ne : σ i x ≠ σ i v := fun h => fresh (σ i |>.injective h ▸ hx)
    simp [swap,Equiv.swap_apply_def,ne]
    split
    · exact all _ (mem_insert_self ..)
    exact old
  simpa [swap,h] using old

theorem hit_count {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    (s : Finset V) (r : Finset (Fin 16 × V)) :
    ((hits s r).card : ℝ) ≤ Fintype.card (Draw V) * ((s.card:ℝ)/Fintype.card V)^r.card := by
  have hn : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  induction r using Finset.induction_on with
  | empty => simp [hits]
  | @insert a r ha ih =>
    have e : ((hits s (insert a r)).card : ℝ) * Fintype.card V ≤ (hits s r).card * (s.card:ℝ) := by
      exact_mod_cast next_hit s r a.1 a.2 ha
    rw [card_insert_of_notMem ha,pow_succ,← mul_assoc,mul_div_assoc',le_div_iff₀ hn]
    exact e.trans (mul_le_mul_of_nonneg_right ih (by positivity))

theorem choose_estimate (n k : ℕ) (hk : 0 < k) : (n.choose k : ℝ) ≤ (3*n/(k:ℝ))^k := by
  have h := Real.pow_div_factorial_le_exp (k:ℝ) (by positivity) k
  have t : Real.exp k ≤ (3:ℝ)^k := by
    simpa [Real.exp_nat_mul] using pow_le_pow_left₀ (Real.exp_pos 1).le
      (show Real.exp 1 ≤ 3 by linarith [Real.exp_one_lt_d9]) k
  apply (Nat.choose_le_pow_div k n).trans
  have kp : 0 < (k:ℝ) := by positivity
  calc
    _ = ((k:ℝ)^k / k.factorial) * ((n:ℝ)/k)^k := by rw [div_pow]; field_simp
    _ ≤ 3^k * ((n:ℝ)/k)^k := mul_le_mul_of_nonneg_right (h.trans t) (by positivity)
    _ = _ := by rw [← mul_pow,mul_div_assoc']

theorem union_estimate (n k : ℕ) (hk : 0 < k) (small : 2*k ≤ n) :
    (n.choose k : ℝ) * ((16*k).choose k : ℝ) * ((k:ℝ)/n)^(15*k) ≤ (1/4:ℝ)^k := by
  have h : 2*(k:ℝ) ≤ n := by exact_mod_cast small
  have kp : 0 < (k:ℝ) := by positivity
  have np : 0 < (n:ℝ) := by linarith
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul (choose_estimate n k hk) (choose_estimate (16*k) k hk) (by positivity)
      (by positivity)) (by positivity : 0 ≤ ((k:ℝ)/n)^(15*k))).trans
  rw [pow_mul,← mul_pow,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  push_cast
  have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ (k:ℝ)/n)
    (show (k:ℝ)/n ≤ 1/2 by rw [div_le_iff₀ np]; linarith) 14
  rw [show 3*(n:ℝ)/k * (3*(16*k)/k) * ((k:ℝ)/n)^15 = 144 * ((k:ℝ)/n)^14 by field_simp; ring]
  linarith

def exceptions {V : Type} [Fintype V] [DecidableEq V] (s : Finset V) : Finset (Draw V) :=
  let slots := (univ : Finset (Fin 16)) ×ˢ s
  (slots.powersetCard s.card).biUnion fun t => hits s (slots \ t)

theorem exceptions_count {V : Type} [Fintype V] [Nonempty V] [DecidableEq V] (s : Finset V) :
    ((exceptions s).card : ℝ) ≤ (16*s.card).choose s.card *
      (Fintype.card (Draw V) * ((s.card:ℝ)/Fintype.card V)^(15*s.card)) := by
  let slots := (univ : Finset (Fin 16)) ×ˢ s
  have n : slots.card = 16*s.card := by simp [slots]
  unfold exceptions
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum,← n,← card_powersetCard,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro t ht
  obtain ⟨sub,eq⟩ := mem_powersetCard.mp ht
  have h := hit_count s (slots \ t)
  rwa [card_sdiff_of_subset sub,n,eq,show 16*s.card-s.card = 15*s.card by omega] at h

theorem expansion_exists (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] :
    ∃ σ : Draw V, Expands σ := by
  let n := Fintype.card V
  let M : ℝ := Fintype.card (Draw V)
  let bad := fun k => (univ.powersetCard k).biUnion (exceptions (V := V))
  have size (k : ℕ) (hk : k ∈ Ico 1 (n/2+1)) : ((bad k).card:ℝ) ≤ M * (1/4:ℝ)^k := by
    obtain ⟨lo,hi⟩ := mem_Ico.mp hk
    have a := union_estimate n k lo (by omega)
    apply (Nat.cast_le.mpr card_biUnion_le).trans
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ _s ∈ (univ : Finset V).powersetCard k,
          ((16*k).choose k:ℝ) * (M * ((k:ℝ)/n)^(15*k)) := by
        apply sum_le_sum
        intro s hs
        simpa only [(mem_powersetCard.mp hs).2] using exceptions_count s
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,card_powersetCard,card_univ]
        unfold n at *
        linarith only [mul_le_mul_of_nonneg_left a (by unfold M; positivity : 0 ≤ M)]
  have pos : 0 < M := by unfold M; exact_mod_cast Fintype.card_pos
  have total : ((∑ k ∈ Ico 1 (n/2+1), (bad k).card : ℕ) : ℝ) < M := by
    rw [Nat.cast_sum]
    apply (sum_le_sum size).trans_lt
    rw [← mul_sum]
    apply mul_lt_of_lt_one_right pos
    rw [sum_Ico_eq_sub _ (by omega),geom_sum_eq (by norm_num : (1/4:ℝ) ≠ 1),sum_range_one]
    rw [pow_zero,show (1/4:ℝ)-1 = -(3/4) by norm_num]
    linarith [show 0 < (1/4:ℝ)^(n/2+1) by positivity]
  have smaller : ((Ico 1 (n/2+1)).biUnion bad).card < (univ : Finset (Draw V)).card := by
    rw [card_univ]
    exact card_biUnion_le.trans_lt (by unfold M at total; exact_mod_cast total)
  obtain ⟨σ,_,good⟩ := exists_mem_notMem_of_card_lt_card smaller
  refine ⟨σ,fun s hs => ?_⟩
  let slots := (univ : Finset (Fin 16)) ×ˢ s
  let miss := slots.filter fun a => σ a.1 a.2 ∉ s
  have e : (miss.card:ℝ) = ∑ i, ∑ v, if v ∈ s ∧ σ i v ∉ s then (1:ℝ) else 0 := by
    unfold miss slots
    rw [← sum_boole,sum_product]
    simp [ite_and]
  rw [← e,Nat.cast_le]
  by_contra! fail
  have len : slots.card = 16*s.card := by simp [slots]
  obtain ⟨t,sub,incl,eq⟩ := exists_subsuperset_card_eq (show miss ⊆ slots from filter_subset _ _)
    fail.le (by omega)
  apply good
  refine mem_biUnion.mpr ⟨s.card,mem_Ico.mpr ⟨by omega,by unfold n; omega⟩,mem_biUnion.mpr
    ⟨s,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,mem_biUnion.mpr
      ⟨t,mem_powersetCard.mpr ⟨incl,eq⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩⟩⟩
  intro a ha
  obtain ⟨p,q⟩ := mem_sdiff.mp ha
  exact by_contra fun h => q (sub (mem_filter.mpr ⟨p,h⟩))

end RhoFloor.Track103
