module
public import RhoFloor.Frontier.Track111Storage

@[expose] public section
noncomputable section
namespace RhoFloor.Track111
open Finset Real Filter

/-- Overlay an entire previously unused slab in a partial oracle. -/
theorem store_fresh {X J A : Type} (q : X → Option Bool)
    (addr : J × A → X) (inj : Function.Injective addr) (clean : ∀ z, q (addr z) = none)
    (answer : J → A → Bool) :
    ∃ p, refines q p ∧ (∀ i, i ∉ Set.range addr → p i = q i) ∧
      ∀ a, agrees p a → ∀ j x, a (addr (j,x)) = answer j x := by
  classical
  let p := fun i => if h : i ∈ Set.range addr then
    some (answer h.choose.1 h.choose.2) else q i
  refine ⟨p,?_,fun i hi => by simp only [p,dite_eq_right hi],?_⟩
  · intro i b e
    have h : i ∉ Set.range addr := by
      rintro ⟨z,rfl⟩
      simp [clean] at e
    simpa only [p,dite_eq_right h] using e
  intro a ha j x
  apply ha
  have h : addr (j,x) ∈ Set.range addr := ⟨_,rfl⟩
  unfold p
  rw [dite_eq_left h,inj h.choose_spec]

/-- A dependent infinite sequence of finite extensions.
The invariant may include all still-unpaid constraints on future lengths. -/
theorem infinite_stages {X : Type} (ok : ℕ → (X → Option Bool) → Prop)
    (goal : ℕ → (X → Bool) → Prop) (initial : ∃ p, ok 0 p)
    (step : ∀ n p, ok n p → ∃ q, ok (n+1) q ∧ refines p q ∧ ∀ a, agrees q a → goal n a) :
    ∃ a, ∀ n, goal n a := by
  classical
  let State := fun n => {p // ok n p}
  choose next spec using fun n (p : State n) => step n p.val p.property
  let seq : ∀ n, State n := Nat.rec (motive := State)
    ⟨initial.choose,initial.choose_spec⟩ (fun n p => ⟨next n p,(spec n p).1⟩)
  obtain ⟨a,h⟩ := final_oracle (fun n => (seq n).val) (fun n => (spec n (seq n)).2.1)
  exact ⟨a,fun n => (spec n (seq n)).2.2 a (h (n+1))⟩

/-- The forcing interface supplies decisions, their cost invariant, and
the touched prefixes. Prefix choice comes strictly after this interface. -/
theorem simultaneous_storage {X : Type} (P J A : ℕ → Type)
    [∀ n, Fintype (P n)] [∀ n, Fintype (J n)] [∀ n, DecidableEq (P n)]
    (addr : ∀ n, P n × A n → X) (inj : ∀ n, Function.Injective (addr n))
    (T : ∀ n, (X → Bool) → J n → A n → Bool)
    (ok ready : ℕ → (X → Option Bool) → Prop)
    (initial : ∃ p, ok 0 p)
    (force : ∀ n p, ok n p → ∃ q v, ∃ used : Finset (P n), refines p q ∧ ready n q ∧
      used.card + Fintype.card (J n) ≤ Fintype.card (P n) ∧
      (∀ i ∉ used, ∀ x, q (addr n (i,x)) = none) ∧ (∀ a, agrees q a → T n a = v))
    (advance : ∀ n q p, ready n q → refines q p →
      (∀ i, i ∉ Set.range (addr n) → p i = q i) → ok (n+1) p) :
    ∃ a : X → Bool, ∀ n, ∃ slot : J n ↪ P n, ∀ j x, a (addr n (slot j,x)) = T n a j x := by
  apply infinite_stages ok _ initial
  intro n p hp
  obtain ⟨q,v,u,hq,r,b,clean,decisions⟩ := force n p hp
  obtain ⟨slot,free⟩ := fresh_prefixes (J := J n) u b
  let pack := fun z : J n × A n => addr n (slot z.1,z.2)
  have one : Function.Injective pack := by
    intro a b e
    have d := inj n e
    exact Prod.ext (slot.injective (congrArg Prod.fst d)) (congrArg (fun z : P n × A n => z.2) d)
  obtain ⟨p',e,d,h⟩ := store_fresh q pack one (fun z => clean _ (free z.1) _) v
  refine ⟨p',advance n q p' r e (fun i hi => d i ?_),fun i c hc => e i c (hq i c hc),?_⟩
  · rintro ⟨z,rfl⟩
    exact hi ⟨_,rfl⟩
  intro a ha
  refine ⟨slot,?_⟩
  rw [decisions a (fun i c hc => ha i c (e i c hc))]
  exact h a ha

theorem all_clocks_schedule (s : ℕ → ℕ) (growth : Superlinear s) :
    ∃ r j : ℕ → ℕ, (∀ n, r n ≤ s n) ∧ (∀ᶠ n in atTop, r n < r (n+1)) ∧
      Tendsto j atTop atTop ∧ ∀ᶠ n in atTop, n^2*2^(n+j n*n)+n < 2^(r n-n) := by
  obtain ⟨r,h,b,m⟩ := increasing_cap s growth
  let j := fun n => min n (r n/n-5)
  refine ⟨r,j,b,m,tendsto_atTop.2 (fun k => ?_),?_⟩
  · filter_upwards [h (k+5),eventually_ge_atTop k,eventually_gt_atTop 0] with n hk hn p
    have := (Nat.le_div_iff_mul_le p).mpr hk
    unfold j
    omega
  filter_upwards [h 5,eventually_gt_atTop 0] with n hn p
  apply all_clock_room p
  apply (Nat.le_div_iff_mul_le p).mp
  have := (Nat.le_div_iff_mul_le p).mpr hn
  unfold j
  omega

end RhoFloor.Track111
