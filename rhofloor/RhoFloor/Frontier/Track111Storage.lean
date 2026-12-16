module
public import RhoFloor.Frontier.Track111Recursion

@[expose] public section
noncomputable section
namespace RhoFloor.Track111
open Finset Real Filter

def agrees {X : Type} (p : X → Option Bool) (a : X → Bool) :=
  ∀ i b, p i = some b → a i = b

def refines {X : Type} (p q : X → Option Bool) :=
  ∀ i b, p i = some b → q i = some b

theorem force_query {X W : Type} [DecidableEq X] (p : X → Option Bool)
    (cells : W → Finset X) (accepts : W → (X → Bool) → Prop)
    (locality : ∀ w a b, (∀ i ∈ cells w, a i = b i) → accepts w a → accepts w b)
    (K : ℕ) (writes : ∀ w, (cells w).card ≤ K) :
    ∃ (q : X → Option Bool) (used : Finset X) (ans : Prop),
      refines p q ∧ used.card ≤ K ∧ (∀ i ∉ used, q i = p i) ∧
      ∀ a, agrees q a → ((∃ w, accepts w a) ↔ ans) := by
  classical
  by_cases yes : ∃ a w, agrees p a ∧ accepts w a
  · obtain ⟨a,w,ha,h⟩ := yes
    let q := fun i => if i ∈ cells w then some (a i) else p i
    refine ⟨q,cells w,True,?_,writes w,fun i hi => by simp [q,hi],?_⟩
    · intro i b hb
      simp [q,hb,ha i b hb]
    intro b hb
    exact ⟨fun _ => trivial,fun _ => ⟨w,locality w a b
      (fun i hi => (hb i _ (by simp [q,hi])).symm) h⟩⟩
  refine ⟨p,∅,False,fun _ _ h => h,by simp,fun _ _ => rfl,?_⟩
  exact fun a ha => ⟨fun ⟨w,h⟩ => yes ⟨a,w,ha,h⟩,False.elim⟩

theorem final_oracle {X : Type} (p : ℕ → X → Option Bool)
    (step : ∀ n, refines (p n) (p (n+1))) : ∃ a, ∀ n, agrees (p n) a := by
  classical
  have mono (n m : ℕ) (h : n ≤ m) : refines (p n) (p m) := by
    induction m, h using Nat.le_induction with
    | base => exact fun _ _ e => e
    | succ m _ ih => exact fun i b e => step m i b (ih i b e)
  refine ⟨fun i => decide (∃ n, p n i = some true),?_⟩
  intro n i b e
  cases b with
  | true => exact decide_eq_true ⟨n,e⟩
  | false =>
    apply decide_eq_false
    rintro ⟨m,hm⟩
    have h := mono n (max m n) (le_max_right ..) i _ e
    have h' := mono m (max m n) (le_max_left ..) i _ hm
    simp [h] at h'

theorem fresh_prefixes {P J : Type} [Fintype P] [Fintype J] [DecidableEq P]
    (used : Finset P) (room : used.card + Fintype.card J ≤ Fintype.card P) :
    ∃ slot : J ↪ P, ∀ j, slot j ∉ used := by
  let S := univ \ used
  have h : Fintype.card J ≤ Fintype.card ↥S := by
    rw [Fintype.card_coe,show S = univ \ used from rfl,card_sdiff_of_subset (subset_univ _),
      card_univ]
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
  exact ⟨f.trans (Function.Embedding.subtype _),fun j => (mem_sdiff.mp (f j).property).2⟩

theorem seal_table {P J X : Type} (stale : P → X → Option Bool)
    (slot : J ↪ P) (clean : ∀ j x, stale (slot j) x = none) (value : J → X → Bool) :
    ∃ a : P → X → Bool, (∀ p, agrees (stale p) (a p)) ∧ ∀ j, a (slot j) = value j := by
  classical
  let a := fun p x => if h : ∃ j, slot j = p then value h.choose x else (stale p x).getD false
  refine ⟨a,?_,?_⟩
  · intro p i b e
    have hn : ¬ ∃ j, slot j = p := by
      rintro ⟨j,rfl⟩
      simp [clean] at e
    simp [a,hn,e]
  intro j
  funext x
  simp [a]

theorem geometric_writes {b : ℝ} (hb : 2 ≤ b) (n : ℕ) :
    ∑ i ∈ range (n+1), b^i ≤ 2*b^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ,pow_succ]
    have p : 0 ≤ b^n := pow_nonneg (by linarith) _
    nlinarith

theorem endpoint_writes {c r R J : ℝ} {n : ℕ} (hc : 0 < c) (hn : 0 < n)
    (price : (n:ℝ) ≤ r) (pos : 0 ≤ R) (sched : J ≤ √n)
    (paid : r*R ≤ √n * ∑ i ∈ range (n+1), ((2:ℝ)^(1+c))^i) :
    R + J ≤ 3 * (2:ℝ)^((1+c)*n) / √n := by
  let b := (2:ℝ)^(1+c)
  have hb : 2 ≤ b := by
    simpa [b] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show 1 ≤ 1+c by linarith)
  have hs : 0 < √(n:ℝ) := by positivity
  have sq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  have h := paid.trans (mul_le_mul_of_nonneg_left (geometric_writes hb n) hs.le)
  have bound : R*√n ≤ 2*b^n := by
    apply le_of_mul_le_mul_left _ hs
    change r*R ≤ √n * (2*b^n) at h
    nlinarith [mul_le_mul_of_nonneg_right price pos,congrArg (fun a => a*R) sq]
  have ne : (n:ℝ) ≤ b^n := by
    have p : (n:ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    exact p.trans (pow_le_pow_left₀ (by norm_num) hb n)
  rw [Real.rpow_mul_natCast (by norm_num), le_div_iff₀ hs]
  change _ ≤ 3*b^n
  nlinarith [mul_le_mul_of_nonneg_right sched hs.le]

theorem normalized_endpoint {c K : ℝ} (hc : 0 < c) (r R J : ℕ → ℝ)
    (price : ∀ᶠ n in atTop, (2+c)*n-K ≤ r n)
    (bill : ∀ᶠ n in atTop, 0 ≤ R n ∧ J n ≤ √n ∧
      r n * R n ≤ √n * ∑ i ∈ range (n+1), ((2:ℝ)^(1+c))^i) :
    ∀ᶠ n in atTop, R n + J n < (2:ℝ)^(r n-n) := by
  have big := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [price,bill,eventually_gt_atTop 0,big.eventually (eventually_gt_atTop
    (3*(2:ℝ)^K)), (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop K)] with n p q hn hs nk
  have r0 : (n:ℝ) ≤ r n := by nlinarith
  apply (endpoint_writes hc hn r0 q.1 q.2.1 q.2.2).trans_lt
  have s : 3*(2:ℝ)^K < √n := hs
  rw [div_lt_iff₀ (by positivity)]
  calc
    _ ≤ 3 * (2:ℝ)^((r n-n)+K) := by
      gcongr
      · norm_num
      · linarith
    _ = (2:ℝ)^(r n-n) * (3*2^K) := by rw [Real.rpow_add (by norm_num)]; ring
    _ < _ := mul_lt_mul_of_pos_left s (by positivity)

theorem five_endpoint (n : ℕ) : ((2:ℝ)+3)*n = 5*n := by ring

def Superlinear (s : ℕ → ℕ) : Prop := ∀ K : ℕ, ∀ᶠ n in atTop, K*n ≤ s n

theorem increasing_cap (s : ℕ → ℕ) (h : Superlinear s) :
    ∃ r, Superlinear r ∧ (∀ n, r n ≤ s n) ∧ ∀ᶠ n in atTop, r n < r (n+1) := by
  classical
  let a := fun n => sInf (Set.range fun i : ℕ => s (n+i)/(n+i))
  have p (n : ℕ) : a n ≤ s n/n := by
    apply Nat.sInf_le
    exact ⟨0,by simp⟩
  have mono (n : ℕ) : a n ≤ a (n+1) := by
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨i,rfl⟩
    apply Nat.sInf_le
    exact ⟨1+i,by simp [add_assoc]⟩
  have grow (K : ℕ) : ∀ᶠ n in atTop, K ≤ a n := by
    obtain ⟨m,hm⟩ := eventually_atTop.mp (h K)
    filter_upwards [eventually_ge_atTop m,eventually_gt_atTop 0] with n hn pos
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨i,rfl⟩
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (hm _ (by omega))
  refine ⟨fun n => a n*n,fun K => (grow K).mono (fun n hn => Nat.mul_le_mul_right n hn),
    fun n => (Nat.mul_le_mul_right _ (p n)).trans (Nat.div_mul_le_self _ _),?_⟩
  filter_upwards [grow 1] with n hn
  exact (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self n) hn).trans_le
    (Nat.mul_le_mul_right _ (mono n))

theorem all_clock_room {n r j : ℕ} (hn : 1 ≤ n) (scale : (j+5)*n ≤ r) :
    n^2*2^(n+j*n)+n < 2^(r-n) := by
  have h := Nat.lt_two_pow_self (n := n)
  have a := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
  rw [← pow_mul] at a
  have p := Nat.mul_lt_mul_of_pos_right a (show 0 < 2^(n+j*n) by positivity)
  rw [← pow_add] at p
  have hi : 2^(n*2+(n+j*n)+1) ≤ 2^(r-n) := by
    apply Nat.pow_le_pow_right (by decide)
    rw [add_mul] at scale
    omega
  rw [pow_succ] at hi
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (show n ≤ n*2+(n+j*n) by omega)
  omega

theorem padded_clock {c c' j : ℝ} (d : ℕ) (n : ℝ) (hn : 0 ≤ n)
    (gap : c' < c) (poly : j ≤ d*c') :
    (2:ℝ)^(j*n) ≤ ((2:ℝ)^(c'*n))^d ∧ (2:ℝ)^(c'*n) ≤ (2:ℝ)^(c*n) := by
  rw [← Real.rpow_mul_natCast (by norm_num)]
  constructor
  · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right gap.le hn)

end RhoFloor.Track111
