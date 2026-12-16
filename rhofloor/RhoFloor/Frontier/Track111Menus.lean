module
public import RhoFloor.Frontier.Track111Storage

@[expose] public section
noncomputable section
namespace RhoFloor.Track111
open Finset Real Filter

/-- Each earlier point forbids at most one setting of the fixed bits.
This version permits different dimensions for the different tests. -/
theorem disjoint_tests {I X : Type} [DecidableEq X] (P R : I → Type)
    [∀ i, Fintype (P i)] [∀ i, Fintype (R i)]
    (addr : ∀ i, P i × R i → X) (axis : ∀ i, Function.Injective (addr i))
    (value : ∀ i, R i → Bool) (tests : Finset I)
    (space : ∀ i ∈ tests, (∑ j ∈ tests, Fintype.card (R j)) < Fintype.card (P i)) :
    ∃ (used : Finset X) (out : X → Bool),
      used.card ≤ ∑ j ∈ tests, Fintype.card (R j) ∧
      ∀ i ∈ tests, ∃ p, ∀ r, addr i (p,r) ∈ used ∧ out (addr i (p,r)) = value i r := by
  classical
  induction tests using Finset.induction_on with
  | empty => exact ⟨∅,fun _ => false,by simp⟩
  | @insert i s fresh ih =>
    rw [sum_insert fresh] at space ⊢
    obtain ⟨u,w,b,h⟩ := ih (fun j hj =>
      (Nat.le_add_left _ _).trans_lt (space j (mem_insert_of_mem hj)))
    have good : ∃ p, ∀ r, addr i (p,r) ∉ u := by
      by_contra! bad
      choose r hr using bad
      have inj : Function.Injective (fun p => addr i (p,r p)) := fun _ _ e =>
        congrArg Prod.fst (axis i e)
      have a := card_le_card_of_injOn _ (s := univ) (fun p _ => hr p) inj.injOn
      rw [card_univ] at a
      have := space i (mem_insert_self ..)
      omega
    obtain ⟨p,clean⟩ := good
    let f := fun r => addr i (p,r)
    let v := fun x => if e : ∃ r, f r = x then value i e.choose else w x
    refine ⟨univ.image f ∪ u,v,?_,?_⟩
    · apply (card_union_le _ _).trans
      exact Nat.add_le_add (card_image_le.trans_eq card_univ) b
    intro j hj
    rcases mem_insert.mp hj with rfl|hs
    · refine ⟨p,fun r => ⟨mem_union_left _ (mem_image_of_mem f (mem_univ r)),?_⟩⟩
      have e : ∃ t, f t = f r := ⟨r,rfl⟩
      have a : e.choose = r := congrArg Prod.snd (axis _ e.choose_spec)
      change v (f r) = _
      rw [show v (f r) = value _ e.choose from dite_eq_left e,a]
    obtain ⟨q,hq⟩ := h j hs
    refine ⟨q,fun r => ⟨mem_union_right _ (hq r).1,?_⟩⟩
    have e : ¬∃ t, f t = addr j (q,r) := by
      rintro ⟨t,ht⟩
      apply clean t
      change f t ∈ u
      rw [ht]
      exact (hq r).1
    simpa [v,e] using (hq r).2

theorem menu_hole {X : Type} [Fintype X] (s : Finset X)
    (room : s.card < Fintype.card X) : ∃ x, x ∉ s := by
  by_contra! all
  have a := card_le_card (show univ ⊆ s from fun x _ => all x)
  rw [card_univ] at a
  omega

theorem restriction_diagonal {I P R X : Type} [Fintype P] [Fintype R] [Fintype I]
    [DecidableEq X] (addr : I → P × R → X) (axis : ∀ i, Function.Injective (addr i))
    (menu : I → Finset (R → Bool))
    (small : ∀ i, (menu i).card < 2^Fintype.card R)
    (space : Fintype.card I * Fintype.card R < Fintype.card P) :
    ∃ out : X → Bool, ∀ i, ∃ p, (fun r => out (addr i (p,r))) ∉ menu i := by
  classical
  choose m hm using fun i => menu_hole (menu i) (by simpa [Fintype.card_fun] using small i)
  obtain ⟨_,out,_,all⟩ := disjoint_tests (fun _ => P) (fun _ => R) addr axis m univ
    (by intro _ _; simpa using space)
  refine ⟨out,fun i => ?_⟩
  obtain ⟨p,h⟩ := all i (mem_univ i)
  refine ⟨p,?_⟩
  rw [show (fun r => out (addr i (p,r))) = m i from funext fun r => (h r).2]
  exact hm i

theorem literal_diagonal {N B R : ℕ} (pos : 0 < B)
    (candidate : Fin N → Fin B → Fin R → Bool)
    (room : 1+N/B < 2^R) :
    ∃ out : Fin B → Fin R → Bool, ∀ i, out ≠ candidate i := by
  classical
  let pool := fun b : Fin B => univ.filter fun i : Fin N => i.val % B = b.val
  have sparse (b : Fin B) : (pool b).card ≤ 1+N/B := by
    have inj : Set.InjOn (fun i : Fin N => i.val / B) (pool b) := by
      intro i hi j hj e
      change i.val / B = j.val / B at e
      have a := (mem_filter.mp hi).2
      have c := (mem_filter.mp hj).2
      have h := Nat.mod_add_div i.val B
      rw [a,e,← c,Nat.mod_add_div] at h
      exact Fin.ext h.symm
    have le := card_le_card_of_injOn _ (t := range (1+N/B)) (fun i _ =>
      mem_range.mpr (by have : i.val / B ≤ N / B := Nat.div_le_div_right i.isLt.le; omega)) inj
    simpa using le
  choose out gap using fun b => menu_hole ((pool b).image fun i => candidate i b)
    (by simpa [Fintype.card_fun] using ((card_image_le.trans (sparse b)).trans_lt room :
      ((pool b).image fun i => candidate i b).card < _))
  refine ⟨out,fun i h => ?_⟩
  let b : Fin B := ⟨i.val % B,Nat.mod_lt _ pos⟩
  exact gap b (h.symm ▸ mem_image_of_mem (fun j => candidate j b)
    (show i ∈ pool b from mem_filter.mpr ⟨mem_univ _,rfl⟩))

theorem block_partition {k n : ℕ} (small : k ≤ n) : 2^(n-k)*2^k = 2^n := by
  rw [← pow_add,Nat.sub_add_cancel small]

theorem prefix_menu {n k r N : ℕ}
    (choices : N ≤ 2 * 2^(r-n+1))
    (enoughRows : r-n+3 < 2^k) :
    1+N/2^(n-k) < 2^(2^k) := by
  have p := Nat.div_le_self N (2^(n-k))
  have e := Nat.pow_lt_pow_right (by decide : 1 < 2) enoughRows
  rw [show r-n+3 = (r-n+1)+1+1 by omega,pow_succ,pow_succ] at e
  have := Nat.two_pow_pos (r-n+1)
  omega

theorem prefix_clock {c C' : ℝ} (positive : 0 < c)
    (sub : C' < 2+c) (K : ℝ) (pos : 0 < K) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, K*(n:ℝ)^d * (1+2^((C'-2)*n)) ≤ (2:ℝ)^(c*n) := by
  let z := max 0 (C'-2)
  have gap : 0 < c-z := sub_pos.mpr (max_lt positive (by linarith))
  filter_upwards [poly_absorb (2*K) (by positivity) d gap] with n h
  have one : 1 ≤ (2:ℝ)^(z*n) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (le_max_left ..) (by positivity))
  have a : (2:ℝ)^((C'-2)*n) ≤ (2:ℝ)^(z*n) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
  calc
    _ ≤ K*(n:ℝ)^d * (2*2^(z*n)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 2*K*(n:ℝ)^d * 2^(z*n) := by ring
    _ ≤ (2:ℝ)^((c-z)*n)*2^(z*n) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring

theorem literal_threshold {C c : ℝ} :
    (∀ C' : ℝ, C < C' → c ≤ C'-2) ↔ 2+c ≤ C := by
  constructor
  · intro h
    by_contra! e
    have := h ((C+(2+c))/2) (by linarith)
    linarith
  intro h y hy
  linarith

theorem description_menu {n C B A D wide bits : ℕ}
    (sparse : wide*bits ≤ D*n) :
    (5*(C*n) + A*(2*C*n) + (B+1)*n + wide*bits) ≤
      (5*C+2*A*C+B+1+D)*n := by linarith

theorem fanout_envelope {F D k C n B L : ℕ} (fork : 2 ≤ F)
    (few : k ≤ 2*L) (growth : F^D*L^2 ≤ B*n) :
    2*C*k*(∑ i ∈ range (D+1), F^i)*L ≤ 8*C*B*n := by
  have e : ∑ i ∈ range (D+1), F^i ≤ 2*F^D := by
    induction D with
    | zero => simp
    | succ D ih =>
      have h := ih (by
        apply le_trans _ growth
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [sum_range_succ,pow_succ]
      nlinarith [Nat.mul_le_mul_left (F^D) fork]
  calc
    _ ≤ 2*C*(2*L)*(2*F^D)*L := by gcongr
    _ = 8*C*(F^D*L^2) := by ring
    _ ≤ _ := by rw [mul_assoc (8*C) B]; gcongr

theorem projection_criterion (s f : ℕ → ℕ) :
    Superlinear (fun n => min (s n) (f n)) ↔
    ¬ ∃ C : ℕ, ∀ m, ∃ n ≥ m, min (s n) (f n) ≤ C*n := by
  constructor
  · rintro h ⟨C,sub⟩
    obtain ⟨m,hm⟩ := eventually_atTop.mp (h (C+1))
    obtain ⟨n,hn,e⟩ := sub (m+1)
    have := hm n (by omega)
    simp only [add_mul,one_mul] at this
    omega
  intro h C
  by_contra bad
  apply h
  refine ⟨C,fun m => ?_⟩
  by_contra! all
  exact bad (eventually_atTop.mpr ⟨m,fun n hn => (all n hn).le⟩)

end RhoFloor.Track111
