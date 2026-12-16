module
public import RhoFloor.Frontier.Track104Obstruction

@[expose] public section
noncomputable section
namespace RhoFloor.Track104
open Finset Module
open scoped Classical

variable {m p : ℕ}

theorem collision (x y : Bits m) (ne : x ≠ y) :
    2^p * #{a : Hashes m p | bucket x a = bucket y a} = Fintype.card (Hashes m p) := by
  let d (a : Hashes m p) := bucket x a - bucket y a
  have onto : Function.Surjective d := by
    intro z
    obtain ⟨a,h⟩ := affine_pair x y ne (z,0)
    obtain ⟨hx,hy⟩ := Prod.mk.inj h
    exact ⟨a,by simp [d,hx,hy]⟩
  have h := uniform_fiber _ (by intros; simp [d,bucket]; abel) onto 0
  simpa [d,sub_eq_zero,bits_card] using h

def crowded (S : Finset (Bits m)) (a : Hashes m p) :=
  S.filter fun x => ∃ y ∈ S.erase x, bucket x a = bucket y a

theorem halve (S : Finset (Bits m)) (large : 2*#S ≤ 2^p) :
    ∃ a : Hashes m p, 2*#(crowded S a) ≤ #S := by
  let H := Hashes m p
  let N := Fintype.card H
  let C (x : Bits m) := univ.filter (fun a : H => ∃ y ∈ S.erase x, bucket x a = bucket y a)
  have row (x : Bits m) : 2*#(C x) ≤ N := by
    let F (y : Bits m) := univ.filter (fun a : H => bucket x a = bucket y a)
    have sub : C x ⊆ (S.erase x).biUnion F := by
      intro a ha
      obtain ⟨y,hy,e⟩ := (mem_filter.mp ha).2
      exact mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨mem_univ _,e⟩⟩
    have u : 2^p * #(C x) ≤ #(S.erase x)*N := by
      apply (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)).trans
      rw [mul_sum]
      exact (sum_const_nat fun y hy => collision x y (mem_erase.mp hy).1.symm).le
    apply le_of_mul_le_mul_left _ (show 0 < 2^p by positivity)
    rw [mul_left_comm]
    apply (Nat.mul_le_mul_left _ u).trans
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left 2 (card_erase_le ..)).trans large)
  by_contra! no
  have z := sum_lt_sum_of_nonempty univ_nonempty (fun a _ => no a)
  rw [sum_const,card_univ,smul_eq_mul,← mul_sum] at z
  unfold crowded at z
  conv_rhs at z => arg 2; arg 2; ext; rw [card_filter]
  rw [sum_comm,mul_sum] at z
  have e := sum_le_card_nsmul S (fun x => 2*#(C x)) N (fun i _ => row i)
  rw [smul_eq_mul,mul_comm] at e
  simp only [sum_boole,Nat.cast_id] at z
  exact z.not_ge e

theorem singleton_part (S : Finset (Bits m)) (a : Hashes m p) :
    ∃ T, Disjoint (crowded S a) T ∧ crowded S a ∪ T = S ∧
      Set.InjOn (fun x => bucket x a) (T : Set (Bits m)) := by
  refine ⟨S \ crowded S a,disjoint_sdiff_self_right,union_sdiff_of_subset (filter_subset ..),?_⟩
  intro x hx y hy e
  have q := mem_sdiff.mp hx
  by_contra ne
  exact q.2 (mem_filter.mpr ⟨q.1,y,mem_erase.mpr ⟨Ne.symm ne,(mem_sdiff.mp hy).1⟩,e⟩)

theorem check_address {X Y : Type} (S : Finset X) (f : X → Y)
    (inj : Set.InjOn f S) :
    ∃ table : Y → Option X, ∀ x, table (f x) = some x ↔ x ∈ S := by
  let ok (y : Y) := ∃ x ∈ S, f x = y
  refine ⟨fun y => if h : ok y then some (Classical.choose h) else none,?_⟩
  intro x
  dsimp only
  split
  next h =>
    have t := Classical.choose_spec h
    rw [Option.some.injEq]
    exact ⟨fun e => e ▸ t.1,fun e => inj t.1 e t.2⟩
  next h => simp [show x ∉ S from fun t => h ⟨x,t,rfl⟩]

theorem split_readout {U V : Type} [Fintype U] [Fintype V] (T : U → V → Bit) (x : U) (y : V) :
    (∑ j, (if j = y then 1 else 0 : Bit) *
      ∑ i, T i j*(if i = x then 1 else 0)) = T x y := by simp

theorem split_cost (u v b Q : ℝ) (pos : 0 < u) (v0 : 0 ≤ v) (b1 : 1 ≤ b) (eq : u*v = Q)
    (lo : Q*b ≤ 4*u^2) (hi : u^2 ≤ Q*b) :
    u+v+b*v ≤ 9*Real.sqrt (Q*b) := by
  have u1 := (Real.le_sqrt pos.le (by nlinarith)).mpr hi
  have l : b*v ≤ 4*u := by apply le_of_mul_le_mul_left _ pos; nlinarith [congrArg (· * b) eq]
  nlinarith

-- Charge each hash level by its indicator trees, multiplexers and full address check.
theorem sparse_bill (mc : Finset (Bits m) → ℝ) (zero : mc ∅ = 0)
    (layer : ∀ (S : Finset (Bits m)) (p : ℕ) (a : Hashes m p), 2^p < 4*#S →
      mc S ≤ mc (crowded S a) + 40*Real.sqrt (#S*(m+1:ℝ)) + (m+1))
    (t : ℕ) (S : Finset (Bits m)) (h : #S < 2^t) :
    mc S ≤ 160*Real.sqrt (#S*(m+1:ℝ)) + t*(m+1:ℝ) := by
  induction t generalizing S with
  | zero =>
    rw [pow_zero] at h
    rw [card_eq_zero.mp (by omega : #S = 0),zero]; simp
  | succ t ih =>
    by_cases e : #S = 0
    · rw [card_eq_zero.mp e,zero]; positivity
    let p := Nat.clog 2 (2*#S)
    have l : 2*#S ≤ 2^p := Nat.le_pow_clog (by decide) _
    have u : 2^p < 4*#S := by
      have z : 2^p.pred < 2*#S := Nat.pow_pred_clog_lt_self _ (by omega)
      cases eq : p with
      | zero => simp; omega
      | succ n => rw [eq,Nat.pred_succ] at z; rw [pow_succ]; omega
    obtain ⟨a,ha⟩ := halve S l
    rw [pow_succ] at h
    have r := ih (crowded S a) (by omega)
    have c : 2*(#(crowded S a):ℝ) ≤ #S := by exact_mod_cast ha
    have sq : 4*Real.sqrt (#(crowded S a)*(m+1:ℝ)) ≤ 3*Real.sqrt (#S*(m+1:ℝ)) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right c (by positivity : (0:ℝ) ≤ m+1)]
    push_cast
    linarith [layer S p a u]

theorem sparse_scale (s l t k : ℝ) (hk : 0 ≤ k*l) (hs : 0 ≤ s)
    (scale : 320^2*(k*l) ≤ s^2) (overhead : 2*t*l ≤ s) :
    160 * Real.sqrt (k*l) + t*l ≤ s := by
  have h : 320 * Real.sqrt (k*l) ≤ s := by
    apply le_of_sq_le_sq _ hs
    rw [mul_pow,Real.sq_sqrt hk]
    exact scale
  linarith

theorem sparse_obstruction {U V : Type} [AddCommGroup U] [Module Bit U] [FiniteDimensional Bit U]
    [AddCommGroup V] [Module Bit V] [FiniteDimensional Bit V] (s t : ℕ)
    (short : s^2 / (320^2*(m+1)) < 2^t) (slack : 2*t*(m+1) ≤ s)
    (R : U →ₗ[Bit] Bits (2*p)) (A : U →ₗ[Bit] V) (g : Bits (2*p) → V)
    (π : V →ₗ[Bit] Bits (2^m)) (onto : Function.Surjective π)
    (stretch : finrank Bit U < finrank Bit V)
    (mc : Finset (Bits m) → ℝ) (zero : mc ∅ = 0)
    (layer : ∀ (S : Finset (Bits m)) (r : ℕ) (a : Hashes m r), 2^r < 4*#S →
      mc S ≤ mc (crowded S a) + 40*Real.sqrt (#S*(m+1:ℝ)) + (m+1))
    (idx : Fin (2^m) ≃ Bits m)
    (cover : ∀ y, mc ((univ.filter fun i => π y i ≠ 0).image idx) ≤ s → ∃ x, A x+g (R x) = y) :
    s^2 / (320^2*(m+1)) ≤ p := by
  apply mc_lower R A g π onto stretch
  intro y hy
  apply cover
  let S := (univ.filter fun i => π y i ≠ 0).image idx
  have q : #S ≤ s^2 / (320^2*(m+1)) := by
    unfold S
    rw [card_image_of_injective _ idx.injective]; exact hy
  apply (sparse_bill mc zero layer t S (q.trans_lt short)).trans
  apply sparse_scale _ _ _ _ (by positivity) (by positivity)
  · have c : 320^2*(#S*(m+1)) ≤ s^2 := by
      rw [mul_left_comm]
      exact (Nat.le_div_iff_mul_le (by positivity)).mp q
    exact_mod_cast c
  · exact_mod_cast slack

end RhoFloor.Track104
