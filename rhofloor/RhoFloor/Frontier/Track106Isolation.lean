module
public import RhoFloor.Frontier.Track106Split
public import Mathlib.Algebra.MvPolynomial.SchwartzZippel
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section
noncomputable section
namespace RhoFloor.Track106
open Finset Real

open Matrix MvPolynomial
open scoped Classical NNRat

theorem six_sockets {u j : ℕ} (socket : Fin u × Fin 6 → Fin j)
    (kernel : ∀ i, Even #{a | socket a = i}) :
    #(univ.image socket) ≤ 3*u := by
  have eq := card_eq_sum_card_fiberwise (s := univ) (t := univ.image socket)
    (f := socket) (fun a ha => mem_image_of_mem socket ha)
  have h : (∑ _i ∈ univ.image socket, 2) ≤ ∑ i ∈ univ.image socket, #{a | socket a = i} := by
    refine sum_le_sum fun i hi => ?_
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    have pos : 0 < #{b | socket b = socket a} :=
      card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    obtain ⟨k,hk⟩ := kernel (socket a)
    omega
  rw [← eq,sum_const,smul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h
  omega

theorem socket_count (u j : ℕ) :
    Fintype.card (Fin u × Fin 6 → Fin (3*u)) * j^(6*u) =
      (3*u)^(6*u) * Fintype.card (Fin u × Fin 6 → Fin j) := by
  simp [Nat.mul_comm u 6]

theorem socket_union (x C : ℝ) (u : ℕ) :
    (2*C)^u * (C/3)^(3*u) * (3*x)^(6*u) = (54*C^4*x^6)^u := by
  rw [pow_mul,pow_mul,← mul_pow,← mul_pow]
  congr 1
  ring

theorem transpose_unique {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I (ZMod 2)) (unit : IsUnit A) (x : I → ZMod 2) :
    (∃! y, A *ᵥ y = x) ∧ (∃! y, Aᵀ *ᵥ y = x) := by
  have solve (B : Matrix I I (ZMod 2)) (u : IsUnit B) : ∃! y, B *ᵥ y = x := by
    obtain ⟨y,h⟩ := mulVec_surjective_iff_isUnit.mpr u x
    exact ⟨y,h,fun z hz => mulVec_injective_of_isUnit u (hz.trans h.symm)⟩
  exact ⟨solve A unit,solve _ ((isUnit_transpose _).mpr unit)⟩

theorem character_collision {I : Type} [Fintype I] (bias : I → ℝ) {p : ℝ}
    (formula : p*(Fintype.card I+1) = 1 + ∑ i, bias i)
    (distance : ∀ i, bias i ≤ 1/((Fintype.card I:ℝ)+1)) :
    p ≤ 2/((Fintype.card I:ℝ)+1) := by
  rw [le_div_iff₀ (by positivity),formula]
  have e := sum_le_sum (s := univ) fun i _ => distance i
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one_div] at e
  linarith [div_le_one_of_le₀ (by linarith : (Fintype.card I:ℝ) ≤ Fintype.card I+1) (by positivity)]

theorem isolate_rate {s D : ℝ} (hs : 1 ≤ s) (lo : 4*s ≤ D) (hi : D ≤ 8*s) :
    1/16 ≤ s/D*(1-(s-1)*2/D) := by
  have hd : 0 < D := by linarith
  have a : 1/8 ≤ s/D := by rw [le_div_iff₀ hd]; linarith
  have b : 1/2 ≤ 1-(s-1)*2/D := by
    have : (s-1)*2/D ≤ 1/2 := by rw [div_le_iff₀ hd]; linarith
    linarith
  exact le_trans (by norm_num) (mul_le_mul a b (by norm_num) (by positivity))

theorem list_exponents (n : ℕ) :
    2^n * 15^(16*(n+1)) < (16:ℕ)^(16*(n+1)) ∧
    2^n * 3^(4*(n+1)) < (4:ℕ)^(4*(n+1)) := by
  have step (b d : ℕ) (h : 2*b < d) (_hb : 0 < b) :
      2^n * b^(n+1) < d^(n+1) := by
    induction n with
    | zero => simp; omega
    | succ n ih =>
      rw [pow_succ 2,pow_succ b,pow_succ d]
      calc
        _ = 2^n * b^(n+1) * (2*b) := by ring
        _ < _ := Nat.mul_lt_mul_of_lt_of_le ih h.le (by omega)
  simp only [pow_mul]
  exact ⟨step _ _ (by norm_num) (by norm_num),step _ _ (by norm_num) (by norm_num)⟩

-- Adapt the finite counting argument of Track 104 to both rates.
theorem trial_list {X H : Type} [Fintype X] [Fintype H] [Nonempty H]
    (n d b : ℕ) (hd : 0 < d) (eqn : d = b+1)
    (budget : 2^n*b^(d*(n+1)) < d^(d*(n+1))) (size : Fintype.card X ≤ 2^n) (good : X → H → Prop)
    (rate : ∀ x, Fintype.card H ≤ d * #{h | good x h}) :
    ∃ L : Fin (d*(n+1)) → H, ∀ x, ∃ i, good x (L i) := by
  let t := d*(n+1)
  let bad (x : X) := univ.filter (fun h => ¬good x h)
  let failures (x : X) := univ.image (fun f : Fin t → ↥(bad x) => fun i => (f i).val)
  have row (x : X) : d^t * #(failures x) ≤ (b*Fintype.card H)^t := by
    have e := card_filter_add_card_filter_not (s := univ) (good x)
    rw [card_univ] at e
    have u := rate x
    have eq : #{h | good x h} + #(bad x) = Fintype.card H := by convert e using 1
    have limit : d * #(bad x) ≤ b*Fintype.card H := by
      have bound := Nat.mul_le_mul_left d eq.le
      rw [Nat.mul_add] at bound
      nlinarith
    have c : #(failures x) ≤ #(bad x)^t := by
      simpa using (card_image_le (s := univ)
        (f := fun f : Fin t → ↥(bad x) => fun i => (f i).val))
    exact (Nat.mul_le_mul_left _ c).trans ((mul_pow d _ t).symm.le.trans (Nat.pow_le_pow_left limit t))
  have bound : #(univ.biUnion failures) < Fintype.card (Fin t → H) := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ d^t)
    calc
      _ ≤ d^t * ∑ x, #(failures x) := Nat.mul_le_mul_left _ card_biUnion_le
      _ ≤ ∑ _x : X, (b*Fintype.card H)^t := by
        rw [mul_sum]; exact sum_le_sum fun x _ => row x
      _ = Fintype.card X * b^t * Fintype.card H^t := by simp [mul_pow, mul_assoc]
      _ < _ := by
        rw [Fintype.card_fun,Fintype.card_fin]
        exact Nat.mul_lt_mul_of_pos_right ((Nat.mul_le_mul_right _ size).trans_lt budget)
          (pow_pos Fintype.card_pos _)
  obtain ⟨L, hl⟩ := exists_mem_notMem_of_card_lt_card (by rw [card_univ]; exact bound :
    #(univ.biUnion failures) < #(univ : Finset (Fin t → H)))
  refine ⟨L, fun x => ?_⟩
  by_contra! no
  exact hl.2 (mem_biUnion.mpr ⟨x,mem_univ _,mem_image.mpr
    ⟨fun i => ⟨L i, mem_filter.mpr ⟨mem_univ _, no i⟩⟩,mem_univ _,rfl⟩⟩)

theorem no_cancellation {K I : Type} [Field K] {m : ℕ} (S : Finset I)
    (e : I → Fin m →₀ ℕ) (inj : Function.Injective e) (ne : S.Nonempty)
    (deg : ∀ i, (e i).sum (fun _ => id) ≤ m) :
    let P := ∑ i ∈ S, monomial (e i) (1:K)
    P ≠ 0 ∧ P.totalDegree ≤ m := by
  obtain ⟨i,hi⟩ := ne
  refine ⟨fun h => ?_,totalDegree_finsetSum_le fun j _ => (totalDegree_monomial_le _ _).trans (deg j)⟩
  have a := congrArg (fun P : MvPolynomial (Fin m) K => P.coeff (e i)) h
  simp [coeff_monomial,inj.eq_iff,hi] at a

theorem fingerprint {K : Type} [Field K] [Fintype K] {m : ℕ} (P : MvPolynomial (Fin m) K)
    (ne : P ≠ 0) (deg : P.totalDegree ≤ m) (size : 2*m+2 ≤ Fintype.card K) :
    (#{f ∈ Fintype.piFinset (fun _ : Fin m => (univ : Finset K)) | eval f P = 0} : ℚ≥0) /
      (Fintype.card K:ℚ≥0)^m ≤ 1/2 := by
  have h := schwartz_zippel_totalDegree ne (univ : Finset K)
  rw [card_univ] at h
  refine h.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  exact_mod_cast (show P.totalDegree * 2 ≤ Fintype.card K by omega)

theorem functional_parity {K I : Type} [AddCommGroup K] (φ : K →+ ZMod 2)
    (S : Finset I) (f : I → K) : ∑ i ∈ S, φ (f i) = φ (∑ i ∈ S, f i) := by
  rw [map_sum]

theorem discrete_product {K I : Type} [Field K] (S : Finset I) (g : K) (e : I → ℕ) :
    ∏ i ∈ S, g^(e i) = g^(∑ i ∈ S, e i) := by rw [prod_pow_eq_pow_sum]

theorem signed_or {I R : Type} [Fintype I] [CommRing R] (c : I → R) (yes : Prop)
    (hit : yes → ∃ i, c i = 1) (none : ¬yes → ∀ i, c i = 0) :
    1 - ∏ i, (1-c i) = if yes then 1 else 0 := by
  split
  · obtain ⟨i,h⟩ := hit ‹_›
    rw [prod_eq_zero (mem_univ i) (by simp [h]),sub_zero]
  simp [none ‹_›]

def branch (active : Bool) (w : Fin 3) : ℤ :=
  if active then (if w = 1 ∨ w = 2 then -1 else 0) else if w = 0 then 1 else 0

theorem pinned_witness :
    (∑ w, branch false w) = 1 ∧ (∑ w, branch true w) = -2 ∧
    (1-(1-2)*(1-1):ℤ) = 1 ∧ (1-(1-0)*(1-0):ZMod 2) = 0 := by
  norm_num [branch,Fin.sum_univ_three]

theorem short_volumes (m n S h C : ℕ) (hm : m+1 ≤ C*(n+1)) (hs : S+n ≤ C*(n+1)) (hh : 1 ≤ h) :
    16*(n+1)*(m+1)*(S+n+m+1) ≤ 32*C^2*(n+1)^3 ∧
    4*(n+1)*(S+n+(m+1)*h) ≤ 8*C*(n+1)^2*h := by
  have a : S+n+m+1 ≤ 2*(C*(n+1)) := by omega
  have b : S+n+(m+1)*h ≤ 2*(C*(n+1))*h := by nlinarith
  constructor
  · exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hm) a) (le_of_eq (by ring))
  exact le_trans (Nat.mul_le_mul_left _ b) (le_of_eq (by ring))

end RhoFloor.Track106
