module
public import RhoFloor.Frontier.Track118Counting
public import Mathlib.Algebra.Order.Chebyshev
public import RhoFloor.Frontier.Track105Fourier
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section
noncomputable section
namespace RhoFloor.Track118
open Finset Track112 Track116
open scoped Classical

open Track105

def collisions {X Y : Type} [DecidableEq Y] (S : Finset X) (f : X → Y) :=
  ∑ x ∈ S, #{y ∈ S | f y = f x}

theorem collision_image {X Y : Type} [DecidableEq Y] (S : Finset X) (f : X → Y) :
    #S^2 ≤ #(S.image f)*collisions S f := by
  let g := fun i => #{y ∈ S | f y = i}
  have c : collisions S f = ∑ i ∈ S.image f, (g i)^2 := by
    unfold collisions
    rw [← sum_fiberwise_of_maps_to (show (S : Set X).MapsTo f (S.image f) from
      fun _ h => mem_image_of_mem _ h)]
    apply sum_congr rfl
    intro i _
    rw [sum_congr rfl (g := fun _ => g i) (fun x hx => by rw [(mem_filter.mp hx).2])]
    rw [sum_const,smul_eq_mul,pow_two]
  have h := sq_sum_le_card_mul_sum_sq (s := S.image f) (f := g)
  rw [c]
  exact le_trans (by rw [show ∑ i ∈ S.image f, g i = #S from (card_eq_sum_card_image f S).symm]) h

variable {b k : ℕ}

theorem toe_collision (x y : Cube b) (diff : x ≠ y) (k : ℕ) :
    2^k * #{d : Cube (b+k) | toe (k := k) d x = toe d y} = Fintype.card (Cube (b+k)) := by
  have nz : x + -y ≠ 0 := by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr diff
  have h := Track104.uniform_fiber _ (fun d e => toe_add d e _) (toe_onto (k := k) _ nz) 0
  have e (d : Cube (b+k)) : toe (k := k) d (x + -y) = toe d x - toe d y := by
    rw [toe_linear,sub_eq_add_neg]
    congr 1
    funext i
    simp [toe]
  simpa only [e,sub_eq_zero,Cube,Fintype.card_fun,Fintype.card_fin,
    show Fintype.card Bit = 2 by decide] using h

theorem few_collisions (S : Finset (Cube b)) (k : ℕ) :
    ∃ d : Cube (b+k), 2^k*collisions S (toe (k := k) d) ≤ #S*(2^k+#S) := by
  let D := Fintype.card (Cube (b+k))
  have one (x : Cube b) : (∑ d : Cube (b+k), 2^k*#{y ∈ S | toe (k := k) d y = toe d x})
      ≤ D*(2^k+#S) := by
    simp only [card_filter,mul_sum]
    rw [sum_comm]
    have each (y : Cube b) (_ : y ∈ S) :
        (∑ d : Cube (b+k), 2^k * (if toe (k := k) d y = toe d x then 1 else 0)) ≤
          D + if y = x then D*2^k else 0 := by
      by_cases eq : y = x
      · subst y; simp [D]
      simp only [eq,ite_false,add_zero,← mul_sum,← card_filter]
      exact (toe_collision y x eq k).le
    apply (sum_le_sum each).trans
    rw [sum_add_distrib,sum_const,smul_eq_mul,sum_ite_eq']
    split <;> nlinarith [Nat.zero_le (D*2^k)]
  by_contra! all
  have e := sum_lt_sum_of_nonempty univ_nonempty (fun d _ => all d)
  simp only [sum_const,card_univ,smul_eq_mul,collisions,mul_sum] at e
  rw [sum_comm] at e
  have h := e.trans_le (sum_le_sum fun i _ => one i)
  rw [sum_const,smul_eq_mul] at h
  unfold D at h
  nlinarith

theorem initial_cover (S : Finset (Cube b)) (large : 8*2^k ≤ #S) :
    ∃ seed : Seed b k, #(univ \ S.image (hashWord seed))*8 ≤ 2^k := by
  obtain ⟨d,small⟩ := few_collisions S k
  let f := toe (b := b) (k := k) d
  have h := Nat.mul_le_mul_left (2^k) (collision_image S f)
  have w := Nat.mul_le_mul_left #(S.image f) small
  change _ ≤ #(S.image f)*(#S*(2^k+#S)) at w
  have p : 0 < #S := lt_of_lt_of_le (by positivity) large
  have q : 2^k*#S ≤ #(S.image f)*(2^k+#S) := by
    apply Nat.le_of_mul_le_mul_left _ p
    change 2^k*#S^2 ≤ 2^k*(#(S.image f)*collisions S (toe (k := k) d)) at h
    nlinarith
  have atoms : Fintype.card (Cube k) = 2^k := by simp [Cube,Bit]
  refine ⟨(d,0),?_⟩
  have eq : hashWord (b := b) (k := k) (d,0) = f := by funext x; simp [hashWord,f]
  rw [eq]
  have z := card_sdiff_add_card_eq_card (subset_univ (S.image f))
  rw [card_univ,atoms] at z
  apply Nat.le_of_mul_le_mul_right _ p
  nlinarith [Nat.mul_le_mul_left #(S.image f) large]

def CoverTest (S : Finset (Cube b)) (k r : ℕ) (choices : ℕ → Finset (Cube k)) :=
  ∃ (seed : Seed b k) (vs : List (Cube k)), vs.length = r ∧
    (∀ i : Fin vs.length, vs.get i ∈ choices i.val) ∧ translates (S.image (hashWord seed)) vs = univ

theorem quantified_cover (S : Finset (Cube b)) (k r : ℕ) (choices : ℕ → Finset (Cube k))
    (least : ∀ i < r, accuracy i ≤ k) (done : k < accuracy r)
    (bias : ∀ i < r, ∀ t : Finset (Cube k), #(univ \ t)*2^accuracy i ≤ 2^k →
      ∃ v ∈ choices i, #(univ \ extend t v)*2^accuracy (i+1) ≤ 2^k) :
    (CoverTest S k r choices → 2^k ≤ #S*(k+1)) ∧
      (8*2^k ≤ #S → CoverTest S k r choices) := by
  constructor
  · rintro ⟨seed,vs,len,_,all⟩
    exact cover_sound S seed vs (by rw [len]; exact rounds_bound k r least) all
  intro large
  obtain ⟨seed,start⟩ := initial_cover (k := k) S large
  exact ⟨seed,covering_shifts (G := Cube k) k r (S.image (hashWord seed)) start choices done bias⟩

theorem valid_failures (valid sat : Language) (P : Algorithm)
    (domain : ∀ T x, sat T x → valid T x)
    (dense : Dense sat (fun T x => if valid T x then P T x else false)) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ t in Filter.atTop, ∃ T, t ≤ T ∧ T ≤ t^k ∧
      ∃ x, valid T x ∧ ¬(P T x = true ↔ sat T x) := by
  obtain ⟨k,p,h⟩ := dense
  refine ⟨k,p,?_⟩
  filter_upwards [h] with t ht
  obtain ⟨T,lo,hi,bad⟩ := ht
  refine ⟨T,lo,hi,?_⟩
  by_contra! all
  apply bad
  intro x
  by_cases ok : valid T x
  · simpa [ok] using all x ok
  simp [ok,mt (domain T x) ok]

def query (S : Finset (Cube b)) (r : ℕ → ℕ) (choices : ∀ k, ℕ → Finset (Cube k)) (k : ℕ) :=
  if k = 0 then S.Nonempty else CoverTest S k (r k) (choices k)

theorem count_by_covers (S : Finset (Cube b)) (r : ℕ → ℕ)
    (choices : ∀ k, ℕ → Finset (Cube k))
    (least : ∀ k, ∀ i < r k, accuracy i ≤ k) (done : ∀ k, k < accuracy (r k))
    (bias : ∀ k, ∀ i < r k, ∀ t : Finset (Cube k), #(univ \ t)*2^accuracy i ≤ 2^k →
      ∃ v ∈ choices k i, #(univ \ extend t v)*2^accuracy (i+1) ≤ 2^k)
    (answer : ℕ → Bool) (solver : ∀ k ≤ b, answer k = true ↔ query S r choices k) :
    (approximate b answer = 0 ↔ #S = 0) ∧ #S ≤ approximate b answer ∧
      approximate b answer ≤ 16*(b+1)*#S := by
  have cap : #S ≤ 2^b := by simpa [Cube,Bit] using card_le_univ S
  have first : answer 0 = true ↔ 0 < #S := by
    rw [solver _ (Nat.zero_le _),query,ite_eq_left rfl,card_pos]
  apply estimate_factor b _ answer cap first
  · intro k hk yes
    have test := (solver k hk).mp yes
    by_cases z : k = 0
    · subst k; simpa using first.mp yes
    rw [query,ite_eq_right z] at test
    exact (quantified_cover S k _ _ (least k) (done k) (bias k)).1 test
  intro k hk large
  apply (solver k hk).mpr
  unfold query
  split
  · exact card_pos.mp ((by positivity : 0 < 8*2^k).trans_le large)
  exact (quantified_cover S k _ _ (least k) (done k) (bias k)).2 large

-- Construct short lists of shifts for all dimensions simultaneously.
-- The same lists work for every set and every sequence of earlier shifts.
open Module
abbrev Character (k : ℕ) := Dual Bit (Cube k)
def energyAt (A : Finset (Cube k)) (φ : Character k) :=
  (∑ x ∈ A, (signBit (φ x) : ℝ))^2

theorem holes_fourier [Fintype (Character k)] (t : Finset (Cube k)) (v : Cube k) :
    (∑ φ : Character k, energyAt (univ \ t) φ * (signBit (φ v) : ℝ)) =
      (2:ℝ)^k * #(univ \ extend t v) := by
  let A := univ \ t
  have eq (φ : Character k) : energyAt A φ * (signBit (φ v) : ℝ) =
      ∑ x ∈ A, ∑ y ∈ A, (signBit (φ x):ℝ) * signBit (φ (y+v)) := by
    simp only [energyAt,sq,map_add,sign_sum,Int.cast_mul,← mul_sum,← sum_mul,mul_assoc]
  have sz : Fintype.card (Character k) = 2^k := by
    rw [Module.card_eq_pow_finrank (K := Bit),Subspace.dual_finrank_eq]
    simp [Bit,Cube]
  have pair (x y : Cube k) :
      (∑ φ : Character k, (signBit (φ x):ℝ) * signBit (φ (y+v))) =
        if x-v = y then (2:ℝ)^k else 0 := by
    have h := fourier_indicator x (y+v)
    rw [sz] at h
    simp only [sub_eq_iff_eq_add]
    exact_mod_cast h
  have sub : (A.filter fun x => x-v ∈ A) = univ \ extend t v := by
    ext x
    simp [A,extend,sub_eq_add_neg,not_or]
  rw [sum_congr rfl fun φ _ => eq φ,sum_comm]
  simp_rw [show ∀ x, (∑ φ : Character k, ∑ y ∈ A, (signBit (φ x):ℝ) *
    signBit (φ (y+v))) = _ from fun x => sum_comm,pair,sum_ite_eq]
  rw [← sum_filter,sub,sum_const,nsmul_eq_mul,mul_comm]

theorem energy_sum [Fintype (Character k)] (t : Finset (Cube k)) :
    (∑ φ : Character k, energyAt (univ \ t) φ) = (2:ℝ)^k * #(univ \ t) := by
  simpa [signBit,extend] using holes_fourier t 0

variable {F : Type} [Field F] [Fintype F] [Module Bit F]
def shortShift (k : ℕ) (ℓ : Dual Bit F) (p : F × F) : Cube k :=
  fun i => ℓ (p.2*p.1^i.val)

theorem character_indices (φ : Character k) (ne : φ ≠ 0) :
    ∃ s : Finset (Fin k), s.Nonempty ∧ ∀ x, φ x = ∑ i ∈ s, x i := by
  let e (i : Fin k) : Cube k := Pi.single i 1
  let s := univ.filter fun i => φ (e i) ≠ 0
  have eq (x : Cube k) : φ x = ∑ i ∈ s, x i := by
    have h : (∑ i, x i • e i) = x := by
      funext j
      simp [e,Pi.single_apply]
    conv => lhs; rw [← h]
    rw [map_sum,sum_filter]
    apply sum_congr rfl
    intro i _
    rw [map_smul,smul_eq_mul]
    exact (show ∀ a b : Bit, a*b = if b ≠ 0 then a else 0 by decide) _ _
  refine ⟨s,?_,eq⟩
  by_contra! empty
  exact ne (LinearMap.ext fun x => by simp [eq,empty])

theorem short_bias (ℓ : Dual Bit F) (ne : ℓ ≠ 0) (a : ℕ) (wide : k*2^a ≤ Fintype.card F)
    (φ : Character k) (nz : φ ≠ 0) :
    (∑ p, (signBit (φ (shortShift k ℓ p)):ℝ))*2^a ≤ Fintype.card (F × F) := by
  obtain ⟨s,⟨i,hi⟩,eq⟩ := character_indices φ nz
  let P : Polynomial F := ∑ j ∈ s, Polynomial.X^j.val
  have pn : P ≠ 0 := by
    have h : P.coeff i.val = 1 := by
      simp [P,Polynomial.coeff_X_pow,Fin.val_inj,hi]
    intro h'
    simp [h'] at h
  have deg : P.natDegree ≤ k :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => by simp [j.isLt.le]
  have fair : ∑ v, (signBit (ℓ v):ℝ) = 0 := by
    exact_mod_cast (show ∑ v, signBit (ℓ v) = 0 by rw [orthogonal,ite_eq_right ne])
  have h := field_bias P pn (fun v => (signBit (ℓ v):ℝ)) fair (by simp [signBit]) a
    ((Nat.mul_le_mul_right _ deg).trans wide)
  simp only [Fintype.sum_prod_type, Fintype.card_prod,Nat.cast_mul,eq,shortShift]
  simpa only [P,Polynomial.eval_finsetSum,Polynomial.eval_pow,Polynomial.eval_X,mul_sum,map_sum,sq] using h

theorem improving_shift {I : Type} [Fintype I] [Nonempty I] (shift : I → Cube k)
    (i : ℕ) (bias : ∀ φ : Character k, φ ≠ 0 →
      (∑ j, (signBit (φ (shift j)):ℝ))*2^accuracy i ≤ Fintype.card I)
    (t : Finset (Cube k)) (small : #(univ \ t)*2^accuracy i ≤ 2^k) :
    ∃ j, #(univ \ extend t (shift j))*2^accuracy (i+1) ≤ 2^k := by
  let _ : Fintype (Character k) := Fintype.ofInjective (fun g => ⇑g)
    (fun _ _ e => LinearMap.ext (congrFun e))
  let holes := fun j => #(univ \ extend t (shift j))
  let N : ℝ := 2^k
  let D : ℝ := 2^accuracy i
  let M : ℝ := Fintype.card I
  let A := univ \ t
  let E := energyAt A
  have pn : 0 < N := by unfold N; positivity
  have pd : 0 < D := by unfold D; positivity
  have pm : 0 < M := by unfold M; positivity
  have low : (#A:ℝ)*D ≤ N := by unfold D N A; exact_mod_cast small
  have each (φ : Character k) (hφ : φ ∈ univ) :
      (∑ j, E φ * signBit (φ (shift j)))*D ≤ E φ * M +
        if φ = 0 then (#A:ℝ)^2*M*D else 0 := by
    by_cases zero : φ = 0
    · subst φ
      have energy : E 0 = (#A:ℝ)^2 := by simp [E,energyAt,signBit]
      simp only [energy,LinearMap.zero_apply,show signBit 0 = 1 by rfl,Int.cast_one,
        mul_one,sum_const,card_univ,nsmul_eq_mul,ite_true]
      unfold M
      nlinarith [mul_nonneg (sq_nonneg (#A:ℝ)) (Nat.cast_nonneg (α := ℝ) (Fintype.card I))]
    rw [← mul_sum,mul_assoc,ite_eq_right zero,add_zero]
    exact mul_le_mul_of_nonneg_left (bias φ zero) (sq_nonneg _)
  have bound := sum_le_sum each
  have e : ∑ φ, E φ = N * #A := energy_sum t
  have h (j) : (∑ φ, E φ * signBit (φ (shift j))) = N * holes j := holes_fourier t _
  rw [← sum_mul,sum_comm,sum_congr rfl (fun j _ => h j),sum_add_distrib,← sum_mul,e,
    sum_ite_eq',ite_eq_left (mem_univ _)] at bound
  obtain ⟨best,_,minim⟩ := exists_min_image univ holes univ_nonempty
  have b : M*(N * holes best)*D ≤ N*#A*M + (#A:ℝ)^2*M*D := by
    refine le_trans ?_ bound
    apply mul_le_mul_of_nonneg_right _ pd.le
    have v := sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
      (show (holes best:ℝ) ≤ holes j by exact_mod_cast minim j hj) pn.le
    simpa [M] using v
  have b' : (holes best:ℝ)*D ≤ 2*#A := by
    apply le_of_mul_le_mul_left _ (mul_pos pm pn)
    nlinarith [mul_le_mul_of_nonneg_left low (show 0 ≤ (#A:ℝ)*M by positivity)]
  have b'' : (holes best:ℝ)*2^accuracy (i+1) ≤ N := by
    have eq : (2:ℝ)^accuracy (i+1)*2 = D*D := by
      rw [← pow_succ,shift_exponent,mul_comm 2,pow_mul,sq]
    nlinarith [mul_le_mul_of_nonneg_right b' pd.le,congrArg ((holes best:ℝ) * ·) eq]
  exact ⟨best,by unfold N at b''; exact_mod_cast b''⟩

theorem shift_supply (k i w : ℕ) (wide : accuracy i + Nat.clog 2 k ≤ w) :
    ∃ choices : Finset (Cube k), #choices ≤ 2^(2*w) ∧
      ∀ t : Finset (Cube k), #(univ \ t)*2^accuracy i ≤ 2^k →
      ∃ v ∈ choices, #(univ \ extend t v)*2^accuracy (i+1) ≤ 2^k := by
  have nz : w ≠ 0 := by exact Nat.ne_of_gt (lt_of_lt_of_le (by unfold accuracy; positivity) wide)
  let K := GaloisField 2 w
  let _ : Fintype K := Fintype.ofFinite K
  have size : Fintype.card K = 2^w := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 w nz
  obtain ⟨ℓ,one⟩ := Module.Projective.exists_dual_eq_one Bit (one_ne_zero : (1:K) ≠ 0)
  have ne : ℓ ≠ 0 := by intro e; simp [e] at one
  have bound : k*2^accuracy i ≤ Fintype.card K := by
    rw [size,mul_comm]
    apply (Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide : 1 < 2) k)).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) wide
  refine ⟨univ.image (shortShift k ℓ),card_image_le.trans ?_,?_⟩
  · rw [card_univ,Fintype.card_prod,size,← pow_add,two_mul]
  intro t ht
  obtain ⟨p,h⟩ := improving_shift (shortShift k ℓ) i (short_bias ℓ ne _ bound) t ht
  exact ⟨_,mem_image.mpr ⟨p,mem_univ _,rfl⟩,h⟩

theorem small_menus (k r : ℕ) (least : ∀ i < r, accuracy i ≤ k) (done : k < accuracy r) :
    ∃ (w : ℕ → ℕ) (choices : ℕ → Finset (Cube k)),
      (∑ i ∈ range r, 2*w i) ≤ 48*(k+1) ∧
      (∀ i, #(choices i) ≤ 2^(2*w i)) ∧
      ∀ i < r, ∀ t : Finset (Cube k), #(univ \ t)*2^accuracy i ≤ 2^k →
        ∃ v ∈ choices i, #(univ \ extend t v)*2^accuracy (i+1) ≤ 2^k := by
  let need (i) := accuracy i + Nat.clog 2 k
  let w (i) := 2^Nat.clog 2 (need i)
  have cap (i) : w i ≤ 2*need i := by
    have p : 1 ≤ need i := by exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
    by_cases z : Nat.clog 2 (need i) = 0
    · simp [w,z]; omega
    have h : 2^(Nat.clog 2 (need i)-1) < need i := by
      by_contra! large
      have := Nat.clog_le_of_le_pow large
      omega
    unfold w
    conv => lhs; arg 2; rw [← Nat.sub_add_cancel (by omega : 1 ≤ Nat.clog 2 (need i))]
    rw [pow_succ]; omega
  choose menus sizes ok using fun i => shift_supply k i (w i) (Nat.le_pow_clog (by decide) _)
  exact ⟨w,menus,shift_seeds _ _ least done w (fun i _ => cap i),sizes,fun i _ => ok i⟩

theorem counting_family :
    ∃ (r : ℕ → ℕ) (w : ℕ → ℕ → ℕ) (choices : ∀ k, ℕ → Finset (Cube k)),
      (∀ k i, #(choices k i) ≤ 2^(2*w k i)) ∧
      (∀ b k, k ≤ b → ((b+k)+k+(∑ i ∈ range (r k), 2*w k i))+k+(b+r k) ≤ 54*(b+1)) ∧
      ∀ (b : ℕ) (S : Finset (Cube b)) (answer : ℕ → Bool),
        (∀ k ≤ b, answer k = true ↔ query S r choices k) →
        (approximate b answer = 0 ↔ #S = 0) ∧ #S ≤ approximate b answer ∧
        approximate b answer ≤ 16*(b+1)*#S := by
  have endAt (n : ℕ) : ∃ j, n < accuracy j :=
    ⟨n,lt_of_lt_of_le (Nat.lt_two_pow_self (n := n))
      ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ n)).trans (Nat.le_add_left _ _))⟩
  let r (n) := Nat.find (endAt n)
  have least (n j) (hj : j < r n) : accuracy j ≤ n := le_of_not_gt (Nat.find_min (endAt n) hj)
  have done (n) : n < accuracy (r n) := Nat.find_spec (endAt n)
  choose w menus bound sizes improve using fun n => small_menus n (r n) (least n) (done n)
  refine ⟨r,w,menus,sizes,?_,fun _ S => count_by_covers S r menus least done improve⟩
  intro b n hn
  exact quantified_bits _ _ _ _ hn ((Nat.lt_two_pow_self.le).trans (rounds_bound n _ (least n))) (bound n)

end RhoFloor.Track118
