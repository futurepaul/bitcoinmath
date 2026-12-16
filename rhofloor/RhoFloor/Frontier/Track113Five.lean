module
public import RhoFloor.Frontier.Track113Tables

@[expose] public section
namespace RhoFloor.Track113

-- Position r in each mask represents an entire list of five two-input gates.
def words5 : List ℕ := [0,7,11,13,14,19,21,22,25,26,28,31]
def wires5 := List.range 32
def sites5 := List.range 5
def slot (z i : ℕ) :=
  4*i + 2*(z.testBit i).toNat + (z.testBit ((i+1)%5)).toNat
def neighbors (i : ℕ) := (1 <<< ((i+4)%5)) ||| (1 <<< ((i+1)%5))
def compatible (z y i : ℕ) : Bool :=
  (z &&& neighbors i == y &&& neighbors i) && (z.testBit i != y.testBit i)
def any5 (s : List ℕ) (p : ℕ → ℕ) := s.foldr (fun x a => p x ||| a) 0
def every5 (s : List ℕ) (p : ℕ → ℕ) := s.foldr (fun x a => p x &&& a) (full 20)
def inv5 (a : ℕ) := full 20 ^^^ a
def gate5 (z i : ℕ) := stripe 20 (slot z i)
def matches5 (z w : ℕ) := every5 sites5 fun i =>
  if w.testBit i then gate5 z i else inv5 (gate5 z i)
def legal5 (z : ℕ) := any5 words5 (matches5 z)
def same5 (z y : ℕ) := every5 sites5 fun i => inv5 (gate5 z i ^^^ gate5 y i)
def forced5 (z : ℕ) := legal5 z &&& inv5 (any5 wires5 fun y =>
  if z = y then 0 else same5 z y)
def covers5 := every5 words5 fun w => any5 wires5 fun z => matches5 z w
def broken5 := any5 wires5 fun z => forced5 z &&& any5 sites5 fun i =>
  inv5 (legal5 (z ^^^ (1 <<< i))) &&&
    any5 wires5 (fun y => if compatible z y i then forced5 y else 0)

theorem exhaustive_flip : covers5 &&& inv5 broken5 = 0 := by decide +kernel

private theorem any_bit (s : List ℕ) (p : ℕ → ℕ) (r : ℕ) :
    (any5 s p).testBit r = true ↔ ∃ x ∈ s, (p x).testBit r = true := by
  induction s with
  | nil => simp [any5]
  | cons a s ih => simp [any5] at ih ⊢; exact or_congr_right ih

private theorem every_bit (s : List ℕ) (p : ℕ → ℕ) {r : ℕ} (hr : r < 2^20) :
    (every5 s p).testBit r = true ↔ ∀ x ∈ s, (p x).testBit r = true := by
  induction s with
  | nil => simpa [every5,full_bit] using hr
  | cons a s ih => simp [every5] at ih ⊢; exact fun _ => ih

private theorem inv_bit {r : ℕ} (hr : r < 2^20) (a : ℕ) :
    (inv5 a).testBit r = true ↔ ¬ a.testBit r = true := by
  rw [inv5, Nat.testBit_xor, full_bit,decide_eq_true hr]; simp

theorem five_maps (f : ℕ → Bool) (S : ℕ → Prop)
    (cover : ∀ w ∈ words5, ∃ z ∈ wires5, S z ∧ ∀ i ∈ sites5, f (slot z i) = w.testBit i)
    (valid : ∀ z, S z → ∃ w ∈ words5, ∀ i ∈ sites5, f (slot z i) = w.testBit i)
    (flip : ∀ z y i, S z → S y → i ∈ sites5 → compatible z y i → S (z ^^^ (1 <<< i))) :
    False := by
  obtain ⟨r,hr,packr⟩ := pack 20 f
  have gate (z i) (hi : i ∈ sites5) : (gate5 z i).testBit r = f (slot z i) := by
    have h : slot z i < 20 := by
      simp [sites5] at hi
      unfold slot
      cases z.testBit i <;> cases z.testBit ((i+1)%5) <;> simp <;> omega
    simp [gate5,stripe_bit _ _ _ h,hr,packr _ h]
  have mat (z w) : (matches5 z w).testBit r = true ↔
      ∀ i ∈ sites5, f (slot z i) = w.testBit i := by
    rw [matches5,every_bit _ _ hr]
    refine forall_congr' fun i => forall_congr' fun hi => ?_
    cases w.testBit i <;> simp [inv_bit hr,gate _ _ hi]
  have law (z) : (legal5 z).testBit r = true ↔
      ∃ w ∈ words5, ∀ i ∈ sites5, f (slot z i) = w.testBit i := by
    simp only [legal5,any_bit,mat]
  have force (z) (h : (forced5 z).testBit r = true) : S z := by
    rw [forced5,Nat.testBit_and,Bool.and_eq_true,inv_bit hr,law,any_bit] at h
    obtain ⟨w,hw,eq⟩ := h.1
    obtain ⟨y,hy,sy,e⟩ := cover w hw
    by_cases same : z = y
    · exact same.symm ▸ sy
    apply False.elim
    apply h.2
    refine ⟨y,hy,?_⟩
    rw [ite_eq_right same,same5,every_bit _ _ hr]
    intro i hi
    rw [inv_bit hr,Nat.testBit_xor,gate _ _ hi,gate _ _ hi,eq _ hi,e _ hi]
    simp
  have cv : covers5.testBit r = true := by
    rw [covers5,every_bit _ _ hr]
    intro w hw
    obtain ⟨z,hz,_,e⟩ := cover w hw
    exact (any_bit ..).mpr ⟨z,hz,(mat ..).mpr e⟩
  have br : broken5.testBit r = true := by
    by_contra bad
    have hh := congrArg (fun a : ℕ => a.testBit r) exhaustive_flip
    simp [Nat.testBit_and,cv,(inv_bit hr _).mpr bad] at hh
  simp only [broken5,any_bit,Nat.testBit_and,Bool.and_eq_true,inv_bit hr] at br
  obtain ⟨z,_,hz,i,hi,fail,y,_,hy⟩ := br
  split at hy
  next h => exact fail ((law _).mpr (valid _ (flip z y i (force _ hz) (force _ hy) hi h)))
  next => simp at hy

theorem no_single_flip : ∀ w ∈ words5, ∀ i ∈ sites5, w ^^^ (1 <<< i) ∉ words5 := by
  decide +kernel

-- Rectangular support in each nonempty conditional fiber is all we use of CI.
theorem singleton_function (P : ℕ → ℕ → Prop)
    (ok : ∀ z w, P z w → w ∈ words5)
    (splice : ∀ z w y v i, P z w → P y v → i ∈ sites5 → slot z i = slot y i →
      w.testBit i ≠ v.testBit i → ∃ u, P u (w ^^^ (1 <<< i))) :
    ∃ f : ℕ → Bool, ∀ z w, P z w → ∀ i ∈ sites5, f (slot z i) = w.testBit i := by
  classical
  let one := fun k => ∃ z w i, P z w ∧ i ∈ sites5 ∧ slot z i = k ∧ w.testBit i = true
  refine ⟨fun k => decide (one k),fun z w h i hi => ?_⟩
  have bound (y j : ℕ) : slot y j / 4 = j := by
    unfold slot
    cases y.testBit j <;> cases y.testBit ((j+1)%5) <;> simp <;> omega
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  refine ⟨?_,fun e => ⟨z,w,i,h,hi,rfl,e⟩⟩
  rintro ⟨y,v,j,g,_,eq,t⟩
  have : j = i := by rw [← bound y j,eq,bound]
  subst j
  by_contra bad
  obtain ⟨u,hu⟩ := splice z w y v i h g hi eq.symm (by rwa [t])
  exact no_single_flip _ (ok _ _ h) _ hi (ok _ _ hu)

theorem joint_cycle_obstruction (P : ℕ → ℕ → Prop)
    (ok : ∀ z w, P z w → w ∈ words5)
    (onto : ∀ w ∈ words5, ∃ z ∈ wires5, P z w)
    (single : ∀ z w y v i, P z w → P y v → i ∈ sites5 → slot z i = slot y i →
      w.testBit i ≠ v.testBit i → ∃ u, P u (w ^^^ (1 <<< i)))
    (pair : ∀ z w y v i, P z w → P y v → i ∈ sites5 → compatible z y i →
      ∃ u, P (z ^^^ (1 <<< i)) u) : False := by
  obtain ⟨f,hf⟩ := singleton_function P ok single
  apply five_maps f (fun z => ∃ w, P z w)
  · intro w hw
    obtain ⟨z,hz,h⟩ := onto w hw
    exact ⟨z,hz,⟨w,h⟩,hf z w h⟩
  · rintro z ⟨w,h⟩
    exact ⟨w,ok z w h,hf z w h⟩
  · rintro z y i ⟨w,h⟩ ⟨v,g⟩
    exact pair z w y v i h g

-- Cross-multiplication on a conditional fiber exchanges the single output
-- or the entire adjacent pair, including its internal wire.
def switchSites (w v i : ℕ) :=
  let mask := (1 <<< i) ||| (1 <<< ((i+4)%5))
  w ^^^ ((w ^^^ v) &&& mask)

theorem conditional_independence_five (p : ℕ → ℕ → ℝ)
    (nn : ∀ z w, 0 ≤ p z w)
    (bounded : ∀ z w, z ∉ wires5 → p z w = 0)
    (marginal : ∀ w, (∑ z ∈ Finset.range 32, p z w) =
      if w ∈ words5 then 1/12 else 0)
    (single : ∀ z y w v i, i ∈ sites5 → slot z i = slot y i → w.testBit i ≠ v.testBit i →
      p z w * p y v = p z (w ^^^ (1 <<< i)) * p y (v ^^^ (1 <<< i)))
    (pair : ∀ z y w v i, i ∈ sites5 → compatible z y i →
      p z w * p y v = p (z ^^^ (1 <<< i)) (switchSites w v i) *
        p (y ^^^ (1 <<< i)) (switchSites v w i)) : False := by
  apply joint_cycle_obstruction (fun z w => p z w ≠ 0)
  · intro z w h
    by_contra no
    have hz : z ∈ wires5 := by by_contra he; exact h (bounded z w he)
    have e := marginal w
    rw [ite_eq_right no,Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nn i w)] at e
    exact h (e z (by simpa [wires5] using hz))
  · intro w hw
    have e := marginal w
    rw [ite_eq_left hw] at e
    by_contra! blank
    have zero := Finset.sum_eq_zero (s := Finset.range 32) (f := fun z => p z w)
      fun z hz => blank z (by simpa [wires5] using hz)
    linarith
  · intro z w y v i a b site same diff
    have nz := mul_ne_zero a b
    rw [single z y w v i site same diff] at nz
    exact ⟨z,left_ne_zero_of_mul nz⟩
  intro z w y v i a b site same
  have nz := mul_ne_zero a b
  rw [pair z y w v i site same] at nz
  exact ⟨_,left_ne_zero_of_mul nz⟩

end RhoFloor.Track113
