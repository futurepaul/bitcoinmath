module
public import RhoFloor.Frontier.Track114Codes

@[expose] public section
noncomputable section
namespace RhoFloor.Track117
open Finset
open scoped Classical

abbrev Vec (m : ℕ) := Fin m → ZMod 2
abbrev Generator (m : ℕ) := Fin m → Vec m
abbrev Positions (m : ℕ) := Fin m ⊕ Fin m
def generate {m : ℕ} (A : Generator m) (x : Finset (Fin m)) : Vec m := ∑ i ∈ x, A i
def supp {m : ℕ} (v : Vec m) := univ.filter fun i => v i ≠ 0
def readBits {m : ℕ} (s : Finset (Fin m)) : Vec m := fun i => if i ∈ s then 1 else 0

theorem read_support {m : ℕ} (v : Vec m) : readBits (supp v) = v := by
  funext i
  simp only [readBits,supp,mem_filter,mem_univ,true_and]
  generalize v i = z
  revert z
  decide

def oddAccept {m : ℕ} (A : Generator m) (w : Finset (Positions m ⊕ Unit)) :=
  generate A w.toLeft.toLeft = readBits w.toLeft.toRight

open scoped symmDiff in
theorem odd_distance_one {m : ℕ} (A : Generator m) :
    let u : Finset (Positions m ⊕ Unit) := ∅
    oddAccept A u ∧ oddAccept A {Sum.inr ()} ∧
    (u ∆ {Sum.inr ()}).card = 1 := by
  have a : (∅ : Finset (Positions m ⊕ Unit)).toLeft = ∅ := by ext; simp
  have b : ({Sum.inr ()} : Finset (Positions m ⊕ Unit)).toLeft = ∅ := by ext; simp
  have c : (∅ : Finset (Positions m)).toLeft = ∅ := by ext; simp
  have d : (∅ : Finset (Positions m ⊕ Unit)) ∆ {Sum.inr ()} = {Sum.inr ()} := by ext; simp [mem_symmDiff]
  simp [oddAccept,a,b,c,d,generate,readBits,funext_iff]

def budget (m : ℕ) := m^2/(1000*Nat.clog 2 (2*m))
def descriptionBits (m s : ℕ) := s*(9+3*Nat.clog 2 (3*s+2*m+1))

theorem description_short (m : ℕ) (h : 5 ≤ m) :
    2*descriptionBits m (budget m) < m^2 := by
  let L := Nat.clog 2 (2*m)
  have p : 2*m ≤ 2^L := Nat.le_pow_clog (by decide) _
  have pos : 1 ≤ L := by
    by_contra! bad
    rw [show L = 0 by omega,pow_zero] at p
    omega
  have small : budget m ≤ m^2 := Nat.div_le_self ..
  have ports : Nat.clog 2 (3*budget m+2*m+1) ≤ L*3 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_mul]
    apply le_trans _ (Nat.pow_le_pow_left p 3)
    nlinarith [Nat.mul_le_mul_left (m^2) h]
  have a : budget m * (1000*L) ≤ m^2 := Nat.div_mul_le_self ..
  unfold descriptionBits
  have b := Nat.mul_le_mul_left (budget m) (show 9+3*Nat.clog 2 (3*budget m+2*m+1) ≤ 18*L by omega)
  nlinarith [show 0 < m^2 by positivity]

def smallWords (m : ℕ) := (range (2*m/16+1)).biUnion fun j =>
  powersetCard j (univ : Finset (Positions m))

theorem entropy_integer : 16^16 < 2^6*15^15 ∧ 16^16 < 2^8*15^15 := by decide +kernel

theorem entropy_bound (m : ℕ) (hm : 5 ≤ m) : 2*(smallWords m).card < 2^m := by
  let n := 2*m
  have h : (smallWords m).card*15^(n-n/16) ≤ 16^n := by
    have e : (smallWords m).card ≤ ∑ j ∈ range (n/16+1), n.choose j := by
      apply card_biUnion_le.trans
      simp [Positions,n,two_mul]
    apply (Nat.mul_le_mul_right _ e).trans
    rw [sum_mul,show (16:ℕ) = 1+15 by decide,add_pow]
    apply le_trans _ (sum_le_sum_of_subset (range_mono (by omega : n/16+1 ≤ n+1)))
    apply sum_le_sum
    intro j hj
    rw [one_pow,one_mul,Nat.cast_id,mul_comm (15^_)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by have := mem_range.mp hj; omega))
  have t := Nat.pow_le_pow_left h 16
  rw [mul_pow,← pow_mul,← pow_mul,mul_comm n 16,pow_mul 16] at t
  have u := t.trans (Nat.pow_le_pow_left entropy_integer.1.le n)
  rw [mul_pow,← pow_mul,← pow_mul] at u
  have v : (smallWords m).card^16 ≤ 2^(6*n) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 15^(15*n) by positivity)
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))).trans u
  apply (Nat.pow_lt_pow_iff_left (by decide : 16 ≠ 0)).mp
  rw [mul_pow,← pow_mul]
  apply (Nat.mul_le_mul_left _ v).trans_lt
  rw [← pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by unfold n; omega)

def fiber {m : ℕ} (x : Finset (Fin m)) (y : Vec m) :=
  univ.filter fun A : Generator m => generate A x = y

theorem uniform_image {m : ℕ} (x : Finset (Fin m)) (hx : x.Nonempty) (y : Vec m) :
    (fiber x y).card * 2^m ≤ 2^(m^2) := by
  obtain ⟨i,hi⟩ := hx
  let shift := fun v : Vec m => fun j : Fin m => if j = i then v else 0
  let encode := fun p : (fiber x y) × Vec m => p.1.val + shift p.2
  have eq (p : (fiber x y) × Vec m) : generate (encode p) x = y+p.2 := by
    have h := (mem_filter.mp p.1.property).2
    simp [generate,encode,Pi.add_apply,sum_add_distrib,shift,hi,show ∑ j ∈ x, p.1.val j = y from h]
  have inj : Function.Injective encode := by
    intro a b h
    have e := congrArg (fun A => generate A x) h
    change generate (encode a) x = generate (encode b) x at e
    rw [eq,eq] at e
    have k := add_left_cancel e
    unfold encode at h
    rw [k] at h
    exact Prod.ext (Subtype.ext (add_right_cancel h)) k
  simpa [Vec,Generator,ZMod.card,Fintype.card_fun,← pow_mul,pow_two] using
    Fintype.card_le_of_injective _ inj

def failures (m : ℕ) := (smallWords m).biUnion fun w =>
  if w.toLeft.Nonempty then fiber w.toLeft (readBits w.toRight) else ∅

theorem bad_generators (m : ℕ) (hm : 5 ≤ m) : 2*(failures m).card < 2^(m^2) := by
  have e : (failures m).card * 2^m ≤ (smallWords m).card * 2^(m^2) := by
    apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
    rw [sum_mul,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro w _
    split
    next h => exact uniform_image _ h _
    simp
  apply Nat.lt_of_mul_lt_mul_right (a := 2^m)
  rw [mul_assoc,mul_comm (2^(m^2))]
  exact (Nat.mul_le_mul_left 2 e).trans_lt (by
    rw [← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (entropy_bound _ hm) (by positivity))

def good {m : ℕ} (A : Generator m) :=
  ∀ x : Finset (Fin m), x.Nonempty → 2*m/16 < x.card + (supp (generate A x)).card

theorem distance_even {m : ℕ} (A : Generator m) (avoid : A ∉ failures m) : good A := by
  intro x hx
  by_contra! fail
  let w := x.disjSum (supp (generate A x))
  have hw : w ∈ smallWords m := mem_biUnion.mpr
    ⟨w.card,mem_range.mpr (by simp [w]; omega),mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  apply avoid
  exact mem_biUnion.mpr ⟨w,hw,by simp [w,hx,fiber,read_support]⟩

abbrev Supports (m : ℕ) := Fin m → Vec m → Prop
def fits {m : ℕ} (P : Supports m) (A : Generator m) :=
  ∀ i y, P i y ↔ generate A {i} = y

theorem identify {m : ℕ} {P : Supports m} {A B : Generator m}
    (a : fits P A) (b : fits P B) : A = B := by
  funext i
  simpa [generate] using (a i _).mp ((b i _).mpr rfl)

theorem systematic_diagonal (m : ℕ) (hm : 5 ≤ m)
    (decode : (Fin (descriptionBits m (budget m)) → Bool) → Supports m) :
    ∃ A : Generator m, good A ∧ ∀ d, ¬fits (decode d) A := by
  let S := univ.filter fun A => ∃ d, fits (decode d) A
  have hs : S.card ≤ 2^descriptionBits m (budget m) := by
    choose f hf using fun A : S => (mem_filter.mp A.property).2
    have inj : Function.Injective f := by
      intro a b e
      exact Subtype.ext (identify (hf a) (e.symm ▸ hf b))
    simpa using Fintype.card_le_of_injective _ inj
  have a : 2*S.card ≤ 2^(m^2) := by
    apply (Nat.mul_le_mul_left 2 hs).trans
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by have := description_short _ hm; omega)
  have b := bad_generators _ hm
  have c : (S ∪ failures m).card < (univ : Finset (Generator m)).card := by
    apply (card_union_le ..).trans_lt
    simp only [card_univ,Generator,Vec,Fintype.card_fun,ZMod.card,Fintype.card_fin,← pow_mul]
    rw [sq] at a b
    omega
  obtain ⟨A,_,h⟩ := exists_mem_notMem_of_card_lt_card c
  rw [mem_union,not_or] at h
  exact ⟨A,distance_even A h.2,fun d fit => h.1 (mem_filter.mpr ⟨mem_univ _,d,fit⟩)⟩

end RhoFloor.Track117
