module

public import RhoFloor.Frontier.Track67Cleanup
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

@[expose] public section
noncomputable section
namespace RhoFloor.Track90
open Track67 Finset Module Submodule

variable {I X : Type} {n r k u d : ℕ}

/-- Projection forgets the patch coordinates. Earlier faces need not be
disjoint from faces in other books. -/
theorem book_base [DecidableEq X] (L w : ℕ) (earlier : Finset I)
    (faces : I → Finset X) (project : X → ℕ)
    (size : ∀ i ∈ earlier, (faces i).card ≤ 2^w)
    (slots : earlier.card < 2^(L-2*w)) :
    ∃! b : ℕ, b < 2^(L-w) ∧ b ∉ (earlier.biUnion faces).image project ∧
      ∀ c < 2^(L-w), c ∉ (earlier.biUnion faces).image project → b ≤ c := by
  let used := (earlier.biUnion faces).image project
  have small : used.card < 2^(L-w) := by
    apply lt_of_le_of_lt (card_image_le.trans (card_biUnion_le.trans (sum_le_sum size)))
    rw [sum_const,smul_eq_mul]
    by_cases h : 2*w ≤ L
    · convert Nat.mul_lt_mul_of_pos_right slots (show 0 < 2^w by positivity) using 1
      rw [← pow_add,show L-2*w+w = L-w by omega]
    rw [Nat.sub_eq_zero_of_le (by omega : L ≤ 2*w),pow_zero] at slots
    rw [show earlier.card = 0 by omega,zero_mul]
    positivity
  let S := range (2^(L-w)) \ used
  have hS : S.Nonempty := sdiff_nonempty.mpr (fun h => small.not_ge (by
    simpa using card_le_card h))
  have hb := mem_sdiff.mp (S.min'_mem hS)
  have lo (c : ℕ) (hc : c < 2^(L-w)) (hu : c ∉ used) : S.min' hS ≤ c :=
    S.min'_le c (mem_sdiff.mpr ⟨mem_range.mpr hc,hu⟩)
  exact ⟨_,⟨mem_range.mp hb.1,hb.2,lo⟩,fun c h =>
    le_antisymm (h.2.2 _ (mem_range.mp hb.1) hb.2) (lo c h.1 h.2.1)⟩

theorem aggregate_slack (S : Finset I) (L w : I → ℕ) (rank : I → ℝ)
    (pos : ∀ i ∈ S, 0 ≤ rank i)
    (budget : (∑ i ∈ S, rank i) + S.card < ∑ i ∈ S, ((L i:ℝ)-2*w i)) :
    (∑ i ∈ S, (⌈rank i⌉₊ : ℝ)) < (∑ i ∈ S, ((L i - 2*w i : ℕ):ℝ)) ∧
      ∃ i ∈ S, ⌈rank i⌉₊ ≤ L i - 2*w i := by
  have h := sum_le_sum (s := S) (f := fun i => (⌈rank i⌉₊ : ℝ))
    (g := fun i => rank i + 1) (fun i hi => (Nat.ceil_lt_add_one (pos i hi)).le)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at h
  have hd : ∀ i ∈ S, (L i:ℝ) - 2*w i ≤ ((L i - 2*w i : ℕ):ℝ) := by
    intro i _
    by_cases hl : 2*w i ≤ L i
    · rw [Nat.cast_sub hl]; push_cast; exact le_rfl
    have ht : (L i:ℝ) < 2*w i := by exact_mod_cast (not_le.mp hl)
    exact (sub_nonpos.mpr ht.le).trans (by positivity)
  have t := (h.trans_lt budget).trans_le (sum_le_sum hd)
  refine ⟨t,?_⟩
  by_contra! hn
  exact t.not_ge (sum_le_sum (fun i hi => by exact_mod_cast (hn i hi).le))

theorem clipping (L w c : ℕ) :
    ((L-2*w:ℕ):ℤ) - c = L - 2*(w:ℤ) - c + ((2*w-L:ℕ):ℤ) := by omega

def confidence (a δ : ℝ) := max 0 (1-2*a/δ)

theorem threshold_charge {e a δ : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a) (he : a ≤ e)
    (correct : Bool) (triangle : correct = false → δ ≤ a+e) :
    0 ≤ confidence a δ ∧ confidence a δ ≤ 1 ∧
    (if correct then 1-confidence a δ else 1+confidence a δ) ≤ 2*e/δ := by
  have hp : 0 ≤ 2*a/δ := by positivity
  have hs : 2*a/δ ≤ 2*e/δ := by gcongr
  refine ⟨le_max_left ..,max_le (by norm_num) (by linarith),?_⟩
  cases correct
  · have hd := triangle rfl
    simp only [Bool.false_eq_true,↓reduceIte,confidence]
    rw [add_max,max_le_iff]
    constructor
    · rw [le_div_iff₀ hδ]; linarith
    have hh : 2 ≤ 2*a/δ+2*e/δ := by rw [← add_div,le_div_iff₀ hδ]; linarith
    linarith
  · simp only [↓reduceIte,confidence]
    linarith [le_max_right (0:ℝ) (1-2*a/δ)]

theorem queue_safe (L start : ℤ) (cost supply : I → ℤ) (first last : Finset I)
    (positive : ∀ i ∈ first, cost i ≤ supply i) (negative : ∀ i ∈ last, supply i ≤ cost i)
    (init : L ≤ start) (finish : L ≤ start + (∑ i ∈ first, (supply i - cost i)) +
      ∑ i ∈ last, (supply i - cost i)) :
    (∀ A ⊆ first, L ≤ start + ∑ i ∈ A, (supply i - cost i)) ∧
    (∀ A ⊆ last, L ≤ start + (∑ i ∈ first, (supply i - cost i)) + ∑ i ∈ A, (supply i - cost i)) := by
  constructor
  · intro A hA
    exact init.trans (le_add_of_nonneg_right (sum_nonneg fun i hi => sub_nonneg.mpr (positive i (hA hi))))
  intro A hA
  exact finish.trans (add_le_add_right
    (sum_le_sum_of_subset_of_nonpos hA (fun i hi _ => sub_nonpos.mpr (negative i hi))) _)

/-- The first decoding pass recovers the key (including side) and the
two field symbols. Re-encoding excludes malformed input off the image. -/
theorem unambiguous_parse {K P : Type} [Field K] (pack : P → K) (hp : Function.Injective pack)
    (write : I × P × Kˣ → X) (read : X → I × K × K)
    (slots : ∀ i p z, read (write (i,p,z)) = (i,z.val,z.val * pack p)) :
    Function.Injective write ∧
      ∀ x ∈ Set.range write, ∃! a : I × P × Kˣ, write a = x := by
  have inj : Function.Injective write := by
    rintro ⟨i,p,z⟩ ⟨j,q,v⟩ h
    have e := congrArg read h
    rw [slots,slots,Prod.mk.injEq,Prod.mk.injEq] at e
    obtain ⟨rfl,hz,hq⟩ := e
    obtain rfl := Units.ext hz
    obtain rfl := hp (mul_left_cancel₀ z.ne_zero hq)
    rfl
  exact ⟨inj,by rintro _ ⟨a,rfl⟩; exact ⟨a,rfl,fun _ h => inj h⟩⟩

theorem cycle_cancellation (I J A C : Finset (Fin n)) (x y z : Cube n)
    (hi : 0 < I.card) (hj : 0 < J.card) (ha : A.card = I.card)
    (hc : A = I → C.card ≤ J.card) :
    (∑ p : Word I, ∑ q : Word J,
      (Mono A (x + mask I p) * (Mono C (y + mask J q) + Mono C (x + mask I p)) +
       Mono A (y + mask J q) * (Mono C z + Mono C (y + mask J q)) +
       Mono A z * (Mono C (x + mask I p) + Mono C z))) =
    if I = A ∧ J = C then 1 else 0 := by
  rw [cycle_sum hi hj (fun p => Mono A (x + mask I p)) (fun p => Mono C (x + mask I p))
    (fun q => Mono A (y + mask J q)) (fun q => Mono C (y + mask J q)) (Mono A z) (Mono C z)]
  change faceSum I x (Mono A) * faceSum J y (Mono C) = _
  rw [face_exact _ ha.le]
  by_cases he : I = A
  · rw [face_exact _ (hc he.symm)]; simp [he]
  simp [he]

theorem salt_elimination (f : Word (Cube u)) (hm : f ∈ aff (coords id)^d) (hd : d < u) :
    ∑ z : {z : Cube u // z ≠ 0}, f z.val = f 0 :=
  salt_zero _ (low_sum hm (by simpa using hd))

theorem address_volume (put : Layer (Fin n) d × Cube (r+d) ×
    {z : Cube u // z ≠ 0} × Fin 3 → Cube n) (h : Function.Injective put) :
    n.choose d * (2^(r+d) * ((2^u - 1) * 3)) ≤ 2^n := by
  have he := Fintype.card_le_of_injective put h
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,← Nat.card_eq_fintype_card
    (α := Layer (Fin n) d),Set.powersetCard.card,Nat.card_fin] at he
  have hc : Fintype.card {z : Cube u // z ≠ 0} = Fintype.card (Cube u) - 1 := by
    rw [Fintype.card_subtype_compl (fun z : Cube u => z = 0)]
    simp
  simpa only [hc,Cube,Word,Fintype.card_fun,Fintype.card_fin,ZMod.card] using he


/-- A common book for the light weights. Earlier groups are already
charged at their own weights. An eligible translate avoids every
earlier projection, and choosing the minimum removes all ties. -/
theorem shared_book [DecidableEq X] (L w : ℕ) (groups : Finset I)
    (eligible : Finset ℕ) (faces : I → Finset X) (project : X → ℕ)
    (fit : groups.card ≤ L+1) (many : 2^(L-w) ≤ 2*eligible.card)
    (charge : ∀ i ∈ groups, 8*(L+1)*(faces i).card ≤ 2^(L-w)) :
    ∃! b, b ∈ eligible ∧ b ∉ (groups.biUnion faces).image project ∧
      ∀ c ∈ eligible, c ∉ (groups.biUnion faces).image project → b ≤ c := by
  let used := (groups.biUnion faces).image project
  have hu : 8*(L+1)*used.card ≤ (L+1)*2^(L-w) := by
    apply le_trans (Nat.mul_le_mul_left _ (card_image_le.trans card_biUnion_le))
    rw [Finset.mul_sum]
    apply le_trans (sum_le_sum charge)
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ fit
  have h : 8*used.card ≤ 2^(L-w) := Nat.le_of_mul_le_mul_left
    (by rw [← mul_assoc,mul_comm (L+1)]; exact hu) (Nat.succ_pos L)
  have pos : 0 < 2^(L-w) := by positivity
  let S := eligible \ used
  have hs : S.Nonempty := sdiff_nonempty.mpr (fun he => by
    have : eligible.card ≤ used.card := card_le_card he
    omega)
  obtain ⟨hb,hb'⟩ := mem_sdiff.mp (S.min'_mem hs)
  have lo (c) (hc : c ∈ eligible) (hn : c ∉ used) : S.min' hs ≤ c :=
    S.min'_le c (mem_sdiff.mpr ⟨hc,hn⟩)
  exact ⟨_,⟨hb,hb',lo⟩,fun _ hc => le_antisymm (hc.2.2 _ hb hb') (lo _ hc.1 hc.2.1)⟩

theorem pilot_charge (S : Finset I) (w cost : I → ℕ) (L D : ℕ)
    (h : ∀ i ∈ S, cost i = 0 ∨ (cost i = 1 ∧ 165*L ≤ 1000*w i) ∨
      (cost i = 2 ∧ 330*L ≤ 1000*w i)) (hw : ∑ i ∈ S, w i ≤ D)
    (pilot : 1000*D*1000 < 995*165*L*S.card) :
    1000*(∑ i ∈ S, cost i) < 995*S.card := by
  have hl : 0 < 165*L := by
    by_contra! he
    rw [show L = 0 by omega] at pilot
    simp at pilot
  have hle : 165*L*(∑ i ∈ S, cost i) ≤ 1000*D := by
    apply le_trans _ (Nat.mul_le_mul_left 1000 hw)
    rw [Finset.mul_sum,Finset.mul_sum]
    apply sum_le_sum
    intro i hi
    rcases h i hi with e|⟨e,he⟩|⟨e,he⟩ <;> rw [e] <;> omega
  apply lt_of_mul_lt_mul_left _ hl.le
  nlinarith

theorem decoder_average (S : Finset I) (e a : I → ℝ) (correct : I → Bool) (δ : ℝ)
    (hd : 0 < δ) (ha : ∀ i ∈ S, 0 ≤ a i) (he : ∀ i ∈ S, a i ≤ e i)
    (ht : ∀ i ∈ S, correct i = false → δ ≤ a i + e i) :
    (∑ i ∈ S, if correct i then 1-confidence (a i) δ else 1+confidence (a i) δ) ≤
      2*(∑ i ∈ S, e i)/δ := by
  rw [Finset.mul_sum,div_eq_mul_inv,Finset.sum_mul]
  exact sum_le_sum fun i hi => by rw [← div_eq_mul_inv]; exact (threshold_charge hd (ha i hi) (he i hi) (correct i) (ht i hi)).2.2

end RhoFloor.Track90
