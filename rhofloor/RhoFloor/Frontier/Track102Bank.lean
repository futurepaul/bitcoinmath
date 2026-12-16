module
public import RhoFloor.Frontier.Track102Price
public import RhoFloor.Frontier.Track102Shortcuts
public import RhoFloor.Frontier.Track102Readout

@[expose] public section
noncomputable section
namespace RhoFloor.Track102
open Module Finset
open scoped Classical

/-- A changed pair has three possible nonzero values. -/
theorem code_volume (b w : ℕ) :
    #{z : Fin b → Fin 4 | #{i | z i ≠ 0} ≤ w} ≤
      ∑ j ∈ range (w+1), b.choose j * 3^j := by
  let S := fun z : Fin b → Fin 4 => univ.filter (fun i => z i ≠ 0)
  let fiber := fun s : Finset (Fin b) => univ.filter (fun z => S z = s)
  have each (s : Finset (Fin b)) : (fiber s).card ≤ 3^s.card := by
    let f := fun z : fiber s => fun i : s =>
      (⟨z.val i, (mem_filter.mp (show i.val ∈ S z.val by
        rw [(mem_filter.mp z.property).2]; exact i.property)).2⟩ : {a : Fin 4 // a ≠ 0})
    have inj : Function.Injective f := by
      intro x y he
      apply Subtype.ext
      funext i
      by_cases h : i ∈ s
      · exact congrArg Subtype.val (congrFun he ⟨i,h⟩)
      have zero (z : fiber s) : z.val i = 0 := by
        by_contra nz
        exact h ((mem_filter.mp z.property).2 ▸ (show i ∈ S z.val from mem_filter.mpr ⟨mem_univ _,nz⟩))
      rw [zero,zero]
    have h := Fintype.card_le_of_injective f inj
    rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_coe,
      show Fintype.card {a : Fin 4 // a ≠ 0} = 3 by decide] at h
    exact h
  let shell := fun j => (univ.powersetCard j).biUnion fiber
  apply le_trans (b := ((range (w+1)).biUnion shell).card)
  · apply card_le_card
    intro z hz
    exact mem_biUnion.mpr ⟨(S z).card,mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hz).2),
      mem_biUnion.mpr ⟨S z,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩⟩
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro j _
  rw [show b.choose j = ((univ : Finset (Fin b)).powersetCard j).card by simp]
  exact card_biUnion_le_card_mul _ _ _ (fun s hs => (each s).trans_eq
    (congrArg (fun d => 3^d) (mem_powersetCard.mp hs).2))

theorem distance_union {I : Type} [Fintype I] (n h b w : ℕ)
    (rows : I → Cube (n+h) → Fin b → Fin 4)
    (flat : ∀ x, x ≠ 0 → ∀ z, #{i | rows i x = z} * 2^(2*b) ≤ Fintype.card I) :
    #{i | ∃ x, x ≠ 0 ∧ #{j | rows i x j ≠ 0} ≤ w} * 2^(2*b) ≤
      2^(n+h) * (∑ j ∈ range (w+1), b.choose j * 3^j) * Fintype.card I := by
  let S := univ.filter (fun z : Fin b → Fin 4 => #{i | z i ≠ 0} ≤ w)
  let X := (univ : Finset (Cube (n+h))).erase 0
  let P := X ×ˢ S
  let E := fun p : Cube (n+h) × (Fin b → Fin 4) => univ.filter (fun i => rows i p.1 = p.2)
  have size : P.card ≤ 2^(n+h) * (∑ j ∈ range (w+1), b.choose j * 3^j) := by
    rw [card_product]
    apply Nat.mul_le_mul _ (code_volume b w)
    simpa [Cube,Bit,ZMod.card] using (show X.card ≤ (univ : Finset (Cube (n+h))).card from card_erase_le)
  apply le_trans (b := (∑ p ∈ P, (E p).card)*2^(2*b))
  · apply Nat.mul_le_mul_right
    apply le_trans _ card_biUnion_le
    apply card_le_card
    intro i hi
    obtain ⟨x,hx,h⟩ := (mem_filter.mp hi).2
    exact mem_biUnion.mpr ⟨(x,rows i x),mem_product.mpr ⟨mem_erase.mpr ⟨hx,mem_univ _⟩,
      mem_filter.mpr ⟨mem_univ _,h⟩⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  rw [sum_mul]
  have h := sum_le_card_nsmul P (fun p => (E p).card*2^(2*b)) (Fintype.card I) (fun p hp =>
    flat p.1 (mem_erase.mp (mem_product.mp hp).1).1 p.2)
  exact h.trans (Nat.mul_le_mul_right _ size)

theorem changed_anchor {n h b w : ℕ} (Z : Cube n → Cube h)
    (code : Cube n × Cube h → Fin b → Pair)
    (dist : ∀ z, z ≠ 0 → w ≤ #{j | code z j ≠ 0})
    (x v : Cube n) (ne : v ≠ 0) :
    w ≤ #{j | code (v,Z (x+v)-Z x) j ≠ 0} :=
  dist _ (fun h => ne (congrArg Prod.fst h))

theorem active_variation : ∀ L M l u z : Bit,
    ((L+l)*(M+z+u) - L*(M+z)) - ((L+l)*(M+u)-L*M) = l*z := by decide

theorem variation_rank {V E : Type} [AddCommGroup V] [Module Bit V] [FiniteDimensional Bit V]
    [AddCommGroup E] [Module Bit E] [FiniteDimensional Bit E]
    (r : ℕ) (diff : V →ₗ[Bit] Cube (r+1)) (mask : V →ₗ[Bit] E) :
    finrank Bit mask.range ≤ finrank Bit (mask.domRestrict diff.ker).range + (r+1) := by
  let D := mask.domRestrict diff.ker
  have sub : finrank Bit D.ker ≤ finrank Bit mask.ker := by
    let L := (diff.ker.subtype.comp D.ker.subtype).codRestrict mask.ker (fun x => x.property)
    exact LinearMap.finrank_le_finrank_of_injective (f := L)
      (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun t : mask.ker => (t : V)) h)))
  have a := D.finrank_range_add_finrank_ker
  have b := mask.finrank_range_add_finrank_ker
  have c := diff.finrank_range_add_finrank_ker
  have d := diff.range.finrank_le
  rw [show finrank Bit (Cube (r+1)) = r+1 by simp [Cube]] at d
  change _ ≤ finrank Bit D.range + _
  omega

theorem difference_failures (b active T r : ℕ) (rank : ℕ → ℕ)
    (changed failed : Finset ℕ) (inside : changed ⊆ range b) (many : active ≤ changed.card)
    (stuck : rank b ≤ T*r) (inc : Monotone rank)
    (gain : ∀ i ∈ changed, i ∉ failed → rank i < rank (i+1)) :
    active ≤ failed.card + T*r := by
  have h : (changed \ failed).card ≤ rank b := by
    have e : ∀ n, ((changed \ failed) ∩ range n).card ≤ rank n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [range_add_one]
        by_cases h : n ∈ changed \ failed
        · rw [inter_insert_of_mem h,card_insert_of_notMem (by simp)]
          have g := gain n (mem_sdiff.mp h).1 (mem_sdiff.mp h).2
          omega
        rw [inter_insert_of_notMem h]
        exact ih.trans (inc (by omega))
    simpa [inter_eq_left.mpr (sdiff_subset.trans inside : changed \ failed ⊆ range b)] using e b
  have size : changed.card ≤ (changed \ failed).card + failed.card := card_le_card_sdiff_add_card
  omega

theorem bank_bill (p b g t J n : ℕ) (lam : ℝ) (hp : (p:ℝ) ≤ (1+lam)*n+1)
    (hb : (b:ℝ) ≤ (1/2+2*lam)*n+1) (hg : (g:ℝ) ≤ lam*n) (ht : (t:ℝ) ≤ lam*n)
    (degree : ℕ) (read : degree ≤ 3 * max 4 (2*J)) :
    (p:ℝ)+b+g+2*t ≤ (3/2+6*lam)*n+2 ∧ degree ≤ 12+6*J := by
  exact ⟨by linarith,by omega⟩

end RhoFloor.Track102
