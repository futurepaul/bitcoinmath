module
public import RhoFloor.Frontier.Track112Fibers
public import RhoFloor.Frontier.Track112Folding

@[expose] public section
noncomputable section
namespace RhoFloor.Track116
open Finset Track112
open scoped Classical

open Track105
variable {X : Type} [AddCommGroup X] [Module Bit X] [Fintype X]
variable {b t u a s w r : ℕ}

theorem two_placements (F : Finset (Cube r)) (A B : Finset (Fin r))
    (dis : Disjoint A B) (first last : Cube r)
    (placeA : ∀ y, (∀ i ∈ A, y i = first i) → y ∈ F)
    (placeB : ∀ y, (∀ i ∈ B, y i = last i) → y ∈ F) :
    ∀ i, ∃ x ∈ F, ∃ y ∈ F, x-y = Pi.single i 1 := by
  have axis (S : Finset (Fin r)) (z : Cube r) (i) (off : i ∉ S)
      (place : ∀ y, (∀ j ∈ S, y j = z j) → y ∈ F) :
      ∃ x ∈ F, ∃ y ∈ F, x-y = Pi.single i 1 := by
    refine ⟨Pi.single i 1+z,place _ ?_,z,place _ (by simp),by abel⟩
    intro j hj
    have ne : j ≠ i := fun e => off (e ▸ hj)
    simp [ne]
  intro i
  by_cases h : i ∈ A
  · exact axis B last i (disjoint_left.mp dis h) placeB
  exact axis A first i h placeA

-- Projection to the record bits removes only the output address.
theorem product_obstruction (G : X → Cube b) (π : Cube b → Cube r)
    (L : X →ₗ[Bit] Cube r) (H : Cube t →ₗ[Bit] Cube r) (c : Cube r) (z : X → Cube t)
    (eq : ∀ x, π (G x) = c + L x + H (z x))
    (axes : ∀ i, ∃ x y, π (G x)-π (G y) = Pi.single i 1) :
    2^r ≤ #(univ.image G)*2^t := by
  choose x y h using axes
  let T := L.coprod H
  have unit (i) : T (x i-y i,z (x i)-z (y i)) = Pi.single i 1 := by
    rw [← h,eq,eq]
    change L (x i-y i)+H (z (x i)-z (y i)) = _
    rw [map_sub,map_sub]; abel
  have onto : Function.Surjective T := by
    intro v
    refine ⟨∑ i, v i • (x i-y i,z (x i)-z (y i)),?_⟩
    rw [map_sum]
    simp_rw [map_smul,unit]
    ext j
    simp [Pi.single_apply]
  let decode := fun p : Cube b × Cube t => π p.1 + H p.2
  have cover : (univ : Finset (Cube r)) ⊆ (univ.image G ×ˢ univ).image decode := by
    intro v _
    obtain ⟨⟨i,j⟩,e⟩ := onto (v-c)
    change L i+H j = v-c at e
    refine mem_image.mpr ⟨(G i,j-z i),mem_product.mpr ⟨mem_image_of_mem _ (mem_univ i),mem_univ _⟩,?_⟩
    change π (G i)+H (j-z i) = v
    rw [eq,map_sub]
    calc
      _ = c+(L i+H j) := by abel
      _ = _ := by rw [e]; abel
  simpa [Cube,Bit] using (card_le_card cover).trans card_image_le

def stable (F : Finset (Cube b)) (v : Cube b) := ∀ y ∈ F, y+v ∈ F

omit [Fintype X] in
theorem kernel_products (raw : X →ₗ[Bit] Cube u) (z : X → Cube t)
    (tri : ∀ i x y, raw x = raw y → (∀ j < i, z x j = z y j) → z x i = z y i)
    (x h : X) (zero : raw h = 0) : z (x+h) = z x := by
  funext i
  induction i using WellFounded.induction
      (show WellFounded ((· < ·) : Fin t → Fin t → Prop) from wellFounded_lt) with
  | h i ih => exact tri i _ _ (by simp [zero]) ih

theorem kernel_translation (raw : X →ₗ[Bit] Cube u) (G : X → Cube b)
    (B : X →ₗ[Bit] Cube b) (c : Cube b) (z : X → Cube t) (read : Cube t → Cube b)
    (eq : ∀ x, G x = c+B x+read (z x))
    (tri : ∀ i x y, raw x = raw y → (∀ j < i, z x j = z y j) → z x i = z y i)
    (x y : X) (same : raw x = raw y) : stable (univ.image G) (G x-G y) := by
  have zero : raw (x-y) = 0 := by rw [map_sub,same,sub_self]
  have e := kernel_products raw z tri y (x-y) zero
  rw [add_sub_cancel] at e
  intro v hv
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  refine mem_image.mpr ⟨i+(x-y),mem_univ _,?_⟩
  simp only [eq,map_add,map_sub,kernel_products raw z tri i _ zero,e]
  abel

-- For a fixed raw address, the image translates into the stabilizer.
omit [AddCommGroup X] [Module Bit X] in
theorem raw_obstruction (G : X → Cube b) (raw : X → Cube u)
    (shift : Cube r →ₗ[Bit] Cube b)
    (symm : ∀ x y, raw x = raw y → stable (univ.image G) (G x-G y))
    (broken : ∀ h ≠ 0, ¬stable (univ.image G) (shift h)) :
    #(univ.image G)*2^r ≤ 2^u*2^b := by
  let F := univ.image G
  have wit (v : F) : ∃ x, G x = v.val := (by obtain ⟨x,_,e⟩ := mem_image.mp v.property; exact ⟨x,e⟩)
  choose pick hp using wit
  let enc := fun a : F × Cube r => (raw (pick a.1),a.1.val+shift a.2)
  have inj : Function.Injective enc := by
    rintro ⟨x,i⟩ ⟨y,j⟩ e
    obtain ⟨r₀,eq⟩ := Prod.mk.inj e
    change x.val+shift i = y.val+shift j at eq
    have h := symm _ _ r₀
    rw [hp,hp] at h
    have same : j-i = 0 := by
      by_contra ne
      apply broken _ ne
      rw [map_sub,show shift j-shift i = x.val-y.val by
        calc
          _ = (y.val+shift j)-(y.val+shift i) := by abel
          _ = _ := by rw [← eq]; abel]
      exact h
    have ji := sub_eq_zero.mp same
    subst j
    exact Prod.ext (Subtype.ext (add_right_cancel eq)) rfl
  have h := Fintype.card_le_of_injective enc inj
  rw [Fintype.card_prod,Fintype.card_coe] at h
  simpa [F,Cube,Bit] using h

theorem raw_three_quarters (C b u loss r δ : ℕ)
    (support : 2^b ≤ C*2^loss) (raw : C*2^r ≤ 2^u*2^b)
    (cost : 8*loss ≤ b+δ) (bank : 7*b ≤ 8*r+δ) : 3*b ≤ 4*u+δ := by
  have h : 2^b * 2^r ≤ 2^u * 2^b * 2^loss := (Nat.mul_le_mul_right (2^r) support).trans (by
    rw [mul_right_comm]; exact Nat.mul_le_mul_right _ raw)
  rw [← pow_add,← pow_add,← pow_add] at h
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  omega

def bankAddress (base w low : ℕ) := base*2^w+low

theorem bank_legal (base w low m : ℕ) (h : low < 2^w) (fit : (base+1)*2^w ≤ m) :
    bankAddress base w low < m ∧ (bankAddress base w low)%m = bankAddress base w low := by
  rw [add_mul,one_mul] at fit
  have e : bankAddress base w low < m := by unfold bankAddress; omega
  exact ⟨e,Nat.mod_eq_of_lt e⟩

abbrev Dual (s w : ℕ) := Fin s → Bool → Cube w

theorem dual_size (s w : ℕ) : Fintype.card (Dual s w) = 2^(2*w*s) := by
  simp only [Dual,Cube,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,show Fintype.card Bit = 2 by decide,← pow_mul]
  rw [mul_comm w 2]

theorem break_bank (h : Dual s w) (ne : h ≠ 0) (bit : Bool) :
    ∃ i j, ∃ bank : Cube w → Bool, bank 0 = bit ∧ bank (0+h i j) ≠ bit := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hi
  change h i j ≠ 0 at hj
  exact ⟨i,j,fun v => if v = 0 then bit else !bit,by simp,by simp [hj]⟩

end RhoFloor.Track116
