module

public import RhoFloor.Frontier.Track96Chart
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section
namespace RhoFloor.Track96

open Finset Module Submodule
noncomputable section
variable {n d : ℕ}

abbrev Square (n : ℕ) := Fin n → Row n

def good (n d : ℕ) : Finset (Square n) := univ.filter fun y => weight d y ≤ d

def inflate (s : Finset (Fin n)) (d : ℕ)
    (w : (Fin n → Row d) × (↥s → Row (n-d))) : Square n :=
  fun i j => if h : j.val < d then w.1 i ⟨j.val,h⟩ else
    if hi : i ∈ s then w.2 ⟨i,hi⟩ ⟨j.val-d,by omega⟩ else 0

theorem chart_count (hd : d ≤ n) :
    (good n d).card ≤ 2^(n*d+n+d*(n-d)) := by
  let L := (univ : Finset (Finset (Fin n))).filter fun s => s.card ≤ d
  let T := fun s : Finset (Fin n) => univ.image (inflate s d)
  have sub : good n d ⊆ L.biUnion T := by
    intro y hy
    let s := univ.filter (fun i => (pivots d (y i)).Nonempty)
    have hs : s.card ≤ d := by
      have he := (mem_filter.mp hy).2
      simpa [weight,active,sum_boole,s] using he
    refine mem_biUnion.mpr ⟨s,mem_filter.mpr ⟨mem_univ _,hs⟩,mem_image.mpr
      ⟨(fun i j => y i ⟨j.val,by omega⟩,fun i j => y i ⟨j.val+d,by omega⟩),mem_univ _,?_⟩⟩
    funext i j
    unfold inflate
    split
    · rfl
    split
    · apply congrArg (y i)
      exact Fin.ext (by simp; omega)
    rename_i hi
    have h : ¬(pivots d (y i)).Nonempty := fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact (no_tail h j (by omega)).symm
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  have lt (s) (h : s ∈ L) : (T s).card ≤ 2^(n*d+d*(n-d)) := by
    apply card_image_le.trans
    simp only [card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,
      Row,Bit,ZMod.card,← pow_mul,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have := Nat.mul_le_mul_right (n-d) (mem_filter.mp h).2
    nlinarith
  apply (sum_le_sum lt).trans
  rw [sum_const,smul_eq_mul]
  have hl : L.card ≤ 2^n := (card_le_univ L).trans (by simp)
  apply (Nat.mul_le_mul_right _ hl).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem chart_budget (hn : n = 4*d) (hd : 4 ≤ d) :
    (good n d).card ≤ 2^(2*n*d) ∧ n*n = 2*(2*n*d) := by
  subst n
  refine ⟨(chart_count (by omega : d ≤ 4*d)).trans (Nat.pow_le_pow_right (by decide) ?_),by ring⟩
  rw [show 4*d-d = 3*d by omega]
  nlinarith

def padWord (n d : ℕ) (w : Fin n → Row (2*d)) : Square n :=
  fun i j => if hj : j.val < 2*d then w i ⟨j.val,hj⟩ else 0

theorem leading_zeros (h : 2*d ≤ n) :
    Function.Injective (padWord n d) ∧ (univ.image (padWord n d)).card = 2^(2*n*d) := by
  have inj : Function.Injective (padWord n d) := by
    intro x y eq
    funext i j
    simpa [padWord] using congrFun (congrFun eq i) (⟨j.val,by omega⟩ : Fin n)
  refine ⟨inj,?_⟩
  rw [card_image_of_injective _ inj]
  simp only [card_univ,Row,Fintype.card_fun,Fintype.card_fin,Bit,ZMod.card,← pow_mul]
  congr 1
  ring

def allActive (n d : ℕ) : Finset (Square n) := univ.filter (fun y => weight d y = n)

theorem tail_room (hn : n = 4*d) (hd : 4 ≤ d) :
    2^(2*n*d) < (allActive n d).card := by
  let f : (Fin n → Row (n-1)) → Square n :=
    fun w i j => if h : j.val < n-1 then w i ⟨j.val,h⟩ else 1
  have inj : Function.Injective f := by
    intro x y eq
    funext i j
    simpa [f] using congrFun (congrFun eq i) (⟨j.val,by omega⟩ : Fin n)
  have sub : univ.image f ⊆ allActive n d := by
    intro y hy
    obtain ⟨w,_,rfl⟩ := mem_image.mp hy
    have h (i) : active d (f w i) = 1 := by
      have hx : (pivots d (f w i)).Nonempty :=
        ⟨⟨n-1,by omega⟩,mem_filter.mpr ⟨mem_univ _,by simp; omega,by simp [f]⟩⟩
      simp [active,hx]
    exact mem_filter.mpr ⟨mem_univ _,by simp [weight,h]⟩
  apply lt_of_lt_of_le _ (card_le_card sub)
  rw [card_image_of_injective _ inj]
  simp only [card_univ,Row,Fintype.card_fun,Fintype.card_fin,Bit,ZMod.card,← pow_mul]
  apply pow_lt_pow_right₀ (by decide)
  rw [mul_right_comm]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)

theorem decoder (hn : n = 4*d) (hd : 4 ≤ d) :
    ∃ D : Equiv.Perm (Square n),
      (∀ x, finrank Bit (span Bit (Set.range x)) ≤ d → ∃ w, D (padWord n d w) = x) ∧
      ∀ x, d < weight d (chart n (standard n) x) → weight d (chart n (standard n) x) < n →
        ∀ w, D (padWord n d w) ≠ x := by
  let C := Equiv.ofBijective _ (chart_perm (m := n) (standard n))
  let A := univ.image (padWord n d)
  have hc : A.card = 2^(2*n*d) := (leading_zeros (by omega : 2*d ≤ n)).2
  obtain ⟨B,hB,hsub,hcard⟩ := exists_subsuperset_card_eq
    (subset_union_left (s₁ := good n d) (s₂ := allActive n d))
    (show (good n d).card ≤ A.card by rw [hc]; exact (chart_budget hn hd).1)
    (le_trans (hc.le.trans (tail_room hn hd).le) (card_le_card subset_union_right))
  let e : ↥A ≃ ↥B := Fintype.equivOfCardEq (by simp [hcard])
  let P : Equiv.Perm (Square n) := Equiv.extendSubtype e
  refine ⟨P.trans C.symm,?_,?_⟩
  · intro x hx
    have h : C x ∈ B := hB (mem_filter.mpr ⟨mem_univ _,low_rank_chart x hx⟩)
    obtain ⟨⟨u,hu⟩,he⟩ := e.surjective ⟨C x,h⟩
    obtain ⟨w,_,rfl⟩ := mem_image.mp hu
    refine ⟨w,?_⟩
    change C.symm (P _) = x
    apply C.symm_apply_eq.mpr
    exact (Equiv.extendSubtype_apply_of_mem e _ hu).trans (congrArg Subtype.val he)
  intro x hx hx' w hw
  have h : padWord n d w ∈ A := mem_image.mpr ⟨w,mem_univ _,rfl⟩
  have eq : P (padWord n d w) = C x := C.symm_apply_eq.mp hw
  have hb : C x ∈ B := by
    rw [← eq,show P = Equiv.extendSubtype e from rfl,Equiv.extendSubtype_apply_of_mem e _ h]
    exact Subtype.property _
  rcases mem_union.mp (hsub hb) with he|he
  · exact hx.not_ge (mem_filter.mp he).2
  exact hx'.ne (mem_filter.mp he).2
