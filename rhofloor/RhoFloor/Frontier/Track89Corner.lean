module

public import RhoFloor.Frontier.Track89Recovery

@[expose] public section
namespace RhoFloor.Track89

open Matrix Finset
open scoped Matrix
noncomputable section
variable {n r : ℕ}

theorem binary_center (A : Rect r r) (h : ∀ B, A * B = B * A) : A = 0 ∨ A = 1 := by
  by_cases hr : 0 < r
  · let k : Fin r := ⟨0,hr⟩
    have eq (i j) : A i j = if j = i then A k k else 0 := by
      have e := congrArg (fun M : Rect r r => M i k) (h (single j k 1))
      by_cases hi : i = j <;> simpa [Matrix.mul_apply,single_apply,hi,eq_comm] using e
    rcases (by decide : ∀ x : Bit, x = 0 ∨ x = 1) (A k k) with hz|ho
    · left; ext i j; simp [eq i j,hz]
    right; ext i j; simp [eq i j,ho,Matrix.one_apply,eq_comm]
  left; ext i; exact False.elim (hr (Nat.zero_lt_of_lt i.isLt))

theorem orientation (H K : Rect r r) (h : ∀ B, H*B = B*H) (k : ∀ B, K*B = B*K)
    (ne : H ≠ K) : (H = 1 ∧ K = 0) ∨ (H = 0 ∧ K = 1) := by
  rcases binary_center H h with h₁|h₁ <;> rcases binary_center K k with h₂|h₂ <;> grind

theorem inner_inverse (A : Rect r r) : ∃ H : Rect r r, A*H*A = A := by
  let f := A.toLin'
  let g := f.rangeRestrict
  obtain ⟨s,hs⟩ := g.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr
    (by rintro ⟨v,x,rfl⟩; exact ⟨x,rfl⟩))
  obtain ⟨p,hp⟩ := (LinearMap.range f).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  refine ⟨Matrix.toLin'.symm (s.comp p),Matrix.toLin'.injective ?_⟩
  rw [Matrix.toLin'_mul,Matrix.toLin'_mul,LinearEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro x
  have eq := LinearMap.congr_fun hp (g x)
  change p (f x) = g x at eq
  change f (s (p (f x))) = f x
  rw [eq]
  exact congrArg Subtype.val (LinearMap.congr_fun hs (g x))

theorem corner_step (A : Rect r r) (hn : A ≠ 0) (hr : A.rank < r) :
    ∃ H : Rect r r, A*H*A = A ∧ (A*H)*(A*H) = A*H ∧ A*H ≠ 0 ∧
      (A*H).rank = A.rank ∧ (A*H).rank < r := by
  obtain ⟨H,h⟩ := inner_inverse A
  have e : (A*H).rank = A.rank := le_antisymm (rank_mul_le_left _ _)
    (by simpa only [h] using rank_mul_le_left (A*H) A)
  exact ⟨H,h,by rw [← Matrix.mul_assoc,h],fun hz => hn (by simpa [hz] using h.symm),
    e,e.trans_lt hr⟩

theorem primitive_chart (hr : r < n) (L : Input n r ≃ₗ[Bit] Input n r)
    (T : Rect n n ≃ₗ[Bit] Rect n n) (P Q : (Rect n n)ˣ)
    (a b : Fin r → Bit) (h : b ⬝ᵥ a = 1) :
    let e := vecMulVec a b
    let x := fun i => L.symm (vecMulVec ((P : Rect n n).col i) b,0)
    let y := fun j => L.symm (0,vecMulVec a ((Q : Rect n n).row j))
    let B := fun i j => polar (scrambled L T) (x i) (y j)
    e * e = e ∧ (∀ i, (L (x i)).1 * e = (L (x i)).1) ∧
      (∀ j, e * (L (y j)).2 = (L (y j)).2) ∧
      (∀ i j, B i j = T (vecMulVec ((P : Rect n n).col i) ((Q : Rect n n).row j))) ∧
      (∑ i, B i i) = T (↑(P*Q)) ∧ ∀ z, scrambled L T z ≠ ∑ i, B i i := by
  intro e x y B
  have hb (i j) : B i j = T (vecMulVec ((P : Rect n n).col i) ((Q : Rect n n).row j)) := by
    simp [B,x,y,polar_scramble,beta,vecMulVec_mul_vecMulVec,h]
  have he : (∑ i, B i i) = T (↑(P*Q)) := by
    simp only [hb,← map_sum]
    congr 1
    ext i j
    simp [Matrix.sum_apply,Matrix.mul_apply,vecMulVec_apply]
  refine ⟨by simp [e,vecMulVec_mul_vecMulVec,h],by simp [e,x,vecMulVec_mul_vecMulVec,h],
    by simp [e,y,vecMulVec_mul_vecMulVec,h],hb,he,?_⟩
  intro z hz
  rw [he] at hz
  have t := uv_rank (L z).1 (L z).2
  rw [T.injective hz,rank_unit,Fintype.card_fin] at t
  omega
