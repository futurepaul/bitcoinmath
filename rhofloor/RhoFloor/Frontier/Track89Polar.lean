module

public import RhoFloor.Frontier.Track89Adjoint

@[expose] public section
namespace RhoFloor.Track89
open Matrix Finset
open scoped Matrix
noncomputable section
variable {n r : ℕ}

def probeU (i : Fin n) (k : Fin r) : Input n r := (single i k 1,0)
def probeV (k : Fin r) (j : Fin n) : Input n r := (0,single k j 1)

theorem unit_probe (i j : Fin n) (k l : Fin r) :
    beta (probeU i k) (probeV l j) = if k = l then single i j 1 else 0 := by
  simp only [beta,probeU,probeV,Matrix.zero_mul,add_zero]
  by_cases h : k = l
  · subst l
    simp [single_mul_single_same]
  rw [ite_eq_right h,single_mul_single_of_ne _ _ _ _ h]

def polarTable {X : Type} [Add X] (f : X → Bit) : Matrix X X Bit := of (polar f)

private theorem unit_detect (H : Rect n n →ₗ[Bit] Bit) (h : H ≠ 0) :
    ∃ i j, H (single i j 1) = 1 := by
  by_contra! hn
  apply h
  ext M
  have e : M = ∑ i, ∑ j, M i j • single i j (1 : Bit) := by
    ext i j
    simp [Matrix.sum_apply,Matrix.single_apply,ite_and]
  rw [e,map_sum]
  have hz (i j) : H (single i j 1) = 0 :=
    (by decide : ∀ x : Bit, x ≠ 1 → x = 0) _ (hn i j)
  simp only [map_sum,map_smul,hz,smul_zero,sum_const_zero,LinearMap.zero_apply]

theorem polar_lower (L : Input n r ≃ₗ[Bit] Input n r) (T : Rect n n ≃ₗ[Bit] Rect n n)
    (H : Rect n n →ₗ[Bit] Bit) (h : H ≠ 0) :
    2*r ≤ (polarTable (fun x => H (scrambled L T x))).rank := by
  let F := H.comp T.toLinearMap
  have hf : F ≠ 0 := by
    intro he
    apply h
    ext x
    simpa [F] using DFunLike.congr_fun he (T.symm x)
  obtain ⟨i,j,hij⟩ := unit_detect F hf
  let a : Fin r ⊕ Fin r → Input n r := Sum.elim (probeU i) (fun k => probeV k j)
  let b : Fin r ⊕ Fin r → Input n r := Sum.elim (fun k => probeV k j) (probeU i)
  let M := polarTable (fun x => H (scrambled L T x))
  have he : M.submatrix (L.symm ∘ a) (L.symm ∘ b) = 1 := by
    ext k l
    change polar (fun x => H (scrambled L T x)) (L.symm (a k)) (L.symm (b l)) = _
    simp only [polar,← map_sub]
    rw [← polar,polar_scramble,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    change F (beta (a k) (b l)) = _
    cases k with
    | inl k =>
      cases l with
      | inl l => simp [a,b,unit_probe,apply_ite F,hij,Matrix.one_apply]
      | inr l => simp [a,b,probeU,beta]
    | inr k =>
      cases l with
      | inl l => simp [a,b,probeV,beta]
      | inr l =>
        rw [beta_comm]
        simp [a,b,unit_probe,apply_ite F,hij,Matrix.one_apply,eq_comm]
  have ht := rank_submatrix_le M (L.symm ∘ a) (L.symm ∘ b)
  rw [he,rank_one,Fintype.card_sum,Fintype.card_fin,← two_mul] at ht
  exact ht

def goldreich (a b c d e : Fin n) (x : Fin n → Bit) :=
  x a + x b + x c + x d * x e

theorem p5_rank (a b c d e : Fin n) :
    (polarTable (goldreich a b c d e)).rank ≤ 2 := by
  let U : Matrix (Fin n → Bit) (Fin 2) Bit := of fun x k => if k = 0 then x d else x e
  let V : Matrix (Fin 2) (Fin n → Bit) Bit := of fun k x => if k = 0 then x e else x d
  have h : polarTable (goldreich a b c d e) = U * V := by
    ext x y
    simp [U,V,polarTable,polar,goldreich,Matrix.mul_apply,Fin.sum_univ_two]
    ring
  rw [h]
  exact (rank_mul_le_left U V).trans (by simpa using U.rank_le_card_width)

theorem p5_separation (hr : 2 ≤ r) (L : Input n r ≃ₗ[Bit] Input n r)
    (T : Rect n n ≃ₗ[Bit] Rect n n) (H : Rect n n →ₗ[Bit] Bit) (h : H ≠ 0)
    {m : ℕ} (a b c d e : Fin m) (A : Input n r ≃ₗ[Bit] (Fin m → Bit)) :
    (fun x => H (scrambled L T x)) ≠ fun x => goldreich a b c d e (A x) := by
  intro eq
  have he : polarTable (fun x => H (scrambled L T x)) =
      (polarTable (goldreich a b c d e)).submatrix A A := by
    rw [eq]
    ext
    simp [polarTable,polar]
  have ht := polar_lower L T H h
  rw [he] at ht
  have hu := ht.trans ((rank_submatrix_le _ A A).trans (p5_rank a b c d e))
  omega

theorem p5_odd (x : Fin 8 → Bit) (y : Fin 4 → Bit) (hy : y 0+y 1+y 2+y 3 = 1) :
    (goldreich 0 1 2 6 7 x - y 0) + (goldreich 0 3 4 6 7 x - y 1) +
    (goldreich 1 3 5 6 7 x - y 2) + (goldreich 2 4 5 6 7 x - y 3) = 1 := by
  have e : (2 : Bit) = 0 := by decide
  have e' : -(1:Bit) = 1 := by decide
  unfold goldreich
  calc
    _ = 2*(x 0+x 1+x 2+x 3+x 4+x 5+2*x 6*x 7)-(y 0+y 1+y 2+y 3) := by ring
    _ = _ := by rw [hy,e,zero_mul,zero_sub,e']


theorem p5_family {J : Type} [Nonempty J] (a b c d e : J → Fin n) :
    ∃ H : (J → Bit) →ₗ[Bit] Bit, H ≠ 0 ∧
      (polarTable (fun x => H (fun i => goldreich (a i) (b i) (c i) (d i) (e i) x))).rank ≤ 2 := by
  obtain ⟨i⟩ := ‹Nonempty J›
  refine ⟨LinearMap.proj i,?_,p5_rank _ _ _ _ _⟩
  intro h
  have e' := LinearMap.congr_fun h (fun _ => 1)
  exact one_ne_zero (show (1:Bit) = 0 from e')
