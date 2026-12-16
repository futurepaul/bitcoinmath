module

public import RhoFloor.Frontier.Track88Transfer

@[expose] public section
noncomputable section
namespace RhoFloor.Track95
open RhoFloor.Track74 RhoFloor.Track88
open Finset hiding val
open scoped BigOperators

open Module
variable {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module F W]
  {s n d : ℕ}

/-- Last layer of any vector circuit, with arbitrary earlier product wires. -/
def represented (f : V → W) (s : ℕ) :=
  ∃ (A : V →+ W) (b : W) (L : Cube s →ₗ[F] W) (Y : V → Cube s),
    ∀ x, f x = A x+b+L (Y x)

def polar (f : V → W) (x y : V) := f (x+y)-f x-f y+f 0

theorem vector_span (f : V → W) (h : represented f s) :
    ∃ U : Submodule F W, finrank F U ≤ s ∧ ∀ x y, polar f x y ∈ U := by
  obtain ⟨A,b,L,Y,hf⟩ := h
  refine ⟨L.range,by simpa [Cube] using L.finrank_range_le,fun x y =>
    ⟨Y (x+y)-Y x-Y y+Y 0,?_⟩⟩
  simp only [polar,hf,map_add,map_sub,map_zero]
  abel

theorem polar_surjective (f : V → W) (h : represented f s)
    (onto : ∀ z, ∃ x y, polar f x y = z) : finrank F W ≤ s := by
  obtain ⟨U,hu,hp⟩ := vector_span f h
  have e : U = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro z
    obtain ⟨x,y,rfl⟩ := onto z
    exact hp _ _
  rwa [e,finrank_top] at hu

theorem pair_minimum (a b : Fin d → Fin n) (lt : ∀ i, a i < b i)
    (distinct : ∀ i j, a i = a j → b i = b j → i = j)
    (f : Cube n → Cube d) (l : Fin d → Cube n → F) (hl : ∀ i, Deg 1 (l i))
    (hf : ∀ x i, f x i = l i x+x (a i)*x (b i)) (h : represented f s) : d ≤ s := by
  obtain ⟨U,hu,hp⟩ := vector_span f h
  have test (i : Fin d) : Pi.single i (1:F) ∈ U := by
    let x : Cube n := Pi.single (a i) 1
    let y : Cube n := Pi.single (b i) 1
    have e : polar f x y = Pi.single i 1 := by
      funext j
      have h0 := (hl j).affine x y 0
      rw [add_zero,add_zero] at h0
      have g : polar f x y j = x (a j)*y (b j)+y (a j)*x (b j) := by
        simp only [polar,Pi.add_apply,Pi.sub_apply,hf,Pi.zero_apply]
        calc
          _ = (l j (x+y)+l j x-(l j y+l j 0)) +
            (x (a j)*y (b j)+y (a j)*x (b j)) + ((l j 0+l j 0)-(l j x+l j x)) := by ring
          _ = _ := by rw [h0,twice,twice]; ring
      have bad : a j ≠ b i ∨ b j ≠ a i := by
        by_contra! hn
        have hi := lt i; have hj := lt j; omega
      have hz : y (a j)*x (b j) = 0 := by
        rcases bad with he|he <;> simp [x,y,he]
      rw [g,hz,add_zero]
      by_cases he : j = i
      · subst j; simp [x,y]
      have ne : a j ≠ a i ∨ b j ≠ b i := not_and_or.mp (fun e => he (distinct j i e.1 e.2))
      rcases ne with eq|eq <;> simp [x,y,he,eq]
    rw [← e]; exact hp _ _
  have e : U = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro z
    rw [← univ_sum_single z]
    apply U.sum_mem
    intro j _
    rcases bit (z j) with h'|h' <;> simp [h',test]
  rw [e,finrank_top] at hu
  simpa [Cube] using hu

theorem goldreich (a b i j k : Fin d → Fin n) (lt : ∀ r, a r < b r)
    (distinct : ∀ r t, a r = a t → b r = b t → r = t)
    (h : represented (fun x : Cube n => fun r =>
      x (i r)+x (j r)+x (k r)+x (a r)*x (b r)) s) : d ≤ s :=
  pair_minimum a b lt distinct _ _ (fun r =>
    ((Deg.coord (i r)).add (Deg.coord (j r))).add (Deg.coord (k r))) (fun _ _ => rfl) h

def boxLeft (i : Fin (3*n)) : Fin (3*n) := ⟨3*(i.val/3)+i.val%3/2,by omega⟩
def boxRight (i : Fin (3*n)) : Fin (3*n) := ⟨3*(i.val/3)+1+min 1 (i.val%3),by omega⟩

theorem lowmc_minimum (f : Cube (3*n) → Cube (3*n)) (l : Fin (3*n) → Cube (3*n) → F)
    (hl : ∀ i, Deg 1 (l i))
    (eq : ∀ x i, f x i = l i x + x (boxLeft i)*x (boxRight i))
    (h : represented f s) : 3*n ≤ s := by
  apply pair_minimum boxLeft boxRight _ _ f l hl eq h
  · intro i
    simp only [Fin.lt_def,boxLeft,boxRight]
    omega
  intro i j ha hb
  simp only [Fin.ext_iff,boxLeft,boxRight] at ha hb
  omega

variable {K : Type} [Field K] [Fintype K]

theorem odd_cube (h : Odd n) (card : Fintype.card K = 2^n) :
    Function.Surjective (fun x : K => x^3) := by
  classical
  have hc : (Nat.card Kˣ).Coprime 3 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_units,card,Nat.coprime_comm,
      Nat.prime_three.coprime_iff_not_dvd]
    obtain ⟨k,rfl⟩ := h
    have e : (2:ℕ)^(2*k+1) % 3 = 2 := by
      rw [pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod]; norm_num
    intro hd
    have zero := Nat.mod_eq_zero_of_dvd hd
    generalize (2:ℕ)^(2*k+1) = a at e zero
    omega
  intro y
  by_cases hy : y = 0
  · exact ⟨0,by simp [hy]⟩
  obtain ⟨x,hx⟩ := hc.pow_left_bijective.2 (Units.mk0 y hy)
  exact ⟨x.val,congrArg Units.val hx⟩

theorem mimc_minimum [CharP K 2] [Module F K] (h : Odd n) (hn : 1 < n) (card : Fintype.card K = 2^n)
    (bill : represented (fun x : K => x^3) s) : n ≤ s := by
  classical
  have hc : 2 < Fintype.card K := by
    rw [card]; exact Nat.pow_lt_pow_right (by decide : 1 < 2) hn
  have ex : ∃ t : K, t ≠ 0 ∧ t ≠ 1 := by
    by_contra! hh
    have sub : (univ : Finset K) ⊆ {0,1} := by
      intro a _
      by_cases ha : a = 0 <;> simp [ha,hh]
    have := card_le_card sub
    simp at this; omega
  obtain ⟨t,ht,ht'⟩ := ex
  have two : (2:K) = 0 := by simpa using CharP.cast_eq_zero K 2
  have nt : t+t^2 ≠ 0 := by
    rw [show t+t^2 = t*(t-1) by linear_combination t*two]
    exact mul_ne_zero ht (sub_ne_zero.mpr ht')
  have dim : finrank F K = n := by
    have e := Module.card_eq_pow_finrank (K := F) (V := K)
    rw [card,show Fintype.card F = 2 by decide] at e
    exact ((Nat.pow_right_injective (by decide : 2 ≤ 2)) e).symm
  rw [← dim]
  apply polar_surjective _ bill
  intro z
  obtain ⟨u,hu⟩ := odd_cube h card (z/(t+t^2))
  refine ⟨u,t*u,?_⟩
  change u^3 = _ at hu
  calc
    _ = u^3*(t+t^2) := by
      unfold polar
      linear_combination (u^3*(t+t^2))*two
    _ = z := (eq_div_iff nt).mp hu

end RhoFloor.Track95
