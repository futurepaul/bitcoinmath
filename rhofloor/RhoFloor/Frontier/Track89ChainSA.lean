module

public import RhoFloor.Frontier.Track89Marginals

@[expose] public section
namespace RhoFloor.Track89

noncomputable section

/-- Literals include the constant one and both orientations of each bit. -/
structure LocalLaw (Ω : Type) where
  E : (Ω → ℝ) →ₗ[ℝ] ℝ
  norm : E 1 = 1
  lit : (Ω → ℝ) → Prop
  one : lit 1
  flip : ∀ {x}, lit x → lit (1-x)
  nn : ∀ {x y z}, lit x → lit y → lit z → 0 ≤ E (x*y*z)

variable {Ω : Type} (P : LocalLaw Ω) {n : ℕ}

def productTests (a b m : Ω → ℝ) :=
  ∀ t, P.lit t → P.E (t*(a*b)) = P.E (t*m) ∧ P.E (t*((1-a)*m)) = 0 ∧ P.E (t*((1-b)*m)) = 0

theorem product_swap {a b m : Ω → ℝ} (h : productTests P a b m) : productTests P b a m :=
  fun t ht => ⟨by rw [mul_comm b a]; exact (h t ht).1,(h t ht).2.2,(h t ht).2.1⟩

theorem implies_zero {a b c : Ω → ℝ} (ha : P.lit a) (hb : P.lit b) (hc : P.lit c)
    (h : P.E ((1-a)*b) = 0) (g : P.E ((1-b)*c) = 0) : P.E ((1-a)*c) = 0 := by
  have p := P.nn (P.flip ha) hb (P.flip hc)
  have q := P.nn ha (P.flip hb) hc
  have t := P.nn (P.flip ha) hc P.one
  rw [mul_one] at t
  have e : (1-a)*b*(1-c)+a*(1-b)*c = (1-a)*b+(1-b)*c-(1-a)*c := by ring
  have f := congrArg P.E e
  simp only [map_add,map_sub] at f
  linarith only [p,q,t,f,h,g]

theorem diagonal_zero {a v w z m : Ω → ℝ}
    (ha : P.lit a) (hz : P.lit z) (h : productTests P a v m) (g : productTests P w z (1-m)) :
    P.E ((1-a)*(1-z)) = 0 := by
  have u := (h (1-z) (P.flip hz)).2.1
  have t := (g (1-a) (P.flip ha)).2.2
  rw [show (1-a)*(1-z) = (1-z)*((1-a)*m)+(1-a)*((1-z)*(1-m)) by ring,map_add,u,t,add_zero]

theorem off_diagonal {a w z v m : Ω → ℝ}
    (ha : P.lit a) (hw : P.lit w) (hz : P.lit z)
    (hd : P.E ((1-a)*(1-w)) = 0) (h : productTests P a v m)
    (g : productTests P w z m) :
    P.E ((1-a)*z) = 0 := by
  have e := (g (1-a) (P.flip ha)).1
  have hm := (h 1 P.one).2.1
  rw [one_mul] at hm
  rw [hm] at e
  have hn := P.nn (P.flip ha) (P.flip hw) (P.flip hz)
  have hp := P.nn (P.flip ha) hz P.one
  rw [mul_one] at hp
  rw [show (1-a)*(1-w)*(1-z) = (1-a)*(1-w)-(1-a)*z+(1-a)*(w*z) by ring,
    map_add,map_sub,hd,e] at hn
  linarith

theorem all_one (hn : 3 ≤ n) (U V W Z : Fin n → Ω → ℝ)
    (M : Fin n → Fin n → Ω → ℝ)
    (hu : ∀ i, P.lit (U i)) (hv : ∀ i, P.lit (V i)) (hw : ∀ i, P.lit (W i))
    (hz : ∀ i, P.lit (Z i)) (h : ∀ i j, productTests P (U i) (V j) (M i j))
    (g : ∀ i j, productTests P (W i) (Z j) (if i = j then 1-M i j else M i j)) :
    ∀ i, P.E (1-U i) = 0 := by
  have diag (i) : productTests P (W i) (Z i) (1-M i i) := by simpa using g i i
  have a (i j) (he : i ≠ j) : P.E ((1-U i)*Z j) = 0 :=
    off_diagonal P (hu i) (hw i) (hz j)
      (diagonal_zero P (hu i) (hw i) (h i i) (product_swap P (diag i))) (h i j)
      (by simpa [he] using g i j)
  have b (i j) (he : i ≠ j) : P.E ((1-Z i)*U j) = 0 :=
    off_diagonal P (hz i) (hv i) (hu j)
      (diagonal_zero P (hz i) (hv i) (product_swap P (diag i))
        (by rw [sub_sub_cancel]; exact h i i))
      (product_swap P (by simpa [Ne.symm he] using g j i)) (product_swap P (h j i))
  intro i
  obtain ⟨j,k,hij,hjk,hki⟩ : ∃ j k : Fin n, i ≠ j ∧ j ≠ k ∧ k ≠ i := by
    let x : Fin n := ⟨0,by omega⟩
    let y : Fin n := ⟨1,by omega⟩
    let z : Fin n := ⟨2,by omega⟩
    by_cases hx : i = x
    · exact ⟨y,z,by subst i; simp [x,y,z]⟩
    by_cases hy : i = y
    · exact ⟨x,z,by subst i; simp [x,y,z]⟩
    exact ⟨x,y,hx,by simp [x,y],Ne.symm hy⟩
  have hit := implies_zero P (hu i) (hz j) (hz i) (a i j hij)
    (implies_zero P (hz j) (hu k) (hz i) (b j k hjk) (a k i hki))
  have ban := diagonal_zero P (hu i) (hz i) (h i i) (diag i)
  have split : (1-U i) = (1-U i)*Z i+(1-U i)*(1-Z i) := by ring
  exact (congrArg P.E split).trans (by rw [map_add,hit,ban,add_zero])


theorem sa_infeasible (hn : 3 ≤ n) (U V W Z : Fin n → Ω → ℝ)
    (M : Fin n → Fin n → Ω → ℝ)
    (hu : ∀ i, P.lit (U i)) (hv : ∀ i, P.lit (V i)) (hw : ∀ i, P.lit (W i))
    (hz : ∀ i, P.lit (Z i)) (h : ∀ i j, productTests P (U i) (V j) (M i j))
    (g : ∀ i j, productTests P (W i) (Z j) (if i = j then 1-M i j else M i j)) : False := by
  let N := fun i j => if i = j then 1-M i j else M i j
  have ht (i j) : productTests P (V i) (U j) (M j i) := product_swap P (h j i)
  have gt (i j) : productTests P (Z i) (W j) (if i = j then 1-M j i else M j i) := by
    simpa only [eq_comm] using product_swap P (g j i)
  have hr (i j) : productTests P (U i) (V j) (if i = j then 1-N i j else N i j) := by
    by_cases e : i = j <;> simpa [N,e] using h i j
  have hs (i j) : productTests P (V i) (U j) (if i = j then 1-N j i else N j i) := by
    simpa only [eq_comm] using product_swap P (hr j i)
  let i : Fin n := ⟨0,by omega⟩
  have u := all_one P hn U V W Z M hu hv hw hz h g i
  have v := all_one P hn V U Z W (fun i j => M j i) hv hu hz hw ht gt i
  have w := all_one P hn W Z U V N hw hz hu hv g hr i
  have z := all_one P hn Z W V U (fun i j => N j i) hz hw hv hu
    (fun i j => product_swap P (g j i)) hs i
  have bound (a b m) (ha : P.lit a) (hb : P.lit b) (h₁ : P.E (1-a) = 0)
      (h₂ : P.E (1-b) = 0) (h₃ : productTests P a b m) : 1 ≤ P.E m := by
    have he := (h₃ 1 P.one).1
    have hh := P.nn (P.flip ha) (P.flip hb) P.one
    simp only [one_mul,mul_one] at hh he
    rw [show (1-a)*(1-b) = (1-a)+(1-b)-1+a*b by ring,map_add,map_sub,map_add,h₁,h₂,P.norm,he] at hh
    linarith
  have p := bound _ _ _ (hu i) (hv i) u v (h i i)
  have q := bound _ _ _ (hw i) (hz i) w z (g i i)
  simp only [↓reduceIte,map_sub,P.norm] at q
  linarith
