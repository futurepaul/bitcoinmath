module
public import RhoFloor.Frontier.Track110Parity

@[expose] public section
namespace RhoFloor.Track110
open Finset Module Track105
open scoped Classical
noncomputable section

variable {n B k : ℕ}

/-- Every clause is critical at every solution, so a difference of
two legal flip sets is itself legal. -/
theorem piece_bound {J : Type} (C : J → Finset (Fin n)) (p : J → Fin n → Bool)
    (T : Finset J) (cheap : T.card ≤ n) (S : Finset (Table n))
    (sol : isolated C p univ T S)
    (allSolutions : ∀ x, (∀ c ∈ T, ∃ i ∈ C c, x i = p c i) → x ∈ S)
    (block : Fin n → Fin B) (width : ∀ b, #{i | block i = b} = k)
    (parity : ∀ x ∈ S, ∀ y ∈ S, ∀ b, Even #{i ∈ changes x y | block i = b}) :
    S.card ≤ 2^(k/2*B) := by
  rcases S.eq_empty_or_nonempty with e|hne
  · simp [e]
  obtain ⟨x,hx⟩ := hne
  have crit (y) (hy : y ∈ S) := (critical_bijection C p T cheap y
    (fun i => sol.2.2 y hy i (mem_univ _))).2
  have inj : Function.Injective (changes x) := by
    intro u v eq
    funext i
    have e := Finset.ext_iff.mp eq i
    simp only [changes,mem_filter,mem_univ,true_and] at e
    exact (show ∀ a b c : Bool, (a ≠ b ↔ a ≠ c) → b = c by decide) _ _ _ e
  rw [← card_image_of_injective S inj,
    show k/2*B = places block univ by simp [places,width,mul_comm]]
  apply flip_bound _ _ _ (fun _ _ => subset_univ _)
  · intro D hD E hE
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hD
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hE
    let w : Table n := fun j => if z j = x j then y j else x j
    have hw : w ∈ S := allSolutions w (fun c hc =>
      (flip_subtract _ _ _ _ _ (crit x hx c hc) (crit z hz c hc) (sol.2.1 y hy c hc)).1)
    refine mem_image.mpr ⟨w,hw,?_⟩
    ext j
    simp only [changes,mem_filter,mem_univ,true_and,mem_sdiff,w]
    split <;> grind
  intro D hD
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hD
  exact parity x hx y hy

theorem disjoint_pairing (k : ℕ) (hk : 2 ≤ k) :
    2*(k/2)+k%2 = k ∧ k/2+k%2 = (k+1)/2 ∧
    (∀ a b : Cube (k/2), ∀ c : Cube (k%2),
      ((∑ i, a i)+(∑ i, b i)+(∑ i, c i) = 0 ↔
       ∃! label : Cube (k/2) × Cube (k%2),
         (∑ i, label.1 i)+(∑ i, label.2 i) = 0 ∧
         (∀ i, a i+b i = label.1 i) ∧ c = label.2)) ∧
    0 < (k+1)/2 := by
  refine ⟨by omega,by omega,?_,by omega⟩
  intro a b c
  constructor
  · intro h
    refine ⟨(a+b,c),⟨by simpa [sum_add_distrib] using h,fun _ => rfl,rfl⟩,?_⟩
    exact fun y hy => Prod.ext (funext fun i => (hy.2.1 i).symm) hy.2.2.symm
  rintro ⟨y,⟨e,h,g⟩,_⟩
  rw [show y.1 = a+b from funext fun i => (h i).symm,← g] at e
  simpa [sum_add_distrib] using e

theorem density_one_cover {P : Type} [Fintype P] (S : P → Finset (Table n))
    (block : Fin n → Fin B) (hk : 2 ≤ k)
    (width : ∀ b, #{i | block i = b} = k)
    (pieces : ∀ i, ∃ (T : Finset (Fin n)) (C : Fin n → Finset (Fin n)) (p : Fin n → Table n),
      isolated C p univ T (S i) ∧
      (∀ x, (∀ c ∈ T, ∃ j ∈ C c, x j = p c j) → x ∈ S i) ∧
      ∀ x ∈ S i, ∀ y ∈ S i, ∀ b, Even #{j ∈ changes x y | block j = b})
    (covers : 2^((k-1)*B) ≤ (univ.biUnion S).card) :
    2^(((k+1)/2-1)*B) ≤ Fintype.card P := by
  apply (parity_minimum k B _ hk _).1
  apply (covers.trans card_biUnion_le).trans
  rw [← card_univ,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i _
  obtain ⟨T,C,p,h,a,b⟩ := pieces i
  exact piece_bound C p T (by simpa using card_le_univ T) _ h a block width b

end
end RhoFloor.Track110
