module

public import RhoFloor.Frontier.Track86Plane
public import RhoFloor.Frontier.Track86Coupled
public import RhoFloor.Frontier.Track86Cycles
public import RhoFloor.Frontier.Track86Triangle

@[expose] public section
namespace RhoFloor.Track86
open Matrix Finset Track73
open scoped Matrix
noncomputable section

/-- Uniqueness of the common incident line excludes a four-cycle. -/
theorem plane_intersection (x y : Fin 21) (h : x ≠ y) :
    ∃ i j : Fin 5, line4 (x,i) = line4 (y,j) ∧
      ∀ k l, line4 (x,k) = line4 (y,l) → k = i ∧ l = j := by
  obtain ⟨i,j,he,hu⟩ := plane4.2.1 (y-x) (sub_ne_zero.mpr h.symm)
  refine ⟨i,j,?_,fun k l hk => hu k l ?_⟩
  · change x + delta4 i = y + delta4 j
    rw [sub_eq_iff_eq_add.mp he]; abel
  change x + delta4 k = y + delta4 l at hk
  rw [sub_eq_iff_eq_add,← add_right_inj x,hk]; abel

theorem order_four_cover :
    (∀ y : Cube (Bool × Fin 21 × Fin 5), #{j | y j = true} ≤ 2 →
      ∃ u v p, twins Prod.fst line4 u v p = y) ∧
    (∀ S : Finset (Bool × Fin 21 × Fin 5), S.card ≤ 3 → ∀ y : Cube (Bool × Fin 21 × Fin 5),
      ∃ u v p, ∀ j ∈ S, twins Prod.fst line4 u v p j = y j) :=
  ⟨twin_cover Prod.fst line4 plane4.1,twin_triples Prod.fst line4 plane4.1⟩

/-- A separating set of kernel generators suffices for all zero and equality tests. -/
theorem kernel_tests {I K M : Type} (L : Cube I → Cube K) (v : M → Cube I)
    (hv : ∀ j, L (v j) = L (fun _ => false))
    (span : ∀ f : Cube I → Bool, f (fun _ => false) = false →
      (∀ x y, f (fun i => x i ^^ y i) = (f x ^^ f y)) → (∀ j, f (v j) = false) →
      ∀ x, L x = L (fun _ => false) → f x = false) (a b : I) :
    (column L a = (fun _ => false) ↔ ∀ j, v j a = false) ∧
    (column L a = column L b ↔ ∀ j, v j a = v j b) := by
  rw [(equal_rows L a b).1,(equal_rows L a b).2]
  refine ⟨⟨fun h j => h _ (hv j),span (fun x => x a) rfl (fun _ _ => rfl)⟩,
    fun h j => h _ (hv j),fun h x hx => ?_⟩
  have e := span (fun z => z a ^^ z b) rfl
    (fun u w => by dsimp only; cases u a <;> cases u b <;> cases w a <;> cases w b <;> rfl)
    (fun j => by rw [h]; simp) x hx
  simpa using e

theorem packed_mux {I J N : Type} [Fintype I] [Fintype J] {l : ℕ}
    (s b d : J × Fin l → I) (h : Odd l) (hl : 3 ≤ l)
    (hm : 0 < Fintype.card I) (hn : (4*l-1)*Fintype.card I ≤ Fintype.card J)
    (G : Cube I → Cube N) (w : J × Fin l ↪ N)
    (hw : ∀ x i, G x (w i) = cycleMap s b d x i) : Avoid G := by
  apply project_avoid _ w w.injective
  rw [show (fun (x : Cube I) i => G x (w i)) = cycleMap s b d from funext fun x => funext (hw x)]
  exact odd_cycles s b d h hl hm hn

theorem packed_triangles {I J N : Type} [Fintype I] [Fintype J]
    (p q : J → Fin 3 → I) (a b c : J → I)
    (hn : 9*(Fintype.card I+1) ≤ 2*Fintype.card J)
    (G : Cube I → Cube N) (w : J × Fin 3 ↪ N)
    (hw : ∀ x j k, G x (w (j,k)) = triMap p q a b c x j k) : Avoid G := by
  apply project_avoid _ w w.injective
  obtain ⟨y,hy⟩ := triangles069f p q a b c hn
  refine ⟨fun i => y i.1 i.2,fun x hx => hy x ?_⟩
  funext j k
  rw [← hw]; exact congrFun hx (j,k)
