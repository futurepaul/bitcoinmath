module
public import RhoFloor.Frontier.Track92History

@[expose] public section
noncomputable section
namespace RhoFloor.Track92
open Track76 Track85 LinearMap Module Fintype

variable {P : Board} {B M : ℕ} {K : Type} [Field K]
  {A : ℕ → Type} [∀ v, AddCommGroup (A v)] [∀ v, Module K (A v)]

abbrev Input (P : Board) (B : ℕ) (K : Type) := P.Item × Fin B → K
abbrev Lines (P : Board) (M : ℕ) (K : Type) := P.Wire × Fin M → K

def pin (C : (P.ports B M).LinearND A K) (z : Set (P.Wire × Fin M)) :
    Submodule K (Trace C) where
  carrier := {x | ∀ e ∈ z, x.val (.inl e) = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {x y} hx hy e he => by
    change x.val (.inl e) + y.val (.inl e) = 0
    rw [hx e he,hy e he,add_zero]
  smul_mem' := fun a x hx e he => by
    change a • x.val (.inl e) = 0
    rw [hx e he,smul_zero]

def readOut (C : (P.ports B M).LinearND A K) (z : Set (P.Wire × Fin M)) :
    pin C z →ₗ[K] Input P B K :=
  LinearMap.pi fun i => (proj (.inr i)).comp ((Trace C).subtype.comp (pin C z).subtype)

/-- A maximal set of local zero constraints preserving all messages kills
every ambiguity in the edge trace, even over an infinite field. -/
theorem trace_reduction (C : (P.ports B M).LinearND A K) :
    ∃ z, Function.Bijective (readOut C z) := by
  classical
  let S := {z | Function.Surjective (readOut C z)}
  have init : ∅ ∈ S := by
    intro x
    have hz : C.lift x ∈ C.W :=
      LinearMap.mem_ker.mpr (funext fun e => sub_eq_zero.mpr (C.matchEdge x e))
    exact ⟨⟨(traceMap C).rangeRestrict ⟨_,hz⟩,fun _ h => False.elim h⟩,funext (C.read x)⟩
  obtain ⟨z,hz,hmax⟩ := Set.Finite.exists_maximalFor id S (Set.toFinite _) ⟨_,init⟩
  change Function.Surjective (readOut C z) at hz
  refine ⟨z,?_,hz⟩
  intro a b h
  let x := a - b
  have hx : readOut C z x = 0 := by
    funext i
    exact sub_eq_zero.mpr (congrFun h i)
  apply sub_eq_zero.mp
  change x = 0
  have silent (e : P.Wire × Fin M) : x.val.val (.inl e) = 0 := by
    by_contra hn
    have more : insert e z ∈ S := by
      intro y
      obtain ⟨b,hb⟩ := hz y
      let a := b.val.val (.inl e) / x.val.val (.inl e)
      let c := b - a • x
      have hc : c.val ∈ pin C (insert e z) := by
        rintro f (rfl|hf)
        · change b.val.val (.inl f) - a * x.val.val (.inl f) = 0
          rw [show a * x.val.val (.inl f) = _ from div_mul_cancel₀ _ hn,sub_self]
        exact c.property f hf
      refine ⟨⟨c.val,hc⟩,?_⟩
      change readOut C z (b - a • x) = y
      funext i
      change readOut C z b i - a * readOut C z x i = y i
      rw [hb,hx]; simp
    exact hn (x.property e (hmax more (Set.subset_insert _ _) (Set.mem_insert _ _)))
  apply Subtype.ext
  apply Subtype.ext
  exact funext fun j => Sum.casesOn j silent (fun i => congrFun hx i)

structure Routing (P : Board) (B M : ℕ) (K : Type) [Field K] where
  edge : Input P B K →ₗ[K] Lines P M K
  splice : ∀ (n : ℕ) (g : ℕ → Fin n) (x : Fin n → Input P B K),
    (∀ e : P.Wire × Fin M, edge (x (g (P.edges.get e.1).1)) e =
      edge (x (g (P.edges.get e.1).2)) e) →
    ∃ y : Input P B K,
      (∀ e : P.Wire × Fin M, edge y e = edge (x (g (P.edges.get e.1).1)) e) ∧
      ∀ i : P.Item × Fin B, y i = x (g (P.pairs.get i.1).1) i ∧
        y i = x (g (P.pairs.get i.1).2) i

theorem linear_routing (C : (P.ports B M).LinearND A K) : Nonempty (Routing P B M K) := by
  obtain ⟨z,hz⟩ := trace_reduction C
  let f := (LinearEquiv.ofBijective (readOut C z) hz).symm
  have rd (x : Input P B K) (i) : (f x).val.val (.inr i) = x i :=
    congrFun ((LinearEquiv.ofBijective (readOut C z) hz).apply_symm_apply x) i
  let E : Input P B K →ₗ[K] Lines P M K :=
    LinearMap.pi fun e => (proj (.inl e)).comp
      ((Trace C).subtype.comp ((pin C z).subtype.comp f.toLinearMap))
  refine ⟨E,?_⟩
  intro n g x he
  choose a ha hw hd using fun j => realizes C (f (x j)).val
  let G := P.ports B M
  let b := fun v => a (g v) v
  have matchB (e) : C.lval e (b (G.l e)) = C.rval e (b (G.r e)) :=
    (hw _ e).trans ((he e).trans ((hw _ e).symm.trans (ha _ e)))
  have hb : b ∈ C.W := LinearMap.mem_ker.mpr (funext fun e => sub_eq_zero.mpr (matchB e))
  let t := (traceMap C).rangeRestrict ⟨b,hb⟩
  have ht : t ∈ pin C z := fun e h =>
    (hw (g (G.l e)) e).trans ((f _).property e h)
  let y := readOut C z ⟨t,ht⟩
  have hy : f y = ⟨t,ht⟩ := (LinearEquiv.ofBijective (readOut C z) hz).symm_apply_apply _
  refine ⟨y,fun e => ?_,fun i => ?_⟩
  · change (f y).val.val (.inl e) = _
    rw [hy]
    exact hw _ _
  · exact ⟨(hd _ i).trans (rd _ _), (C.sound b matchB i).trans
      ((C.sound _ (ha (g (G.t i))) i).symm.trans ((hd _ i).trans (rd _ _)))⟩

end RhoFloor.Track92
