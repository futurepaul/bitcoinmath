module

public import RhoFloor.Frontier.Track85Masks
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace RhoFloor.Track85
open Track76 LinearMap Fintype Module

variable {V I E F : Type} {G : Ports V I E} {A : V → Type}
  [Field F] [∀ v, AddCommGroup (A v)] [∀ v, Module F (A v)]
  (C : G.LinearND A F)

abbrev Double (I F : Type) := (I → F) × (I → F)

/-- Zero, identity and a companion matrix. All pairwise differences
are invertible in every characteristic. -/
def mix (c : Fin 3) (x : Double I F) : Double I F :=
  if c = 0 then 0 else if c = 1 then x else (-x.2, x.1 + x.2)

def perturb {G : Ports V I E} (g : V → Fin 3) (x : Double I F × Double I F) (v : V) : Double I F := by
  classical
  exact mix (g v) x.1 + ((fun i => if G.s i = v then x.2.1 i else 0),
    fun i => if G.s i = v then x.2.2 i else 0)

def doubleTest (G : Ports V I E) (g : V → Fin 3) (j : Bool) (v : V) :
    (Double I F × Double I F) →ₗ[F] (I → F) where
  toFun x := if j then (perturb (G := G) g x v).1 else (perturb (G := G) g x v).2
  map_add' := by
    intro x y
    funext i
    by_cases h : G.s i = v <;> cases j <;>
      simp [perturb,mix,h] <;> split_ifs <;> simp <;> abel
  map_smul' := by
    intro c x
    funext i
    by_cases h : G.s i = v <;> cases j <;>
      simp [perturb,mix,h] <;> split_ifs <;> simp [mul_add]

def evaluateMix (g : V → Fin 3) (j : Bool) :
    (Double I F × Double I F) →ₗ[F] (E → F) :=
  C.glue.comp (LinearMap.pi fun v => (proj v).comp (C.lift.comp (doubleTest G g j v)))

private theorem separate (a b : Fin 3) (ne : a ≠ b) (f : (I → F) →ₗ[F] F)
    (x : Double I F)
    (h : f (mix a x).1 = f (mix b x).1)
    (k : f (mix a x).2 = f (mix b x).2) : f x.1 = 0 ∧ f x.2 = 0 := by
  fin_cases a <;> fin_cases b <;> first | exact (ne rfl).elim |
    (norm_num [mix] at h k; grind)

theorem chromatic [Fintype I] [Fintype E] (g : V → Fin 3)
    (supply : ∀ e, g (G.l e) ≠ g (G.r e))
    (intra : ∀ i, g (G.s i) = g (G.t i)) (sep : ∀ i, G.s i ≠ G.t i)
    (code : G.LinearND A F) : 2 * card I ≤ card E := by
  let f := (evaluateMix code g true).prod (evaluateMix code g false)
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    rintro ⟨x,y⟩ hz
    have eq (j : Bool) (e : E) :
        code.lval e (code.lift (doubleTest G g j (G.l e) (x,y)) (G.l e)) =
        code.rval e (code.lift (doubleTest G g j (G.r e) (x,y)) (G.r e)) := by
      cases j
      · exact sub_eq_zero.mp (congrFun (congrArg Prod.snd hz) e)
      exact sub_eq_zero.mp (congrFun (congrArg Prod.fst hz) e)
    have hy : y = 0 := by
      have same (j : Bool) (i : I) :
          doubleTest G g j (G.s i) (x,y) i = doubleTest G g j (G.t i) (x,y) i := by
        have rd (w) : code.dst i (code.lift w (G.t i)) = w i :=
          (code.sound _ (code.matchEdge w) i).symm.trans (code.read w i)
        have h := code.sound (fun v => code.lift (doubleTest G g j v (x,y)) v) (eq j) i
        rwa [code.read,rd] at h
      apply Prod.ext
      · funext i
        simpa [doubleTest,perturb,sep i,intra i] using same true i
      funext i
      simpa [doubleTest,perturb,sep i,intra i] using same false i
    subst y
    have edge (e : E) : code.lval e (code.lift x.1 (G.l e)) = 0 ∧
        code.lval e (code.lift x.2 (G.l e)) = 0 := by
      apply separate _ _ (supply e) ((code.lval e).comp ((proj (G.l e)).comp code.lift)) x
      · simpa [doubleTest,perturb,← code.matchEdge] using eq true e
      simpa [doubleTest,perturb,← code.matchEdge] using eq false e
    exact Prod.ext (Prod.ext (code.zero_edges sep (fun e => (edge e).1))
      (code.zero_edges sep (fun e => (edge e).2))) rfl
  have h := LinearMap.finrank_le_finrank_of_injective inj
  simp only [Double,finrank_prod,finrank_pi] at h
  omega

def tripartite : Board where
  edges := [(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),
    (2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(3,6),(3,7),(3,8),(4,6),(4,7),(4,8),(5,6),(5,7),(5,8)]
  pairs := [(0,1),(0,2),(1,2),(3,4),(3,5),(4,5),(6,7),(6,8),(7,8)]

theorem tripartite_bound {A : ℕ → Type} [∀ v, AddCommGroup (A v)] [∀ v, Module F (A v)]
    {B M : ℕ} (code : (tripartite.ports B M).LinearND A F) : 2 * B ≤ 3 * M := by
  let g := fun i => Fin.ofNat 3 (i / 3)
  have e : ∀ j : tripartite.Wire, g (tripartite.edges.get j).1 ≠ g (tripartite.edges.get j).2 :=
    by decide +kernel
  have d : ∀ j : tripartite.Item, g (tripartite.pairs.get j).1 = g (tripartite.pairs.get j).2 ∧
      (tripartite.pairs.get j).1 ≠ (tripartite.pairs.get j).2 := by decide +kernel
  have h := chromatic g (fun i => e i.1) (fun i => (d i.1).1) (fun i => (d i.1).2) code
  simp only [Board.Item,Board.Wire,card_prod,card_fin] at h
  change 2 * (9*B) ≤ 27*M at h
  omega

end RhoFloor.Track85
