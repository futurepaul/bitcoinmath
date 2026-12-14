module

public import RhoFloor.Frontier.Track68Diagonal
public import RhoFloor.Frontier.Track68Formula

/-! Paths of parameter changes and a forward recurrence for two-copy coefficients. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track68
open Matrix TrivSqZeroExt Relation

variable {n t : ℕ} {R : Type} [CommRing R]

def Port.lin (p : Port n t R) (k : Fin n) (z : Fin t → R) := p.inp k + p.wire ⬝ᵥ z

namespace Net

variable (C : Net n t R)

def forward (x y : Fin n → R) (k : Fin n) :=
  (1 - C.K (C.left x) (C.right y))⁻¹ *ᵥ C.v (C.left x) (C.right y) k

theorem forward_system (h : C.Legal) (x y : Fin n → R) (k : Fin n) :
    (1 - C.K (C.left x) (C.right y)) *ᵥ C.forward x y k = C.v (C.left x) (C.right y) k := by
  rw [forward, mulVec_mulVec, mul_nonsing_inv _ (by rw [(C.strictK h _ _).det]; exact isUnit_one),
    one_mulVec]

theorem forward_step (h : C.Legal) (x y : Fin n → R) (k : Fin n) (i : Fin t) :
    C.forward x y k i = C.left x i * (C.b i).lin k (C.forward x y k) +
      C.right y i * (C.a i).lin k (C.forward x y k) := by
  have e := C.forward_system h x y k
  rw [sub_mulVec, one_mulVec, sub_eq_iff_eq_add] at e
  conv => lhs; rw [e]
  rw [Pi.add_apply]
  change C.v _ _ _ i + ((fun j => C.left x i * (C.b i).wire j +
    C.right y i * (C.a i).wire j) ⬝ᵥ C.forward x y k) = _
  rw [mix]
  unfold v Port.lin
  ring

theorem psi_forward (h : C.Legal) (x y : Fin n → R) (k : Fin n) :
    C.psi k x y = C.out.lin k (C.forward x y k) :=
  schur_forward _ _ _ _ (C.strictK h _ _).det (C.forward_system h x y k)

end Net

def project (b : Bool) : D →+ Bit where
  toFun z := if b then fst z + snd z else fst z
  map_zero' := by simp
  map_add' z w := by cases b <;> simp; ring

theorem proj_mul (b : Bool) (u v : D) (h : snd u = 0 ∨ snd v = 0) :
    project b (u*v) = project b u * project b v := by
  rcases h with h | h <;> cases b <;> simp [project, h] <;> ring

def Port.projected (p : Port n t D) (b : Bool) : Port n t Bit :=
  ⟨project b p.bias, project b ∘ p.inp, project b ∘ p.wire⟩

def Net.projected (T : Net n t D) (b : Bool) : Net n t Bit :=
  ⟨fun i => (T.a i).projected b, fun i => (T.b i).projected b, T.out.projected b⟩

def Port.clean (p : Port n t D) :=
  snd p.bias = 0 ∧ (∀ k, snd (p.inp k) = 0) ∧ ∀ j, snd (p.wire j) = 0

abbrev Tag (t : ℕ) := Fin t × Bool

namespace Net
variable (T : Net n t D)

def port (u : Tag t) := if u.2 then T.a u.1 else T.b u.1

/-- A single parameter can only change one port. We allow the whole port to vary. -/
def OneSource :=
  (∀ u v, ¬ (T.port u).clean → ¬ (T.port v).clean → u = v) ∧
  (∀ u, ¬ (T.port u).clean → T.out.clean)

def Edge (u v : Tag t) := fst ((T.port v).wire u.1) ≠ 0
def Active (v : Tag t) := ∃ u, ¬ (T.port u).clean ∧ ReflTransGen T.Edge u v
def Hot (i : Fin t) := ∃ s, T.Active (i,s)

theorem proj_legal (h : T.Legal) (b : Bool) : (T.projected b).Legal := by
  intro i j hij
  simp [projected, Port.projected, (h i j hij).1, (h i j hij).2]

theorem port_before (h : T.Legal) (v : Tag t) (i : Fin t)
    (hi : (T.port v).wire i ≠ 0) : i < v.1 := by
  by_contra! e
  exact hi (by unfold port; split; exacts [(h _ _ e).1, (h _ _ e).2])

theorem edge_lt (h : T.Legal) {u v : Tag t} (e : T.Edge u v) : u.1 < v.1 :=
  T.port_before h v u.1 fun hz => e (by rw [hz, fst_zero])

theorem path_le (h : T.Legal) {u v : Tag t} (e : ReflTransGen T.Edge u v) : u.1 ≤ v.1 := by
  induction e with
  | refl => exact le_rfl
  | tail _ he ih => exact ih.trans (T.edge_lt h he).le

theorem path_eq (h : T.Legal) {u v : Tag t} (e : ReflTransGen T.Edge u v)
    (he : u.1 = v.1) : u = v := by
  rcases e.cases_tail with eq | ⟨w,hw,hv⟩
  · exact eq.symm
  · exact ((T.path_le h hw).trans_lt (T.edge_lt h hv)).ne he |>.elim

theorem unique_edge (hs : (T.projected false).SingleUse) : Relator.RightUnique T.Edge := by
  intro u v w ev ew
  have conv : ∀ a : Tag t, ((T.projected false).side a.1 a.2).wire u.1 =
      fst ((T.port a).wire u.1) := by
    intro a
    cases a with
    | mk i s => cases s <;> rfl
  have e := (hs u.1 v.1 v.2 (by rw [conv]; exact ev)).2 w.1 w.2 (by rw [conv]; exact ew)
  exact Prod.ext e.1 e.2

theorem one_active (h : T.Legal) (hs : (T.projected false).SingleUse)
    (hp : T.OneSource) (i : Fin t) : ¬ T.Active (i,true) ∨ ¬ T.Active (i,false) := by
  by_contra! bad
  obtain ⟨u,hu,pu⟩ := bad.1
  obtain ⟨v,hv,pv⟩ := bad.2
  obtain rfl := hp.1 u v hu hv
  rcases ReflTransGen.total_of_right_unique (T.unique_edge hs) pu pv with e | e
  · exact (show true ≠ false by decide) (congrArg Prod.snd (T.path_eq h e rfl))
  · exact Bool.false_ne_true (congrArg Prod.snd (T.path_eq h e rfl))

theorem idle_clean {u : Tag t} (ha : ¬ T.Active u) : (T.port u).clean :=
  by_contra fun h => ha ⟨u,h,.refl⟩

theorem idle_input {v : Tag t} (ha : ¬ T.Active v) (j : Fin t)
    (hj : (T.port v).wire j ≠ 0) : ¬ T.Hot j := by
  rintro ⟨s,u,hu,he⟩
  apply ha
  refine ⟨u,hu,he.tail ?_⟩
  intro hzero
  exact hj (TrivSqZeroExt.ext hzero ((T.idle_clean ha).2.2 j))

theorem upstream (h : T.Legal) (hp : T.OneSource) (v : Tag t) (j : Fin t)
    (hj : snd ((T.port v).wire j) ≠ 0) : ¬ T.Hot j := by
  rintro ⟨s,u,hu,he⟩
  have dirty : ¬ (T.port v).clean := fun hc => hj (hc.2.2 j)
  obtain rfl := hp.1 u v hu dirty
  exact (T.port_before h u j (fun hz => hj (by rw [hz, snd_zero]))).not_ge (T.path_le h he)

end Net
end RhoFloor.Track68
