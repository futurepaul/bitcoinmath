module

public import RhoFloor.Frontier.Track68Flow

/-! Project a first-order computation to the two Boolean parameter settings. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track68
open Matrix TrivSqZeroExt

variable {n t : ℕ} {b : Bool} {H J : Prop} {u v : D} {a c : Bit}

def Carries (b : Bool) (H : Prop) (u : D) (a : Bit) :=
  project b u = a ∧ (¬ H → snd u = 0)

theorem Carries.plus (hu : Carries b H u a) (hv : Carries b H v c) :
    Carries b H (u+v) (a+c) :=
  ⟨by rw [map_add,hu.1,hv.1], fun i => by rw [snd_add,hu.2 i,hv.2 i,zero_add]⟩

theorem Carries.times (hu : Carries b H u a) (hv : Carries b J v c)
    (hs : ¬ H ∨ ¬ J) {K : Prop} (h : H → K) (j : J → K) : Carries b K (u*v) (a*c) := by
  constructor
  · rw [proj_mul _ _ _ (hs.imp hu.2 hv.2), hu.1, hv.1]
  · intro hk
    rw [DualNumber.snd_mul, hu.2 (mt h hk), hv.2 (mt j hk), mul_zero, zero_mul, zero_add]

theorem carries_sum {ι : Type} [Fintype ι] {f : ι → D} {g : ι → Bit}
    (h : ∀ i, Carries b H (f i) (g i)) : Carries b H (∑ i, f i) (∑ i, g i) :=
  ⟨by rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (h i).1,
    fun e => by rw [snd_sum]; exact Finset.sum_eq_zero fun i _ => (h i).2 e⟩

namespace Net
variable (T : Net n t D)

theorem wire_flow (h : T.Legal) (hp : T.OneSource) (d : Tag t) (b : Bool)
    (w : Fin t → D) (w' : Fin t → Bit)
    (ih : ∀ j, j < d.1 → Carries b (T.Hot j) (w j) (w' j)) :
    Carries b (T.Active d) ((T.port d).wire ⬝ᵥ w)
      (((T.port d).projected b).wire ⬝ᵥ w') := by
  apply carries_sum
  intro j
  by_cases e : (T.port d).wire j = 0
  · simp [Carries, Port.projected, e]
  have hw := ih j (T.port_before h d j e)
  constructor
  · have ok : snd ((T.port d).wire j) = 0 ∨ snd (w j) = 0 :=
      or_iff_not_imp_left.mpr fun hne => hw.2 (T.upstream h hp d j hne)
    rw [proj_mul _ _ _ ok, hw.1]
    rfl
  · intro ha
    rw [DualNumber.snd_mul, (T.idle_clean ha).2.2 j, hw.2 (T.idle_input ha j e),
      mul_zero, zero_mul, zero_add]

theorem eval_flow (h : T.Legal) (hp : T.OneSource) (d : Tag t) (b : Bool)
    (x : Input n) (ih : ∀ j, j < d.1 → Carries b (T.Hot j)
      (T.run (liftBit ∘ x) j) ((T.projected b).run x j)) :
    Carries b (T.Active d) ((T.port d).eval (liftBit ∘ x) (T.run (liftBit ∘ x)))
      (((T.port d).projected b).eval x ((T.projected b).run x)) := by
  apply Carries.plus _ (T.wire_flow h hp d b _ _ ih)
  apply Carries.plus ⟨rfl, fun ha => (T.idle_clean ha).1⟩
  apply carries_sum
  intro k
  constructor
  · rw [proj_mul _ _ _ (Or.inr (show snd ((liftBit ∘ x) k) = 0 from rfl))]
    have hx : project b ((liftBit ∘ x) k) = x k := by cases b <;> simp [project, lift_inl]
    rw [hx]
    rfl
  · intro ha
    rw [DualNumber.snd_mul, (T.idle_clean ha).2.1 k,
      show snd ((liftBit ∘ x) k) = 0 from rfl, mul_zero, zero_mul, zero_add]

theorem run_flow (h : T.Legal) (hp : T.OneSource) (hs : (T.projected false).SingleUse)
    (b : Bool) (x : Input n) (i : Fin t) :
    Carries b (T.Hot i) (T.run (liftBit ∘ x) i) ((T.projected b).run x i) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [T.run_fixed h _ i, (T.projected b).run_fixed (T.proj_legal h _) _ i]
    exact (T.eval_flow h hp (i,true) b x ih).times (T.eval_flow h hp (i,false) b x ih)
      (T.one_active h hs hp i) (fun e => ⟨_,e⟩) (fun e => ⟨_,e⟩)

theorem lin_flow (h : T.Legal) (hp : T.OneSource) (d : Tag t) (b : Bool)
    (k : Fin n) (z : Fin t → D) (z' : Fin t → Bit)
    (ih : ∀ j, j < d.1 → Carries b (T.Hot j) (z j) (z' j)) :
    Carries b (T.Active d) ((T.port d).lin k z) (((T.port d).projected b).lin k z') :=
  Carries.plus ⟨rfl,fun ha => (T.idle_clean ha).2.1 k⟩ (T.wire_flow h hp d b _ _ ih)

theorem forward_flow (h : T.Legal) (hp : T.OneSource) (hs : (T.projected false).SingleUse)
    (b : Bool) (x y : Input n) (k : Fin n) (i : Fin t) :
    Carries b (T.Hot i) (T.forward (liftBit ∘ x) (liftBit ∘ y) k i)
      ((T.projected b).forward x y k i) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [T.forward_step h, (T.projected b).forward_step (T.proj_legal h _)]
    have act := T.one_active h hs hp i
    have ec := fun s x => T.eval_flow h hp (i,s) b x (fun j _ => T.run_flow h hp hs b x j)
    have lc := fun s => T.lin_flow h hp (i,s) b k _ _ ih
    apply Carries.plus
    · exact (ec true x).times (lc false) act (fun e => ⟨_,e⟩) (fun e => ⟨_,e⟩)
    · exact (ec false y).times (lc true) act.symm (fun e => ⟨_,e⟩) (fun e => ⟨_,e⟩)

theorem psi_project (h : T.Legal) (hp : T.OneSource) (hs : (T.projected false).SingleUse)
    (b : Bool) (x y : Input n) (k : Fin n) :
    project b (T.psi k (liftBit ∘ x) (liftBit ∘ y)) = (T.projected b).psi k x y := by
  rw [T.psi_forward h, (T.projected b).psi_forward (T.proj_legal h _)]
  unfold Port.lin dotProduct
  rw [map_add, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have e := T.forward_flow h hp hs b x y k i
  have hi : snd (T.out.wire i) = 0 ∨ ¬ T.Hot i := by
    by_cases hot : T.Hot i
    · obtain ⟨s,u,hu,_⟩ := hot
      exact Or.inl ((hp.2 u hu).2.2 i)
    · exact Or.inr hot
  rw [proj_mul _ _ _ (hi.imp_right e.2), e.1]
  rfl

def psiAnom (k : Fin n) (x y : Input n) :=
  T.delta k x y + ((T.projected false).psi k x y + (T.projected true).psi k x y)

theorem zero_anomaly (h : T.Legal) (hp : T.OneSource) (hs : (T.projected false).SingleUse)
    (k : Fin n) (x y : Input n) : T.psiAnom k x y = 0 := by
  rw [psiAnom, ← T.psi_project h hp hs, ← T.psi_project h hp hs, delta]
  generalize T.psi k (liftBit ∘ x) (liftBit ∘ y) = w
  change snd w + (fst w + (fst w + snd w)) = 0
  rw [← add_assoc (fst _), CharTwo.add_self_eq_zero, zero_add, CharTwo.add_self_eq_zero]

end Net
end RhoFloor.Track68
