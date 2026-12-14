module
public import RhoFloor.Frontier.Track65Brooks

@[expose] public section
namespace RhoFloor.Track65
open Track59 FreeGroup
noncomputable section

abbrev Label := F₂ × F₂ × Bool

@[ext] structure Heis where
  v : Label → ℚ
  w : Label → Label → ℚ
  skew : ∀ i j, w i j = -w j i
  finite : ∃ s : Finset Label, ∀ i ∉ s, v i = 0 ∧ ∀ j, w i j = 0

def heisenbergMul (x y : Heis) : Heis where
  v i := x.v i + y.v i
  w i j := x.w i j + y.w i j + (x.v i*y.v j - x.v j*y.v i)/2
  skew i j := by rw [x.skew i j,y.skew i j]; ring
  finite := by
    obtain ⟨s,h⟩ := x.finite
    obtain ⟨t,k⟩ := y.finite
    refine ⟨s ∪ t,fun i hi => ?_⟩
    simp only [Finset.mem_union,not_or] at hi
    simp [(h i hi.1).1,(h i hi.1).2,(k i hi.2).1,(k i hi.2).2]

namespace Heis
instance : One Heis := ⟨⟨0,0,by simp,⟨∅,by simp⟩⟩⟩
instance : Mul Heis := ⟨heisenbergMul⟩
instance : Inv Heis := ⟨fun x => ⟨-x.v,-x.w,by intro i j; simp [x.skew i j],by
  obtain ⟨s,h⟩ := x.finite
  exact ⟨s,fun i hi => by simp [(h i hi).1,(h i hi).2]⟩⟩⟩

@[simp] lemma v_one (i) : (1:Heis).v i = 0 := rfl
@[simp] lemma w_one (i j) : (1:Heis).w i j = 0 := rfl
@[simp] lemma v_inv (x : Heis) (i) : x⁻¹.v i = -x.v i := rfl
@[simp] lemma w_inv (x : Heis) (i j) : x⁻¹.w i j = -x.w i j := rfl
@[simp] lemma v_mul (x y : Heis) (i) : (x*y).v i = x.v i + y.v i := rfl
@[simp] lemma w_mul (x y : Heis) (i j) :
    (x*y).w i j = x.w i j + y.w i j + (x.v i*y.v j - x.v j*y.v i)/2 := rfl

instance : Group Heis where
  mul_assoc := by intros; ext <;> simp <;> ring
  one_mul := by intro x; ext <;> simp
  mul_one := by intro x; ext <;> simp
  inv_mul_cancel := by intro x; ext <;> simp; ring

lemma conj_w (x y : Heis) (i j) : (x*y*x⁻¹).w i j =
    y.w i j + x.v i*y.v j - x.v j*y.v i := by simp; ring

lemma comm_w (x y : Heis) (i j) : (x*y*x⁻¹*y⁻¹).w i j =
    x.v i*y.v j - x.v j*y.v i := by simp; ring

def Quiet (x : Heis) (g : F₂) :=
  (∀ i : Label, i.1 = g → x.v i = 0) ∧
  ∀ i j : Label, i.1 = g → j.1 = g → x.w i j = 0

lemma Quiet.inv {x : Heis} {g : F₂} (h : Quiet x g) : Quiet x⁻¹ g :=
  ⟨fun i e => by simp [h.1 i e],fun i j e f => by simp [h.2 i j e f]⟩

lemma Quiet.mul {x y : Heis} {g : F₂} (h : Quiet x g) (k : Quiet y g) : Quiet (x*y) g :=
  ⟨fun i e => by simp [h.1 i e,k.1 i e],
   fun i j e f => by simp [h.1 i e,h.1 j f,h.2 i j e f,k.2 i j e f]⟩

lemma Quiet.conj {y : Heis} {g : F₂} (h : Quiet y g) (x : Heis) : Quiet (x*y*x⁻¹) g :=
  ⟨fun i e => by simp [h.1 i e], fun i j e f => by
    rw [conj_w]; simp [h.1 i e,h.1 j f,h.2 i j e f]⟩

end Heis

/-- Right translations with a state-dependent group multiplier. -/
@[ext] structure Motion where
  pos : Base
  fee : Base → Heis

namespace Motion
instance : One Motion := ⟨⟨1,fun _ => 1⟩⟩
instance : Mul Motion := ⟨fun x y => ⟨x.pos*y.pos,fun p => x.fee p * y.fee (p*x.pos)⟩⟩
instance : Inv Motion := ⟨fun x => ⟨x.pos⁻¹,fun p => (x.fee (p*x.pos⁻¹))⁻¹⟩⟩
@[simp] lemma pos_mul (x y : Motion) : (x*y).pos = x.pos*y.pos := rfl
@[simp] lemma pos_inv (x : Motion) : x⁻¹.pos = x.pos⁻¹ := rfl
@[simp] lemma pos_one : (1 : Motion).pos = 1 := rfl
@[simp] lemma fee_mul (x y : Motion) (p) : (x*y).fee p = x.fee p * y.fee (p*x.pos) := rfl
@[simp] lemma fee_inv (x : Motion) (p) : x⁻¹.fee p = (x.fee (p*x.pos⁻¹))⁻¹ := rfl
@[simp] lemma fee_one (p) : (1:Motion).fee p = 1 := rfl
instance : Group Motion where
  mul_assoc := by intros; apply Motion.ext <;> simp [mul_assoc,funext_iff]
  one_mul := by intro; apply Motion.ext <;> simp [funext_iff]
  mul_one := by intro; apply Motion.ext <;> simp [funext_iff]
  inv_mul_cancel := by intro; apply Motion.ext <;> simp [funext_iff]
end Motion

def basisStep (p : Base) (i : Bool) : Heis where
  v j := if p.2 ≠ 1 ∧ j = (p.1,p.2,i) then 1 else 0
  w := 0
  skew := by simp
  finite := ⟨{(p.1,p.2,i)},by simp; grind⟩

def walk : F₄ →* Motion := lift fun i => ⟨edge i,fun p => Sum.elim (basisStep p) (fun _ => 1) i⟩

@[simp] lemma walk_pos (x : F₄) : (walk x).pos = dest x := by
  let π : Motion →* Base := ⟨⟨Motion.pos,rfl⟩,fun _ _ => rfl⟩
  have h : π.comp walk = dest := by
    apply FreeGroup.ext_hom; intro i
    simp [π,walk,dest]
  exact DFunLike.congr_fun h x

def schreierRightAction (s : Base × Heis) (x : F₄) : Base × Heis :=
  (s.1*dest x, s.2*(walk x).fee s.1)

lemma action_mul (s : Base × Heis) (x y : F₄) :
    schreierRightAction (schreierRightAction s x) y = schreierRightAction s (x*y) := by
  simp [schreierRightAction,mul_assoc]

theorem schreierRightAction_inv_cancel (s : Base × Heis) (x : F₄) :
    schreierRightAction (schreierRightAction s x) x⁻¹ = s := by
  rw [action_mul]; simp [schreierRightAction]

def fourLetters : Fin 4 ≃ F2xF2Gen := Fintype.equivOfCardEq (by simp [F2xF2Gen])
def actionFinFour (s : Base × Heis) (x : FreeGroup (Fin 4)) :=
  schreierRightAction s (FreeGroup.map fourLetters x)

theorem actionFinFour_laws (s : Base × Heis) (x y : FreeGroup (Fin 4)) :
    actionFinFour s 1 = s ∧ actionFinFour (actionFinFour s x) y = actionFinFour s (x*y) ∧
    actionFinFour (actionFinFour s x) x⁻¹ = s := by
  simp [actionFinFour,action_mul,
    show schreierRightAction s 1 = s by simp [schreierRightAction]]

def magnus : dest.ker →* Heis where
  toFun x := (walk x.val).fee 1
  map_one' := by simp
  map_mul' x y := by simp [show dest x.val = 1 from x.property]

lemma conj_fee (x y : F₄) (hy : dest y = 1) (p : Base) :
    (walk (x*y*x⁻¹)).fee p = (walk x).fee p * (walk y).fee (p*dest x) * ((walk x).fee p)⁻¹ := by
  simp [hy]

lemma square_fee (i j : Bool) (p : Base) :
    (walk (square i j)).fee p = basisStep p i * (basisStep (p.1,p.2*of j) i)⁻¹ := by
  simp [walk,square,edge]
  congr 1
  ext <;> simp

/-- Absence is tested at *all* base points, relative to the initial first coordinate. -/
def absent (x : F₄) (g : F₂) := ∀ p : Base, ((walk x).fee p).Quiet (p.1*g)
def hit (x : F₄) (g : F₂) := ¬ absent x g

lemma square_absent (i j : Bool) {g : F₂} (hg : g ≠ 1) : absent (square i j) g := by
  intro p
  rw [square_fee]
  have h (b : F₂) : (basisStep (p.1,b) i).Quiet (p.1*g) := by
    refine ⟨fun x hx => ?_,fun _ _ _ _ => rfl⟩
    simp [basisStep]
    rintro _ rfl
    simp at hx
    exact hg hx
  exact (h _).mul (h _).inv

theorem support_all {s : ℕ} (W : Definitions F2xF2Gen s)
    (P : ProofDag _ (f2xF2ExtRelators W)) :
    dest (retract W P.evalProof) = 1 ∧ ∀ g, hit (retract W P.evalProof) g →
      covered (P.shifts.map (fun x => (dest (retract W x)).1)) g := by
  let r := retract W
  refine supportProduct P (fun x => (dest (r x)).1) (fun x => dest (r x) = 1)
    (fun x => hit (r x)) ?_ ?_ ?_ ?_
  · rintro x (⟨i,j,rfl⟩|⟨i,rfl⟩)
    · simp [r]
      exact fun _ h => by_contra fun hn => h (square_absent i j hn)
    · simp [r,hit,absent,Heis.Quiet]
  · intro x hx
    refine ⟨by simp [hx],fun g h k => h (fun p => ?_)⟩
    simpa only [_root_.map_inv,Motion.fee_inv,walk_pos,hx,inv_one,mul_one] using (k p).inv
  · intro x y hx hy
    refine ⟨by simp [hx,hy],fun g h => ?_⟩
    by_contra! he
    apply h
    intro p
    have a : absent (r x) g := not_not.mp he.1
    have b : absent (r y) g := not_not.mp he.2
    simpa only [_root_.map_mul,Motion.fee_mul,walk_pos,hx,mul_one] using (a p).mul (b p)
  · intro x y hy
    refine ⟨by simp [hy],fun g h k => h (fun p => ?_)⟩
    rw [_root_.map_mul r,_root_.map_mul r,_root_.map_inv r,conj_fee _ _ hy]
    simpa [mul_assoc] using (k (p*dest (r x))).conj ((walk (r x)).fee p)

def S1 (x : F₄) := {g : F₂ | ∃ i : Label, i.1 = g ∧ ((walk x).fee 1).v i ≠ 0}
def diagonal (x : F₄) := {g : F₂ | ∃ i j : Label, i.1 = g ∧ j.1 = g ∧ ((walk x).fee 1).w i j ≠ 0}

lemma hit_of_diag {x : F₄} {g : F₂} (h : g ∈ S1 x ∪ diagonal x) : hit x g := by
  intro k
  have he : ((walk x).fee 1).Quiet g := by simpa using k 1
  rcases h with ⟨i,hi,h⟩|⟨i,j,hi,hj,h⟩
  · exact h (he.1 i hi)
  · exact h (he.2 i j hi hj)

theorem diagSupport_union_subset_supportProduct {s : ℕ} (W : Definitions F2xF2Gen s)
    (P : ProofDag _ (f2xF2ExtRelators W)) :
    S1 (retract W P.evalProof) ∪ diagonal (retract W P.evalProof) ⊆
      {g | covered (P.shifts.map (fun x => (dest (retract W x)).1)) g} :=
  fun g h => (support_all W P).2 g (hit_of_diag h)

end
end RhoFloor.Track65
