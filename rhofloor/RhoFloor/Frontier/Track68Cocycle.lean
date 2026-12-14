module

public import RhoFloor.Frontier.Track68Orbit

/-! The explicit obstruction class for the right action by pullback. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track68

variable {n : ℕ} {G : Type} [Group G] (ρ : Action G n)
  {P Q : Kernel n} {f : Input n → Bit}

def pull (P : Kernel n) (g : G) : Kernel n :=
  fun i x y => P (ρ g i) (move ρ g x) (move ρ g y)

def defect (P : Kernel n) (g : G) : Kernel n := pull ρ P g - P

theorem cocycle (P : Kernel n) (g h : G) :
    defect ρ P (g*h) = pull ρ (defect ρ P g) h + defect ρ P h := by
  funext k x y
  simp [defect,pull,move_mul]

theorem kw_sub {q : Input n → Bit} (hp : P ∈ MKW f) (hq : Q ∈ MKW q) :
    P - Q ∈ MKW (f-q) := by
  intro x y
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hp x y, hq x y]
  ring

theorem defect_homogeneous (hf : Preserves ρ f) (hp : P ∈ MKW f) (g : G) :
    defect ρ P g ∈ MKW 0 := by
  have hm : pull ρ P g ∈ MKW f := by
    intro x y
    have e := hp (move ρ g x) (move ρ g y)
    rw [← Equiv.sum_comp (ρ g)] at e
    simpa only [move_at, hf _ _] using! e
  simpa [defect] using kw_sub hm hp

/-- Vanishing means the cocycle is a coboundary with a homogeneous primitive. -/
theorem obstruction (hf : Preserves ρ f) (hp : P ∈ MKW f) :
    (∃ Q ∈ MKW (0 : Input n → Bit), defect ρ P = defect ρ Q) ↔ OddOrbit ρ f := by
  rw [← orbit_criterion ρ hf]
  constructor
  · rintro ⟨Q,hq,e⟩
    refine ⟨P-Q,by simpa using kw_sub hp hq,?_⟩
    intro g i x y
    have hh := congrFun (congrFun (congrFun (congrFun e g) i) x) y
    simp only [defect,pull,Pi.sub_apply] at hh ⊢
    linear_combination hh
  · rintro ⟨Q,hq,hi⟩
    refine ⟨P-Q,by simpa using kw_sub hp hq,?_⟩
    funext g i x y
    simp [defect,pull,hi _ _ _ _]

end RhoFloor.Track68
