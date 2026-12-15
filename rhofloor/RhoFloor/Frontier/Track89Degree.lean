module

public import RhoFloor.Frontier.Track89Filtered
public import RhoFloor.Frontier.Track89Minors

@[expose] public section
namespace RhoFloor.Track89
open Matrix Finset MvPolynomial
noncomputable section

variable {m n r d : ℕ} {Y : Matrix (Fin m) (Fin n) Bit}
    {p : Polynomial (Slots m n r)}

def represents (Y : Matrix (Fin m) (Fin n) Bit) (p : Polynomial (Slots m n r))
    (f : Chain m n r) : Prop :=
  ∀ e S, bd Y f e S = if e = 0 then evalBits p S else 0

theorem degree_normalize {s : ℤ} {f : Chain m n r} (h : represents Y p f)
    (hs : s < r) (hf : low s (transformed f)) :
    ∃ g, represents Y p g ∧ low ((p.totalDegree : ℤ)-2) (transformed g) := by
  suffices H : ∀ t : ℕ, ∀ (s : ℤ) (f : Chain m n r),
      s ≤ (p.totalDegree:ℤ)-2+t → represents Y p f → s < r → low s (transformed f) →
      ∃ g, represents Y p g ∧ low ((p.totalDegree : ℤ)-2) (transformed g) from
    H (r+2) s f (by omega) h hs hf
  intro t
  induction t with
  | zero =>
    intro b g hb hg _ hl
    exact ⟨g,hg,fun e S he => hl e S (by omega)⟩
  | succ t ih =>
    intro b g hb hg hr hl
    by_cases he : b ≤ (p.totalDegree:ℤ)-2
    · exact ⟨g,hg,fun e S hS => hl e S (by omega)⟩
    have hu : low (b+1) (transformed (bd Y g)) := by
      intro e S hS
      by_cases hz : e = 0
      · have eq : bd Y g e = evalBits p := funext fun T => by rw [hg,ite_eq_left hz]
        unfold transformed
        rw [eq]
        exact coeff_degree _ _ (by omega)
      have eq : bd Y g e = 0 := funext fun T => by rw [hg,ite_eq_right hz]; rfl
      simp [transformed,eq,coefficient]
    obtain ⟨u,hu',hdeg⟩ := filtered_drop Y g hr hl hu
    exact ih (b-1) u (by omega) (fun e S => by rw [hu']; exact hg e S) (by omega) hdeg

private theorem initial_rep (hr : 1 ≤ r) (hp : uvSystem r Y p) :
    ∃ f, represents Y p f ∧ low ((p.totalDegree : ℤ)-2) (transformed f) := by
  obtain ⟨a,b,rfl⟩ := hp
  let i : Label m n := (a,b)
  let f : Chain m n r := fun e _ => if e = mark i then 1 else 0
  have hmark (e : Marks m n) (j : Label m n) :
      e+mark j = mark i ↔ e = 0 ∧ j = i := by
    constructor
    · intro he
      have hj : j = i := by
        by_contra h
        have := congrFun he j
        simp [mark,Pi.single_eq_of_ne h] at this
      subst j
      exact ⟨add_right_cancel (he.trans (zero_add _).symm),rfl⟩
    rintro ⟨rfl,rfl⟩
    rw [zero_add]
  refine degree_normalize (s := 0) (f := f) ?_ (by omega) ?_
  · intro e S
    by_cases h : e = 0
    · subst e
      simp only [bd,f,hmark]
      simp [bitRow,evalBits,Matrix.mul_apply,map_sum,leftVars,rightVars,i]
    simp [bd,f,hmark,h]
  intro e S hS
  exact coeff_constant _ _ (by omega)

theorem dynamic_normal_form (hr : 1 ≤ r) (hd : d ≤ r+1) (hp : PC (uvSystem r Y) d p) :
    ∃ f, represents Y p f ∧ low ((p.totalDegree : ℤ)-2) (transformed f) ∧
      low ((r:ℤ)-1) (transformed f) := by
  have normalize (p : Polynomial (Slots m n r)) (f : Chain m n r)
      (h : represents Y p f) (hf : low ((r:ℤ)-1) (transformed f)) :
      ∃ g, represents Y p g ∧ low ((p.totalDegree : ℤ)-2) (transformed g) ∧
        low ((r:ℤ)-1) (transformed g) := by
    by_cases hh : (r:ℤ)-1 ≤ (p.totalDegree:ℤ)-2
    · exact ⟨f,h,fun e S ht => hf e S (by omega),hf⟩
    obtain ⟨g,hg,hl⟩ := degree_normalize h (by omega) hf
    exact ⟨g,hg,hl,fun e S ht => hl e S (by omega)⟩
  induction hp with
  | zero =>
    exact normalize 0 0 (fun e S => by simp [bd,evalBits])
      (fun e S _ => by simp [transformed,coefficient])
  | boolean x _ =>
    refine normalize _ 0 ?_ ?_
    · intro e S
      simp [bd,evalBits,CharTwo.add_self_eq_zero]
    exact fun _ _ _ => by simp [transformed,coefficient]
  | initial hp hd' =>
    obtain ⟨f,hf,hg⟩ := initial_rep hr hp
    exact ⟨f,hf,hg,fun e S ht => hg e S (by omega)⟩
  | add _ _ ih ih' =>
    obtain ⟨f,hf,_,hl⟩ := ih
    obtain ⟨g,hg,_,hl'⟩ := ih'
    refine normalize _ (f+g) ?_ ?_
    · intro e S
      rw [bd_add,Pi.add_apply,Pi.add_apply,hf,hg]
      split <;> simp [evalBits]
    rw [transform_add]
    exact low_add hl hl'
  | @times p x _ ht ih =>
    obtain ⟨f,hf,hl,_⟩ := ih
    let g : Chain m n r := fun e S => point S x * f e S
    refine normalize _ g ?_ ?_
    · intro e S
      have he : bd Y g e S = point S x * bd Y f e S := by
        simp only [bd,g,Finset.mul_sum,mul_left_comm (point S x)]
      rw [he,hf]
      split <;> simp [evalBits,mul_comm]
    intro e S hS
    unfold transformed g
    rw [coeff_bit]
    split
    · rename_i hx
      have he := card_erase_of_mem hx
      exact (congrArg₂ (· + ·) (hl e S (by omega)) (hl e (S.erase x) (by omega))).trans (add_zero _)
    rfl

theorem pc_lower (hr : 1 ≤ r) (hp : PC (uvSystem r Y) d 1) : r+2 ≤ d := by
  by_contra h
  obtain ⟨f,hf,hl,_⟩ := dynamic_normal_form hr (by omega) hp
  rw [totalDegree_one] at hl
  have hz : f = 0 := by
    funext e
    apply (Finite.injective_iff_surjective.mpr coeff_surj)
    funext S
    rw [show coefficient (f e) S = 0 from hl e S (by omega)]
    simp [coefficient]
  have he := hf 0 ∅
  simp [hz,bd,evalBits] at he

theorem pc_exact (Y : Matrix (Fin m) (Fin n) Bit) (hr : 1 ≤ r) (hy : r < Y.rank) :
    IsLeast {d | PC (uvSystem r Y) d 1} (r+2) :=
  ⟨pc_upper Y hy, fun _ hp => pc_lower hr hp⟩
