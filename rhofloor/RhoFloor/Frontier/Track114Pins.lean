module
public import RhoFloor.Frontier.Track114Subflat

@[expose] public section
namespace RhoFloor.Track114
open Finset Module Track105
open scoped Classical
noncomputable section

variable {V : Type} [AddCommGroup V] [Module Bit V]

abbrev Slice (V : Type) [AddCommGroup V] [Module Bit V] := V × Submodule Bit V

def pts (S : Slice V) : Set V := {x | x-S.1 ∈ S.2}
def dim (S : Slice V) := finrank Bit S.2
def small (S : Slice V) (d : ℕ) (f : V → Bit) :=
  ∃ g : V → Bit, Degree d g ∧ ∀ x ∈ pts S, f x = g x

variable {S T : Slice V} {f g : V → Bit} {a b : ℕ}

theorem anchor (S : Slice V) : S.1 ∈ pts S := by simp [pts]

theorem restrict_small (h : small S a f) (sub : pts T ⊆ pts S) : small T a f := by
  obtain ⟨g,hg,eq⟩ := h
  exact ⟨g,hg,fun x hx => eq x (sub hx)⟩

theorem raise_small (h : small S a f) (le : a ≤ b) : small S b f := by
  obtain ⟨g,hg,eq⟩ := h
  exact ⟨g,degree_raise hg le,eq⟩

theorem add_small (hf : small S a f) (hg : small S a g) :
    small S a (fun x => f x+g x) := by
  obtain ⟨F,h,e⟩ := hf
  obtain ⟨G,k,r⟩ := hg
  exact ⟨_,degree_sum _ _ _ h k,fun x hx => by simp only [e x hx,r x hx]⟩

theorem mul_small (hf : small S a f) (hg : small S b g) :
    small S (a+b) (fun x => f x*g x) := by
  obtain ⟨F,h,e⟩ := hf
  obtain ⟨G,k,r⟩ := hg
  exact ⟨_,degree_product _ _ _ _ h k,fun x hx => by simp only [e x hx,r x hx]⟩

theorem constant_on (c : Bit) (eq : ∀ x ∈ pts S, f x = c) : small S a f :=
  ⟨_,degree_const a c,eq⟩

theorem affine_part (hf : Degree 1 f) : ∃ L : Dual Bit V, ∀ x, f x = L x+f 0 := by
  let l (x) := f x-f 0
  have h (x y) : l (x+y) = l x+l y := by
    have e := (degree_base _).mp ((degree_step 0 _).mp hf y) x 0
    simp only [derivBit,zero_add] at e
    unfold l
    rw [← sub_add_sub_cancel (f (x+y)) (f x) (f 0),e,add_comm]
  refine ⟨{toFun := l, map_add' := h, map_smul' := ?_},fun x => (sub_add_cancel _ _).symm⟩
  intro c x
  rcases (show ∀ a : Bit, a = 0 ∨ a = 1 by unfold Bit; decide) c with rfl|rfl <;> simp [l]

variable [FiniteDimensional Bit V]

theorem pin (hf : small S 1 f) {x : V} (hx : x ∈ pts S) :
    ∃ T : Slice V, pts T ⊆ pts S ∧ dim S ≤ dim T+1 ∧
      ∀ y ∈ pts S, y ∈ pts T ↔ f y = f x := by
  obtain ⟨F,h,e⟩ := hf
  obtain ⟨L,r⟩ := affine_part h
  refine ⟨(x,S.2 ⊓ L.ker),?_,?_,?_⟩
  · rintro y ⟨hy,_⟩
    change y-S.1 ∈ S.2
    simpa using S.2.add_mem hy hx
  · have hdim := Submodule.finrank_sup_add_finrank_inf_eq S.2 L.ker
    have le := (S.2 ⊔ L.ker).finrank_le
    have hL := L.finrank_range_add_finrank_ker
    have hr : finrank Bit L.range ≤ 1 := L.range.finrank_le.trans (by simp)
    change finrank Bit S.2 ≤ finrank Bit (S.2 ⊓ L.ker : Submodule Bit V)+1
    omega
  intro y hy
  have hyx : y-x ∈ S.2 := by simpa using S.2.sub_mem hy hx
  change (y-x ∈ S.2 ∧ L (y-x) = 0) ↔ _
  rw [e y hy,e x hx,r y,r x,map_sub,sub_eq_zero,add_left_inj,and_iff_right hyx]

theorem two_point (hf : small S 1 f) (hg : small S 1 g)
    {x y : V} (hx : x ∈ pts S) (hy : y ∈ pts S) :
    ∃ T : Slice V, pts T ⊆ pts S ∧ dim S ≤ dim T+1 ∧ x ∈ pts T ∧ y ∈ pts T ∧
      small T 1 (fun z => f z*g z) := by
  by_cases h : f y = f x
  · obtain ⟨T,sub,cost,e⟩ := pin hf hx
    refine ⟨T,sub,cost,(e x hx).mpr rfl,(e y hy).mpr h,?_⟩
    have he : small T 0 f := constant_on (f x) fun z hz => (e _ (sub hz)).mp hz
    exact mul_small he (restrict_small hg sub)
  by_cases k : g y = g x
  · obtain ⟨T,sub,cost,e⟩ := pin hg hx
    refine ⟨T,sub,cost,(e x hx).mpr rfl,(e y hy).mpr k,?_⟩
    have he : small T 0 g := constant_on (g x) fun z hz => (e _ (sub hz)).mp hz
    exact mul_small (restrict_small hf sub) he
  have same := (show ∀ a b c d : Bit, a ≠ c → b ≠ d → a+b = c+d by unfold Bit; decide)
    _ _ _ _ h k
  obtain ⟨T,sub,cost,e⟩ := pin (add_small hf hg) hx
  refine ⟨T,sub,cost,(e x hx).mpr rfl,(e y hy).mpr same,?_⟩
  obtain ⟨F,deg,eq⟩ := restrict_small hf sub
  refine ⟨_,degree_scale _ (1+(f x+g x)) _ deg,fun z hz => ?_⟩
  rw [← eq z hz]
  exact (show ∀ a b c : Bit, a+b = c → a*b = (1+c)*a by unfold Bit; decide)
    _ _ _ ((e z (sub hz)).mp hz)

theorem quadratic_pin (hf : small S 2 f) (v : V) (hv : v ∈ S.2) :
    ∃ T : Slice V, pts T ⊆ pts S ∧ dim S ≤ dim T+1 ∧ v ∈ T.2 ∧
      ∀ x ∈ pts T, derivBit f v x = derivBit f v S.1 := by
  have shift (x) (hx : x ∈ pts S) : x+v ∈ pts S := by
    change x+v-S.1 ∈ S.2
    rw [add_sub_right_comm]
    exact S.2.add_mem hx hv
  obtain ⟨F,h,e⟩ := hf
  have aff : small S 1 (derivBit f v) :=
    ⟨_,(degree_step _ _).mp h v,by intro x hx; simp only [derivBit,e x hx,e _ (shift x hx)]⟩
  obtain ⟨T,sub,cost,r⟩ := pin aff (anchor S)
  refine ⟨T,sub,cost,?_,fun x hx => (r x (sub hx)).mp hx⟩
  have vv : v+v = 0 := by rw [← one_smul Bit v,← add_smul,bit_cancel,zero_smul]
  have h₁ := (r _ (shift _ (anchor S))).mpr (by
    unfold derivBit
    rw [add_assoc,vv,add_zero,sub_eq_add_neg,sub_eq_add_neg,CharTwo.neg_eq,CharTwo.neg_eq,add_comm])
  have h₀ := (r _ (anchor S)).mpr rfl
  simpa using T.2.sub_mem h₁ h₀

end
end RhoFloor.Track114
