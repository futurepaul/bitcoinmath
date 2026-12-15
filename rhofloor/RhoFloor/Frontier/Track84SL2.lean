module

public import RhoFloor.Frontier.Track84Slices

@[expose] public section
noncomputable section
namespace RhoFloor.Track84
open RhoFloor.Track67 Finset Module Submodule

variable {I J K : Type} {e : Side I J K} {a b c f g : SignalOn K}


theorem sl2_table (a b c d u v : B)
    (h : (a+b+c)*(d+u+v) ≠ a*d+b*u+c*v) :
    (a+c)*(u+v)+(b+c)*(d+v) = 1 ∧ c*v = (a*d+c*v)*(b*u+c*v) := by
  revert a b c d u v
  decide

theorem sl2_invariance [Fintype J] (ha : ∀ x, slice (reverseSide e) a x ∈ vars J)
    (hb : ∀ x, slice (reverseSide e) b x ∈ vars J) (hs : a*b ∈ separated e)
    (hn : here (reverseSide e) (a*b) ∉ vars J) : here e (a*b) ∈ vars I ^ 2 := by
  classical
  replace hn := mt affine_criterion hn
  push Not at hn
  obtain ⟨u,v,h⟩ := hn
  let p := slice (reverseSide e) (a*b)
  have ht (x) : p x (u+v) ≠ p x u+p x v+p x 0 := by
    intro he
    have eq : p x (u+v)+p 0 (u+v) = p x u+p 0 u+(p x v+p 0 v)+(p x 0+p 0 0) :=
      difference_aff (hs.2 x) u v
    rw [he,add_add_add_comm (p x u) (p 0 u),add_add_add_comm (p x u+p x v)] at eq
    exact h (add_left_cancel eq)
  have he : here e (a*b) =
      (slice e (a*b) u + slice e (a*b) 0)*(slice e (a*b) v + slice e (a*b) 0) := by
    ext x
    have hv := ht x
    change slice (reverseSide e) a x (u+v)*slice (reverseSide e) b x (u+v) ≠ _ at hv
    rw [difference_aff (ha x),difference_aff (hb x)] at hv
    exact (sl2_table _ _ _ _ _ _ hv).2
  rw [he,sq]; exact mul_mem_mul (hs.1 u) (hs.1 v)

def low (e : Side I J K) := separated e ⊓
  ((vars I ^ 2).comap (here e) ⊓ (vars J ^ 2).comap (here (reverseSide e)))

theorem flipped {p : SignalOn K} (h : p ∈ low (reverseSide e)) : p ∈ low e :=
  ⟨⟨h.1.2,h.1.1⟩,h.2.2,h.2.1⟩

theorem quadratic_low (h : Regular e) : vars K ^ 2 ≤ low e := by
  intro f hf
  have side {I J : Type} {r : Side I J K} (hr : Regular r) : here r f ∈ vars I ^ 2 :=
    restrict_power (fun x => r x 0) (aff_one _)
      (fun i => (slice_aff hr (aff_mem _ i) 0).1) hf
  exact ⟨⟨quadratic_unmixed h hf,quadratic_unmixed (flip_regular h) hf⟩,
    side h,side (flip_regular h)⟩

theorem gate_low [Fintype J] (ha : a ∈ separated e) (hb : b ∈ separated e)
    (hs : a*b ∈ separated e) (fa : here (reverseSide e) a ∈ vars J)
    (fb : here (reverseSide e) b ∈ vars J) (hn : here (reverseSide e) (a*b) ∉ vars J) :
    a*b ∈ low e := by
  have lin {f : SignalOn K} (hf : f ∈ separated e) (fl : here (reverseSide e) f ∈ vars J)
      (x) : slice (reverseSide e) f x ∈ vars J := by
    change slice (reverseSide e) f 0 ∈ vars J at fl
    simpa [add_assoc] using add_mem (hf.2 x) fl
  refine ⟨hs,sl2_invariance (lin ha fa) (lin hb fb) hs hn,?_⟩
  change here (reverseSide e) a * here (reverseSide e) b ∈ vars J ^ 2
  rw [sq]; exact mul_mem_mul fa fb

theorem flip_factor (h : Regular e) (ha : a ∈ vars K) (hb : b ∈ vars K)
    (hn : here (reverseSide e) (a*b) ∉ vars J) (hs : a*b*c ∈ Unmixed e) :
    here e (a*b*c) ∈ vars I ^ 2 := by
  have ex : ∃ y, slice e a y + slice e a 0 = 1 := by
    by_contra! he
    have eq : here (reverseSide e) a = fun _ => a (e 0 0) := by
      ext y
      have eq := (const_cases (slice_aff h ha y).2).resolve_right (he y)
      have eq' : a (e 0 y)+a (e 0 0) = 0 := congrFun eq 0
      rw [← twice (a (e 0 0))] at eq'
      exact add_right_cancel eq'
    apply hn
    change here (reverseSide e) a * here (reverseSide e) b ∈ _
    rw [eq]
    rcases bit (a (e 0 0)) with hh|hh <;> rw [hh]
    · exact (zero_mul (here (reverseSide e) b)).symm ▸ zero_mem _
    rw [show (fun _ : Word J => (1 : B)) = 1 from rfl,one_mul]
    exact (slice_aff (flip_regular h) hb 0).1
  obtain ⟨y,hy⟩ := ex
  have he : here e (a*b*c) = slice e a 0 * (slice e (a*b*c) y + slice e (a*b*c) 0) := by
    ext x
    exact (show ∀ i j k l r s : B, i+j=1 → j*l*s=j*(i*k*r+j*l*s) by decide)
      _ _ _ _ _ _ (congrFun hy x)
  rw [he,sq]
  exact mul_mem_mul (slice_aff h ha 0).1 (hs y)

theorem second_low (h : Regular e) (ha : a ∈ vars K) (hb : b ∈ vars K)
    (hx : here e (a*b) ∉ vars I) (hy : here (reverseSide e) (a*b) ∉ vars J)
    (hf : f ∈ plus (vars K) (a*b)) (hg : g ∈ plus (vars K) (a*b))
    (hs : f*g ∈ separated e) : f*g ∈ low e := by
  have ex : ∃ u ∈ vars K, ∃ v ∈ vars K, ∃ w, f*g = u*v+a*b*w := by
    rcases cases_plus hf with hf|⟨u,hu,rfl⟩ <;> rcases cases_plus hg with hg|⟨v,hv,rfl⟩
    · exact ⟨_,hf,_,hg,0,by simp⟩
    · exact ⟨_,hf,_,hv,f,by rw [mul_add,mul_comm (a*b)]⟩
    · exact ⟨_,hu,_,hg,g,by rw [add_mul]⟩
    exact ⟨_,hu,_,hv,u+v+1,by
      rw [add_mul,mul_add,mul_add,idem,mul_add,mul_add,mul_one,mul_comm u (a*b)]
      simp only [add_assoc]⟩
  obtain ⟨u,hu,v,hv,w,he⟩ := ex
  have hl : u*v ∈ low e := quadratic_low h (by rw [sq]; exact mul_mem_mul hu hv)
  rw [he] at hs ⊢
  have hw : a*b*w ∈ separated e := by simpa [← add_assoc] using add_mem hl.1 hs
  exact add_mem hl ⟨hw,flip_factor h ha hb hy hw.1,flip_factor (flip_regular h) ha hb hx hw.2⟩

end RhoFloor.Track84
