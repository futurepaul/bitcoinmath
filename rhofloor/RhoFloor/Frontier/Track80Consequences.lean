module

public import RhoFloor.Frontier.Track80Planes
public import RhoFloor.Frontier.Track80Walls

/-! Explicit fiber statements and the full vertex-link condition. -/

@[expose] public section
noncomputable section
namespace RhoFloor.Track80
open RhoFloor.Track67 Submodule

variable {n : ℕ} {f : Signal n}

theorem minimum_projection (f : Signal n) :
    IsLeast {k : ℕ | ∃ L : Cube n →ₗ[B] Cube k,
      ∀ c, ∃ p ∈ Q n, ∀ y, L y = c → f y = p y} (waist_quad f) := by
  refine ⟨(projection_iff _ _).mp (waist_spec _ _),?_⟩
  intro k hk
  obtain ⟨V,hV,hf⟩ := (projection_iff f k).mpr hk
  exact waist_le hV hf

theorem both_fibers (h : MCle f 3) :
    ∃ u ∈ A n, ∃ v ∈ A n, ∃ l ∈ A n, ∀ c : B, ∃ p ∈ Q n,
      ∀ y, u y*v y + l y = c → f y = p y := by
  obtain ⟨q,⟨u,hu,v,hv,l,hl,rfl⟩,hf⟩ := sr_witness h
  obtain ⟨p,hp,r,hr,e⟩ := split_flat hf
  rw [flat_one] at hp hr
  refine ⟨u,hu,v,hv,l,hl,fun c => ⟨p+c • r,add_mem hp ((Q n).smul_mem c hr),?_⟩⟩
  intro y hy
  rw [e,Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,Pi.mul_apply,hy]
  rfl

theorem sr_factorization :
    waist_SR1 f ≤ 1 ↔ ∃ h, SR h ∧ ∃ p ∈ Q n, ∃ q ∈ Q n, f = p+h*q := by
  constructor
  · intro hw
    obtain ⟨V,hV,hf⟩ := waist_spec .sr f
    change waist .sr f ≤ 1 at hw
    generalize waist .sr f = k at hV hw
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
    · cases hV
      rw [flat_one] at hf
      exact ⟨_,sr_affine (zero_mem _),_,hf,_,zero_mem _,by simp⟩
    cases hV with | step h ha =>
      cases h
      obtain ⟨p,hp,q,hq,e⟩ := split_flat hf
      rw [flat_one] at hp hq
      exact ⟨_,ha,_,hp,_,hq,e⟩
  rintro ⟨h,hh,p,hp,q,hq,rfl⟩
  exact waist_le (.step .start hh) (add_mem (global_flat hp)
    (flat_scale (frozen (new_mem _ _)) (global_flat hq)))

private theorem constant_on_sums {g : Signal n} (hg : g ∈ A n)
    (x : Cube n) (l : List (Cube n)) (h : ∀ a ∈ l, g (x+a) = g x) :
    g (x+l.sum) = g x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have e := affine_stable.mp hg a (x+l.sum) x
    have el := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rw [diff,diff,h a (by simp),el] at e
    rw [List.sum_cons,add_comm a,← add_assoc]
    exact add_right_cancel e

/-- Any finite clique of directions in the vertex link spans a simplex.
The statement also allows repeated and oblique directions. -/
theorem flag_link (hf : f ∈ Q n) (x : Cube n) (l : List (Cube n)) (t : B)
    (h0 : f x = t) (h1 : ∀ a ∈ l, f (x+a) = t)
    (h2 : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → f (x+a+b) = t) :
    f (x+l.sum) = t := by
  induction l with
  | nil => simpa using h0
  | cons a l ih =>
    have h (b) (hb : b ∈ l) := h1 b (List.mem_cons_of_mem _ hb)
    have hl := ih h (fun b hb c hc => h2 b (List.mem_cons_of_mem _ hb) c
      (List.mem_cons_of_mem _ hc))
    have step (b) (hb : b ∈ l) : diff f a (x+b) = diff f a x := by
      have hab : f (x+b+a) = t := by
        by_cases e : b = a
        · simpa [e,add_assoc] using h0
        exact h2 b (List.mem_cons_of_mem _ hb) a (by simp) e
      rw [diff,diff,hab,h b hb,h0,h1 a (by simp)]
    have e := constant_on_sums (quadratic_diff hf a) x l step
    rw [diff,diff,hl,h1 a (by simp),h0] at e
    rw [List.sum_cons,add_comm a,← add_assoc]
    exact add_right_cancel e

end RhoFloor.Track80
