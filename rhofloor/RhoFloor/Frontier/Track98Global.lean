module

public import RhoFloor.Frontier.Track98Charts

@[expose] public section
noncomputable section
namespace RhoFloor.Track98
open Track67 Finset Equiv Module Submodule

variable {n r k : ℕ}

/-- A maximal changed grade suffices, even if tests take arbitrary values above it. -/
theorem edge_test {F : Perm (Cube n)} {X H : Finset (Cube n)}
    (g : Cube n → ℕ) (fixed : ∀ x, x ∉ X → x ∉ H → F x = x)
    (test : ∀ x ∈ X, ∃ a ∈ inputs n ^ r, a x = 1 ∧ (∀ y ∈ H, a y = 0) ∧
      ∀ y ∈ X, y ≠ x → g y ≤ g x → a y = 0)
    (room : r+k+1 < n) (f : Word (Cube n)) (hf : f ∈ inputs n ^ (k+1))
    (blind : ∀ a ∈ inputs n ^ r, moment a (f ∘ F) = 0) :
    ∀ x ∈ X, f (F x) = f x := by
  by_contra! bad
  let D := X.filter fun x => f (F x) ≠ f x
  obtain ⟨z,hz,ne⟩ := bad
  obtain ⟨x,hx,mx⟩ := exists_max_image D g ⟨z,mem_filter.mpr ⟨hz,ne⟩⟩
  obtain ⟨a,ha,one,zero,delta⟩ := test x (mem_filter.mp hx).1
  have s : ∑ y, a y * (f (F y) - f y) = 0 := by
    have h := low_moment ha hf (by rw [Fintype.card_fin]; omega)
    change moment a (f ∘ F - f) = 0
    rw [map_sub,blind a ha,h,sub_self]
  rw [sum_eq_single x,one,one_mul] at s
  · exact (mem_filter.mp hx).2 (sub_eq_zero.mp s)
  · intro y _ hy
    by_cases eq : f (F y) = f y
    · rw [eq,sub_self,mul_zero]
    by_cases ret : y ∈ H
    · rw [zero y ret,zero_mul]
    have mem : y ∈ X := by
      by_contra h
      exact eq (congrArg f (fixed y h ret))
    rw [delta y mem hy (mx y (mem_filter.mpr ⟨mem,eq⟩)),zero_mul]
  · simp

def Hits (D : Finset (Cube n)) (k : ℕ) (x : Cube n) :=
  ∀ K : Submodule B (Cube n), n ≤ finrank B K + k + 1 → ∃ v ∈ K, x+v ∈ D

/-- H is the return set, S the assigned centers. A decreasing rank takes
unassigned points to the first return even after a parity repair on H. -/
theorem global_chart (P : Perm (Cube n)) (H X S : Finset (Cube n)) (y₀ : Cube n)
    (fixed : ∀ x, x ∉ X → x ∉ H → P x = x)
    (rank g : Cube n → ℕ)
    (path : ∀ x ∈ X \ S, P x = y₀ ∨ (P x ∈ X \ S ∧ rank (P x) < rank x))
    (pairs : ∀ y ∈ H, y ≠ y₀ → ∃ x ∈ S, x ∈ X ∧ P x = y)
    (hit : ∀ x, Hits H (n-r-2) x) (escape : ∀ x ∈ S, Hits (X \ S) (n-r-2) x)
    (test : ∀ x ∈ X, ∃ t ∈ inputs n ^ r, t x = 1 ∧ (∀ y ∈ H, t y = 0) ∧
      ∀ y ∈ X, y ≠ x → g y ≤ g x → t y = 0)
    (room : r+2 ≤ n) : 3*n-2*r-4 ≤ Tclean P := by
  apply chart_grade room
  intro f left right
  obtain ⟨l,hl,Q,p,hf⟩ := right
  have q := p.pull P.symm
  rw [pull_aff,show ⇑P ∘ ⇑P.symm = id by funext x; simp] at q
  let u := f ∘ P.symm
  have hu : Cheap (inputs n) (n-r-2) u := ⟨_,hl,_,q,⟨_,hf,rfl⟩⟩
  have eq : u ∘ P = f := by funext x; simp [u]
  have edge : ∀ x ∈ X, u (P x) = u x := by
    apply edge_test g fixed test (by omega : r+(n-r-2)+1 < n) u (cheap_flat 0 hu).1
    intro t ht
    rw [eq]
    obtain ⟨i,hi,U,pr,h⟩ := left
    exact low_moment ht (pr.degree (aff_one _) h) (by rw [Fintype.card_fin]; omega)
  have main (x) (hx : x ∈ X \ S) : u x = u y₀ := by
    induction x using WellFounded.induction (measure rank).wf with
    | h x ih =>
      rw [← edge x (mem_sdiff.mp hx).1]
      rcases path x hx with e|⟨h,d⟩
      · rw [e]
      exact ih _ d h
  have ret (y) (hy : y ∈ H) : u y = u y₀ := by
    by_cases e : y = y₀
    · rw [e]
    obtain ⟨x,hx,hX,rfl⟩ := pairs y hy e
    obtain ⟨K,d,c⟩ := (cheap_flat x hu).2
    obtain ⟨v,hv,hm⟩ := escape x hx K d
    rw [edge x hX,← c v hv,main _ hm]
  rw [← eq]
  apply Submodule.mem_one.mpr
  refine ⟨u y₀,funext fun x => ?_⟩
  obtain ⟨K,d,c⟩ := (cheap_flat (P x) hu).2
  obtain ⟨v,hv,hm⟩ := hit (P x) K d
  exact (ret _ hm).symm.trans (c _ hv)

theorem log_grade {N b : ℕ} (hn : 2 ≤ N) (hb : b = Nat.clog 2 (64*N^2)) :
    b*65536 ≤ 524288 * Nat.clog 2 N := by
  have base : N ≤ 2^Nat.clog 2 N := Nat.le_pow_clog (by decide) _
  have pos : 1 ≤ Nat.clog 2 N := by
    by_contra! h
    rw [show Nat.clog 2 N = 0 by omega,pow_zero] at base
    omega
  have e : b ≤ 6+2*Nat.clog 2 N := by
    rw [hb]
    apply (Nat.clog_le_iff_le_pow (by decide)).mpr
    rw [pow_add,mul_comm 2 (Nat.clog 2 N),pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left base 2)
  omega

end RhoFloor.Track98
