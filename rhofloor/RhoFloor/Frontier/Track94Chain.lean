module

public import RhoFloor.Frontier.Track94Geometry
public import Mathlib.GroupTheory.Perm.List
public import Mathlib.GroupTheory.Perm.Sign

@[expose] public section
noncomputable section
namespace RhoFloor.Track94
open Track67 Finset
open scoped Classical

open Equiv Submodule Module

variable {n r k : ℕ}

theorem parity_split {α : Type} [Fintype α] [DecidableEq α]
    (xs : List α) (a b : α) (hne : a ≠ b) :
    ∃ F : Perm α, Perm.sign F = 1 ∧
      (∀ x, x ≠ a → x ≠ b → F x = xs.formPerm x) ∧
      (F = xs.formPerm ∨ (F a = xs.formPerm b ∧ F b = xs.formPerm a)) := by
  rcases Int.units_eq_one_or (Perm.sign xs.formPerm) with h|h
  · exact ⟨xs.formPerm,h,fun _ _ _ => rfl,.inl rfl⟩
  exact ⟨xs.formPerm * swap a b,by rw [map_mul,Perm.sign_swap hne,h]; simp,
    fun x ha hb => by simp [swap_apply_of_ne_of_ne ha hb],.inr (by simp)⟩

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

/-- Rank along B decreases toward the first return. Assigned centers lead to the others. -/
theorem chain_clean (rows : List (Cube n)) (H X S : Finset (Cube n)) (a b y₀ : Cube n)
    (ab : a ≠ b) (ha : a ∈ H) (hb : b ∈ H) (dis : Disjoint X H)
    (listed : ∀ x ∈ rows, x ∈ X ∨ x ∈ H)
    (rank g : Cube n → ℕ)
    (path : ∀ x ∈ X \ S, rows.formPerm x = y₀ ∨
      (rows.formPerm x ∈ X \ S ∧ rank (rows.formPerm x) < rank x))
    (pairs : ∀ y ∈ H, y ≠ y₀ → ∃ x ∈ S, x ∈ X ∧ rows.formPerm x = y)
    (hit : ∀ x, Hits H k x) (escape : ∀ x ∈ S, Hits (X \ S) k x)
    (test : ∀ x ∈ X, ∃ t ∈ inputs n ^ r, t x = 1 ∧ (∀ y ∈ H, t y = 0) ∧
      ∀ y ∈ X, y ≠ x → g y ≤ g x → t y = 0)
    (room : r+k+1 < n) :
    ∃ F : Perm (Cube n), Perm.sign F = 1 ∧ 2*n+k-r-2 ≤ Tclean F ∧
      ∀ x ∈ X, F x = rows.formPerm x := by
  obtain ⟨F,sign,agree,_⟩ := parity_split rows a b ab
  have off (x) (h : x ∉ H) := agree x (by rintro rfl; contradiction) (by rintro rfl; contradiction)
  have ex (x) (h : x ∈ X) := off x (disjoint_left.mp dis h)
  have sep : Separated F (n-r-2) k := by
    intro f left right
    obtain ⟨l,hl,Q,p,hf⟩ := right
    have q := p.pull F.symm
    rw [pull_aff,show ⇑F ∘ ⇑F.symm = id by funext x; simp] at q
    let u := f ∘ F.symm
    have hu : Cheap (inputs n) k u := ⟨_,hl,_,q,⟨_,hf,rfl⟩⟩
    have eq : u ∘ F = f := by funext x; simp [u]
    have edge : ∀ x ∈ X, u (rows.formPerm x) = u x := by
      intro x hx
      rw [← ex x hx]
      apply edge_test (F := F) g _ test room u (cheap_flat x hu).1 _ x hx
      · intro z hX hH
        rw [off z hH]
        exact List.formPerm_apply_of_notMem (fun h => (listed z h).elim hX hH)
      · intro t ht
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
    obtain ⟨K,d,c⟩ := (cheap_flat (F x) hu).2
    obtain ⟨v,hv,hm⟩ := hit (F x) K d
    exact (ret _ hm).symm.trans (c _ hv)
  obtain ⟨C,hc,ht⟩ := Tclean_spec F
  have := (two_end (by omega) sep C hc).2
  exact ⟨F,sign,by omega,ex⟩

end RhoFloor.Track94
