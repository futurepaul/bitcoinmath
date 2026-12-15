module

public import RhoFloor.Frontier.Track86Gates

@[expose] public section
namespace RhoFloor.Track86
open Matrix Finset Track73
open scoped Matrix
noncomputable section

variable {P L E : Type}

def twins (a : E → P) (b : E → L) (u : Bool → Cube P) (v : Bool → Cube L)
    (p : Cube E) (j : Bool × E) := (u j.1 (a j.2) && v j.1 (b j.2)) ^^ p j.2

private theorem isolate (a : E → P) (b : E → L)
    (hi : Function.Injective (fun e => (a e,b e))) (S : Finset E) (hs : S.card ≤ 1) :
    ∃ u : Cube P, ∃ v : Cube L, ∀ e, (u (a e) && v (b e)) = true ↔ e ∈ S := by
  classical
  by_cases he : S.Nonempty
  · obtain ⟨e,h⟩ := he
    refine ⟨fun p => decide (p = a e),fun l => decide (l = b e),fun j => ?_⟩
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨fun k => (show j = e from hi (Prod.ext k.1 k.2)).symm ▸ h,
      fun k => by rw [card_le_one.mp hs j k e h]; simp⟩
  exact ⟨fun _ => false,fun _ => false,by simp [not_nonempty_iff_eq_empty.mp he]⟩

/-- Put one odd twin pair in each copy and use the common pins to set the orientation. -/
theorem twin_cover (a : E → P) (b : E → L)
    (hi : Function.Injective (fun e => (a e,b e))) [Fintype E] (y : Cube (Bool × E))
    (hy : #{j | y j = true} ≤ 2) :
    ∃ u v p, twins a b u v p = y := by
  classical
  let R := univ.filter fun i => y (false,i) ≠ y (true,i)
  have hr : R.card ≤ 2 := by
    have h : R ⊆ (univ.filter (fun j => y j = true)).image Prod.snd := by
      intro i h
      have hn := (mem_filter.mp h).2
      by_cases hf : y (false,i) = true
      · exact mem_image.mpr ⟨(false,i),mem_filter.mpr ⟨mem_univ _,hf⟩,rfl⟩
      exact mem_image.mpr ⟨(true,i),mem_filter.mpr ⟨mem_univ _,by grind⟩,rfl⟩
    exact (card_le_card h).trans (card_image_le.trans hy)
  have splitR : ∃ A B : Finset E, A.card ≤ 1 ∧ B.card ≤ 1 ∧
      ∀ e, e ∈ R ↔ ¬(e ∈ A ↔ e ∈ B) := by
    by_cases h : R.card ≤ 1
    · exact ⟨R,∅,h,by simp,by simp⟩
    obtain ⟨i,j,hij,he⟩ := card_eq_two.mp (show R.card = 2 by omega)
    exact ⟨{i},{j},by simp,by simp,by simp [he]; grind⟩
  obtain ⟨A,B,hA,hB,he⟩ := splitR
  obtain ⟨u,v,hu⟩ := isolate a b hi A hA
  obtain ⟨w,z,hw⟩ := isolate a b hi B hB
  refine ⟨fun c => if c then w else u, fun c => if c then z else v,
    fun i => (u (a i) && v (b i)) ^^ y (false,i),?_⟩
  funext ⟨c,i⟩
  have hk := he i
  rw [← hu,← hw] at hk
  simp only [R,mem_filter,mem_univ,true_and] at hk
  have e : ∀ f g m n : Bool, (m ≠ n ↔ ¬(f = true ↔ g = true)) →
      (f ^^ (f ^^ m)) = m ∧ (g ^^ (f ^^ m)) = n := by decide
  cases c
  · exact (e _ _ _ _ hk).1
  exact (e _ _ _ _ hk).2

theorem twin_triples (a : E → P) (b : E → L)
    (hi : Function.Injective (fun e => (a e,b e))) [Fintype E]
    (S : Finset (Bool × E)) (hs : S.card ≤ 3) (y : Cube (Bool × E)) :
    ∃ u v p, ∀ j ∈ S, twins a b u v p j = y j := by
  classical
  by_cases h : ∀ j ∈ S, y j = true
  · exact ⟨fun _ _ => false,fun _ _ => false,fun _ => true,fun j hj => (h j hj).symm⟩
  let f (j) := decide (j ∈ S) && y j
  have ht : (univ.filter fun j => f j = true) ⊂ S := by
    simp only [f,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨fun _ hj => (mem_filter.mp hj).2.1,fun k => h fun _ hj => (mem_filter.mp (k hj)).2.2⟩
  obtain ⟨u,v,p,hp⟩ := twin_cover a b hi f (by have := card_lt_card ht; omega)
  exact ⟨u,v,p,fun j hj => by rw [hp]; simp [f,hj]⟩

theorem twin_bias :
    let f (x : Fin 4 → Bool) := (x 0 && x 1) ^^ (x 2 && x 3)
    #{x | f x = true} = 6 ∧ Fintype.card (Fin 4 → Bool) = 16 ∧
    (1:ℚ) - 2 * 6 / 16 = 1/4 := by decide +kernel

theorem plane_counts (q : ℕ) :
    let p := q^2+q+1
    let m := 4*p+(q+1)*p
    let n := 2*((q+1)*p)
    (q+5)*n + 8*m = 2*(q+5)*m := by dsimp only; ring

/-- Cyclic difference set model of the plane of order four. -/
def delta4 (i : Fin 5) : Fin 21 := ![0,1,4,14,16] i
def line4 (e : Fin 21 × Fin 5) := e.1 + delta4 e.2

theorem plane4 :
    Function.Injective (fun e : Fin 21 × Fin 5 => (e.1,line4 e)) ∧
    (∀ d : Fin 21, d ≠ 0 → ∃ i j, delta4 i - delta4 j = d ∧
      ∀ k l, delta4 k - delta4 l = d → k = i ∧ l = j) ∧
    (line4 (0,1) = line4 (1,0) ∧ line4 (1,2) = line4 (5,0) ∧
      line4 (5,4) = line4 (0,0)) ∧
    4*21+Fintype.card (Fin 21 × Fin 5) = 189 ∧
    Fintype.card (Bool × Fin 21 × Fin 5) = 210 := by
  refine ⟨?_,by decide +kernel,by decide +kernel,by simp,by simp⟩
  rintro ⟨x,i⟩ ⟨y,j⟩ h
  obtain ⟨rfl,h'⟩ := Prod.mk.inj h
  have he : ∀ i j, delta4 i = delta4 j → i = j := by decide +kernel
  exact Prod.ext rfl (he i j (add_left_cancel h'))
