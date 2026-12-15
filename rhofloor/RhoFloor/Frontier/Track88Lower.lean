module

public import RhoFloor.Frontier.Track88Ball
public import RhoFloor.Frontier.Track88Graphs

@[expose] public section
noncomputable section
namespace RhoFloor.Track88
open RhoFloor.Track74 Finset

open Module
open scoped Classical

theorem transcript {V : Type} [AddCommGroup V] {f : V → F} {h : ℕ} (hf : Helpers h f) :
    ∃ (A B : Fin h → V × Cube h → F) (q : V × Cube h → F),
      (∀ i, Deg 1 (A i)) ∧ (∀ i, Deg 1 (B i)) ∧ Deg 2 q ∧
      ∀ x, f x = 1 ↔ ∃ y : Cube h, q (x,y) = 1 ∧ ∀ i, y i = A i (x,y)*B i (x,y) := by
  induction hf with
  | @done V _ q hq =>
    refine ⟨fun _ _ => 0,fun _ _ => 0,fun p => q p.1,fun _ => .const _ _,fun _ => .const _ _,
      hq.degree.pre Prod.fst (fun _ _ => rfl),?_⟩
    simp
  | @gate V _ a b h g ha hb _ ih =>
    obtain ⟨A,B,q,hA,hB,hq,he⟩ := ih
    let route := fun p : V × Cube (h+1) => ((p.1,p.2 0),drop p.2)
    have lin : ∀ x y, route (x+y) = route x + route y := fun _ _ => rfl
    refine ⟨Fin.cons (fun p => a p.1) (fun i p => A i (route p)),
      Fin.cons (fun p => b p.1) (fun i p => B i (route p)),q ∘ route,?_,?_,hq.pre _ lin,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ha.pre Prod.fst fun _ _ => rfl
      | succ i => exact (hA i).pre _ lin
    · intro i
      cases i using Fin.cases with
      | zero => exact hb.pre Prod.fst fun _ _ => rfl
      | succ i => exact (hB i).pre _ lin
    · intro x
      rw [he]
      simp only [Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ,Function.comp_apply,route]
      constructor
      · rintro ⟨y,h1,h2⟩
        refine ⟨push (a x*b x) y,?_,Fin.cons_zero ..,?_⟩
        · simpa [push,show drop = (@Fin.tail h (fun _ => F)) from rfl] using h1
        · intro i
          simpa [push,show drop = (@Fin.tail h (fun _ => F)) from rfl] using h2 i
      · rintro ⟨y,h1,hy,h2⟩
        rw [hy] at h1 h2
        exact ⟨drop y,h1,h2⟩

abbrev Description (n h : ℕ) :=
  (Fin h → Bool → low (n+h) 1) × low (n+h) 2

theorem graph_floor (a b h : ℕ)
    (all : ∀ c : Fin b → Pairs a → F, ∃ f, Helpers h f ∧ ∀ x, f x = 1 ↔ mqGraph c x) :
    b*a.choose 2 ≤ graphBits (a+b) h := by
  let V := Cube a × Cube b
  let n := a+b
  let e := LinearEquiv.ofFinrankEq (R := F) (V × Cube h) (Cube (n+h))
    (by simp [V,n,Cube,Module.finrank_prod])
  let decode := fun w : Description n h => fun x : V => ∃ y : Cube h,
    w.2.val (e (x,y)) = 1 ∧ ∀ i, y i = (w.1 i false).val (e (x,y))*(w.1 i true).val (e (x,y))
  have enc (c : Fin b → Pairs a → F) : ∃ w, decode w = mqGraph c := by
    obtain ⟨f,hf,hc⟩ := all c
    obtain ⟨A,B,q,hA,hB,hq,he⟩ := transcript hf
    let pack {d : ℕ} (p : V × Cube h → F) (hp : Deg d p) : low (n+h) d :=
      ⟨p ∘ e.symm,hp.pre e.symm (map_add _)⟩
    refine ⟨(fun i t => if t then pack _ (hB i) else pack _ (hA i),pack _ hq),?_⟩
    funext x
    apply propext
    rw [← hc,he]
    simp [decode,pack]
  have size : Fintype.card (TranscriptCode n h) = Fintype.card (Description n h) := by
    have c (d) : Fintype.card (low (n+h) d) = 2^finrank F (low (n+h) d) := by
      rw [Module.card_eq_pow_finrank (K := F),show Fintype.card F = 2 by decide]
    have pc : Fintype.card (Pairs (n+h)) = (n+h).choose 2 := by simp [Pairs]
    simp only [TranscriptCode,Description,Fintype.card_prod,Fintype.card_fun,
      c,(quadratic_dimension _).1,(quadratic_dimension _).2,pc,Cube,Fintype.card_fin,
      show Fintype.card F = 2 by decide,← pow_add]
    rw [add_assoc 1 n h]
  let iso := Fintype.equivOfCardEq size
  apply graph_count a b h (decode ∘ iso)
  intro c
  obtain ⟨w,hw⟩ := enc c
  exact ⟨iso.symm w,by simp [hw]⟩

theorem hard_graph (n h : ℕ) (hn : 2048 ≤ n) (hh : 2048*h^2 < n^3) :
    ∃ c : Fin (n-n/2) → Pairs (n/2) → F,
      ¬ ∃ f, Helpers h f ∧ ∀ x, f x = 1 ↔ mqGraph c x := by
  by_contra h'
  push Not at h'
  have he := graph_floor (n/2) (n-n/2) h h'
  rw [Nat.add_sub_of_le (by omega : n/2 ≤ n)] at he
  exact hh.not_ge (graph_growth hn rfl he)

end RhoFloor.Track88
