module

public import RhoFloor.Frontier.Track66AndXor
@[expose] public section
namespace RhoFloor.Track66
open Matrix Finset
open scoped Matrix
noncomputable section

open Track57 Track60
abbrev Gate := Dial 3 → Bit

def cube : List (Dial 3) := [![0,0,0], ![0,0,1], ![0,1,0], ![0,1,1],
  ![1,0,0], ![1,0,1], ![1,1,0], ![1,1,1]]

theorem in_cube (x : Dial 3) : x ∈ cube := by
  have he : x = ![x 0, x 1, x 2] := by funext i; fin_cases i <;> rfl
  rw [he]
  rcases bit_cases (x 0) with h|h <;> rcases bit_cases (x 1) with j|j <;>
    rcases bit_cases (x 2) with k|k <;> rw [h,j,k] <;> decide +kernel

inductive Shape where
  | linear (a b c g : Bit)
  | majority (a b c : Lit 3)
  | select (a b c : Lit 3)
  | hard (a b : Lit 3) (c : Fin 3) (g : Bit)

def Shape.eval : Shape → Gate
  | .linear a b c g => fun x => a*x 0 + b*x 1 + c*x 2 + g
  | .majority a b c => fun x => maj (lit a x) (lit b x) (lit c x)
  | .select a b c => fun x => mux (lit a x) (lit b x) (lit c x)
  | .hard a b c g => AndXor a b c g

def eight (f : Bit → Bit → Bit → Shape) : List Shape :=
  [f 0 0 0, f 0 0 1, f 0 1 0, f 0 1 1, f 1 0 0, f 1 0 1, f 1 1 0, f 1 1 1]

def families (i j k : Fin 3) : List Shape :=
  eight (fun a b c => .select (i,a) (j,b) (k,c)) ++
  eight (fun a b c => .hard (i,a) (j,b) k c)

def shapes : List Shape :=
  eight (fun a b c => .linear a b c 0) ++ eight (fun a b c => .linear a b c 1) ++
  eight (fun a b c => .majority (0,a) (1,b) (2,c)) ++
  families 0 1 2 ++ families 1 2 0 ++ families 2 0 1

def tables : List (List Bit) := shapes.map (fun p => cube.map p.eval)

def covered (l : List Bit) : Bool :=
  l.count 0 ≤ 3 || l.count 1 ≤ 3 || tables.contains l

theorem cover256 (a b c d e f g h : Bit) : covered [a,b,c,d,e,f,g,h] = true := by
  revert a b c d e f g h
  decide +kernel

private theorem small (f : Gate) (u : Bit) (h : (cube.map f).count u ≤ 3) :
    #{x | f x = u} ≤ 3 := by
  let l := cube.filter fun x => f x == u
  have ht : (univ.filter fun x => f x = u) ⊆ l.toFinset := by
    intro x hx
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨in_cube x, beq_iff_eq.mpr (mem_filter.mp hx).2⟩)
  apply (card_le_card ht).trans ((List.toFinset_card_le l).trans _)
  simpa [l, List.count_eq_countP, List.countP_eq_length_filter, List.filter_map, Function.comp_def]
    using h

theorem gate_cases (f : Gate) :
    (∃ u, #{x | f x = u} ≤ 3) ∨ ∃ p : Shape, f = p.eval := by
  have h : covered (cube.map f) = true := cover256 _ _ _ _ _ _ _ _
  simp only [covered, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem, tables,
    List.mem_map] at h
  rcases h with (h|h)|⟨p,_,hp⟩
  · exact .inl ⟨0, small f _ h⟩
  · exact .inl ⟨1, small f _ h⟩
  exact .inr ⟨p, funext fun x => ((List.map_inj_left.mp hp) x (in_cube x)).symm⟩


variable {m N : ℕ}

def NC03 (G : Printer m N) :=
  ∀ i, ∃ (w : Fin 3 → Fin m) (f : Gate), ∀ x, G x i = f (x ∘ w)

def Other (g : Dial m → Bit) := ∃ e, EasyGate g ∨ SignedGate g e
def Hard (g : Dial m → Bit) :=
  ∃ (a b : Lit m) (c : Fin m) (γ : Bit), ∀ x, g x = AndXor a b c γ x

theorem classify (g : Dial m → Bit) (w : Fin 3 → Fin m) (f : Gate)
    (hg : ∀ x, g x = f (x ∘ w)) : Other g ∨ Hard g := by
  let lift (a : Lit 3) : Lit m := (w a.1, a.2)
  rcases gate_cases f with ⟨u,hu⟩|⟨p,rfl⟩
  · let L : Dial m →ₗ[Bit] Dial 3 := linearOfAdd (fun x => x ∘ w) (by intros; rfl)
    exact .inl ⟨∅,.inl (.inr ⟨L,f,u,hg,hu⟩)⟩
  cases p with
  | linear a b c d =>
    let L : Dial m →ₗ[Bit] Bit := linearOfAdd (fun x => a*x (w 0)+b*x (w 1)+c*x (w 2))
      (by intros; simp only [Pi.add_apply]; ring)
    exact .inl ⟨∅,.inl (.inl ⟨L,d,hg⟩)⟩
  | majority a b c => exact .inl ⟨_,.inr ⟨lift a,lift b,lift c,rfl,.inl hg⟩⟩
  | select a b c => exact .inl ⟨_,.inr ⟨lift a,lift b,lift c,rfl,.inr hg⟩⟩
  | hard a b c d => exact .inr ⟨lift a,lift b,w c,d,hg⟩

theorem on_subset {k : ℕ} (S : Finset (Fin N)) (h : k ≤ S.card)
    (G : Printer m N) (hs : ∀ e : Fin k → Fin N, (∀ i, e i ∈ S) →
      ∃ y : Dial k, RangeAvoidanceDeepFloor.Avoids (fun x => G x ∘ e) y) :
    ∃ y, RangeAvoidanceDeepFloor.Avoids G y := by
  classical
  obtain ⟨T,hT,hc⟩ := exists_subset_card_eq h
  let e := (equivFinOfCardEq hc).symm
  let w (i : Fin k) := (e i).val
  have hw : Function.Injective w := fun _ _ h => e.injective (Subtype.ext h)
  obtain ⟨y,hy⟩ := hs w (fun i => hT (e i).property)
  refine ⟨Function.extend w y 0,fun x he => hy x ?_⟩
  funext i
  change G x (w i) = y i
  rw [he, hw.extend_apply]
