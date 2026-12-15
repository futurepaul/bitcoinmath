module
public import RhoFloor.Frontier.Track92Rank
public import RhoFloor.Frontier.Track92Causal
public import RhoFloor.Frontier.Track92Heawood
public import RhoFloor.Frontier.Track92Tutte

@[expose] public section
noncomputable section
namespace RhoFloor.Track92
open Track85 Track76

def Pieces (P : Board) (v : ℕ) : ℕ → List ℕ → Prop
  | m, [] => ∀ i : P.Item, near m.testBit (P.pairs.get i)
  | m, c :: cs => Isolated P m c ∧
    (∀ j : Site P, near (v ^^^ c).testBit (ends P j) =
      (near m.testBit (ends P j) || near (fun i => !c.testBit i) (ends P j))) ∧
    Pieces P v (m ||| c) cs

theorem component_sum {P : Board} {B M : ℝ} {h : Table P} (H : History P B M h)
    (simple : ∀ i : P.Item, (P.pairs.get i).1 ≠ (P.pairs.get i).2)
    (v m : ℕ) (cs : List ℕ) (ok : Pieces P v m cs) :
    h Set.univ - h (view P m) =
      (cs.map fun c => h Set.univ - h (view P (v ^^^ c))).sum := by
  induction cs generalizing m with
  | nil =>
    rw [← view_residual H simple]
    exact no_inside H _ ok
  | cons c cs ih =>
    obtain ⟨iso,co,rest⟩ := ok
    rw [List.map_cons,List.sum_cons,← ih _ rest,← view_residual H simple,
      ← view_residual H simple,← view_residual H simple,split_views H _ _ _ iso co,add_comm]

theorem two_shores {B M : ℝ} {h : Table biclique} (H : History biclique B M h) :
    4*B ≤ 3*M := by
  have all (m : ℕ) (ok : ∀ e : biclique.Wire, near m.testBit (biclique.edges.get e)) :
      residual h m = 0 := by
    have eq : view biclique m = view biclique 31 := by
      ext j
      cases j with
      | inl e =>
        have t : ∀ e : biclique.Wire, near (31 : ℕ).testBit (biclique.edges.get e) := by
          decide +kernel
        exact iff_of_true (ok e) (t e)
      | inr => rfl
    have sep : ∀ i : biclique.Item, (biclique.pairs.get i).1 ≠ (biclique.pairs.get i).2 := by
      decide +kernel
    rw [view_residual H sep,eq,← view_residual H sep]
    exact no_inside H _ (by decide +kernel)
  have left := all 3 (by decide +kernel)
  have right := all 28 (by decide +kernel)
  have x : residual h 1 + residual h 2 - residual h 3 +
      ((1 : ℕ) - (4 : ℝ))*B ≤ 0 :=
    common_named H 1 2 (fun j => j.val = 0) (by decide +kernel)
  have y : residual h 4 + residual h 8 - residual h 12 +
      ((1 : ℕ) - (4 : ℝ))*B ≤ 0 :=
    common_named H 4 8 (fun j => j.val = 1) (by decide +kernel)
  have z : residual h 12 + residual h 16 - residual h 28 +
      ((2 : ℕ) - (4 : ℝ))*B ≤ 0 :=
    common_named H 12 16 (fun j => j.val = 2 ∨ j.val = 3) (by decide +kernel)
  have p := partition_price H 4 [0,1,2,3,4] [1,2,4,8,16] 6 (by decide +kernel)
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
    Fin.sum_univ_one] at p
  change h (seen biclique 1) + (h (seen biclique 2) + (h (seen biclique 4) +
    (h (seen biclique 8) + h (seen biclique 16)))) ≤ h Set.univ + (6 : ℕ)*M at p
  have total : h Set.univ = (4 : ℕ)*B := H.total
  unfold residual at *
  norm_num at p x y z total
  linarith

variable {B M : ℝ} {α : Type}

theorem heawood_shannon (C : Causal heawood B M α) : 36900499*B ≤ 9942840*M :=
  heawood_ceiling (causal_history C)

theorem tutte_shannon (C : Causal tutte B M α) : 883*B ≤ 108*M :=
  tutte_ceiling (causal_history C)

theorem biclique_shannon (C : Causal biclique B M α) : 4*B ≤ 3*M :=
  two_shores (causal_history C)

section
variable {b m : ℕ} {K : Type} [Field K] {D : ℕ → Type}
  [∀ v, AddCommGroup (D v)] [∀ v, Module K (D v)]

theorem heawood_linear (C : (heawood.ports b m).LinearND D K) :
    36900499*b ≤ 9942840*m := by
  obtain ⟨_,H⟩ := linear_history C
  exact_mod_cast heawood_ceiling H

theorem tutte_linear (C : (tutte.ports b m).LinearND D K) : 883*b ≤ 108*m := by
  obtain ⟨_,H⟩ := linear_history C
  exact_mod_cast tutte_ceiling H

theorem biclique_linear (C : (biclique.ports b m).LinearND D K) : 4*b ≤ 3*m := by
  obtain ⟨_,H⟩ := linear_history C
  exact_mod_cast two_shores H
end
end RhoFloor.Track92
