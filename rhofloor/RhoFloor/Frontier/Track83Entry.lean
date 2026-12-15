module

public import RhoFloor.Frontier.Track83Split

@[expose] public section
namespace RhoFloor.Track83
open Track73 Finset Matrix
open scoped Matrix
noncomputable section

variable {n : ℕ}

/-- In the top-right entry there is only one free literal. Terminate the
path at this literal and omit the now identically zero output. -/
def terminate (b : F) (m : Bits n × Bits n) : PathMask n := (Fin.snoc m.1 b,m.2)

def topCode (a b : F) (t : Bits n) (m : Bits n × Bits n) :=
  (pathCode a b t (terminate b m)).1

private theorem end_zero (a b : F) (t : Bits n) (m : Bits n × Bits n) :
    pathCode a b t (terminate b m) = (topCode a b t m,0) := by
  refine Prod.ext rfl ?_
  simp [terminate,pathCode]

private theorem end_unique (b : F) : Function.Injective (terminate (n := n) b) := by
  rintro ⟨x,y⟩ ⟨z,w⟩ h
  refine Prod.ext (funext fun i => ?_) (congrArg (@Prod.snd (Bits (n+1)) (Bits n)) h)
  simpa [terminate] using congrFun (congrArg Prod.fst h) i.castSucc

theorem top_fiber (a b : F) (t : Bits n) (y : F × Bits n × Bits n) :
    (∃! m, topCode a b t m = y) ↔ parity (y,0) = a + (∑ i, t i) + b := by
  constructor
  · rintro ⟨m,rfl,_⟩
    rw [← end_zero,path_decode]
  intro h
  obtain ⟨⟨v,w⟩,he,hu⟩ := (path_fiber a b t (y,0)).mpr h
  have hb : v (Fin.last n) = b := by
    have e : b-v (Fin.last n) = 0 := congrArg Prod.snd he
    exact (sub_eq_zero.mp e).symm
  let m : Bits n × Bits n := (fun i => v i.castSucc,w)
  have hm : terminate b m = (v,w) := by
    refine Prod.ext ?_ rfl
    funext i
    cases i using Fin.lastCases <;> simp [terminate,m,hb]
  refine ⟨m,?_,fun r hr => end_unique b ?_⟩
  · dsimp only; rw [topCode,hm,he]
  rw [hm]
  apply hu
  rw [end_zero,hr]

theorem entry_masks (n : ℕ) :
    Fintype.card (PathMask n) = 2^(splits (n+1) 2) ∧
    Fintype.card (Bits n × Bits n) = 2^(splits (n+1) 1) ∧
    Fintype.card (PathOut n) = 2^(splits (n+1) 2 + 1) ∧
    Fintype.card (F × Bits n × Bits n) = 2^(splits (n+1) 1 + 1) := by
  rw [(path_size n).1,(path_size n).2]
  simp only [Fintype.card_prod,Bits,Fintype.card_fun,Fintype.card_fin,F,ZMod.card,
    ← pow_add,← pow_succ',splits]
  refine ⟨?_,?_,?_,?_⟩ <;> congr 1 <;> omega

theorem stretch_gap {s L R m N : ℕ} (r : Fin L → ℕ)
    (hs : 0 < s) (hL : s < L) (hr : 0 < R) (h : ∀ i, R ≤ r i)
    (hm : m = s + ∑ i, r i) (hn : N = ∑ i, (r i + 1)) :
    (N:ℚ) < (1 + 1/(R:ℚ))*m := by
  subst m N
  have e := (stretch_ceiling r hs hL hr h).2
  have hq : (0:ℚ) < R := by positivity
  have hv : (↑(∑ i, (r i + 1)):ℚ)*R < ((R:ℚ)+1)*↑(s+∑ i, r i) := by exact_mod_cast e
  field_simp
  exact hv
