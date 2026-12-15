module

public import RhoFloor.Frontier.Track85Cluster
public import RhoFloor.Frontier.Track76Cages

@[expose] public section
noncomputable section
namespace RhoFloor.Track85
open Track76 LinearMap Fintype Module

/-- Repeated edges are separate unit bundles. The tags let a single bit
select several bundles or suppress edges internal to a contraction. -/
structure Board where
  edges : List Arc
  pairs : List Arc
  tag : ℕ → ℕ := id
  offset : ℕ := 64

namespace Board
variable (P : Board) {B M : ℕ}

abbrev Wire := Fin P.edges.length
abbrev Item := Fin P.pairs.length

def ports (B M : ℕ) : Ports ℕ (P.Item × Fin B) (P.Wire × Fin M) where
  s i := (P.pairs.get i.1).1
  t i := (P.pairs.get i.1).2
  l e := (P.edges.get e.1).1
  r e := (P.edges.get e.1).2

def hasE (m : ℕ) (e : P.Wire) := m.testBit (P.tag e.val)
def hasD (m : ℕ) (i : P.Item) := m.testBit (P.offset + i.val)

/-- A separating component label for every new demand. -/
def entails (m n : ℕ) (p : List ℕ) : Bool :=
  let label := fun i => p[i]?.getD 0
  let diff := fun e : Arc => label e.1 != label e.2
  decide (∀ e : P.Wire, P.hasE n e || diff (P.edges.get e) → P.hasE m e = true) &&
  decide (∀ i : P.Item, P.hasD n i → P.hasD m i || diff (P.pairs.get i))

variable {P} {A : ℕ → Type} {F : Type} [Field F]
  [∀ v, AddCommGroup (A v)] [∀ v, Module F (A v)]
  (C : (P.ports B M).LinearND A F)

def quiet (m : ℕ) : Submodule F (Trace C) where
  carrier := {x | (∀ e : P.Wire × Fin M, P.hasE m e.1 → x.val (.inl e) = 0) ∧
    ∀ i : P.Item × Fin B, P.hasD m i.1 → x.val (.inr i) = 0}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨hx,dx⟩ ⟨hy,dy⟩
    exact ⟨fun e h => by simp [hx e h,hy e h], fun i h => by simp [dx i h,dy i h]⟩
  smul_mem' := by
    rintro a x ⟨hx,dx⟩
    exact ⟨fun e h => by simp [hx e h], fun i h => by simp [dx i h]⟩

def score (m : ℕ) := finrank F (Trace C) - finrank F (quiet C m)

theorem silent {m n : ℕ} {p : List ℕ} (ok : P.entails m n p) :
    quiet C m ≤ quiet C n := by
  simp only [entails, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne] at ok
  intro x hx
  obtain ⟨he,hi⟩ := hx
  refine ⟨fun e h => he e (ok.1 e.1 (.inl h)), ?_⟩
  intro i h
  rcases ok.2 i.1 h with a|a
  · exact hi i a
  let L := fun v : ℕ => p[v]?.getD 0
  let s := fun v => decide (L v = L ((P.ports B M).s i))
  refine trace_cut C x s (fun e h => he e (ok.1 _ (.inr ?_))) i ?_
  · change L ((P.ports B M).l e) ≠ L ((P.ports B M).r e)
    exact fun eq => h (by simp only [s,eq])
  · change L ((P.ports B M).s i) ≠ L ((P.ports B M).t i) at a
    simp [s,a.symm]

theorem lower (m n : ℕ) (p : List ℕ) (ok : P.entails m n p) :
    score C n ≤ score C m := Nat.sub_le_sub_left (Submodule.finrank_mono (silent C ok)) _

theorem merge (a b u i : ℕ) (p q r : List ℕ)
    (ok : P.entails (a ||| b) u p && P.entails a i q && P.entails b i r) :
    score C u + score C i ≤ score C a + score C b := by
  simp only [Bool.and_eq_true] at ok
  have join : quiet C a ⊓ quiet C b ≤ quiet C u := by
    refine le_trans ?_ (silent C ok.1.1)
    rintro x ⟨⟨ha,da⟩,hb,db⟩
    constructor
    · intro e h
      simp only [hasE,Nat.testBit_or,Bool.or_eq_true] at h
      exact h.elim (ha e) (hb e)
    intro j h
    simp only [hasD,Nat.testBit_or,Bool.or_eq_true] at h
    exact h.elim (da j) (db j)
  have meet : quiet C a ⊔ quiet C b ≤ quiet C i :=
    sup_le (silent C ok.1.2) (silent C ok.2)
  have := (quiet C a).finrank_sup_add_finrank_inf_eq (quiet C b)
  have h := Submodule.finrank_mono join
  have h' := Submodule.finrank_mono meet
  have hu := (quiet C u).finrank_le
  have hi := (quiet C i).finrank_le
  unfold score
  omega

theorem independent (m k : ℕ) (ok : card {i : P.Item // P.hasD m i} = k) :
    k * B ≤ score C m := by
  classical
  let J := {i : P.Item // P.hasD m i}
  let f : Trace C →ₗ[F] (J × Fin B → F) :=
    LinearMap.pi fun j => (proj (.inr (j.1.val,j.2))).comp (Trace C).subtype
  have onto : Function.Surjective f := by
    intro x
    let z := fun i : P.Item × Fin B => if h : P.hasD m i.1 then x (⟨i.1,h⟩,i.2) else 0
    have hz : C.lift z ∈ C.W :=
      LinearMap.mem_ker.mpr (funext fun e => sub_eq_zero.mpr (C.matchEdge z e))
    refine ⟨(traceMap C).rangeRestrict ⟨C.lift z,hz⟩, ?_⟩
    funext j
    change C.src _ (C.lift z _) = _
    rw [C.read]
    simp [z,j.1.property]
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_pi,card_prod,card_fin] at h
  have hk : quiet C m ≤ LinearMap.ker f := by
    intro x hx
    exact LinearMap.mem_ker.mpr (funext fun j => hx.2 (j.1.val,j.2) j.1.property)
  rw [← ok]
  unfold score J at *
  have := Submodule.finrank_mono hk
  omega

theorem supply (m k : ℕ)
    (ok : card {e : P.Wire // P.hasE m e} = k ∧ ∀ i : P.Item, P.hasD m i = false) :
    score C m ≤ k * M := by
  let J := {e : P.Wire // P.hasE m e}
  let f : Trace C →ₗ[F] (J × Fin M → F) :=
    LinearMap.pi fun e => (proj (.inl (e.1.val,e.2))).comp (Trace C).subtype
  have hk : LinearMap.ker f ≤ quiet C m := by
    intro x hx
    exact ⟨fun e h => congrFun (LinearMap.mem_ker.mp hx) (⟨e.1,h⟩,e.2),
      fun i h => by simp [ok.2] at h⟩
  have h := f.finrank_range_add_finrank_ker
  have hr := f.range.finrank_le
  rw [finrank_pi,card_prod,card_fin] at hr
  rw [← ok.1]
  unfold score J at *
  have := Submodule.finrank_mono hk
  omega

end Board
end RhoFloor.Track85
