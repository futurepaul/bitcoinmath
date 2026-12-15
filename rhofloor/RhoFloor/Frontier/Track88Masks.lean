module

public import RhoFloor.Frontier.Track88Obstruction

@[expose] public section
noncomputable section
namespace RhoFloor.Track88
open RhoFloor.Track74 Finset

open scoped Classical
open Module
variable {n d h : ℕ}

def restrictMask (U : Directions n d) : Dual F (Cube n) →ₗ[F] Cube d :=
  let b := Module.finBasisOfFinrankEq F U.val U.property
  { toFun := fun a i => a (b i).val
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem restrict_onto (U : Directions n d) : Function.Surjective (restrictMask U) := by
  intro y
  let b := Module.finBasisOfFinrankEq F U.val U.property
  obtain ⟨g,hg⟩ := (b.constr F y).exists_extend
  refine ⟨g,?_⟩
  funext i
  change (g.comp U.val.subtype) (b i) = y i
  rw [hg,Module.Basis.constr_basis]

abbrev Masks (n h : ℕ) := Fin h → Dual F (Cube n) × Dual F (Cube n)

def projectPair (U : Directions n d) (a : Dual F (Cube n) × Dual F (Cube n)) :=
  (restrictMask U a.1, restrictMask U a.2)

def triangular (U : Directions n d) (offset : ℕ → Masks n h → Cube d × Cube d)
    (j : ℕ) (x : Masks n h) :=
  if hj : j < h then projectPair U (x ⟨j,hj⟩) + offset j x else 0

@[instance_reducible] def maskSpace (n h : ℕ) : Fintype (Masks n h) := by
  let _ : Fintype (Dual F (Cube n)) := Fintype.ofInjective (fun a => (a : Cube n → F))
    (fun _ _ h => LinearMap.ext fun x => congrFun h x)
  exact inferInstance

theorem fresh_masks (U : Directions n d) (offset : ℕ → Masks n h → Cube d × Cube d)
    (past : ∀ i x y, (∀ j : Fin h, j.val < i → x j = y j) → offset i x = offset i y) :
    let _ := maskSpace n h
    Fresh h (triangular U offset) := by
  intro inst i hi s
  let f := triangular U offset
  let S := alive f i
  let j : Fin h := ⟨i,hi⟩
  have sur : Function.Surjective (projectPair U) := by
    rintro ⟨a,b⟩
    obtain ⟨l,hl⟩ := restrict_onto U a
    obtain ⟨r,hr⟩ := restrict_onto U b
    exact ⟨(l,r),Prod.ext hl hr⟩
  choose lift he using sur
  let shift : Cube d × Cube d → Masks n h := fun v => Pi.single j (lift v)
  have pre (x : Masks n h) (v : Cube d × Cube d) (k : Fin h) (hk : k.val < i) :
      (x+shift v) k = x k := by
    have ne : k ≠ j := by intro h; subst k; exact lt_irrefl _ hk
    simp [shift,Pi.single_eq_of_ne ne]
  have stable (x : Masks n h) (v) : x+shift v ∈ S ↔ x ∈ S := by
    have eq (l : ℕ) (hl : l < i) : f l (x+shift v) = f l x := by
      have lt : l < h := by omega
      simp only [f,triangular,dite_eq_left lt,pre x v ⟨l,lt⟩ hl,
        past l _ x (fun k hk => pre x v k (by omega))]
    simp only [S,alive,mem_filter,mem_univ,true_and]
    exact ⟨fun hx l hl => (eq l hl) ▸ hx l hl,fun hx l hl => (eq l hl).symm ▸ hx l hl⟩
  have move (x : Masks n h) (v) : f i (x+shift v) = f i x + v := by
    simp only [f,triangular,dite_eq_left hi,past i _ x (pre x v)]
    have e : projectPair U ((x+shift v) j) = projectPair U (x j)+v := by
      calc
        _ = projectPair U (x j) + projectPair U (lift v) := by
          ext <;> simp [projectPair,shift]
        _ = _ := by rw [he]
    rw [e,add_right_comm]
  have twiceShift (x : Masks n h) (v) : x+shift v+shift v = x := by
    rw [add_assoc,← two_smul F,show (2:F) = 0 by decide,zero_smul,add_zero]
  let T := {x : ↥S // f i x.val = 0}
  let e : ↥S ≃ (Cube d × Cube d) × T :=
    { toFun := fun x => (f i x.val,⟨⟨x.val+shift (f i x.val),
          (stable ..).mpr x.property⟩,by
            dsimp only; rw [move,← two_smul F,show (2:F) = 0 by decide,zero_smul]⟩)
      invFun := fun p => ⟨p.2.val.val+shift p.1,(stable ..).mpr p.2.val.property⟩
      left_inv := fun x => Subtype.ext (twiceShift ..)
      right_inv := by
        rintro ⟨v,x⟩
        apply Prod.ext
        · exact (move _ _).trans (by rw [x.property,zero_add])
        · apply Subtype.ext
          apply Subtype.ext
          dsimp only
          rw [move,x.property,zero_add,twiceShift] }
  exact uniform_coordinates S (f i) e (fun _ => rfl) s

theorem random_union (hd : d ≤ n)
    (offset : FlatIndex n d → ℕ → Masks n h → Cube d × Cube d)
    (past : ∀ p i x y, (∀ j : Fin h, j.val < i → x j = y j) → offset p i x = offset p i y) :
    let _ := maskSpace n h
    let event := fun p : FlatIndex n d => alive (triangular p.1 (offset p)) h
    ((univ.biUnion event).card : ℝ) / Fintype.card (Masks n h) ≤
      4*2^((n-d)*(d+1))*((3*2^d-2:ℝ)/4^d)^h := by
  intro inst event
  convert flat_union hd (fun p => triangular p.1 (offset p)) h
    (fun p => fresh_masks _ _ (past p)) using 1
  congr!

end RhoFloor.Track88
