module

public import RhoFloor.Frontier.Track98Charts

@[expose] public section
noncomputable section
namespace RhoFloor.Track98
open Track67 Finset
open scoped Classical

variable {U Y Ω : Type} [AddCommGroup Y] [Fintype Ω]

/-- One Bernoulli trial per projected input. Y u is the vertical fiber. -/
def groupHit (Yset : U → Finset Y) (l : Y) (f : U → Y) (u : U) :=
  f u ∈ (Yset u).image (l+·)


theorem grouped_count (Yset : U → Finset Y) (l : Y) (f : U → Y) (u : U) :
    ((Yset u).filter fun y => f u = l+y).card = if groupHit Yset l f u then 1 else 0 := by
  by_cases h : groupHit Yset l f u
  · rw [ite_eq_left h]
    obtain ⟨y,hy,e⟩ := mem_image.mp h
    rw [show ((Yset u).filter fun z => f u = l+z) = {y} by
      ext z; simp [← e,eq_comm]; aesop]
    simp
  rw [ite_eq_right h,card_eq_zero,filter_eq_empty_iff]
  exact fun y hy eq => h (mem_image.mpr ⟨y,hy,eq.symm⟩)

theorem grouped_mean [Fintype Y] (Yset : U → Finset Y) (l : Y) (u : U) :
    ((univ.filter fun z : Y => groupHit Yset l (fun _ => z) u).card : ℚ) / Fintype.card Y =
      ((Yset u).card : ℚ) / Fintype.card Y := by
  have h : (univ.filter fun z : Y => groupHit Yset l (fun _ => z) u) = (Yset u).image (l+·) := by
    ext z; simp [groupHit]
  rw [h,card_image_of_injective _ (add_right_injective l)]

/- Apply to any set of at most m minus the number of conditioned inputs.
The uniform restriction has multiplicity r. There is no hypothesis on pairs of y's. -/

theorem grouped_independence (S : Finset U) (Yset : U → Finset Y) (l : Y) (f : Ω → U → Y)
    [Fintype Y] (r : ℕ) (uniform : ∀ g : S → Y,
      (univ.filter fun z => (fun u : S => f z u) = g).card = r)
    :
    (univ.filter fun z => ∀ u : S, groupHit Yset l (f z) u).card =
      r * ∏ u : S, (Yset u.val).card := by
  let restrict (z : Ω) (u : S) := f z u
  let T := Fintype.piFinset (fun u : S => (Yset u.val).image (l+·))
  let W := univ.filter fun z => restrict z ∈ T
  have count : W.card = r * T.card := by
    have h := sum_fiberwise_of_maps_to (s := W) (t := T) (g := restrict)
      (fun _ h => (mem_filter.mp h).2) (fun _ => (1:ℕ))
    have eq (g : S → Y) (hg : g ∈ T) :
        (W.filter fun z => restrict z = g) = univ.filter fun z => restrict z = g := by
      ext z
      simp [W]
      exact fun e => e ▸ hg
    simp only [sum_const,smul_eq_mul,mul_one] at h
    rw [← h]
    calc
      _ = ∑ _g ∈ T, r := sum_congr rfl fun g hg => by rw [eq g hg]; exact uniform g
      _ = _ := by simp [mul_comm]
  have hc : T.card = ∏ u : S, (Yset u.val).card := by
    unfold T
    rw [Fintype.card_piFinset]
    exact prod_congr rfl fun _ _ => card_image_of_injective _ (add_right_injective l)
  rw [hc] at count
  rw [← count]
  congr 1
  ext z
  simp [W,T,Fintype.mem_piFinset,restrict,groupHit]


theorem conditioned_loss (Z : Finset U) (Yset : U → Finset Y) (l : Y) (f : U → Y) :
    (∑ u ∈ Z, ((Yset u).filter fun y => f u = l+y).card) ≤ Z.card := by
  calc
    _ ≤ ∑ _u ∈ Z, 1 := sum_le_sum fun u _ => by rw [grouped_count]; split <;> decide
    _ = _ := by simp

/-- Each chart can hit U, yet none supplies the required graph label on U × {0}. -/
theorem conditioned_miss {b m w : ℕ} (A : Cube b → Equiv.Perm (Cube m))
    (G : Set (Cube b)) (l : Cube b) (outside : l ∉ G)
    (U : Set (Cube m)) (f : Cube m → Cube b)
    (forced : ∀ u ∈ U, (∃ k, wt (A k u) ≤ w) → f u = l) :
    ∀ u ∈ U, ¬ retained G A f w u 0 := by
  rintro u hu ⟨mem,h⟩
  simp [forced u hu ⟨_,h⟩,outside] at mem

/-- Little-endian polynomial multiplication modulo X^6+X+1. -/
def binaryProduct (a b : ℕ) : ℕ := Nat.rec 0 (fun i v =>
  let p : ℕ := Nat.rec a (fun _ x => if x < 32 then 2*x else 2*x ^^^ 67) i
  if b.testBit i then v ^^^ p else v) 6

def planeLabel (x : ℕ) := binaryProduct x (binaryProduct x x) % 2

def columnWeight (cols : Fin 6 → ℕ) (x : ℕ) :=
  let v := (List.finRange 6).foldl (fun (v : ℕ) (i : Fin 6) => if x.testBit i.val then v ^^^ cols i else v) 0
  ((List.range 6).filter fun j => v.testBit j).length

theorem wrong_plane :
    let xs := [1,5,17,21]
    let a := columnWeight ![53,57,42,46,15,21]
    let b := columnWeight ![53,57,42,23,37,25]
    1 ^^^ 5 ^^^ 17 = (21 : ℕ) ∧ xs.map planeLabel = [1,0,0,1] ∧
    xs.filter (fun x => decide (a x ≤ 2)) = [21] ∧
    xs.filter (fun x => decide (b x ≤ 2)) = [17] ∧
    xs.filter (fun x => decide ((if planeLabel x = 0 then a else b) x ≤ 2)) = [] := by
  decide +kernel

end RhoFloor.Track98
