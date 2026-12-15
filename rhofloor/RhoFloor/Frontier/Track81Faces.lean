module

public import RhoFloor.Frontier.Track81Census

@[expose] public section
namespace RhoFloor.Track81
open Track73 Track73.Atlas
noncomputable section

open Finset

abbrev Axis := Fin 4 × Fin 4

def axes : List Axis := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

def origins (a : Axis) := points.filter fun n => !(n.testBit a.1.val || n.testBit a.2.val)

def corners (a : Axis) (n : ℕ) (i : Fin 4) :=
  n + i.val % 2 * 2^a.1.val + i.val / 2 * 2^a.2.val

def faces (t : ℕ) (a : Axis) := (origins a).map fun n i => t.testBit (corners a n i)

def mismatch (f g : Four) :=
  decide ((∀ j, f j = true → g j = true) ∧ ∃ j, f j = false ∧ g j = true)

def incompatible (t : ℕ) (a : Axis) :=
  let fs := faces t a
  fs.any fun f => fs.any fun g =>
    mismatch f g || mismatch f (fun j => !g j) || mismatch (fun j => !f j) g

def consistent (t : ℕ) := !(axes.any (incompatible t))

theorem face_census :
    (rows.filter (fun r => consistent r.rep)).map (fun r => (r.rep,r.size,degree r.rep)) =
      [(0x1ee1,48,2),(0x3cc3,8,1),(0x6996,2,1)] := by decide +kernel

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def faceSum (w : Fin 4 → K) (f : Four) :=
  ∑ i, if f i then -w i else w i

def faceWeight (z : Fin 4 → K) (a : Axis) (i : Fin 4) :=
  let u := z a.1
  let v := z a.2
  (if i.val % 2 = 0 then 1+u else 1-u) * (if i.val / 2 = 0 then 1+v else 1-v)

/-- Vanishing against the two-coordinate cylinder indicators. The other two
coordinates have the product weights given above. -/
def ProductZero (t : ℕ) (z : Fin 4 → K) :=
  ∀ a ∈ axes, ∀ f ∈ faces t a, faceSum (faceWeight z a) f = 0

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem flip_zero (w : Fin 4 → K) {f : Four} (h : faceSum w f = 0) :
    faceSum w (fun j => !f j) = 0 := by
  have e : faceSum w (fun j => !f j) = -faceSum w f := by
    rw [faceSum,faceSum,← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    cases f i <;> simp
  rw [e,h,neg_zero]

private theorem mismatch_free (w : Fin 4 → K) (hw : ∀ i, 0 < w i)
    {f g : Four} (hf : faceSum w f = 0) (hg : faceSum w g = 0) :
    mismatch f g = false := by
  by_contra! h
  obtain ⟨hle,i,hi,hj⟩ := of_decide_eq_true (Bool.eq_true_of_not_eq_false h)
  have hlt : faceSum w g < faceSum w f := by
    apply sum_lt_sum
    · intro j _
      cases a : f j
      · cases g j <;> simp; exact (hw j).le
      simp [hle j a]
    exact ⟨i,mem_univ _,by rw [hi,hj]; simp; linarith [hw i]⟩
  exact (ne_of_lt hlt) (hg.trans hf.symm)

theorem disjoint_faces (t : ℕ) (z : Fin 4 → K) (hz : ∀ i, |z i| < 1)
    (h : ProductZero t z) : consistent t = true := by
  simp only [consistent,Bool.not_eq_true',List.any_eq_false,incompatible]
  intro a ha ht
  obtain ⟨f,hf,ht⟩ := List.any_eq_true.mp ht
  obtain ⟨g,hg,ht⟩ := List.any_eq_true.mp ht
  have hw (i) : 0 < faceWeight z a i := by
    have h₁ := abs_lt.mp (hz a.1)
    have h₂ := abs_lt.mp (hz a.2)
    unfold faceWeight; dsimp only
    apply mul_pos <;> split <;> linarith
  have he := h a ha f hf
  have hh := h a ha g hg
  rw [mismatch_free _ hw he hh,mismatch_free _ hw he (flip_zero _ hh),
    mismatch_free _ hw (flip_zero _ he) hh] at ht
  contradiction

theorem unique_nonlinear (r : Row) (hr : r ∈ rows) (hd : 1 < degree r.rep)
    (z : Fin 4 → K) (hz : ∀ i, |z i| < 1) (h : ProductZero r.rep z) :
    r.rep = 0x1ee1 ∧ r.size = 48 := by
  have he : (r.rep,r.size,degree r.rep) ∈
      (rows.filter (fun r => consistent r.rep)).map (fun r => (r.rep,r.size,degree r.rep)) :=
    List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,disjoint_faces _ z hz h⟩,rfl⟩
  rw [face_census] at he
  simp at he; omega

theorem goldreich_hyperbola (z : Fin 4 → K) (h : (1+z 0)*(1+z 1) = 2)
    (h₂ : z 2 = 0) (h₃ : z 3 = 0) : ProductZero 0x1ee1 z := by
  have e : axes.map (fun a => (a,faces 0x1ee1 a)) =
    [
    ((0,1),[![true,false,false,false], ![false,true,true,true], ![false,true,true,true], ![true,false,false,false]]),
    ((0,2),[![true,false,false,true], ![false,false,true,true], ![false,true,true,false], ![true,true,false,false]]),
    ((0,3),[![true,false,false,true], ![false,false,true,true], ![false,true,true,false], ![true,true,false,false]]),
    ((1,2),[![true,false,false,true], ![false,false,true,true], ![false,true,true,false], ![true,true,false,false]]),
    ((1,3),[![true,false,false,true], ![false,false,true,true], ![false,true,true,false], ![true,true,false,false]]),
    ((2,3),[![true,false,false,true], ![false,true,true,false], ![false,true,true,false], ![false,true,true,false]])] := by decide +kernel
  intro a ha f hf
  have hh := List.mem_map_of_mem (f := fun a => (a,faces 0x1ee1 a)) ha
  have aux : ∃ l, (a,l) ∈ axes.map (fun a => (a,faces 0x1ee1 a)) ∧ f ∈ l := ⟨_,hh,hf⟩
  obtain ⟨l,hl,hf⟩ := aux
  rw [e] at hl
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hl
  rcases hl with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf <;>
    rcases hf with rfl|rfl|rfl|rfl <;>
    norm_num [faceSum,Fin.sum_univ_four,faceWeight,h₂,h₃] <;> linarith only [h]

theorem hyperbola_example :
    ∃ z : Fin 4 → ℚ, (∀ i, |z i| < 1) ∧ ProductZero 0x1ee1 z :=
  ⟨![1/3,1/2,0,0],by decide +kernel,goldreich_hyperbola _ (by decide +kernel) rfl rfl⟩

private theorem floor_aux (x y z : K) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1)
    (hp : 0 ≤ y) (hn : z ≤ 0) :
    (1+y*z)^2 + ((y-z)+x*(y+z))^2 ≥ 4/5 := by
  have hu := mul_nonneg (show 0 ≤ 1+x by linarith [(abs_le.mp hx).1])
    (mul_nonneg hp (show 0 ≤ 1+z by linarith [(abs_le.mp hz).1]))
  have hv := mul_nonneg (sub_nonneg.mpr (le_trans (le_abs_self _) hx))
    (mul_nonneg (neg_nonneg.mpr hn) (sub_nonneg.mpr (le_trans (le_abs_self _) hy)))
  have he : -2*y*z ≤ (y-z)+x*(y+z) := by linarith only [hu,hv]
  have h := pow_le_pow_left₀
    (mul_nonneg_of_nonpos_of_nonpos (by linarith : -2*y ≤ 0) hn) he 2
  linarith only [h,sq_nonneg (5*y*z+1)]

theorem mux_floor (x y z : K) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    (1+y*z)^2 + ((y-z)+x*(y+z))^2 ≥ 4/5 := by
  rcases le_total 0 (y*z) with h|h
  · linarith only [h,sq_nonneg (y*z),sq_nonneg ((y-z)+x*(y+z))]
  rcases mul_nonpos_iff.mp h with ⟨a,b⟩|⟨a,b⟩
  · exact floor_aux x y z hx hy hz a b
  have he := floor_aux x (-y) (-z) hx (by simpa) (by simpa) (by linarith) (by linarith)
  linarith only [he]

theorem hyperbola_iff (z : Fin 4 → K) :
    ProductZero 0x1ee1 z ↔ (1+z 0)*(1+z 1) = 2 ∧ z 2 = 0 ∧ z 3 = 0 := by
  refine ⟨fun h => ?_,fun ⟨e,h₂,h₃⟩ => goldreich_hyperbola _ e h₂ h₃⟩
  have a := h (0,1) (by decide +kernel) ![true,false,false,false] (by decide +kernel)
  have b := h (0,2) (by decide +kernel) ![false,false,true,true] (by decide +kernel)
  have c := h (0,3) (by decide +kernel) ![false,false,true,true] (by decide +kernel)
  norm_num [faceSum,Fin.sum_univ_four,faceWeight] at a b c
  exact ⟨by linarith only [a],by linarith only [b],by linarith only [c]⟩
