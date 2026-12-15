module

public import RhoFloor.Frontier.Track80Moments

/-! Strict majority and the seed-202612, trial-8 five-gate circuit. -/

@[expose] public section
noncomputable section
namespace RhoFloor.Track80
open RhoFloor.Track67 Submodule

def maj6 : Signal 6 := fun x =>
  if 4 ≤ (x 0).val+(x 1).val+(x 2).val+(x 3).val+(x 4).val+(x 5).val then 1 else 0

def five : Signal 7 :=
  let p := (X 1 + X 3 + X 5)*(X 3 + X 5 + X 6 + 1)
  let q := (X 0 + X 1 + X 2 + X 3 + X 4 + p)*(X 1 + X 2 + X 3 + p + 1)
  let r := (X 0 + X 2 + X 6 + p + q)*(X 3 + X 5 + p + q + 1)
  let s := (X 0 + X 2 + X 3 + X 5 + X 6 + p + r)*(X 0 + p + q + r)
  let t := (X 0 + X 3 + X 5 + p + q + s)*(X 1 + X 2 + X 4 + X 6 + p + q + 1)
  t + p + q + r + s

private def dual6 : Fin 6 → Signal 6 :=
  ![X 1 + X 2 + X 3 + X 4 + X 5, X 0 + X 2 + X 3 + X 4 + X 5,
    X 0 + X 1 + X 3 + X 4 + X 5, X 0 + X 1 + X 2 + X 4 + X 5,
    X 0 + X 1 + X 2 + X 3 + X 5, X 0 + X 1 + X 2 + X 3 + X 4]

private def basis7 : Fin 8 → Signal 7 := ![X 0,X 1,X 2,X 3,X 4,X 5,X 6,1]
private def dual7 : Fin 8 → Signal 7 :=
  ![X 1 + X 3 + X 6,X 0 + X 2,X 1,X 0 + X 4 + X 6 + 1,X 3 + X 6 + 1,
    X 6,X 0 + X 3 + X 4 + X 5,X 3 + X 4 + 1]

private theorem check6 :
    ∀ i j : Fin 6, sumCube 6 (maj6 * X i * dual6 j) = if i = j then 1 else 0 := by
  decide +kernel

private theorem check7 :
    ∀ i j : Fin 8, sumCube 7 (five * basis7 i * dual7 j) = if i = j then 1 else 0 := by
  decide +kernel

theorem maj_rank : 6 ≤ rankG maj6 := by
  refine dual_certificate X dual6 coordinate ?_ check6
  intro j
  fin_cases j <;> simp [dual6] <;> repeat first | exact coordinate _ | apply add_mem

theorem five_rank : 8 ≤ rankG five := by
  refine dual_certificate basis7 dual7 ?_ ?_ check7
  all_goals
    intro j
    fin_cases j <;> simp [basis7,dual7] <;>
      repeat first | exact coordinate _ | exact one_le.mp unitA | apply add_mem

theorem five_program : MCle five 5 := by
  let p : Signal 7 := (X 1 + X 3 + X 5)*(X 3 + X 5 + X 6 + 1)
  let q := (X 0 + X 1 + X 2 + X 3 + X 4 + p)*(X 1 + X 2 + X 3 + p + 1)
  let r := (X 0 + X 2 + X 6 + p + q)*(X 3 + X 5 + p + q + 1)
  let s := (X 0 + X 2 + X 3 + X 5 + X 6 + p + r)*(X 0 + p + q + r)
  let t := (X 0 + X 3 + X 5 + p + q + s)*(X 1 + X 2 + X 4 + X 6 + p + q + 1)
  let P := plus (A 7) p
  let R := plus P q
  let S := plus R r
  let T := plus S s
  have hp : Program (A 7) 1 P :=
    .gate .start (add_mem (add_mem (coordinate 1) (coordinate 3)) (coordinate 5))
      (add_mem (add_mem (add_mem (coordinate 3) (coordinate 5)) (coordinate 6)) (one_le.mp unitA))
  have hq : Program (A 7) 2 R := by
    have a := fun i => hp.le (coordinate i)
    have b : p ∈ P := new_mem _ _
    exact hp.gate (add_mem (add_mem (add_mem (add_mem (add_mem (a 0) (a 1)) (a 2)) (a 3)) (a 4)) b)
      (add_mem (add_mem (add_mem (add_mem (a 1) (a 2)) (a 3)) b) (hp.le (one_le.mp unitA)))
  have hr : Program (A 7) 3 S := by
    have a := fun i => hq.le (coordinate i)
    have b : p ∈ R := mem_sup_left (new_mem _ _)
    have c : q ∈ R := new_mem _ _
    exact hq.gate (add_mem (add_mem (add_mem (add_mem (a 0) (a 2)) (a 6)) b) c)
      (add_mem (add_mem (add_mem (add_mem (a 3) (a 5)) b) c) (hq.le (one_le.mp unitA)))
  have hs : Program (A 7) 4 T := by
    have a := fun i => hr.le (coordinate i)
    have b : p ∈ S := mem_sup_left (mem_sup_left (new_mem _ _))
    have c : q ∈ S := mem_sup_left (new_mem _ _)
    have d : r ∈ S := new_mem _ _
    exact hr.gate (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem
      (a 0) (a 2)) (a 3)) (a 5)) (a 6)) b) d) (add_mem (add_mem (add_mem (a 0) b) c) d)
  have ht : Program (A 7) 5 (plus T t) := by
    have a := fun i => hs.le (coordinate i)
    have b : p ∈ T := mem_sup_left (mem_sup_left (mem_sup_left (new_mem _ _)))
    have c : q ∈ T := mem_sup_left (mem_sup_left (new_mem _ _))
    have d : s ∈ T := new_mem _ _
    exact hs.gate (add_mem (add_mem (add_mem (add_mem (add_mem (a 0) (a 3)) (a 5)) b) c) d)
      (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (a 1) (a 2)) (a 4)) (a 6)) b) c)
        (hs.le (one_le.mp unitA)))
  refine ⟨5,le_rfl,_,ht,?_⟩
  change t+p+q+r+s ∈ plus T t
  exact add_mem (add_mem (add_mem (add_mem (new_mem T t)
    (mem_sup_left (mem_sup_left (mem_sup_left (mem_sup_left (new_mem _ _))))))
    (mem_sup_left (mem_sup_left (mem_sup_left (new_mem _ _)))))
    (mem_sup_left (mem_sup_left (new_mem _ _)))) (mem_sup_left (new_mem _ _))

theorem sharp_five : waist_quad five = 5 ∧ MCle five 5 ∧ ¬ MCle five 4 := by
  have lo : 5 ≤ waist_quad five := by
    by_contra! h
    have := isotropic_bound (k := 4) (Nat.le_of_lt_succ h) (by decide) five_rank
    omega
  exact ⟨le_antisymm (universal_ceiling _ _) lo,five_program,fun h => by
    have := linear_large (le_refl 4) h; omega⟩

private theorem majority_bits : ∀ a b c d e f : B,
    (if 4 ≤ a.val+b.val+c.val+d.val+e.val+f.val then (1 : B) else 0) =
    a*b*(c*d) + a*b*(e*f) + c*d*(e*f) +
      ((a+b)*(c+d)+(a+b)*(e+f)+(c+d)*(e+f)) * (a*b+c*d+e*f) := by decide +kernel

private theorem pair_prod {V : Bank 6} (i j : Fin 6) (h : X i + X j ∈ V) :
    X i * X j ∈ flat V (A 6) := by
  have e := flat_scale (frozen h) (global_flat (coordinate j))
  rw [add_mul,idem] at e
  have z := add_mem e (global_flat (coordinate j))
  simpa [add_assoc] using z

theorem maj_linear_upper : waist_quad maj6 ≤ 3 := by
  let a : Signal 6 := X 0 + X 1
  let b : Signal 6 := X 2 + X 3
  let c : Signal 6 := X 4 + X 5
  let V := plus (plus (plus 1 a) b) c
  have hV : Tests .linear 3 V :=
    .step (.step (.step .start (add_mem (coordinate _) (coordinate _)))
      (add_mem (coordinate _) (coordinate _))) (add_mem (coordinate _) (coordinate _))
  have ha : a ∈ V := mem_sup_left (mem_sup_left (new_mem _ _))
  have hb : b ∈ V := mem_sup_left (new_mem _ _)
  have hc : c ∈ V := new_mem _ _
  have u := pair_prod 0 1 ha
  have v := pair_prod 2 3 hb
  have w := pair_prod 4 5 hc
  have carry := add_mem (add_mem (flat_scale (frozen ha) (frozen hb))
    (flat_scale (frozen ha) (frozen hc))) (flat_scale (frozen hb) (frozen hc))
  apply waist_le hV
  have eq : maj6 = X 0*X 1*(X 2*X 3) + X 0*X 1*(X 4*X 5) + X 2*X 3*(X 4*X 5) +
      (a*b+a*c+b*c)*(X 0*X 1+X 2*X 3+X 4*X 5) :=
    funext fun x => majority_bits (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  rw [eq]
  exact add_mem (add_mem (add_mem (flat_prod u v) (flat_prod u w)) (flat_prod v w))
    (flat_scale carry (raise_flat aq (add_mem (add_mem u v) w)))

private theorem majority_split : ∀ a b c d e f : B,
    (if 4 ≤ a.val+b.val+c.val+d.val+e.val+f.val then (1 : B) else 0) =
      a*b + ((a+c+d)*(b+c+d)+(c*d+(c+d))) * (a*b+e*f+(a+b+c+d)*(e+f)) := by
  decide +kernel

theorem maj_graded : waist .quad maj6 ≤ 1 ∧ waist_SR1 maj6 ≤ 2 := by
  let u : Signal 6 := (X 0+X 2+X 3)*(X 1+X 2+X 3)
  let v : Signal 6 := X 2*X 3+(X 2+X 3)
  have hu : SR u := single_prod (P := A 6)
    (add_mem (add_mem (coordinate _) (coordinate _)) (coordinate _))
    (add_mem (add_mem (coordinate _) (coordinate _)) (coordinate _))
  have hv : SR v := ⟨_,coordinate 2,_,coordinate 3,_,add_mem (coordinate 2) (coordinate 3),rfl⟩
  have fit (V : Bank 6) (h : u+v ∈ V) : maj6 ∈ flat V (Q 6) := by
    have eq : maj6 = X 0*X 1+(u+v)*(X 0*X 1+X 4*X 5+(X 0+X 1+X 2+X 3)*(X 4+X 5)) :=
      funext fun x => majority_split (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
    rw [eq]
    refine add_mem (global_flat (prodQ (coordinate _) (coordinate _)))
      (flat_scale (frozen h) (global_flat ?_))
    exact add_mem (add_mem (prodQ (coordinate _) (coordinate _)) (prodQ (coordinate _) (coordinate _)))
      (prodQ (add_mem (add_mem (add_mem (coordinate _) (coordinate _)) (coordinate _)) (coordinate _))
        (add_mem (coordinate _) (coordinate _)))
  exact ⟨waist_le (.step .start (add_mem (sr_quad hu) (sr_quad hv))) (fit _ (new_mem _ _)),
    waist_le (.step (.step .start hu) hv) (fit _ (add_mem (mem_sup_left (new_mem _ _)) (new_mem _ _)))⟩

theorem maj_exact : waist_quad maj6 = 3 ∧ waist_SR1 maj6 = 2 ∧ waist .quad maj6 = 1 ∧
    ¬ MCle maj6 3 := by
  have h := sr_six_lower maj_rank
  have l : 3 ≤ waist_quad maj6 := by
    by_contra! hl
    have := linear_radical (k := 2) (Nat.le_of_lt_succ hl) (by decide)
    have := maj_rank
    omega
  have q : 1 ≤ waist .quad maj6 := by
    by_contra! hq
    obtain ⟨V,hV,hf⟩ := waist_spec .quad maj6
    rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hq)] at hV
    cases hV
    have : waist_quad maj6 ≤ 0 := waist_le .start hf
    omega
  exact ⟨le_antisymm maj_linear_upper l,le_antisymm maj_graded.2 h,
    le_antisymm maj_graded.1 q,fun hc => by have := linear_three hc; omega⟩

end RhoFloor.Track80
