module

public import RhoFloor.Frontier.Track80Planes
public import RhoFloor.Frontier.Track80Moments

/-! A short dual obstruction for the four-gate example. -/

@[expose] public section
noncomputable section
namespace RhoFloor.Track80.Scrambler
open RhoFloor.Track67 Submodule

def killer : Signal 6 :=
  let p := (1+X 0+X 2+X 3+X 5)*(1+X 0+X 1+X 4)
  let q := (X 0+X 1)*X 3
  let r := (1+X 0+X 2+X 5)*(X 4+X 5+p+q)
  (X 3+X 5+p+q)*(X 2+X 4+X 5+q+r)

theorem killer_program : MCle killer 4 := by
  let p : Signal 6 := (1+X 0+X 2+X 3+X 5)*(1+X 0+X 1+X 4)
  let q : Signal 6 := (X 0+X 1)*X 3
  let r := (1+X 0+X 2+X 5)*(X 4+X 5+p+q)
  let P := plus (A 6) p
  let S := plus P q
  let T := plus S r
  have a := @coordinate 6
  have b := one_le.mp (@unitA 6)
  have hp : Program (A 6) 1 P :=
    .gate .start (add_mem (add_mem (add_mem (add_mem b (a 0)) (a 2)) (a 3)) (a 5))
      (add_mem (add_mem (add_mem b (a 0)) (a 1)) (a 4))
  have hq : Program (A 6) 2 S := hp.gate (hp.le (add_mem (a 0) (a 1))) (hp.le (a 3))
  have e : p ∈ S := mem_sup_left (new_mem _ _)
  have d : q ∈ S := new_mem _ _
  have hr : Program (A 6) 3 T := hq.gate
    (hq.le (add_mem (add_mem (add_mem b (a 0)) (a 2)) (a 5)))
    (add_mem (add_mem (hq.le (add_mem (a 4) (a 5))) e) d)
  exact ⟨4,le_rfl,_,hr.gate
    (add_mem (add_mem (hr.le (add_mem (a 3) (a 5))) (mem_sup_left e)) (mem_sup_left d))
    (add_mem (add_mem (hr.le (add_mem (add_mem (a 2) (a 4)) (a 5))) (mem_sup_left d))
      (new_mem S r)),new_mem _ _⟩

def dirA : Cube 6 := ![1,1,0,0,0,1]
def dirB : Cube 6 := ![0,0,1,0,0,1]

private theorem probe (i : Fin 6) (a : Cube 6)
    (h0 : sumCube 6 (killer * X i) = 0)
    (h : ∀ j, sumCube 6 (killer * X i * X j) = a j)
    {u : Signal 6} (hu : u ∈ A 6) (hd : killer*u ∈ A 6 ^ 4) :
    diff u a 0 = 0 := by
  let S : Bank 6 := {
    carrier := {p | moment (killer * X i) p = diff p a 0}
    zero_mem' := by simp [diff]
    add_mem' := by
      intro p q hp hq
      change moment _ (p+q) = _
      rw [map_add,hp,hq,diff_add]; rfl
    smul_mem' := by
      intro c p hp
      rcases bit c with rfl|rfl
      · simp [diff]
      · rw [one_smul]; exact hp }
  have incl : A 6 ≤ S := by
    apply aff_le
    · apply one_le.mpr
      change (∑ z, (killer*X i) z * 1) = (1:B)+1
      simpa only [mul_one,twice] using (sumCube_eq _).symm.trans h0
    intro j
    change (∑ z, (killer*X i) z * X j z) = X j (0+a) + X j 0
    rw [zero_add,show X j 0 = 0 from rfl,add_zero]
    exact (sumCube_eq _).symm.trans (h j)
  have eq : moment (killer * X i) u = diff u a 0 := incl hu
  rw [← eq]
  change ∑ z, (killer * X i * u) z = 0
  rw [mul_right_comm]
  exact low_sum (f := killer*u*X i) (d := 4+1) (by
    rw [pow_add,pow_one]; exact mul_mem_mul hd (coordinate _)) (by decide)

theorem directions {u : Signal 6} (hu : u ∈ A 6) (hd : killer*u ∈ A 6 ^ 4) :
    diff u dirA 0 = 0 ∧ diff u dirB 0 = 0 :=
  ⟨probe 2 dirA (by decide +kernel) (by decide +kernel) hu hd,
    probe 0 dirB (by decide +kernel) (by decide +kernel) hu hd⟩

private theorem multiply_factor {u v l p q : Signal 6} (hu : u ∈ A 6) (hv : v ∈ A 6)
    (hl : l ∈ A 6) (hp : p ∈ Q 6) (hq : q ∈ Q 6)
    (he : killer = p+(u*v+l)*q) : killer*u ∈ A 6 ^ 4 := by
  rw [he,add_mul,mul_right_comm _ q,add_mul,mul_right_comm u v,idem,
    show 4 = 2+2 by decide,pow_add]
  exact add_mem (mul_mem_mul hp (aq hu))
    (mul_mem_mul (add_mem (prodQ hu hv) (prodQ hl hu)) hq)

def Resistant (f : Signal 6) :=
  ∀ r ∈ A 6, ∀ s ∈ A 6, ∀ h, SR h → f ≠ r+h*s

theorem rank_resistant {f z : Signal 6} (hf : f ∈ Q 6) (hz : z ∈ Q 6)
    (hr : 6 ≤ rankG (f*z)) : Resistant f := by
  rintro r hR s hs h hq eq
  have flatS : s ∈ (1 : Bank 6) := by
    by_contra hne
    have e : f*s ∈ Q 6 := by
      have p : f*s = r*s+(f+r) := by
        rw [eq,add_mul,mul_assoc,idem,add_right_comm r, double,zero_add]
      rw [p]; exact add_mem (prodQ hR hs) (add_mem hf (aq hR))
    have b := radical_bound (V := plus 1 s) (plus_le unitA hs)
      (f := f*z) (d := 4) (by
        intro a ha
        rw [mul_right_comm,show 4 = 2+2 by decide,pow_add]
        refine mul_mem_mul ?_ hz
        rcases cases_plus ha with ha|⟨c,hc,rfl⟩
        · rcases const_cases ha with rfl|rfl <;> simp [hf]
        rw [mul_add]
        rcases const_cases hc with rfl|rfl
        · simpa using e
        · simpa using add_mem hf e) (by decide)
    rw [dim_new hne,dim_one] at b; omega
  have sr : SR f := by
    rw [eq]
    rcases const_cases flatS with rfl|rfl
    · simpa using sr_affine hR
    obtain ⟨u,hu,v,hv,l,hl,rfl⟩ := hq
    exact ⟨u,hu,v,hv,_,add_mem hR hl,by rw [mul_one,add_left_comm]⟩
  have b : waist_SR1 (f*z) ≤ 1 :=
    waist_le (.step .start sr) (flat_scale (frozen (new_mem _ _)) (global_flat hz))
  have := sr_six_lower hr
  omega

theorem killer_lower (ha : Resistant (diff killer dirA)) (hb : Resistant (diff killer dirB))
    (hc : Resistant (diff killer (dirA+dirB))) : 2 ≤ waist_SR1 killer := by
  by_contra! hw
  obtain ⟨h,hs,hf⟩ : ∃ h, SR h ∧ killer ∈ flat (plus 1 h) (Q 6) := by
    obtain ⟨V,hV,hf⟩ := waist_spec .sr killer
    change waist .sr killer < 2 at hw
    generalize waist .sr killer = k at hV hw
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
    · cases hV; exact ⟨_,sr_affine (zero_mem _),refine_flat le_sup_left hf⟩
    cases hV with | step h ha => cases h; exact ⟨_,ha,hf⟩
  obtain ⟨p,hp,q,hq,e⟩ := split_flat hf
  rw [flat_one] at hp hq
  obtain ⟨u,hu,v,hv,l,hl,rfl⟩ := hs
  have du := directions hu (multiply_factor hu hv hl hp hq e)
  have dv := directions hv (multiply_factor hv hu hl hp hq (by rw [mul_comm v]; exact e))
  have per (a : Cube 6) (h : Resistant (diff killer a))
      (eu : diff u a 0 = 0) (ev : diff v a 0 = 0) : diff l a 0 = 1 := by
    refine (bit _).resolve_left fun el => ?_
    apply h _ (quadratic_diff hp a) _ (quadratic_diff hq a) _
      (show SR (u*v+l) from ⟨u,hu,v,hv,l,hl,rfl⟩)
    ext x
    have shift (t : Signal 6) (ht : t ∈ A 6) (he : diff t a 0 = 0) : t (x+a) = t x :=
      add_right_cancel (((affine_stable.mp ht a x 0).trans he).trans (twice _).symm)
    simp only [e,diff,Pi.add_apply,Pi.mul_apply,shift u hu eu,shift v hv ev,shift l hl el]
    ring
  have add (t : Signal 6) (ht : t ∈ A 6) :
      diff t (dirA+dirB) 0 = diff t dirB 0 + diff t dirA 0 := by
    rw [← affine_stable.mp ht dirB dirA 0]
    simp [diff,add_assoc,← add_assoc (t dirA) (t dirA)]
  have e1 := per dirA ha du.1 dv.1
  have e2 := per dirB hb du.2 dv.2
  have e3 := per _ hc (by rw [add u hu,du.1,du.2,add_zero]) (by rw [add v hv,dv.1,dv.2,add_zero])
  simp [add l hl,e1,e2] at e3

end RhoFloor.Track80.Scrambler
