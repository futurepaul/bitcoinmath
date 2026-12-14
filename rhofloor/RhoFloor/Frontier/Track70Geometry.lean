module

public import RhoFloor.Frontier.Track70Product

@[expose] public section

namespace RhoFloor.Track70
noncomputable section
open Module Finset Track58

variable {V : Type} [AddCommGroup V] [Module Bit V]

variable [Fintype V] {f : BoolFn V}

def mwAdd (f : BoolFn V) : MW f → MW f → MW f :=
  Quotient.lift₂ (fun p q : perp f => Quotient.mk (sameClass f) (p+q)) (by
    intro p q u v hp hq
    apply Quotient.sound
    let F (x : perp f) := fun t : perp f => area x.val t.val
    change F p = F u at hp
    change F q = F v at hq
    change F (p+q) = F (u+v)
    funext t
    have hadd (x y : perp f) : F (x+y) t = F x t + F y t := by
      simp only [F,Submodule.coe_add]
      rw [area_sym,area_add,area_sym t.val x.val,area_sym t.val y.val]
    rw [hadd,hadd,hp,hq])

theorem reduced_alt (f : BoolFn V) (p : MW f) : reducedArea f p p = 0 := by
  induction p using Quotient.inductionOn with
  | _ p => exact area_self p.val

theorem reduced_sym (f : BoolFn V) (p q : MW f) : reducedArea f p q = reducedArea f q p := by
  induction p using Quotient.inductionOn with
  | _ p =>
    induction q using Quotient.inductionOn with
    | _ q => exact area_sym p.val q.val

theorem reduced_add (f : BoolFn V) (p q r : MW f) :
    reducedArea f p (mwAdd f q r) = reducedArea f p q + reducedArea f p r := by
  induction p using Quotient.inductionOn with
  | _ p =>
    induction q using Quotient.inductionOn with
    | _ q =>
      induction r using Quotient.inductionOn with
      | _ r => exact area_add p.val q.val r.val

def mwCylinder (f : BoolFn V) (p q : MW f) :=
  reducedMass f p + reducedMass f q + reducedMass f (mwAdd f p q)

theorem reduced_formula (h : f ∉ RM V 2) :
    ∃ p q : MW f, reducedArea f p q = 1 ∧ cGrMW f = 1 - mwCylinder f p q ∧
      ∀ u v, reducedArea f u v = 1 → mwCylinder f u v ≤ mwCylinder f p q := by
  obtain ⟨p,q,hpq,_,_,he,hu⟩ := mw_formula (mt (lagrangian_iff f).mp h)
  refine ⟨Quotient.mk _ ⟨p,hpq.1⟩,Quotient.mk _ ⟨q,hpq.2.1⟩,hpq.2.2,he,?_⟩
  intro u v
  induction u using Quotient.inductionOn with
  | _ u =>
    induction v using Quotient.inductionOn with
    | _ v => exact fun ha => hu _ _ ⟨u.property,v.property,ha⟩

theorem translate (f : BoolFn V) (a : V) : cGrMW (fun x => f (x+a)) = cGrMW f := by
  apply capacity_equiv (Equiv.refl _) (fun _ _ => rfl)
  intro p
  have he (x : V) : test (fun z => f (z+a)) p x = test f p (x+a) + p.2 a := by
    simp only [test,diff_val,add_right_comm x p.1 a,map_add,← add_assoc,cancel₂]
  simp only [Equiv.refl_apply,mass,Xi,corr,he,phase_add,avg_mul,mul_pow,sign_sq,mul_one]
  rw [shift_mean a (fun z => phase (test f p z))]

theorem sign_pair (a b c d : Bit) (h : a+b+(c+d) = 1) :
    phase a + phase b + (phase c + phase d) ≤ 2 := by
  have aux (x y : Bit) (hx : x+y = 1) : phase x + phase y = 0 := by
    rcases bit_cases x with rfl|rfl <;> rcases bit_cases y with rfl|rfl <;>
      simp [phase] at *
  rcases bit_cases (a+b) with h'|h'
  · rw [h',zero_add] at h
    rw [aux c d h]
    linarith [sign_le a,sign_le b]
  · rw [aux a b h']
    linarith [sign_le c,sign_le d]

theorem signed_bound (f : BoolFn V) (p q : P V) (h : area p q = 1) (a b : Bit) :
    Xi f p * phase a + Xi f q * phase b ≤ 1 := by
  let g (p : P V) (a : Bit) (x : V) := phase (test f p x + a)
  have he (x : V) : g p a x + g p a (x+q.1) + (g q b x + g q b (x+p.1)) ≤ 2 := by
    apply sign_pair
    simp only [test,diff_val,map_add,add_right_comm x p.1 q.1]
    rw [← h,area]
    abel_nf
    simp [two_smul]
  have ht := avg_mono he
  simp only [mean_add,shift_mean,avg_const] at ht
  simp only [g,phase_add,avg_mul] at ht
  unfold Xi corr
  linarith

theorem anti_norm (f : BoolFn V) (p q : P V) (h : area p q = 1) :
    |Xi f p| + |Xi f q| ≤ 1 := by
  have hs (x : ℚ) : ∃ a : Bit, |x| = x * phase a := by
    rcases le_total 0 x with hx|hx
    · exact ⟨0,by rw [abs_of_nonneg hx,phase_zero,mul_one]⟩
    · exact ⟨1,by rw [abs_of_nonpos hx,phase_one,mul_neg_one]⟩
  obtain ⟨a,ha⟩ := hs (Xi f p)
  obtain ⟨b,hb⟩ := hs (Xi f q)
  rw [ha,hb]
  exact signed_bound f p q h a b

theorem peak_lt_one (f : BoolFn V) : peak f < 1 := by
  by_cases he : peak f = 0
  · rw [he]; norm_num
  obtain ⟨p,q,hp,ht⟩ := peak_attain he
  have hu := anti_norm f p q hp.1
  have hv : 0 < |Xi f p| * |Xi f q| := mul_pos
    (abs_pos.mpr fun hz => hp.2.1 (by simp [mass,hz]))
    (abs_pos.mpr fun hz => hp.2.2 (by simp [mass,hz]))
  rw [ht,mass,mass,← sq_abs,← sq_abs (Xi f q)]
  nlinarith [sq_nonneg (1 - (|Xi f p| + |Xi f q|)),
    mul_le_mul_of_nonneg_left hu (add_nonneg (abs_nonneg (Xi f p)) (abs_nonneg (Xi f q)))]

theorem capacity_range (f : BoolFn V) : 0 ≤ cGrMW f ∧ cGrMW f < 1 := by
  unfold cGrMW
  split
  · norm_num
  · have := peak_lt_one f
    have := peak_nonneg f
    constructor <;> grind

theorem zero_iff (f : BoolFn V) : cGrMW f = 0 ↔ f ∈ RM V 2 := by
  constructor
  · intro h
    apply (peak_zero.trans (lagrangian_iff f)).mp
    by_contra hn
    simp only [cGrMW,hn,↓reduceIte] at h
    linarith [peak_lt_one f]
  · exact quad_zero

def volume (f : BoolFn V) :=
  ∑ p : P V, ∑ q : P V, mass f p * mass f q * mass f (p+q)

def twistedVolume (f : BoolFn V) :=
  ∑ p : P V, ∑ q : P V, mass f p * mass f q * mass f (p+q) * phase (area p q)

def curvature (f : BoolFn V) := 1 - twistedVolume f / volume f

theorem curvature_zero (f : BoolFn V) : curvature f = 0 := by
  have he : volume f - twistedVolume f = 0 := by
    simpa only [triangleDefect,volume,twistedVolume,mul_sub,mul_one,sum_sub_distrib] using
      triangle_zero f
  have hn : 0 < volume f := by
    have ha (p q : P V) : 0 ≤ mass f p * mass f q * mass f (p+q) :=
      mul_nonneg (mul_nonneg (mass_range _ _).1 (mass_range _ _).1) (mass_range _ _).1
    apply sum_pos' (fun p _ => sum_nonneg fun q _ => ha p q)
    exact ⟨0,mem_univ _,sum_pos' (fun q _ => ha 0 q) ⟨0,mem_univ _,by simp⟩⟩
  rw [curvature,← sub_eq_zero.mp he,div_self hn.ne',sub_self]

def moment (k : ℕ) (f : BoolFn V) :=
  (∑ p : P V, mass f p ^ k) / Fintype.card V

theorem tensor_moment {W : Type} [AddCommGroup W] [Module Bit W] [Fintype W]
    (k : ℕ) (f : BoolFn V) (g : BoolFn W) :
    moment k (tensor f g) = moment k f * moment k g := by
  let J := fun z : P V × P W => join z.1 z.2
  have hj : Function.Bijective J := by
    constructor
    · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨x,y⟩,⟨u,v⟩⟩ h
      have h1 : (a,c) = (x,u) := congrArg Prod.fst h
      have h2 : (b,d) = (y,v) := (dualProdDualEquivDual Bit V W).injective (congrArg Prod.snd h)
      simp only [Prod.mk.injEq] at *
      tauto
    · intro z
      obtain ⟨p,q,h⟩ := split_point z
      exact ⟨(p,q),h.symm⟩
  unfold moment
  rw [← Equiv.sum_comp (Equiv.ofBijective J hj) (fun p => mass (tensor f g) p ^ k),
    Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,div_mul_div_comm]
  simp only [Equiv.ofBijective_apply,J,tensor_mass,mul_pow,← mul_sum,← sum_mul]

/-- Average over shifts, sum over frequencies. This is the probability
in the intersection of the two symplectic orthogonal hyperplanes. -/
def cylinderProbability (f : BoolFn V) (p q : P V) :=
  avg fun x => ∑ b : D V, if area p (x,b) = 0 ∧ area q (x,b) = 0 then mass f (x,b) else 0

theorem cylinder_identity (f : BoolFn V) (p q : P V) :
    4 * cylinderProbability f p q = 1 + cylinder f p q := by
  have he (u : P V) :
      4 * (if area p u = 0 ∧ area q u = 0 then mass f u else 0) =
      mass f u + mass f u * phase (area p u) + mass f u * phase (area q u) +
      mass f u * phase (area (p+q) u) := by
    rw [area_sym (p+q),area_add,area_sym u p,area_sym u q]
    rcases bit_cases (area p u) with h|h <;> rcases bit_cases (area q u) with k|k <;>
      simp [h,k,phase_zero,phase_one]
    ring
  rw [cylinderProbability,← mean_left]
  simp only [mul_sum,he,sum_add_distrib,mean_add,self_dual,row_sum,avg_const,cylinder]
  ring

end
end RhoFloor.Track70
