module

public import RhoFloor.Frontier.Track70Fourier

@[expose] public section

namespace RhoFloor.Track70
noncomputable section
open Module Finset Track58

variable {V : Type} [AddCommGroup V] [Module Bit V]

def arf (p : P V) := p.2 p.1

theorem polar (p q : P V) : arf (p+q) = arf p + arf q + area p q := by
  simp only [arf,area,Prod.fst_add,Prod.snd_add,LinearMap.add_apply,map_add]
  ac_rfl

variable [Fintype V] {f : BoolFn V} {p q : P V}

theorem arf_vanish (f : BoolFn V) (p : P V) (h : arf p = 1) : Xi f p = 0 := by
  have he : ∀ x, test f p (x+p.1) = test f p x + 1 := by
    intro x
    change p.2 p.1 = 1 at h
    simp only [test,diff_val,cancel₂,map_add,h]
    ac_rfl
  have hs := shift_mean p.1 (fun x => phase (test f p x))
  simp only [he,phase_add,phase_one,avg_mul] at hs
  unfold Xi corr
  linarith

theorem supported_arf (h : mass f p ≠ 0) : arf p = 0 := by
  rcases bit_cases (arf p) with h'|h'
  · exact h'
  · exact (h (by simp [mass,arf_vanish f p h'])).elim

theorem triangle (hp : mass f p ≠ 0) (hq : mass f q ≠ 0) (hs : mass f (p+q) ≠ 0) :
    area p q = 0 := by
  simpa only [polar,supported_arf hp,supported_arf hq,zero_add] using supported_arf hs

def triangleDefect (f : BoolFn V) :=
  ∑ p : P V, ∑ q : P V, mass f p * mass f q * mass f (p+q) * (1 - phase (area p q))

theorem triangle_zero (f : BoolFn V) : triangleDefect f = 0 := by
  apply sum_eq_zero
  intro p _
  apply sum_eq_zero
  intro q _
  by_cases hp : mass f p = 0
  · simp [hp]
  by_cases hq : mass f q = 0
  · simp [hq]
  by_cases hs : mass f (p+q) = 0
  · simp [hs]
  simp [triangle hp hq hs,phase_zero]

/-- Equality in the signed average forces commutation with every supported label. -/
theorem stab_iff : mass f p = 1 ↔ ∀ q, mass f q ≠ 0 → area p q = 0 := by
  have hl (y : V) (b : D V) : mass f (y,b) * phase (area p (y,b)) ≤ mass f (y,b) :=
    mul_le_of_le_one_right (mass_range _ _).1 (sign_le _)
  constructor
  · intro he q hq
    obtain ⟨y,b⟩ := q
    by_contra hn
    have ht : mass f (y,b) * phase (area p (y,b)) < mass f (y,b) :=
      mul_lt_of_lt_one_right (lt_of_le_of_ne (mass_range _ _).1 (Ne.symm hq)) (by simp [phase,hn])
    have h' := mean_strict (fun z => sum_le_sum fun c _ => hl z c) y
      (sum_lt_sum (fun c _ => hl y c) ⟨b,mem_univ _,ht⟩)
    rw [self_dual,he] at h'
    simp only [row_sum,avg_const,lt_self_iff_false] at h'
  · intro h
    rw [← self_dual]
    have he (y : V) (b : D V) : mass f (y,b) * phase (area p (y,b)) = mass f (y,b) := by
      by_cases hz : mass f (y,b) = 0
      · simp [hz]
      rw [h _ hz,phase_zero,mul_one]
    simp only [he,row_sum,avg_const]

omit [Fintype V] in
def center (s : Set (P V)) : Submodule Bit (P V) where
  carrier := {p | ∀ q ∈ s, area p q = 0}
  zero_mem' q _ := by rw [area_sym,area_zero]
  add_mem' {x y} hx hy q hq := by
    rw [area_sym,area_add,area_sym q x,area_sym q y,hx q hq,hy q hq,zero_add]
  smul_mem' c p hp := by
    rcases bit_cases c with rfl|rfl
    · rw [zero_smul]; exact fun q _ => by rw [area_sym,area_zero]
    · rwa [one_smul]

def stab (f : BoolFn V) := center {p | mass f p ≠ 0}
def perp (f : BoolFn V) := center (stab f : Set (P V))

theorem mem_stab : p ∈ stab f ↔ mass f p = 1 := stab_iff.symm

theorem support_perp (h : mass f p ≠ 0) : p ∈ perp f :=
  fun _ hq => (area_sym _ _).trans (stab_iff.mp (mem_stab.mp hq) p h)

theorem isotropic (f : BoolFn V) : stab f ≤ perp f :=
  fun _ hp => support_perp (by rw [mem_stab.mp hp]; norm_num)

theorem test_stab : p ∈ stab f ↔ ∀ x y, test f p x = test f p y :=
  mem_stab.trans (corr_sq_one _)

theorem mass_coset (hp : p ∈ stab f) (q : P V) : mass f (p+q) = mass f q := by
  have ht (x : V) : test f (p+q) x = test f q x + (test f p 0 + p.2 q.1) := by
    rw [← test_stab.mp hp (x+q.1) 0]
    simp only [test,diff_val,Prod.fst_add,Prod.snd_add,LinearMap.add_apply,map_add,
      ← add_assoc,add_right_comm x p.1 q.1]
    abel_nf
    simp [two_smul]
  simp only [mass,Xi,corr,ht,phase_add,avg_mul,mul_pow,sign_sq,mul_one]

abbrev Radical (f : BoolFn V) := (stab f).submoduleOf (perp f)
/-- Compare the two area functionals on the entire perpendicular space.
The coset lemma identifies the kernel relation with difference in the stabilizer. -/
def sameClass (f : BoolFn V) : Setoid (perp f) :=
  Setoid.ker (fun p : perp f => fun q : perp f => area p.val q.val)

abbrev MW (f : BoolFn V) := Quotient (sameClass f)

theorem radical_iff (u : perp f) : u ∈ Radical f ↔ ∀ v : perp f, area u.val v.val = 0 := by
  constructor
  · exact fun h v => (area_sym _ _).trans (v.property u.val h)
  · exact fun h => stab_iff.mpr (fun q hq => h ⟨q,support_perp hq⟩) |> mem_stab.mpr

theorem coset_iff (u v : perp f) : (sameClass f).r u v ↔ u-v ∈ Radical f := by
  change (fun q : perp f => area u.val q.val) = (fun q : perp f => area v.val q.val) ↔ _
  rw [funext_iff,radical_iff]
  apply forall_congr'
  intro q
  rw [Submodule.coe_sub,sub_eq_add_neg,neg_eq_of_add_eq_zero_right (ZModModule.add_self v.val),
    area_sym (u.val + v.val) q.val,area_add,area_sym q.val u.val,area_sym q.val v.val]
  conv_rhs => rw [← bit_sub, sub_eq_zero]

def reducedMass (f : BoolFn V) : MW f → ℚ :=
  Quotient.lift (fun p : perp f => mass f p.val) (by
    intro p q h
    have he : p - q ∈ Radical f := (coset_iff p q).mp h
    have hm := mass_coset (f := f) (p := (p-q).val) he q.val
    simpa using hm)

def reducedArea (f : BoolFn V) : MW f → MW f → Bit :=
  Quotient.lift₂ (fun p q : perp f => area p.val q.val) (by
    intro p q u v h k
    have a : area p.val q.val = area u.val q.val := congrFun
      (show (fun t : perp f => area p.val t.val) = (fun t : perp f => area u.val t.val) from h) q
    have b : area q.val u.val = area v.val u.val := congrFun
      (show (fun t : perp f => area q.val t.val) = (fun t : perp f => area v.val t.val) from k) u
    rw [a,area_sym,b,area_sym])

theorem reduced_nondegenerate (u : MW f) (h : ∀ v, reducedArea f u v = 0) :
    u = Quotient.mk _ 0 := by
  induction u using Quotient.inductionOn with
  | _ p =>
    apply Quotient.sound
    apply (coset_iff p 0).mpr
    rw [radical_iff]
    simp only [Submodule.coe_sub,Submodule.coe_zero,sub_zero]
    exact fun q => h (Quotient.mk _ q)

omit [Fintype V] [Module Bit V] in
theorem affine_step {g : BoolFn V} (hg : g ∈ RM V 1) (x y : V) :
    g (x+y) = g x + (g y + g 0) := by
  have hd : diff y g x = diff y g 0 := rm_succ.mp hg y Fin.elim0 x
  simp only [diff_val,zero_add] at hd
  rw [← hd, add_comm (g x),cancel₂]

omit [Fintype V] in
def slope (g : BoolFn V) (h : g ∈ RM V 1) : D V where
  toFun x := g x + g 0
  map_add' x y := by rw [affine_step h,add_right_comm]
  map_smul' c x := by rcases bit_cases c with rfl|rfl <;> simp

omit [Fintype V] in
theorem slope_step {g : BoolFn V} (h : g ∈ RM V 1) (x y : V) :
    g (x+y) = g x + slope g h y := affine_step h x y

omit [Fintype V] in
def polarMap (f : BoolFn V) (h : f ∈ RM V 2) (x : V) : D V :=
  slope _ (rm_succ.mp h x)

theorem graph_stab (h : f ∈ RM V 2) (x : V) : (x,polarMap f h x) ∈ stab f := by
  rw [test_stab]
  intro y z
  change diff x f y + (diff x f y + diff x f 0) = diff x f z + (diff x f z + diff x f 0)
  rw [← add_assoc,twice,zero_add,← add_assoc,twice,zero_add]

theorem lagrangian_iff (f : BoolFn V) : perp f = stab f ↔ f ∈ RM V 2 := by
  constructor
  · intro he
    rw [rm_succ]
    intro a
    obtain ⟨b,hb⟩ : ∃ b : D V, mass f (a,b) ≠ 0 := by
      by_contra! hz
      simpa [hz] using row_sum f a
    have hm := support_perp hb
    rw [he,test_stab] at hm
    rw [rm_succ]
    intro y _ x
    change diff y (diff a f) x = diff y (diff a f) 0
    have hh (x : V) : diff y (diff a f) x = b y := by
      have h := hm (x+y) x
      simp only [test,map_add] at h
      rw [diff_val]
      have he' := congrArg (· + b x) h
      rw [← add_assoc, add_right_comm _ (b x), cancel₂,cancel₂] at he'
      rw [← he',← add_assoc,twice,zero_add]
    rw [hh,hh]
  · intro h
    refine le_antisymm (fun p hp => ?_) (isotropic f)
    let q := (p.1,polarMap f h p.1)
    have hs : q ∈ stab f := graph_stab h _
    have h0 : p - q ∈ perp f := sub_mem hp (isotropic f hs)
    have hz : (p - q).2 = 0 := by
      ext x
      simpa [area,q] using h0 _ (graph_stab h x)
    have he : p - q = 0 := Prod.ext (by simp [q]) hz
    exact (sub_eq_zero.mp he).symm ▸ hs

end
end RhoFloor.Track70
