module

public import RhoFloor.Frontier.Track73Symmetry
public import RhoFloor.Frontier.Track73Cuts

@[expose] public section
namespace RhoFloor.Track73.Atlas
noncomputable section

variable {f g : Four → Bool} {L : ℕ}

theorem npn_uac (h : NPN f g) (hf : UAC f) : UAC g := by
  obtain ⟨p,z,b,he⟩ := h
  have hp (x y w) : rewire p z (triple x y w) =
      triple (rewire p z x) (rewire p z y) (rewire p z w) := by
    have e (a b c d : Bool) : (a ^^ b ^^ c ^^ d) = ((a ^^ d) ^^ (b ^^ d) ^^ (c ^^ d)) := by
      revert a b c d; decide
    funext i
    exact e _ _ _ _
  intro S hs hc
  obtain ⟨a,A,ha,ht,hw⟩ := pull_triple _ hp hf S hs hc
  refine ⟨a ^^ b,A,ha,ht,fun x hx h => hw x hx ?_⟩
  rw [he] at h
  simpa using h

private theorem abs_sign (b : Bool) : |sign b| = 1 := by cases b <;> norm_num [sign]

private theorem lift_rewire (p : Equiv.Perm (Fin 4)) (x z : Four) (j : Option (Fin 4)) :
    liftSign (rewire p z x) j = sign (bit z j) * liftSign x (j.map p) := by
  cases j with
  | none => exact (one_mul _).symm
  | some j => exact (signed_xor _ _).trans (mul_comm _ _)

theorem npn_ptf (h : NPN f g) (hf : PTF L f) : PTF L g := by
  obtain ⟨p,z,b,he⟩ := h
  obtain ⟨q,hc,hm⟩ := hf
  let transform (t : ℚ × Option (Fin 4) × Option (Fin 4)) :=
    (t.1 * sign b * sign (bit z t.2.1) * sign (bit z t.2.2),t.2.1.map p,t.2.2.map p)
  refine ⟨q.map transform,?_,fun x => ?_⟩
  · simpa only [cost,List.map_map,Function.comp_def,transform,abs_mul,abs_sign,mul_one] using hc
  apply (hm (rewire p z x)).trans_eq
  rw [he,signed_xor]
  simp only [value,List.map_map,Function.comp_def,← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  simp only [transform,lift_rewire]
  linear_combination -(sign (f (rewire p z x)) * t.1 * sign (bit z t.2.1) *
    sign (bit z t.2.2) * liftSign x (t.2.1.map p) * liftSign x (t.2.2.map p)) * sign_square b

def Covered (f : Four → Bool) :=
  ∃ r ∈ rows, r.covered = true ∧ NPN (table r.rep) f

theorem coverage {J ι : Type} [Fintype J] [Fintype ι]
    (pred : J → Four → Bool) (w : J → Fin 4 → ι) (h : ∀ i, Covered (pred i))
    (hn : 19495 * Fintype.card ι + 19494 ≤ Fintype.card J) :
    Avoid (fun (x : Cube ι) i => pred i (x ∘ w i)) := by
  apply mixed_avoid pred w _ hn
  intro i
  obtain ⟨r,hr,hc,hp⟩ := h i
  rcases Bool.or_eq_true_iff.mp hc with q|u
  · obtain ⟨a,ha,hb⟩ := npn_ptf hp (certified_ptf r hr q)
    refine Or.inr ⟨a,ha.trans ?_,hb⟩
    split <;> norm_num
  exact Or.inl (npn_uac hp (cut_sound r hr u))

abbrev Slot := Option (Fin 4)
abbrev TripleTerm := ℚ × Slot × Slot × Slot

def three (c : ℕ) : Slot × Slot × Slot :=
  if c == character 7 then (some 0,some 1,some 2)
  else if c == character 11 then (some 0,some 1,some 3)
  else if c == character 13 then (some 0,some 2,some 3)
  else if c == character 14 then (some 1,some 2,some 3)
  else (none,slots c)

def PTF3 (f : Four → Bool) (L : ℕ) :=
  ∃ p : List TripleTerm, (p.map fun t => |t.1|).sum ≤ L ∧ ∀ x, 1 ≤ sign (f x) *
    (p.map fun t => t.1 * liftSign x t.2.1 * liftSign x t.2.2.1 * liftSign x t.2.2.2).sum

theorem triple_column (x : Four) {c : ℕ} (h : c ∈ cubic) :
    sign (table c x) = liftSign x (three c).1 * liftSign x (three c).2.1 *
      liftSign x (three c).2.2 := by
  have e : cubic.all (fun a => decide (∀ y : Four, table a y =
      (bit y (three a).1 ^^ bit y (three a).2.1 ^^ bit y (three a).2.2))) = true := by
    decide +kernel
  have e' (i) : sign (bit x i) = liftSign x i := by cases i <;> rfl
  have he := of_decide_eq_true (List.all_eq_true.mp e c h)
  rw [he x,signed_xor,signed_xor,e',e',e']

theorem npn_cubic {t : ℕ} (h : NPN (table t) g) (ht : Threshold t cubic L) : PTF3 g L := by
  obtain ⟨p,z,b,he⟩ := h
  obtain ⟨q,hq,hc,hm⟩ := ht
  let tr (a : ℕ × ℚ) : TripleTerm :=
    let s := three a.1
    (a.2 * sign b * sign (bit z s.1) * sign (bit z s.2.1) * sign (bit z s.2.2),
      s.1.map p,s.2.1.map p,s.2.2.map p)
  refine ⟨q.map tr,?_,fun x => ?_⟩
  · simpa only [List.map_map,Function.comp_def,tr,abs_mul,abs_sign,mul_one] using hc
  have hx : ∀ y : Four, encode y ∈ points := by decide +kernel
  apply (hm _ (hx (rewire p z x))).trans_eq
  rw [he,signed_xor]
  simp only [margin,List.map_map,Function.comp_def,← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  rw [Nat.testBit_xor,signed_xor]
  have ht' := triple_column (rewire p z x) (hq a ha)
  unfold table at *
  rw [ht']
  simp only [tr,lift_rewire]
  cases b
  · rw [show sign false = 1 from rfl]; ring
  rw [show sign true = -1 from rfl]; ring

def Affine4 (f : Four → Bool) := ∃ (p : Equiv.Perm (Fin 4)) (b : Bool), ∀ x : Four,
  f x = (x (p 0) ^^ x (p 1) ^^ x (p 2) ^^ x (p 3) ^^ b)

theorem collapse (t : ℕ) (ht : t < 65536) :
    Affine4 (table t) ∨ ∃ L, PTF3 (table t) L := by
  obtain ⟨r,hr,h⟩ := all_tables t ht
  by_cases e : r.rep = 0x6996
  · rw [e] at h
    obtain ⟨p,z,b,hp⟩ := h
    refine Or.inl ⟨p,z 0 ^^ z 1 ^^ z 2 ^^ z 3 ^^ b,fun x => ?_⟩
    have eq : ∀ y : Four, table 0x6996 y = (y 0 ^^ y 1 ^^ y 2 ^^ y 3) := by decide +kernel
    rw [hp,eq]
    unfold rewire
    have assoc (a b c d e f g h i : Bool) :
        ((a ^^ b) ^^ (c ^^ d) ^^ (e ^^ f) ^^ (g ^^ h) ^^ i) =
        (a ^^ c ^^ e ^^ g ^^ (b ^^ d ^^ f ^^ h ^^ i)) := by
      revert a b c d e f g h i; decide +kernel
    exact assoc ..
  obtain ⟨L,hl⟩ := (representative r hr).2.1 e
  exact Or.inr ⟨L,npn_cubic h hl⟩

theorem hard_cubic (r : Row) (hr : r ∈ rows) (hh : r.hard = true) (h : NPN (table r.rep) g) :
    PTF3 g 7 := npn_cubic h ((representative r hr).2.2 hh)
