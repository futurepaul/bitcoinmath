module
public import RhoFloor.Frontier.Track91Gates

@[expose] public section
noncomputable section
namespace RhoFloor.Track91
open RhoFloor.Frontier.Track52 Finset

variable {X Y I : Type} {k m n : ℕ}

variable {W V : Pool X} {a b : X → Bits k}

private theorem triple_mul {u v : X → F4} (hu : Triple W u) (hv : Triple W v) :
    ∃ V, Build W 5 V ∧ (fun x => (u x*v x).re) ∈ V ∧ (fun x => (u x*v x).im) ∈ V := by
  have p := Build.mul .start hu.1 hv.1
  have q := Build.mul .start hu.2.1 hv.2.1
  have r := Build.mul .start hu.2.2 hv.2.2
  have j := (p.union q).union r
  have l := j.xor (Or.inl (Or.inl (Or.inl rfl))) (Or.inl (Or.inr (Or.inl rfl)))
  have t := l.xor (Or.inr (Or.inl (Or.inl (Or.inl rfl)))) (Or.inr (Or.inr (Or.inl rfl)))
  refine ⟨_,t,Or.inr (Or.inl ?_),Or.inl ?_⟩
  · funext x; exact congrArg QuadraticAlgebra.re (field_model.2.2.2 (u x).re (u x).im (v x).re (v x).im)
  funext x; exact congrArg QuadraticAlgebra.im (field_model.2.2.2 (u x).re (u x).im (v x).re (v x).im)

private theorem cross_site (ha : HasProj W a) (hb : HasProj W b) (f g : V3 k) :
    ∃ V, Build W 13 V ∧ ∀ t, (fun x => unpack (H (a x) (b x)) (t,f,g)) ∈ V := by
  let h (t : Bool) := triple_mul (ha (true,t,f)) (hb (false,t,g))
  obtain ⟨_,p,hp,hp'⟩ := h false
  obtain ⟨_,q,hq,hq'⟩ := h true
  have r := (p.union q).xor (Or.inl hp) (Or.inr hq')
  have u := r.xor (Or.inr (Or.inl hp')) (Or.inr (Or.inr hq))
  have v := u.xor (Or.inl rfl) (Or.inr (Or.inr (Or.inr hq')))
  refine ⟨_,v,?_⟩
  have e : ∀ a b : F4, basisBit true * b + basisBit false * a =
      (⟨a.re+b.im,a.im+b.re+b.im⟩ : F4) := by
    rintro ⟨a,b⟩ ⟨c,d⟩; revert a b c d; decide +kernel
  intro t
  cases t
  · refine Or.inr (Or.inr (Or.inl ?_))
    funext x; simp only [unpack,half_product,Fintype.sum_bool,e]; rfl
  refine Or.inl ?_
  funext x; simp only [unpack,half_product,Fintype.sum_bool,e]; rfl

theorem cross_cost (ha : HasProj W a) (hb : HasProj W b) :
    ∃ V, Build W (13*(3^k)^2) V ∧ HasImage V (fun x => H (a x) (b x)) := by
  obtain ⟨_,p,hp⟩ := batch_build (fun i : Site k => fun V =>
    ∀ t, (fun x => unpack (H (a x) (b x)) (t,i)) ∈ V)
    (fun _ _ _ h hh t => h (hh t)) (fun i => cross_site ha hb i.1 i.2)
  rw [Fintype.card_prod,v3_card,← sq,Nat.mul_comm] at p
  exact ⟨_,p,fun i => hp i.2 i.1⟩

theorem extend_proj (h : W ⊆ V) (ha : HasProj W a) : HasProj V a :=
  fun i => ⟨h (ha i).1,h (ha i).2.1,h (ha i).2.2⟩

def Plant (k n : ℕ) (W : Pool (Bits k)) :=
  Build (Input k) n W ∧ HasMargins W id ∧ HasProj W id ∧ HasImage W S

theorem direct_plant (k : ℕ) : ∃ W, Plant k (25*(3^k)^2) W := by
  obtain ⟨_,p,hp,h⟩ := project_all (input_bits (k := k)) (Or.inl rfl)
  obtain ⟨_,q,hq⟩ := cross_cost h h
  exact ⟨_,(p.thenAdd q).pad (by omega),fun i => q.le (hp i),extend_proj q.le h,hq⟩

theorem error_cost (ha : HasBits W a) (hm : HasMargins W a) :
    ∃ V, Build W (10*(3^k)^2) V ∧ HasBits V (fun x => E (a x)) := by
  rw [show 10*(3^k)^2 = Fintype.card (Slot k)*5 by rw [slots]; omega]
  apply batch_build (fun i V => (fun x => E (a x) i) ∈ V) (fun _ _ _ h e => h e)
  rintro ⟨t,i,j⟩
  have hx := ha (t,i,j)
  have hr := hm (true,t,i)
  have hc := hm (false,t,j)
  have r := Build.xor .start hr hx
  have c := Build.xor .start hc hx
  have u := r.mul (Or.inl rfl) (r.le hc)
  have v := c.mul (c.le hx) (Or.inl rfl)
  refine ⟨_,(u.union v).xor (Or.inl (Or.inl rfl)) (Or.inr (Or.inl rfl)),Or.inl ?_⟩
  funext x
  rw [error_formula,Pi.add_apply,outerBits]
  exact (show ∀ a b c : ZMod 2, a*b+c=(a+c)*b+c*(b+c) by decide) _ _ _

def Solver (k r n : ℕ) := ∃ V y, Build (Input k) n V ∧ HasImage V y ∧
    ∀ x, (nz x).card ≤ r → y x = L x

/-- The last gates XOR the correction into the literal plant outputs. -/
def Corrects (W : Pool (Bits k)) (r n : ℕ) :=
  ∃ V d, Build W n V ∧ HasImage V d ∧ HasImage V (fun x => S x + d x) ∧
    (∀ x, (nz x).card ≤ r → S x + d x = L x) ∧
    ∀ x, (nz x).card ≤ min r 1 → d x = 0

private theorem small_correct (x : Bits k) (hx : (nz x).card ≤ 1) : S x = L x := by
  obtain ⟨he,hl⟩ := pack_active x
  have hh := hl.trans_le hx
  have h : pairs (active x) = 0 := by
    generalize active x = l at *
    match l with
    | [] => rfl
    | [_] => simp [pairs]
    | _::_::_ => simp at hh
  simpa only [he,h,add_zero] using cross_terms (active x)

theorem finish_plant {W V : Pool (Bits k)} {d : Bits k → Image k} {r : ℕ}
    (hs : HasImage W S) (p : Build W n V) (hd : HasImage V d)
    (h : ∀ x, (nz x).card ≤ r → S x + d x = L x) (hl : n+2*(3^k)^2 ≤ m) :
    Corrects W r m := by
  obtain ⟨_,q,hq⟩ := add_image (a := S) (fun i => p.le (hs i)) hd
  refine ⟨_,d,(p.thenAdd q).pad hl,fun i => q.le (hd i),hq,h,?_⟩
  intro x hx
  apply add_left_cancel (a := S x)
  rw [h x (le_min_iff.mp hx).1,small_correct x (le_min_iff.mp hx).2,add_zero]

theorem conditional_repair {W : Pool (Bits k)} {r : ℕ} (p : Plant k n W)
    (h : Solver k (min (2*(3^k)^2) (r*(r-1))) m) :
    Corrects W r (12*(3^k)^2+m) := by
  obtain ⟨_,y,q,hy,he⟩ := h
  obtain ⟨V,v,hv⟩ := error_cost (a := id) (fun i => p.1.le (input_bits i)) p.2.1
  have hi : ∀ a ∈ Input k, a ∘ E ∈ V := by
    rintro _ (rfl|rfl|⟨i,rfl⟩)
    · exact v.le (p.1.le (Or.inl rfl))
    · exact v.le (p.1.le (Or.inr (Or.inl rfl)))
    exact hv i
  obtain ⟨_,u,hu⟩ := q.replayOn E hi
  refine finish_plant (d := y ∘ E) p.2.2.2 (v.thenAdd u) (fun i => hu _ (hy i)) ?_ (by omega)
  intro x hx
  rw [Function.comp_apply,he _ (error_support x hx),spatial_repair]

theorem cross_finish {W V : Pool (Bits k)} {r : ℕ} {a b : Bits k → Bits k}
    (hs : HasImage W S) (p : Build W n V) (ha : HasProj V a) (hb : HasProj V b)
    (h : ∀ x, (nz x).card ≤ r → S x + beta (a x) (b x) = L x)
    (hl : n+30*(3^k)^2 ≤ m) : Corrects W r m := by
  obtain ⟨_,u,hu⟩ := cross_cost ha hb
  obtain ⟨_,v,hv⟩ := cross_cost hb ha
  obtain ⟨_,w,hw⟩ := add_image (a := fun x => H (a x) (b x)) (b := fun x => H (b x) (a x))
    (W := _ ∪ _) (fun i => Or.inl (hu i)) (fun i => Or.inr (hv i))
  exact finish_plant hs (p.thenAdd ((u.union v).thenAdd w)) hw h (by omega)

end RhoFloor.Track91
