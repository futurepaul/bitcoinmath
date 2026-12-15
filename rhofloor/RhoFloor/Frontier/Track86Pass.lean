module

public import RhoFloor.Frontier.Track86Round

@[expose] public section
namespace RhoFloor.Track86
open Matrix Finset Track73
open scoped Matrix
noncomputable section

variable {ι J X : Type} [Fintype ι] [DecidableEq ι] [DecidableEq J]
  (B E : J → Mat ι) (w : Rate) (P : ℚ)

def sweep : List J → Mat ι → (J → Bool) × ℚ × Mat ι
  | [], S => (fun _ => false, 0, S)
  | i :: l, S =>
    let q := (S⁻¹ * B i).trace
    let R := S + roundUp P q • B i
    let b := pick (l.map B).sum R (E i)
    let t := sweep l (R - sign b • E i)
    (Function.update t.1 i b, q + t.2.1, t.2.2)

def Valid (w : Rate) (B E : Mat ι) (v : Vec ι) (b : Bool) :=
  Envelope w (v ⬝ᵥ B *ᵥ v) (sign b * (v ⬝ᵥ E *ᵥ v))

def Charge (w : Rate) (P : ℚ) (B E : Mat ι) (v : Vec ι) (b : Bool) :=
  ∀ q : ℚ, 0 ≤ q → q ≤ P →
    (w.u + roundUp P q)*(v ⬝ᵥ B *ᵥ v) - sign b * (v ⬝ᵥ E *ᵥ v) ≤ w.m*q - w.h

theorem sweep_bound (fee : J → ℚ) (hb : ∀ i, Major (B i) (E i)) (l : List J)
    (hl : l.Nodup) (S : Mat ι) (hs : S.PosDef) (hp : phi (l.map B).sum S ≤ P) :
    let t := sweep B E P l S
    t.2.2.PosDef ∧ t.2.1 ≤ phi (l.map B).sum S ∧
      ∀ v, (∀ i ∈ l, Charge ⟨w.u,w.m,fee i⟩ P (B i) (E i) v (t.1 i)) →
      v ⬝ᵥ t.2.2 *ᵥ v ≤ v ⬝ᵥ S *ᵥ v - w.u * (v ⬝ᵥ (l.map B).sum *ᵥ v) +
        w.m * t.2.1 - (l.map fee).sum := by
  induction l generalizing S with
  | nil => simp [sweep,hs,phi]
  | cons i l ih =>
    let D := (l.map B).sum
    let q := (S⁻¹ * B i).trace
    let R := S + roundUp P q • B i
    let b := pick D R (E i)
    let H := R - sign b • E i
    let t := sweep B E P l H
    have hd : D.PosSemidef := by
      suffices ∀ k : List J, (k.map B).sum.PosSemidef from this l
      intro k
      induction k with
      | nil => exact .zero
      | cons a k h => exact (hb a).psd.add h
    have hq : 0 ≤ q := weighted_nonneg hs.inv.posSemidef (qnn (hb i).psd)
    have he : phi (B i+D) S = q + phi D S := by
      rw [phi,add_mul,trace_add,trace_mul_comm]; rfl
    change phi (B i+D) S ≤ P at hp
    have hq' : q ≤ P := by
      rw [he] at hp
      exact (le_add_of_nonneg_right (weighted_nonneg hd (qnn hs.inv.posSemidef))).trans hp
    obtain ⟨hc,hc',hk,_⟩ := rounded hq hq'
    have hh : H.PosDef ∧ phi D H ≤ phi (B i+D) S - q := direct_drop hs (hb i) hd hc hc' hk
    obtain ⟨ht,ht',hv⟩ := ih (List.nodup_cons.mp hl).2 H hh.1 (hh.2.trans (by linarith only [hp,hq]))
    change t.2.2.PosDef ∧ q + t.2.1 ≤ phi (B i+D) S ∧ _
    refine ⟨ht,add_le_of_le_sub_left (ht'.trans hh.2),fun v h => ?_⟩
    change ∀ j ∈ i::l, Charge ⟨w.u,w.m,fee j⟩ P (B j) (E j) v (Function.update t.1 i b j) at h
    have hi := h i List.mem_cons_self
    rw [Function.update_self] at hi
    specialize hv v (by
      intro j hj
      by_cases hji : j = i
      · subst j
        exact False.elim ((List.nodup_cons.mp hl).1 hj)
      simpa only [Function.update_of_ne hji] using h j (List.mem_cons_of_mem _ hj))
    change v ⬝ᵥ t.2.2 *ᵥ v ≤ v ⬝ᵥ S *ᵥ v - w.u * (v ⬝ᵥ (B i+D) *ᵥ v) +
      w.m * (q+t.2.1) - (fee i + (l.map fee).sum)
    apply hv.trans
    simp only [H,R,sub_mulVec,add_mulVec,smul_mulVec,dotProduct_sub,dotProduct_add,
      dotProduct_smul,smul_eq_mul]
    dsimp only [D] at *
    specialize hi q hq hq'
    dsimp only at hi
    linarith only [hi]

variable [Fintype J]

theorem aggregate_pass (fee : X → J → ℚ) (credit : ℚ)
    (charge : ∀ x, credit ≤ ∑ i, fee x i)
    (hb : ∀ i, Major (B i) (E i)) (l : List J) (hl : l.Nodup)
    (hall : ∀ i, i ∈ l) (hu : 0 < w.u) (hm : 0 ≤ w.m)
    (hn : w.m * (Fintype.card ι / w.u) < credit)
    (v : X → Vec ι) (hv : ∀ x, v x ⬝ᵥ v x = Fintype.card ι)
    (G : X → J → Bool → Prop)
    (hg : ∀ x i b, G x i b → Charge ⟨w.u,w.m,fee x i⟩ (Fintype.card ι/w.u) (B i) (E i) (v x) b) :
    let d := (Fintype.card ι : ℚ)
    let A := (l.map B).sum
    let ε := (credit - w.m*(d/w.u)) / (w.u*(d+1))
    let t := sweep B E (d/w.u) l (w.u • (ε • (1 : Mat ι) + A))
    t.2.1 ≤ d/w.u ∧ ∀ x, ¬∀ i, G x i (t.1 i) := by
  intro d A ε t
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hε : 0 < ε := div_pos (sub_pos.mpr hn) (by positivity)
  have ha : A.PosSemidef := by
    suffices ∀ k : List J, (k.map B).sum.PosSemidef from this l
    intro k
    induction k with
    | nil => exact .zero
    | cons a k h => exact (hb a).psd.add h
  let D := ε • (1 : Mat ι) + A
  have hD : D.PosDef := (PosDef.one.smul hε).add_posSemidef ha
  have hp : phi A (w.u • D) ≤ d/w.u := by
    have h := start_phi hD hu
    have hx := weighted_nonneg ((PosSemidef.one (n := ι) (R := ℚ)).smul hε.le)
      (qnn (hD.smul hu).inv.posSemidef)
    change phi A _ ≤ Fintype.card ι / w.u
    rw [← h]
    unfold phi
    conv_rhs => arg 1; lhs; unfold D
    rw [add_mul,trace_add]
    exact le_add_of_nonneg_left hx
  have step := fun f => sweep_bound B E w _ f hb l hl _ (hD.smul hu) hp
  refine ⟨(step (fun _ => 0)).2.1.trans hp,fun x hx => ?_⟩
  obtain ⟨ht,hq,hv'⟩ := step (fee x)
  have h := (qnn ht.posSemidef (v x)).trans (hv' (v x) (fun i _ => hg x i _ (hx i)))
  rw [← List.sum_toFinset (fee x) hl,show l.toFinset = univ by ext; simp [hall]] at h
  have he : ε * (w.u*(d+1)) = credit - w.m*(d/w.u) := by
    unfold ε; field_simp
  simp only [D, A, smul_mulVec, add_mulVec, one_mulVec, dotProduct_smul, dotProduct_add,
    smul_eq_mul,hv] at h
  dsimp only [d] at *
  linarith only [h, he, charge x, mul_pos hε hu, mul_le_mul_of_nonneg_left (hq.trans hp) hm]

theorem one_pass (hb : ∀ i, Major (B i) (E i)) (l : List J) (hl : l.Nodup)
    (hall : ∀ i, i ∈ l) (hu : 0 < w.u) (hm : 0 ≤ w.m)
    (hn : w.m * (Fintype.card ι / w.u) < Fintype.card J * w.h)
    (v : X → Vec ι) (hv : ∀ x, v x ⬝ᵥ v x = Fintype.card ι)
    (G : X → J → Bool → Prop)
    (hg : ∀ x i b, G x i b → Valid w (B i) (E i) (v x) b) :
    let d := (Fintype.card ι : ℚ)
    let A := (l.map B).sum
    let ε := (Fintype.card J*w.h - w.m*(d/w.u)) / (w.u*(d+1))
    let t := sweep B E (d/w.u) l (w.u • (ε • (1 : Mat ι) + A))
    t.2.1 ≤ d/w.u ∧ ∀ x, ¬∀ i, G x i (t.1 i) := by
  exact aggregate_pass B E w (fun _ _ => w.h) (Fintype.card J*w.h)
    (by simp) hb l hl hall hu hm hn v hv G (fun x i b h => hg x i b h _)

omit [DecidableEq J] in
theorem blocks (hb : ∀ i, Major (B i) (E i)) (hu : 0 < w.u) (hm : 0 ≤ w.m)
    (hn : w.m * (Fintype.card ι / w.u) < Fintype.card J * w.h)
    (v : X → Vec ι) (hv : ∀ x, v x ⬝ᵥ v x = Fintype.card ι)
    (G : X → J → Bool → Prop)
    (hg : ∀ x i b, G x i b → Valid w (B i) (E i) (v x) b) :
    ∃ y : J → Bool, ∀ x, ¬∀ i, G x i (y i) := by
  classical
  exact ⟨_,(one_pass B E w hb univ.toList (nodup_toList _) (by simp) hu hm hn v hv G hg).2⟩

/-- Given the initial total, the step reads only the current block and its state. -/
def stream : List J → Mat ι → Mat ι → (J → Bool) × ℚ × Mat ι
  | [], _, S => (fun _ => false, 0, S)
  | i :: l, A, S =>
    let D := A - B i
    let q := (S⁻¹ * B i).trace
    let R := S + roundUp P q • B i
    let b := pick D R (E i)
    let t := stream l D (R - sign b • E i)
    (Function.update t.1 i b, q + t.2.1, t.2.2)

omit [Fintype J] in
theorem stream_eq (l : List J) (S : Mat ι) :
    stream B E P l (l.map B).sum S = sweep B E P l S := by
  induction l generalizing S with
  | nil => rfl
  | cons i s ih =>
    simp only [stream,List.map_cons,List.sum_cons,add_sub_cancel_left,ih,sweep]
