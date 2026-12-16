module
public import RhoFloor.Frontier.Track104Cover

@[expose] public section
noncomputable section
namespace RhoFloor.Track104
open Finset Module
open scoped Classical

-- A chain has n guesses. Port zero is already available.
def scan {n : ℕ} (bias : Bit) (f z : Bits n) : Bits n :=
  fun i => checkGate false ((Fin.cons bias z : Bits (n+1)) i.castSucc) (f i) (z i)

def lastBit {n : ℕ} (bias : Bit) (z : Bits n) := (Fin.cons bias z : Bits (n+1)) (Fin.last n)

theorem scan_exact {n : ℕ} (b : Bit) (f e : Bits n) :
    ∃! z, scan b f z = e := by
  obtain ⟨w,⟨h,g,_⟩,_⟩ := affine_chain n f e b
  let z : Bits n := fun i => w i.succ
  have t : (Fin.cons b z : Bits (n+1)) = w := by
    funext i
    cases i using Fin.cases <;> simp [z,h]
  have eq : scan b f z = e := by funext i; rw [scan,t]; exact g i
  refine ⟨z,eq,?_⟩
  intro y hy
  have q : (Fin.cons b y : Bits (n+1)) = w := by
    funext i
    induction i using Fin.induction with
    | zero => exact h.symm
    | succ i ih =>
      have r := congrFun hy i
      rw [scan,ih] at r
      simpa [checkGate] using r.trans (g i).symm
  exact funext fun i => by simpa using congrFun q i.succ

theorem scan_value {n : ℕ} (b : Bit) (f z : Bits n) :
    lastBit b z = b + ∑ i, f i + ∑ i, scan b f z i := by
  obtain ⟨w,⟨h,g,u⟩,_⟩ := affine_chain n f (scan b f z) b
  let y : Bits n := fun i => w i.succ
  have t : (Fin.cons b y : Bits (n+1)) = w := by
    funext i
    cases i using Fin.cases <;> simp [y,h]
  have eq : scan b f y = scan b f z := by funext i; rw [scan,t]; exact g i
  have a := (scan_exact b f (scan b f z)).unique eq rfl
  rw [a] at t
  rw [lastBit,t,u]

theorem wire_linear {n : ℕ} (L : Dual Bit (Bits n)) (b : Bit) (x e : Bits n) :
    ∃ z, scan b (fun i => x i * L (Pi.single i 1)) z = e ∧
      lastBit b z = b + L x + ∑ i, e i := by
  let f := fun i => x i * L (Pi.single i 1)
  obtain ⟨z,h,_⟩ := scan_exact b f e
  have t : (∑ i, x i • (Pi.single i 1 : Bits n)) = x := by ext; simp [Pi.single_apply]
  have r : ∑ i, f i = L x := by simpa [f] using congrArg L t
  exact ⟨z,h,by rw [scan_value b f,h,r]⟩

abbrev Post := Bits 9 × Bits 9

def leftWires (c mask : Byte) (v : Bit) : Bits 9 :=
  Fin.cons v (fun i => if mask i = 0 then 0 else c i)

def checks (c mask : Byte) (v p : Bit) (z : Post) : Post :=
  (fun i => checkGate true (leftWires c mask v i) v (z.1 i),scan p z.1 z.2)

def offset : Post →ₗ[Bit] Bit :=
  { toFun := fun e => (∑ i, e.1 i) + ∑ i, e.2 i
    map_add' := by intros; simp [sum_add_distrib]; abel
    map_smul' := by intros; simp [mul_sum,mul_add] }

theorem product_surjective (c mask : Byte) (v p : Bit) : Function.Surjective (checks c mask v p) := by
  rintro ⟨a,b⟩
  let w := fun i => a i + leftWires c mask v i*v
  obtain ⟨z,h,_⟩ := scan_exact p w b
  exact ⟨(w,z),Prod.ext (by ext; simp [checks,w,checkGate]) h⟩

theorem post_value (c mask : Byte) (v p dp : Bit) (z : Post) :
    lastBit (p+dp) z.2 - (dp + offset (checks c mask v (p+dp) z)) =
      p + if dot c mask = 0 then v else 0 := by
  have e : ∑ i, leftWires c mask v i * v = v*v + ∑ i, mask i * (c i*v) := by
    rw [Fin.sum_univ_succ]
    simp only [leftWires,Fin.cons_zero,Fin.cons_succ]
    congr 1
    apply sum_congr rfl
    intro i _
    rcases (show ∀ w : Bit, w = 0 ∨ w = 1 by decide) (mask i) with h|h <;> simp [h]
  rw [scan_value (p+dp) z.1,← shared_product mask c v p dp 0]
  simp only [offset,checks,LinearMap.coe_mk,AddHom.coe_mk,checkGate,ite_true,sum_sub_distrib,e]
  abel

variable {I U W : Type} [Fintype I] [AddCommGroup U] [Module Bit U] [Fintype U]
    [AddCommGroup W] [Module Bit W]

def readout (P : Table I) (z : Row I → Fin 8 → Post) : Table I :=
  fun x i => lastBit (P x i) (z x i).2

def translation (dp : Table I) (e : Row I → Fin 8 → Post) : Table I :=
  fun x i => dp x i + offset (e x i)

omit [Fintype I] in
theorem translation_linear (e f : Row I → Fin 8 → Post) (p q : Table I) (a : Bit) :
    translation (p+q) (e+f) = translation p e + translation q f ∧
    translation (a • p) (a • e) = a • translation p e := by
  constructor <;> funext x i <;> simp [translation,mul_add]; abel

theorem compiled_cover {ρ : ℕ} (size : Fintype.card I = 32*ρ)
    (C : U →ₗ[Bit] (I → Byte)) (sel : Fill C (2*ρ))
    (V : W →ₗ[Bit] Table I) (pay : Fill V (5376*ρ))
    (shift : I → Byte) (off dp P y : Table I) (e : Row I → Fin 8 → Post)
    (near : distance (y + translation dp e) P < 2*ρ) :
    ∃ u w z, (∀ x : Row I, ∀ i, checks ((C u+shift) x.1) x.2
        ((V w+off) x i) ((P+dp) x i) (z x i) = e x i) ∧ readout (P+dp) z = y := by
  obtain ⟨u,w,h⟩ := all_syndromes C shift size sel V pay off _ _ _ near
  choose z hz using fun (x : Row I) i => product_surjective ((C u+shift) x.1) x.2
    ((V w+off) x i) ((P+dp) x i) (e x i)
  refine ⟨u,w,z,hz,?_⟩
  funext x i
  have q := post_value ((C u+shift) x.1) x.2 ((V w+off) x i) (P x i) (dp x i) (z x i)
  have a := congrFun (congrFun h x) i
  have he := hz x i
  change checks _ _ _ (P x i+dp x i) _ = _ at he
  rw [he] at q
  rw [Pi.sub_apply,Pi.sub_apply,raw,Pi.add_apply] at a
  change lastBit (P x i+dp x i) _ = _
  unfold translation at a
  rw [CharTwo.sub_eq_add] at a q
  split at q <;> simp_all only [ite_false,Pi.zero_apply,
    add_assoc,add_zero,ite_eq_left] <;> grind

theorem zero_checks_hole {H : ℕ} (P target : Table I) (c : I → Byte) (v : Table I)
    (far : H < distance target P) (bound : 128*(Fintype.card I + #{i | c i = 0}) ≤ H)
    (z : Row I → Fin 8 → Post)
    (clean : ∀ x : Row I, ∀ i, checks (c x.1) x.2 (v x i) (P x i) (z x i) = 0) :
    readout P z ≠ target := by
  have eq : readout P z = raw P c v := by
    funext x i
    have q := post_value (c x.1) x.2 (v x i) (P x i) 0 (z x i)
    simpa [clean,readout,raw,ite_apply] using q
  rw [eq]
  exact hole P target c v far bound

theorem check_degree {S : Type} [AddCommGroup S] (mul : Bool) (a b z : S → Bit)
    (ha : Degree 1 a) (hb : Degree 1 b) (hz : Degree 1 z) :
    Degree 2 (fun s => checkGate mul (a s) (b s) (z s)) := by
  unfold checkGate
  simp only [sub_eq_add_neg,CharTwo.neg_eq]
  apply degree_sum _ _ _ (raise_degree hz (by decide))
  cases mul
  · exact raise_degree (degree_sum _ _ _ ha hb) (by decide)
  · exact degree_product _ _ _ _ ha hb

end RhoFloor.Track104
