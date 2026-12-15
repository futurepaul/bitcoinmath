module

public import RhoFloor.Frontier.Track82Dirty
public import RhoFloor.Frontier.Track82Direct

@[expose] public section
noncomputable section
namespace RhoFloor.Track82
open Track67 Finset Module Submodule

open Track72
variable {X : Type} {S : Space X} {a b c : Word X}

def Slice (S : Space X) (a b c : Word X) :=
  a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ ∃ e : Cube 3 → X,
    (∀ f ∈ S, f ∘ e ∈ inputs 3) ∧
    ∀ x, a (e x) = x 0 ∧ b (e x) = x 1 ∧ c (e x) = x 2

theorem Slice.high (h : Slice S a b c) : a*b*c ∉ S^2 := by
  obtain ⟨_,_,_,e,he,hh⟩ := h
  intro hd
  have g : (a*b*c) ∘ e ∈ (inputs 3)^2 := by
    rw [sq] at hd ⊢
    refine Submodule.mul_induction_on (C := fun f => f ∘ e ∈ inputs 3 * inputs 3)
      hd (fun f hf g hg => mul_mem_mul (he f hf) (he g hg)) ?_
    exact fun _ _ => add_mem
  have z := low_sum g (by decide)
  rw [Fintype.sum_eq_single (1 : Cube 3)] at z
  · simp [(hh _).1,(hh _).2.1,(hh _).2.2] at z
  · intro x hx
    simp only [Function.comp_apply,Pi.mul_apply,(hh x).1,(hh x).2.1,(hh x).2.2]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    have h0 : x i = 0 := (bit _).resolve_right hi
    fin_cases i <;> simp at h0 <;> simp [h0]

private def delta (a b c x y z : B) :=
  (x+a)*(y+b)*(z+c)+x*y*z

private theorem triple (a b c : B) :
    delta a b c 0 0 0 + delta a b c 1 0 0 + delta a b c 0 1 0 + delta a b c 1 1 0 = 0 →
    delta a b c 0 0 0 + delta a b c 1 0 0 + delta a b c 0 0 1 + delta a b c 1 0 1 = 0 →
    delta a b c 0 0 0 + delta a b c 0 1 0 + delta a b c 0 0 1 + delta a b c 0 1 1 = 0 →
    a = 0 ∧ b = 0 ∧ c = 0 := by revert a b c; decide

theorem Slice.rigid (h : Slice S a b c) : Rigid S (a*b*c) := by
  obtain ⟨ha,hb,hc,e,he,hh⟩ := h
  intro σ hu hv
  have step (f : Word X) (hf : f ∈ S) : ∃ d : B, ∀ x, f (σ x) = f x+d := by
    obtain ⟨d,hd⟩ := mem_one.mp (hu _ hf)
    refine ⟨d,fun x => ?_⟩
    have h' : d = f (σ x)+f x := congrFun hd x
    rw [h',add_comm (f (σ x)),← add_assoc,twice,zero_add]
  obtain ⟨u,hu'⟩ := step a ha
  obtain ⟨v,hv'⟩ := step b hb
  obtain ⟨w,hw'⟩ := step c hc
  have hp (x y : Cube 3) := affine_parity (he _ hv) x y
  simp only [Function.comp_apply,diff_apply,Pi.mul_apply,hu',hv',hw',
    show ∀ x, a (e x) = x 0 from fun x => (hh x).1,
    show ∀ x, b (e x) = x 1 from fun x => (hh x).2.1,
    show ∀ x, c (e x) = x 2 from fun x => (hh x).2.2] at hp
  obtain ⟨rfl,rfl,rfl⟩ := triple u v w
    (by simpa [delta] using hp ![1,0,0] ![0,1,0])
    (by simpa [delta] using hp ![1,0,0] ![0,0,1])
    (by simpa [delta] using hp ![0,1,0] ![0,0,1])
  funext x; simp [diff_apply,hu',hv',hw']

variable {n s t : ℕ}

def flip3 (n : ℕ) (x : Cube (n+4)) : Cube (n+4) :=
  fun i => if i.val < 3 then x i else x i + x 0*x 1*x 2

theorem twice_flip (n : ℕ) : Function.Involutive (flip3 n) := by
  intro x; funext i
  have ha : (0:Fin (n+4)).val = 0 := rfl
  have hb : (1:Fin (n+4)).val = 1 := rfl
  have hc : (2:Fin (n+4)).val = 2 := rfl
  by_cases h : i.val < 3 <;> simp only [flip3,ha,hb,hc,h,↓reduceIte]
  norm_num [add_assoc]

def cubic (n : ℕ) : Equiv.Perm (Cube (n+4)) := (twice_flip n).toPerm

def borrowed (F : Cube n → Cube n) (s : ℕ) : Reg (Wires n s) (Cube n × Cube s) :=
  Sum.elim (fun i x => F x.1 i) (fun j x => x.2 j)

def Dirty (F : Cube n → Cube n) (s t : ℕ) := Reach (borrowed id s) (borrowed F s) t

def control (n s : ℕ) (i : Fin (n+4)) : Word (Cube (n+4) × Cube s) := fun x => x.1 i

theorem controls (n s : ℕ) :
    Slice (aff (borrowed (n := n+4) id s)) (control n s 0) (control n s 1) (control n s 2) := by
  let e (x : Cube 3) : Cube (n+4) × Cube s :=
    (fun i => if h : i.val < 3 then x ⟨i.val,h⟩ else 0,0)
  refine ⟨aff_mem (borrowed (n := n+4) id s) (.inl 0),aff_mem (borrowed (n := n+4) id s) (.inl 1),aff_mem (borrowed (n := n+4) id s) (.inl 2),e,?_,?_⟩
  · have h : (aff (borrowed (n := n+4) id s)).map (LinearMap.funLeft B B e) ≤ inputs 3 := by
      rw [map_aff]
      refine aff_le (aff_one _) ?_
      rintro (i|i)
      · by_cases hi : i.val < 3
        · simpa [e,borrowed,hi,Function.comp_def,coords] using!
            aff_mem (coords (id : Cube 3 → Cube 3)) ⟨i.val,hi⟩
        · simp [e,borrowed,hi,Function.comp_def]; exact zero_mem _
      · exact zero_mem _
    exact fun f hf => h ⟨f,hf,rfl⟩
  · intro x
    simp only [control,e,show (1:Fin (n+4)).val = 1 from rfl,
      show (2:Fin (n+4)).val = 2 from rfl,Fin.val_zero]
    exact ⟨rfl,rfl,rfl⟩

theorem endpoints (n s : ℕ) :
    let S := aff (borrowed (n := n+4) id s)
    let T := aff (borrowed (cubic n) s)
    T ≤ plus S (control n s 0*control n s 1*control n s 2) ∧ ¬T ≤ S^2 := by
  let S := aff (borrowed (n := n+4) id s)
  let c := control n s 0*control n s 1*control n s 2
  have hx (i) : control n s i ∈ S := aff_mem (borrowed (n := n+4) id s) (.inl i)
  constructor
  · refine aff_le ((aff_one _).trans le_sup_left) ?_
    rintro (i|j)
    · change (fun x : Cube (n+4) × Cube s => flip3 n x.1 i) ∈ plus S c
      by_cases h : i.val < 3
      · simp only [flip3,h,↓reduceIte]; exact mem_sup_left (hx i)
      · simp only [flip3,h,↓reduceIte]; exact add_mem (mem_sup_left (hx i)) (new_mem S c)
    · exact mem_sup_left (aff_mem (borrowed (n := n+4) id s) (.inr j))
  intro h
  have hg : control n s 3+c ∈ S^2 := h (aff_mem (borrowed (cubic n) s) (.inl 3))
  exact (controls n s).high (by
    simpa [← add_assoc,c] using add_mem (affine_quadratic (aff_one _) (hx 3)) hg)

theorem dirty_lower (h : Dirty (cubic n) s t) : 4 ≤ t := by
  obtain ⟨l,hl,W,⟨p⟩⟩ := h
  refine le_trans (dirty_four (aff_one _) (endpoints n s).1 (endpoints n s).2 ?_ ?_
    (controls n s).rigid (to_walk p)) hl
  · simp [Cube,Wires,Word,pow_add]
  · intro x y he
    exact Prod.ext (funext fun i => he _ (aff_mem (borrowed (n := n+4) id s) (.inl i)))
      (funext fun i => he _ (aff_mem (borrowed (n := n+4) id s) (.inr i)))

def auxiliary (F : Cube n → Cube n) (s : ℕ) (D : Finset (Fin s)) :
    Reg (Wires n s) (Cube n × Cube s) :=
  Sum.elim (fun i x => F x.1 i) (fun j x => if j ∈ D then x.2 j else 0)

def Mixed (F : Cube n → Cube n) (t : ℕ) :=
  ∃ s D, Reach (auxiliary id s D) (auxiliary F s D) t

theorem clean_iff_mixed (F : Equiv.Perm (Cube n)) :
    Tclean F ≤ t ↔ Mixed F t := by
  classical
  constructor
  · intro h
    obtain ⟨C,hc,ht⟩ := Tclean_spec F
    have p := C.trace
    rw [show C.result = _ from hc] at p
    obtain ⟨R,⟨r⟩⟩ := p.restrict (fun x : Cube n × Cube C.scratch => x.1)
    have he (G : Cube n → Cube n) : restrictReg (fun x : Cube n × Cube C.scratch => x.1)
        (clean (s := C.scratch) G) = auxiliary G C.scratch ∅ := by
      funext i x; cases i <;> simp [restrictReg,clean,auxiliary,coords]
    rw [he,he] at r
    exact ⟨_,_,_,ht.le.trans h,_,⟨r⟩⟩
  · rintro ⟨s,D,l,hl,W,⟨p⟩⟩
    obtain ⟨C,hc,ht,_⟩ := borrowed_mixed (fun j (x : Cube s) => if j ∈ D then x j else 0)
      0 (by simp) p
    exact (Nat.find_min' (clean_exists F) ⟨C,hc,rfl⟩).trans (ht.le.trans hl)

theorem hierarchy (F : Equiv.Perm (Cube n)) (t : ℕ) :
    (Tclean F ≤ t ↔ Mixed F t) ∧ ((∃ s, Dirty F s t) → Mixed F t) ∧
    (Dirty F 0 t → ∃ s, Dirty F s t) := by
  refine ⟨clean_iff_mixed F,?_,fun h => ⟨_,h⟩⟩
  rintro ⟨s,h⟩
  exact ⟨s,univ,by simpa [auxiliary] using! h⟩

theorem clean_lower (n : ℕ) : 3 ≤ Tclean (cubic n) := by
  obtain ⟨s,D,l,hl,W,⟨p⟩⟩ := (clean_iff_mixed (cubic n)).mp le_rfl
  obtain ⟨R,⟨r⟩⟩ := p.restrict (fun x : Cube (n+4) × Cube 0 => (x.1,0))
  have he (G : Cube (n+4) → Cube (n+4)) :
      aff (restrictReg (fun x : Cube (n+4) × Cube 0 => (x.1,0)) (auxiliary G s D)) =
      aff (borrowed G 0) := by
    apply le_antisymm (aff_le (aff_one _) _) (aff_le (aff_one _) _)
    · rintro (i|j)
      · exact aff_mem (borrowed G 0) (.inl i)
      simp [restrictReg,auxiliary,Function.comp_def]; exact zero_mem _
    · rintro (i|j)
      · exact aff_mem (restrictReg (fun x : Cube (n+4) × Cube 0 => (x.1,0)) (auxiliary G s D)) (.inl i)
      exact j.elim0
  have h := to_walk r
  rw [he,he] at h
  exact (clean_three (endpoints n 0).1 (aff_one _) (endpoints n 0).2 h).trans hl

end RhoFloor.Track82
