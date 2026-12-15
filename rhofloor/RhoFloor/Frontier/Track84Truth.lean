module

public import RhoFloor.Frontier.Track84Batch

@[expose] public section
noncomputable section
namespace RhoFloor.Track84
open RhoFloor.Track67 Finset Module Submodule

variable {n : ℕ} {X : Type} {S : Space X}


abbrev Spec (n : ℕ) := Option (Fin n) ⊕ Fin n ⊕ Fin n
abbrev Triangle (n : ℕ) := {p : Fin n × Fin n // p.1 ≤ p.2}

theorem triangle_size (n : ℕ) : Fintype.card (Triangle n) = (n+1).choose 2 := by
  let e : Triangle n ≃ (Σ i : Fin n, Fin (i.val+1)) :=
    ⟨fun p => ⟨p.val.2,⟨p.val.1.val,Nat.lt_succ_of_le p.property⟩⟩,
      fun p => ⟨(⟨p.2.val,by omega⟩,p.1),show p.2.val ≤ p.1.val by omega⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [Fintype.card_congr e,Fintype.card_sigma]
  simp only [Fintype.card_fin,Fin.sum_univ_eq_sum_range (fun i => i+1)]
  induction n with
  | zero => decide
  | succ n ih => rw [sum_range_succ,ih,Nat.choose_succ_succ (n+1) 1,Nat.choose_one_right,add_comm]

def innerBits (u x : Cube n) := ∑ i, x i * u i

def universal (z : Word (Spec n)) (x : Cube n) :=
  z (.inl none) + innerBits (fun i => z (.inl (some i))) x +
    innerBits (fun i => z (.inr (.inl i))) x * innerBits (fun i => z (.inr (.inr i))) x

def wedge (u v : Cube n) (i j : Fin n) := u i*v j+u j*v i

def polarEntry (i j : Fin n) (y : Word (Cube n)) :=
  y 0+y (Pi.single i 1+Pi.single j 1)+(y (Pi.single i 1)+y (Pi.single j 1))

@[simp] theorem inner_point (u : Cube n) (i : Fin n) : innerBits u (Pi.single i 1) = u i := by
  simp [innerBits,Pi.single_apply]

@[simp] theorem inner_origin (u : Cube n) : innerBits u 0 = 0 := by simp [innerBits]

theorem inner_add (u x y : Cube n) : innerBits u (x+y) = innerBits u x + innerBits u y := by
  simp [innerBits,add_mul,sum_add_distrib]

theorem polar_expand (z : Word (Spec n)) (i j : Fin n) :
    polarEntry i j (universal z) =
      wedge (fun i => z (.inr (.inl i))) (fun i => z (.inr (.inr i))) i j := by
  simp only [polarEntry,universal,inner_add,inner_origin,inner_point,zero_mul,add_zero,wedge]
  exact (show ∀ a b c d e f g : B,
    a+(a+(b+c)+(d+e)*(f+g))+(a+b+d*f+(a+c+e*g)) = d*g+e*f by decide) _ _ _ _ _ _ _

theorem symmetric_sum (a b : Fin n → Word X)
    (hd : ∀ i, a i*b i ∈ S) (hq : ∀ i j, a i*b j+a j*b i ∈ S) (s : Finset (Fin n)) :
    (∑ i ∈ s, a i)*(∑ i ∈ s, b i) ∈ S := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hc := sum_mem (t := s) (fun j _ => hq i j)
    rw [sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul] at hc
    rw [sum_insert hi,sum_insert hi,add_mul,mul_add,mul_add,← add_assoc,add_assoc (a i*b i)]
    exact add_mem (add_mem (hd i) hc) ih

theorem universal_upper (n : ℕ) : Computes (universal (n := n)) ((n+1).choose 2) := by
  let A (i : Fin n) := coords (id : Word (Spec n) → _) (.inr (.inl i))
  let B' (i : Fin n) := coords (id : Word (Spec n) → _) (.inr (.inr i))
  let U (a : Fin n → Word (Word (Spec n))) (p : Triangle n) :=
    if p.val.1 = p.val.2 then a p.val.1 else a p.val.1 + a p.val.2
  have hu {a} (h : ∀ i, a i ∈ vars (Spec n)) (p : Triangle n) : U a p ∈ vars (Spec n) := by
    unfold U; split; exact h _
    exact add_mem (h _) (h _)
  obtain ⟨P,hp,h⟩ := products (hu (a := A) (fun _ => aff_mem _ _))
    (hu (a := B') (fun _ => aff_mem _ _))
  rw [triangle_size] at hp
  have hd (i) : A i*B' i ∈ P := by simpa [U] using h ⟨(i,i),le_rfl⟩
  have hc (i j) (hij : i < j) : A i*B' j + A j*B' i ∈ P := by
    have hh : (A i+A j)*(B' i+B' j) ∈ P := by
      simpa [U,hij.ne] using h ⟨(i,j),hij.le⟩
    rw [show A i*B' j+A j*B' i = (A i+A j)*(B' i+B' j)+(A i*B' i+A j*B' j) by
      ext; exact (show ∀ a b c d : B, a*d+b*c = (a+b)*(c+d)+(a*c+b*d) by decide) _ _ _ _]
    exact add_mem hh (add_mem (hd i) (hd j))
  refine ⟨P,hp,aff_le ((aff_one _).trans hp.le) ?_⟩
  intro x
  let linPart := ∑ i, x i • coords (id : Word (Spec n) → _) (.inl (some i))
  have hl : linPart ∈ vars (Spec n) := sum_mem fun i _ => smul_mem _ _ (aff_mem _ _)
  have he : coords universal x = coords id (.inl none : Spec n) + linPart +
      (∑ i, x i • A i)*(∑ i, x i • B' i) := by
    ext z
    simp [coords,universal,innerBits,linPart,A,B',Finset.sum_apply]
  rw [he]
  apply add_mem (hp.le (add_mem (aff_mem _ _) hl))
  apply symmetric_sum
  · intro i; rcases bit (x i) with h|h <;> simp [h,hd]
  intro i j
  rcases bit (x i) with e|e <;> rcases bit (x j) with f|f <;> simp [e,f]
  rcases lt_trichotomy i j with hij|rfl|hji
  · exact hc i j hij
  · simp
  rw [add_comm]; exact hc j i hji

def writeUV (u v : Cube n) : Word (Spec n) := Sum.elim 0 (Sum.elim u v)

def readPair (p : Triangle n) (z : Word (Spec n)) :=
  if p.val.1 = p.val.2 then universal z (Pi.single p.val.1 1)
  else polarEntry p.val.1 p.val.2 (universal z)

theorem read_at (p : Triangle n) (u v : Cube n) :
    readPair p (writeUV u v) = if p.val.1 = p.val.2 then u p.val.1*v p.val.1
      else wedge u v p.val.1 p.val.2 := by
  rw [readPair,polar_expand]
  simp [universal,writeUV,inner_point]

theorem read_triangle (p q : Triangle n) :
    readPair p (writeUV (Pi.single q.val.1 1) (Pi.single q.val.2 1)) =
      if q = p then 1 else 0 := by
  obtain ⟨⟨i,j⟩,hij⟩ := p
  obtain ⟨⟨k,l⟩,hkl⟩ := q
  change i ≤ j at hij
  change k ≤ l at hkl
  rw [read_at]
  simp only [wedge,Pi.single_apply,Subtype.mk.injEq,Prod.mk.injEq]
  split_ifs <;> first | rfl | omega

theorem universal_exact (hn : 2 ≤ n) : Exact (universal (n := n)) ((n+1).choose 2) := by
  refine ⟨universal_upper _,?_⟩
  rintro k ⟨P,hp,h⟩
  let i : Fin n := ⟨0,by omega⟩
  have : Nonempty (Triangle n) := ⟨⟨(i,i),le_rfl⟩⟩
  let a (p : Triangle n) : Cube n := Pi.single p.val.1 1
  let b (p : Triangle n) : Cube n := Pi.single p.val.2 1
  rw [← triangle_size]
  apply rectangles hp (fun _ => writeUV 0 0) (fun p => writeUV (a p) (b p))
    (fun p => writeUV (a p) 0) (fun p => writeUV 0 (b p))
  · intro p
    ext (j|j|j) <;> simp [writeUV]
  intro p
  have hf (x) := h (aff_mem (coords universal) x)
  refine ⟨readPair p,?_,fun q => ?_⟩
  · unfold readPair; split
    · exact hf _
    exact add_mem (add_mem (hf _) (hf _)) (add_mem (hf _) (hf _))
  rw [read_triangle]
  simp [read_at,wedge]

end RhoFloor.Track84
