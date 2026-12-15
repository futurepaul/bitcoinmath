module
public import RhoFloor.Frontier.Track91Masks

@[expose] public section
noncomputable section
namespace RhoFloor.Track91
open RhoFloor.Frontier.Track52 Finset

variable {X Y I : Type} {k m n : ℕ}

/-- All signals are whole truth tables. Gates append a wire and retain the old wires. -/
abbrev Pool (X : Type) := Set (X → ZMod 2)
inductive Build (W : Pool X) : ℕ → Pool X → Prop
  | start : Build W 0 W
  | xor {n V a b} : Build W n V → a ∈ V → b ∈ V → Build W (n+1) (insert (a+b) V)
  | mul {n V a b} : Build W n V → a ∈ V → b ∈ V → Build W (n+1) (insert (a*b) V)
  | pad {n m V} : Build W n V → n ≤ m → Build W m V

variable {W U V : Pool X}

theorem Build.le (p : Build W n U) : W ⊆ U := by
  induction p with
  | start => exact Set.Subset.rfl
  | xor _ _ _ ih | mul _ _ _ ih => exact ih.trans (Set.subset_insert ..)
  | pad _ _ ih => exact ih

theorem Build.thenAdd (p : Build W n U) (q : Build U m V) : Build W (n+m) V := by
  induction q with
  | start => exact p
  | xor _ ha hb ih => exact ih.xor ha hb
  | mul _ ha hb ih => exact ih.mul ha hb
  | pad _ h ih => exact ih.pad (Nat.add_le_add_left h _)

theorem Build.union (p : Build W n U) (q : Build W m V) : Build W (n+m) (U ∪ V) := by
  induction q with
  | start => rwa [Set.union_eq_self_of_subset_right p.le]
  | xor _ ha hb ih =>
    rw [Set.union_insert]; exact ih.xor (Or.inr ha) (Or.inr hb)
  | mul _ ha hb ih =>
    rw [Set.union_insert]; exact ih.mul (Or.inr ha) (Or.inr hb)
  | pad _ h ih => exact ih.pad (Nat.add_le_add_left h _)

theorem Build.replayOn (p : Build W n V) (e : Y → X) {A : Pool Y}
    (h : ∀ a ∈ W, a ∘ e ∈ A) : ∃ C, Build A n C ∧ ∀ a ∈ V, a ∘ e ∈ C := by
  induction p with
  | start => exact ⟨_,.start,h⟩
  | xor _ ha hb ih =>
    obtain ⟨C,q,hc⟩ := ih
    refine ⟨_,q.xor (hc _ ha) (hc _ hb),?_⟩
    rintro _ (rfl|hp)
    · exact Or.inl rfl
    exact Or.inr (hc _ hp)
  | mul _ ha hb ih =>
    obtain ⟨C,q,hc⟩ := ih
    refine ⟨_,q.mul (hc _ ha) (hc _ hb),?_⟩
    rintro _ (rfl|hp)
    · exact Or.inl rfl
    exact Or.inr (hc _ hp)
  | pad _ h ih => obtain ⟨C,q,hc⟩ := ih; exact ⟨C,q.pad h,hc⟩

theorem batch_build [Fintype I] (Q : I → Pool X → Prop)
    (mono : ∀ i, ∀ A B, A ⊆ B → Q i A → Q i B)
    (h : ∀ i, ∃ V, Build W n V ∧ Q i V) :
    ∃ V, Build W (Fintype.card I*n) V ∧ ∀ i, Q i V := by
  classical
  suffices ∀ s : Finset I, ∃ V, Build W (s.card*n) V ∧ ∀ i ∈ s, Q i V by
    simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => rw [card_empty,zero_mul]; exact ⟨_,.start,by simp⟩
  | insert i s hi ih =>
    obtain ⟨U,p,hp⟩ := ih
    obtain ⟨V,q,hq⟩ := h i
    rw [card_insert_of_notMem hi,Nat.succ_mul]
    refine ⟨_,p.union q,?_⟩
    rw [forall_mem_insert]
    exact ⟨mono i _ _ Set.subset_union_right hq,fun j hj => mono j _ _ Set.subset_union_left (hp j hj)⟩

theorem xor_sum (hz : 0 ∈ W) (s : Finset I) (a : I → X → ZMod 2)
    (h : ∀ i, a i ∈ W) :
    ∃ V, Build W (s.card-1) V ∧ (fun x => ∑ i ∈ s, a i x) ∈ V := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [card_empty,Nat.zero_sub,sum_empty]; exact ⟨_,.start,hz⟩
  | insert i s hi ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨V,p,hp⟩ := ih
      have e := card_pos.mpr hs
      rw [card_insert_of_notMem hi,show s.card+1-1=s.card-1+1 by omega]
      simp only [sum_insert hi]
      exact ⟨_,p.xor (p.le (h i)) hp,Or.inl rfl⟩
    rw [not_nonempty_iff_eq_empty.mp hs]
    simp
    exact ⟨_,.start,h i⟩

def HasBits (W : Pool X) (a : X → Bits k) := ∀ p, (fun x => a x p) ∈ W
def HasImage (W : Pool X) (a : X → Image k) := HasBits W (fun x => unpack (a x))
def Input (k : ℕ) : Pool (Bits k) :=
  {a | a = 0 ∨ a = 1 ∨ ∃ p, a = fun x => x p}

theorem input_bits : HasBits (Input k) id := fun p => Or.inr (Or.inr ⟨p,rfl⟩)
theorem slots (k : ℕ) : Fintype.card (Slot k) = 2*(3^k)^2 := by simp [Slot,Site,sq]

theorem add_image {a b : X → Image k} (ha : HasImage W a) (hb : HasImage W b) :
    ∃ V, Build W (2*(3^k)^2) V ∧ HasImage V (fun x => a x + b x) := by
  rw [← slots,← Nat.mul_one (Fintype.card (Slot k))]
  apply batch_build (fun p V => (fun x => unpack (a x + b x) p) ∈ V)
    (fun _ _ _ h e => h e)
  intro p
  refine ⟨_,Build.xor .start (ha p) (hb p),Or.inl ?_⟩
  funext x
  cases p with
  | mk t q => cases t <;> rfl

def marg (a : Bits k) (p : Bool × Bool × V3 k) :=
  if p.1 then rows a p.2.1 p.2.2 else cols a p.2.1 p.2.2

def HasMargins (W : Pool X) (a : X → Bits k) :=
  ∀ p, (fun x => marg (a x) p) ∈ W

theorem margins {a : X → Bits k} (ha : HasBits W a) (hz : 0 ∈ W) :
    ∃ V, Build W (4*3^k*(3^k-1)) V ∧ HasMargins V a := by
  rw [show 4*3^k = Fintype.card (Bool × Bool × V3 k) by simp; ring]
  apply batch_build (fun p V => (fun x => marg (a x) p) ∈ V) (fun _ _ _ h e => h e)
  rintro ⟨d,t,i⟩
  rw [← v3_card k,← card_univ]
  cases d
  · exact xor_sum hz _ (fun j x => a x (t,j,i)) (fun _ => ha _)
  exact xor_sum hz _ (fun j x => a x (t,i,j)) (fun _ => ha _)

def Triple (W : Pool X) (z : X → F4) :=
  (fun x => (z x).re) ∈ W ∧ (fun x => (z x).im) ∈ W ∧ (fun x => (z x).re+(z x).im) ∈ W

def projection (a : Bits k) (p : Bool × Bool × V3 k) :=
  halfFT (fun u => marg a (p.1,p.2.1,u)) p.2.2

def HasProj (W : Pool X) (a : X → Bits k) :=
  ∀ p, Triple W (fun x => projection (a x) p)

private theorem half_bit (v : X → V3 k → ZMod 2) (hz : 0 ∈ W)
    (hv : ∀ i, (fun x => v x i) ∈ W) (f : V3 k) (l : F4 →+ ZMod 2) :
    ∃ V, Build W (3^k-1) V ∧ (fun x => l (halfFT (v x) f)) ∈ V := by
  let a (i) (x) := l (phase 1 f i * embed (v x i))
  have h (i) : a i ∈ W := by
    have he (x) : a i x = l (phase 1 f i) * v x i := by
      unfold a
      generalize v x i = b
      rcases (show ∀ t : ZMod 2, t=0 ∨ t=1 by decide) b with rfl|rfl <;> simp
    rcases (show ∀ t : ZMod 2, t=0 ∨ t=1 by decide) (l (phase 1 f i)) with e|e
    · rw [show a i = 0 from funext fun x => by rw [he,e,zero_mul]; rfl]; exact hz
    rw [show a i = (fun x => v x i) from funext fun x => by rw [he,e,one_mul]]
    exact hv i
  obtain ⟨V,p,hp⟩ := xor_sum hz univ a h
  rw [card_univ,v3_card] at p
  exact ⟨_,p,by simp only [halfFT,map_sum]; exact hp⟩

theorem project_all {a : X → Bits k} (ha : HasBits W a) (hz : 0 ∈ W) :
    ∃ V, Build W (12*(3^k)^2) V ∧ HasMargins V a ∧ HasProj V a := by
  obtain ⟨U,q,hq⟩ := margins ha hz
  have hh (p : Bool × Bool × V3 k) : ∃ V, Build U (2*(3^k-1)+1) V ∧
      Triple V (fun x => projection (a x) p) := by
    let v (x : X) (i) := marg (a x) (p.1,p.2.1,i)
    have h (i) : (fun x => v x i) ∈ U := hq _
    obtain ⟨_,l,hl⟩ := half_bit v (q.le hz) h p.2.2 ⟨⟨QuadraticAlgebra.re,rfl⟩,fun _ _ => rfl⟩
    obtain ⟨_,r,hr⟩ := half_bit v (q.le hz) h p.2.2 ⟨⟨QuadraticAlgebra.im,rfl⟩,fun _ _ => rfl⟩
    rw [two_mul]
    exact ⟨_,(l.union r).xor (Or.inl hl) (Or.inr hr),
      Or.inr (Or.inl hl),Or.inr (Or.inr hr),Or.inl rfl⟩
  obtain ⟨V,p,hp⟩ := batch_build (fun i V => Triple V (fun x => projection (a x) i))
    (fun _ _ _ h r => ⟨h r.1,h r.2.1,h r.2.2⟩) hh
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,v3_card] at p
  refine ⟨_,(q.thenAdd p).pad ?_,fun i => p.le (hq i),hp⟩
  have e : 0 < 3^k := by positivity
  generalize 3^k = m at *
  cases m with
  | zero => omega
  | succ m => rw [Nat.add_sub_cancel]; nlinarith

end RhoFloor.Track91
