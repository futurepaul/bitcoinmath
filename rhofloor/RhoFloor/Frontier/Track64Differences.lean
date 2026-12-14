module

public import RhoFloor.Frontier.Track64Clean

@[expose] public section

namespace RhoFloor.Track64
noncomputable section
open Module Submodule Finset Equiv RhoFloor.Track58 RhoFloor.Track61

variable {V : Type} [AddCommGroup V] [Module Bit V]
variable {s d k j : ℕ} {f g : BoolFn V}

/-- A nonzero function must pay the full difference cost, even when k > d. -/
def Budget (f : BoolFn V) (d k : ℕ) :=
  f = 0 ∨ ∃ j, f ∈ RM V j ∧ j + k ≤ d

omit [Module Bit V] in
theorem Budget.low (h : Budget f d k) (hle : d ≤ j+k) : f ∈ RM V j := by
  rcases h with rfl|⟨i,hi,hh⟩
  · exact zero_mem _
  exact RM_mono (by omega) hi

omit [Module Bit V] in
theorem Budget.add (h : Budget f d k) (h' : Budget g d k) : Budget (f+g) d k := by
  by_cases he : f = 0
  · simpa [he]
  obtain ⟨i,_,hi⟩ := h.resolve_left he
  exact Or.inr ⟨d-k,add_mem (h.low (by omega)) (h'.low (by omega)),by omega⟩

omit [Module Bit V] in
theorem Budget.der (h : Budget f d k) (a : V) : Budget (diff a f) d (k+1) := by
  rcases h with rfl|⟨_|i,hi,hh⟩
  · exact Or.inl (map_zero _)
  · left
    funext x
    change f (x+a) - f x = 0
    exact sub_eq_zero.mpr ((hi Fin.elim0 (x+a)).trans (hi Fin.elim0 x).symm)
  exact Or.inr ⟨i,rm_succ.mp hi a,by omega⟩

def topAnnihilator (f : BoolFn V) (hf : f ∈ RM V (s+1)) : Submodule Bit V where
  carrier := {a | ∀ y : Fin s → V, cube s y (diff a f) 0 = 0}
  zero_mem' := by
    have he : diff 0 f = 0 := by ext; simp
    intro y; simp [he]
  add_mem' {a b} ha hb y := by rw [last_add hf,ha y,hb y,zero_add]
  smul_mem' c a ha y := by
    rcases bit_cases c with rfl|rfl
    · have he : diff 0 f = 0 := by ext; simp
      simp [he]
    simpa using ha y

theorem top_iff (hf : f ∈ RM V (s+1)) (a : V) :
    a ∈ topAnnihilator f hf ↔ Budget (diff a f) (s+1) 2 := by
  constructor
  · intro h
    cases s with
    | zero =>
      left
      funext x
      exact ((rm_succ.mp hf a) Fin.elim0 x).trans (h Fin.elim0)
    | succ s =>
      right
      refine ⟨s,?_,le_rfl⟩
      intro y x
      have he := h (Fin.cons x y)
      rw [cube_cons,cube_diff x,diff_apply,zero_add,sub_eq_zero] at he
      exact he
  rintro (he|⟨i,hi,hh⟩) y
  · simp [he]
  cases s with
  | zero => omega
  | succ s =>
    rw [cube_vanish (RM_mono (by omega : i ≤ s) hi) y]; rfl

omit [Module Bit V] in
private theorem diff_commute (a b : V) (f : BoolFn V) :
    diff a (diff b f) = diff b (diff a f) := by
  ext x; simp only [diff_apply,add_right_comm x a b]; abel

private theorem diff_twice (a : V) (f : BoolFn V) : diff a (diff a f) = 0 := by
  have ha : a+a=0 := by rw [← two_smul Bit,show (2:Bit) = 0 by decide,zero_smul]
  funext x
  simp [add_assoc,ha,sub_eq_add_neg,ZMod.neg_eq_self_mod_two,add_comm (f x)]

theorem top_codim [FiniteDimensional Bit V] (hf : f ∈ RM V (s+1)) (hs : f ∉ RM V s) :
    finrank Bit (topAnnihilator f hf) + (s+1) ≤ finrank Bit V := by
  induction s generalizing f with
  | zero =>
    have ht : topAnnihilator f hf < ⊤ := by
      apply lt_top_iff_ne_top.mpr
      intro he
      apply hs
      intro _ x
      have hx : x ∈ topAnnihilator f hf := he.symm ▸ mem_top
      simpa only [cube,LinearMap.id_apply,diff_apply,zero_add,sub_eq_zero] using hx Fin.elim0
    simpa using finrank_lt_finrank_of_lt ht
  | succ s ih =>
    rw [rm_succ] at hs
    obtain ⟨a,ha⟩ := not_forall.mp hs
    have hd := rm_succ.mp hf a
    have ht : topAnnihilator f hf < topAnnihilator _ hd := by
      apply lt_of_le_not_ge
      · intro b hb y
        rw [diff_commute,← cube_cons]
        exact hb _
      · intro h
        have hm : a ∈ topAnnihilator _ hd := by intro y; simp [diff_twice]
        exact ha (((top_iff hf a).mp (h hm)).low le_rfl)
    have hl := finrank_lt_finrank_of_lt ht
    have he := ih hd ha
    omega

def Weighted (U : Submodule Bit V) (f : BoolFn V) (d : ℕ) :=
  ∀ k (us : Fin k → V), (∀ i, us i ∈ U) → Budget (cube k us f) d (2*k)

def graph (q : BoolFn V) (x : V) := (x,q x)
def sectionAt (b : Bit) (x : V) := (x,b)

omit [Module Bit V] in
private theorem section_low {G : BoolFn (V × Bit)} (h : G ∈ RM _ j) (b : Bit) :
    G ∘ sectionAt b ∈ RM V j := by
  induction j generalizing G with
  | zero =>
    intro y x
    exact (h Fin.elim0 (sectionAt b x)).trans (h Fin.elim0 (sectionAt b 0)).symm
  | succ j ih =>
    rw [rm_succ]
    intro a
    rw [show diff a (G ∘ sectionAt b) = diff (a,0) G ∘ sectionAt b by ext; simp [sectionAt]]
    exact ih (rm_succ.mp h (a,0))

omit [Module Bit V] in
private theorem substitute {G : BoolFn (V × Bit)} {q : BoolFn V} (hq : q ∈ RM _ 2)
    (h : G ∈ RM _ j) (he : Budget (diff (0,1) G) j 2) :
    G ∘ graph q ∈ RM V j := by
  have hsplit : G ∘ graph q = G ∘ sectionAt 0 + q * (diff (0,1) G ∘ sectionAt 0) := by
    funext x
    rcases bit_cases (q x) with hx|hx <;> simp [graph,sectionAt,hx]
  rw [hsplit]
  refine add_mem (section_low h _) ?_
  rcases he with he|⟨r,hr,hh⟩
  · rw [he,show (0 : BoolFn (V × Bit)) ∘ sectionAt 0 = (0 : BoolFn V) from rfl,mul_zero]; exact zero_mem _
  exact RM_mono (by omega) (RM_mul hq (section_low hr _))

omit [Module Bit V] in
private theorem graph_low {G : BoolFn (V × Bit)} {q : BoolFn V} (hq : q ∈ RM _ 2)
    (h : Budget G d k) : Budget (G ∘ graph q) (d+1) k := by
  rcases h with rfl|⟨j,hj,hh⟩
  · exact Or.inl rfl
  refine Or.inr ⟨j+1,substitute hq (RM_mono (by omega) hj) ?_,by omega⟩
  rcases (Budget.der (d := j) (k := 0) (Or.inr ⟨_,hj,le_rfl⟩) (0,1)) with he|⟨r,hr,hh⟩
  · exact Or.inl he
  exact Or.inr ⟨_,hr,by omega⟩

omit [Module Bit V] in
private theorem section_cube (us : Fin k → V) (G : BoolFn (V × Bit)) (b : Bit) :
    cube k us (G ∘ sectionAt b) = cube k (fun i => (us i,0)) G ∘ sectionAt b := by
  induction k generalizing G with
  | zero => rfl
  | succ k ih =>
    have he (a : V) : diff a (G ∘ sectionAt b) = diff (a,0) G ∘ sectionAt b := by
      ext; simp [sectionAt]
    change cube k (Fin.tail us) (diff (us 0) _) = _
    rw [he,ih]; rfl
omit [Module Bit V] in

private theorem lift_cube (us : Fin k → V) (G : BoolFn (V × Bit)) (b : Fin k → Bit) :
    cube k (fun i => (us i,0)) (diff (0,1) G) =
    cube k (fun i => (us i,b i)) (diff (0,1) G) := by
  induction k generalizing G with
  | zero => rfl
  | succ k ih =>
    have he (a : V) (c : Bit) : diff (a,0) (diff (0,1) G) = diff (a,c) (diff (0,1) G) := by
      rcases bit_cases c with rfl|rfl
      · rfl
      ext ⟨x,t⟩
      rcases bit_cases t with rfl|rfl <;>
        simp [sub_eq_add_neg,ZMod.neg_eq_self_mod_two,show (1:Bit)+1=0 by decide] <;> abel
    change cube k _ (diff (us 0,0) _) = cube k _ (diff (us 0,b 0) _)
    rw [he _ (b 0),diff_commute (us 0,b 0)]
    exact ih (Fin.tail us) _ (Fin.tail b)

private theorem graph_weight {U : Submodule Bit (V × Bit)} {q : BoolFn V} {G : BoolFn (V × Bit)}
    (hq : q ∈ RM _ 2) (us : Fin k → V) (b : Fin k → Bit)
    (hu : ∀ i, (us i,b i) ∈ U) (hv : ∀ i x, q (x+us i) = q x)
    (h : ∀ m (v : Fin m → V × Bit), (∀ i, v i ∈ U) → Budget (cube m v G) d (2*m+j)) :
    Budget (cube k us (G ∘ graph q)) (d+1) (2*k+j) := by
  induction k generalizing G j with
  | zero => exact graph_low hq (h 0 Fin.elim0 (fun i => i.elim0))
  | succ k ih =>
    let a := (us 0,b 0)
    have hh := ih (j := 2+j) (G := diff a G) (Fin.tail us) (Fin.tail b)
      (fun i => hu i.succ) (fun i => hv i.succ) (fun m v hm => by
        rw [show 2*m+(2+j) = 2*(m+1)+j by omega,← cube_cons]
        exact h _ _ (by intro i; cases i using Fin.cases with
          | zero => exact hu 0
          | succ i => exact hm i))
    rw [show 2*(k+1)+j = 2*k+(2+j) by omega]
    change Budget (cube k (Fin.tail us) (diff (us 0) _)) _ _
    rcases bit_cases (b 0) with hb|hb
    · have he : diff (us 0) (G ∘ graph q) = diff a G ∘ graph q := by
        ext x; simp [a,graph,hv,hb]
      rw [he]; exact hh
    have he : diff (us 0) (G ∘ graph q) = diff a G ∘ graph q +
        (diff (0,1) G ∘ sectionAt 0) ∘ (fun x => x+us 0) := by
      ext x
      rcases bit_cases (q x) with hx|hx <;>
        simp [graph,a,hv,hb,sectionAt,hx,show (1:Bit)+1=0 by decide,
          sub_eq_add_neg,ZMod.neg_eq_self_mod_two] <;> abel_nf <;> simp [two_smul]
    rw [he,map_add]
    apply hh.add
    have shift (m : ℕ) (v : Fin m → V) (f : BoolFn V) :
        cube m v (f ∘ (fun x => x+us 0)) = cube m v f ∘ (fun x => x+us 0) := by
      induction m generalizing f with
      | zero => rfl
      | succ m ih =>
        have ht (a : V) : diff a (f ∘ (fun x => x+us 0)) = diff a f ∘ (fun x => x+us 0) := by
          ext x; simp [add_right_comm x a (us 0)]
        change cube m _ (diff (v 0) _) = _
        rw [ht,ih]; rfl
    rw [shift,section_cube,lift_cube _ _ (Fin.tail b),cube_diff]
    have hd := (h k (fun i => (us i.succ,b i.succ)) (fun i => hu i.succ)).der (0,1)
    rcases hd with hz|⟨r,hr,hd⟩
    · left; funext x; exact congrFun hz _
    right
    refine ⟨r,?_,by omega⟩
    intro y x
    rw [shift]
    exact (section_low hr 0 y (x+us 0)).trans (section_low hr 0 y (0+us 0)).symm

omit [Module Bit V] in
private theorem replace_first (l : List (Gate V)) (a : Gate V) (hl : Legal (l ++ [a])) :
    ∃ t : List (Gate (V × Bit)), Legal t ∧ t.length = l.length ∧
      ∀ f ∈ wires (l ++ [a]), ∃ G ∈ wires t, f = G ∘ graph (a.1*a.2) := by
  induction l with
  | nil =>
    refine ⟨[],trivial,rfl,?_⟩
    intro f hf
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sup.mp (show f ∈ RM V 1 ⊔ Bit ∙ (a.1*a.2) from hf)
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hy
    have hd : (fun z : V × Bit => z.2) ∈ RM _ 1 := by intro y z; simp [cube]
    exact ⟨_,add_mem (pullback_RM (AddMonoidHom.fst V Bit) hx) (smul_mem _ c hd),rfl⟩
  | cons g l ih =>
    obtain ⟨t,ht,he,hg⟩ := ih hl.1
    obtain ⟨u,hu,eu⟩ := hg _ hl.2.1
    obtain ⟨v,hv,ev⟩ := hg _ hl.2.2
    refine ⟨(u,v)::t,⟨ht,hu,hv⟩,by simp [he],?_⟩
    intro f hf
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sup.mp (show f ∈ wires (l++[a]) ⊔ Bit ∙ (g.1*g.2) from hf)
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hy
    obtain ⟨X,hX,rfl⟩ := hg _ hx
    rw [eu,ev]
    exact ⟨X + c • (u*v),add_mem (mem_sup_left hX)
      (mem_sup_right (smul_mem _ c (mem_span_singleton_self _))),rfl⟩

/- A weighted degree bound with j units already spent. -/
private def Spent (U : Submodule Bit V) (f : BoolFn V) (d j : ℕ) :=
  ∀ k (us : Fin k → V), (∀ i, us i ∈ U) → Budget (cube k us f) d (2*k+j)

variable {U : Submodule Bit V}

private theorem Spent.add (hf : Spent U f d j) (hg : Spent U g d j) :
    Spent U (f+g) d j := by
  intro k us hu
  rw [map_add]
  exact (hf k us hu).add (hg k us hu)

private theorem Spent.der (hf : Spent U f d j) (a : V) :
    Spent U (diff a f) d (j+1) := by
  intro k us hu
  rw [cube_diff,← add_assoc]
  exact (hf k us hu).der a

private theorem Spent.double (hf : Spent U f d j) {a : V} (ha : a ∈ U) :
    Spent U (diff a f) d (j+2) := by
  intro k us hu
  rw [← cube_cons,show 2*k+(j+2) = 2*(k+1)+j by omega]
  apply hf
  intro i
  cases i using Fin.cases with
  | zero => exact ha
  | succ i => exact hu i

private def moved (a : V) (f : BoolFn V) : BoolFn V := fun x => f (x+a)

private theorem Spent.move (hf : Spent U f d j) (a : V) :
    Spent U (moved a f) d j := by
  have shift (m : ℕ) (v : Fin m → V) (h : BoolFn V) :
      cube m v (moved a h) = moved a (cube m v h) := by
    induction m generalizing h with
    | zero => rfl
    | succ m ih =>
      change cube m _ (diff (v 0) _) = _
      rw [show diff (v 0) (moved a h) = moved a (diff (v 0) h) by
        ext x; simp [moved,add_right_comm x a],ih]
      rfl
  intro k us hu
  rw [shift]
  rcases hf k us hu with hz|⟨i,hi,hh⟩
  · left; rw [hz]; rfl
  refine Or.inr ⟨i,?_,hh⟩
  intro y x
  rw [shift]
  exact (hi y (x+a)).trans (hi y (0+a)).symm

private theorem Spent.affine (hf : Spent U f d (j+1)) (hg : g ∈ RM V 1)
    (hi : ∀ a ∈ U, ∀ x, g (x+a) = g x) : Spent U (g*f) d j := by
  intro k us hu
  have he : cube k us (g*f) = g*cube k us f := by
    clear hf
    induction k generalizing f with
    | zero => rfl
    | succ k ih =>
      change cube k _ (diff (us 0) _) = _
      rw [show diff (us 0) (g*f) = g*diff (us 0) f by
        ext; simp [hi _ (hu 0),mul_sub],ih (Fin.tail us) (fun i => hu i.succ)]
      rfl
  rw [he]
  rcases hf k us hu with hz|⟨i,h,h'⟩
  · left; rw [hz,mul_zero]
  exact Or.inr ⟨_,RM_mul hg h,by omega⟩

/- A weight-two direction is represented by ordinary second differences
modulo functions of strictly lower weighted degree. -/
private inductive Generated (U : Submodule Bit V) (f : BoolFn V) (d : ℕ) : BoolFn V → Prop
  | small {g : BoolFn V} : Spent U g d 3 → Generated U f d g
  | pair (a b : V) : Generated U f d (diff a (diff b f))
  | add {g h : BoolFn V} : Generated U f d g → Generated U f d h → Generated U f d (g+h)

private theorem Generated.improve (h : Generated U f d g) (us : Fin k → V)
    (hu : ∀ i, us i ∈ U) (hf : Budget (cube k us f) d (2*k+1)) :
    Budget (cube k us g) d (2*k+3) := by
  induction h with
  | small h => exact h _ _ hu
  | pair a b => rw [cube_diff,cube_diff]; exact ((hf.der b).der a)
  | add _ _ x y => rw [map_add]; exact x.add y

private def Represents (U : Submodule Bit V) (f : BoolFn V) (d : ℕ) :=
  ∀ a ∈ U, Generated U f d (diff a f)

private theorem improve_one (hr : Represents U f d) (a : V) (ha : a ∈ U)
    (hl : Budget (diff a f) d 3) (us : Fin k → V) (hu : ∀ i, us i ∈ U) :
    Budget (cube k us (diff a f)) d (2*k+3) := by
  induction k with
  | zero => exact hl
  | succ k ih =>
    have ht := ih (Fin.tail us) (fun i => hu i.succ)
    rw [← cube_cons,show 2*k+3 = 2*(k+1)+1 by omega] at ht
    have hh := (hr _ (hu 0)).improve _ (by
      intro i
      cases i using Fin.cases with
      | zero => exact ha
      | succ i => exact hu i.succ) ht
    rw [cube_cons,diff_commute a (us 0)] at hh
    exact hh

private structure LiftData (A : Submodule Bit (V × Bit)) (D : Submodule Bit V)
    (q : BoolFn V) : Prop where
  quad : q ∈ RM V 2
  lift : ∀ a ∈ D, ∃ b, (a,b) ∈ A
  inv : ∀ a ∈ D, ∀ x, q (x+a) = q x

variable {A : Submodule Bit (V × Bit)} {D : Submodule Bit V}
variable {q : BoolFn V} {G : BoolFn (V × Bit)}

private theorem LiftData.pull (h : LiftData A D q) (hg : Spent A G d j) :
    Spent D (G ∘ graph q) (d+1) j := by
  intro k us hu
  choose b hb using fun i => h.lift (us i) (hu i)
  exact graph_weight h.quad us b hb (fun i => h.inv _ (hu i)) hg

private def vertical (G : BoolFn (V × Bit)) := diff (0,1) G ∘ sectionAt 0

private theorem LiftData.vert (h : LiftData A D q) (hg : Spent A G d j) :
    Spent D (vertical G) (d+1) (j+2) := by
  intro k us hu
  choose b hb using fun i => h.lift (us i) (hu i)
  rw [vertical,section_cube,lift_cube _ _ b,cube_diff]
  rcases (hg k (fun i => (us i,b i)) hb).der (0,1) with hz|⟨i,hi,hh⟩
  · left; rw [hz]; rfl
  exact Or.inr ⟨i,section_low hi _,by omega⟩

omit [Module Bit V] in
private theorem vertical_move (a : V) (b : Bit) (G : BoolFn (V × Bit)) :
    vertical (diff (a,b) G) = diff a (vertical G) := by
  rw [vertical,diff_commute]
  funext x
  rcases bit_cases b with rfl|rfl <;>
    simp [vertical,sectionAt,show (1:Bit)+1=0 by decide,sub_eq_add_neg,ZMod.neg_eq_self_mod_two]
  abel

/- Changing the fresh bit adds a translated vertical difference. After
restriction to the graph, that error still costs two degrees. -/
private theorem LiftData.projected (h : LiftData A D q) (hg : Spent A G d j)
    (a : V × Bit) (ha : ∃ b, (a.1,b) ∈ A) :
    Spent D (diff a G ∘ graph q) (d+1) (j+2) := by
  obtain ⟨b,hb⟩ := ha
  have hp := h.pull (hg.double hb)
  by_cases he : a.2 = b
  · rwa [← he,Prod.mk.eta] at hp
  have eq : diff a G ∘ graph q = diff (a.1,b) G ∘ graph q + moved a.1 (vertical G) := by
    rcases a with ⟨x,y⟩
    change y ≠ b at he
    funext z
    rcases bit_cases y with rfl|rfl <;> rcases bit_cases b with rfl|rfl <;>
      rcases bit_cases (q z) with hz|hz <;>
      simp_all only [ne_eq,not_true_eq_false,Function.comp_apply,diff_apply,Pi.add_apply,
        moved,vertical,graph,sectionAt,Prod.mk_add_mk,add_zero,zero_add,
        show (1:Bit)+1=0 by decide,sub_eq_add_neg,ZMod.neg_eq_self_mod_two] <;>
      abel_nf <;> simp [two_smul]
  rw [eq]
  exact hp.add ((h.vert hg).move _)

private def Horizontal (A : Submodule Bit (V × Bit)) (q : BoolFn V) :=
  ∀ a : V × Bit, ∃ x : V, (∀ z, q (z+x) = q z) ∧ ∃ b, (a.1-x,b) ∈ A

/- Replace each ordinary direction by one fixing both controls. The
discarded direction projects from A, so in a pair it costs at least three
degrees together with the other ordinary difference. -/
private theorem LiftData.transfer (h : LiftData A D q) (hh : Horizontal A q)
    (hg : Spent A G d 0) {g : BoolFn (V × Bit)} (he : Generated A G d g) :
    Generated D (G ∘ graph q) (d+1) (g ∘ graph q) := by
  have adj (a : V × Bit) (x : V) (ha : ∃ b, (a.1-x,b) ∈ A)
      (g : BoolFn (V × Bit)) (hd : Spent A g d 1)
      (hr : Generated D (G ∘ graph q) (d+1) (diff (x,0) g ∘ graph q)) :
      Generated D (G ∘ graph q) (d+1) (diff a g ∘ graph q) := by
    have he' : diff a g = diff (x,0) g + diff (a-(x,0)) (moved (x,0) g) := by
      ext u; simp only [Pi.add_apply,diff_apply,moved,add_assoc,sub_add_cancel]; abel
    rw [he']
    exact hr.add (.small (h.projected (hd.move _) _ ha))
  induction he with
  | small h' => exact .small (h.pull h')
  | add _ _ i j => exact .add i j
  | pair a b =>
    obtain ⟨x,hx,ha⟩ := hh a
    obtain ⟨y,hy,hb⟩ := hh b
    apply adj a x ha _ (hg.der b)
    rw [diff_commute]
    apply adj b y hb _ (hg.der _)
    have hxy : diff (y,0) (diff (x,0) G) ∘ graph q = diff y (diff x (G ∘ graph q)) := by
      ext z; simp [graph,hx,hy]
    rw [hxy]
    exact .pair _ _

omit [Module Bit V] in
private theorem graph_der (x : V) (b : Bit) (G : BoolFn (V × Bit)) (q : BoolFn V) :
    diff x (G ∘ graph q) = diff (x,b) G ∘ graph q +
      (diff x q + fun _ => b) * moved x (vertical G) := by
  ext z
  rcases bit_cases b with rfl|rfl <;> rcases bit_cases (q z) with hz|hz <;>
    rcases bit_cases (q (z+x)) with hy|hy <;>
    simp [graph,moved,vertical,sectionAt,hz,hy,show (1:Bit)+1=0 by decide,
      sub_eq_add_neg,ZMod.neg_eq_self_mod_two] <;> abel_nf <;> simp [two_smul]

/- Lift directions x and y dual to the two controls. Differentiating the
graph identity along y recovers the vertical difference. The coefficient
of its translate is the affine function P whose y-difference is one. -/
private theorem LiftData.vertical_generated (h : LiftData A D q) (hg : Spent A G d 0)
    (x y : V) (b c : Bit) (hx : (x,b) ∈ A) (hy : (y,c) ∈ A)
    (he : ∀ z, diff x q (z+y) = diff x q z + 1) :
    Generated D (G ∘ graph q) (d+1) (vertical G) := by
  let P : BoolFn V := diff x q + fun _ => b
  have hP : P ∈ RM _ 1 := add_mem (rm_succ.mp h.quad x) (by intro a z; simp [cube])
  have hI (a : V) (ha : a ∈ D) (z : V) : P (z+a) = P z := by
    simp [P,add_right_comm z a x,h.inv _ ha]
  have h0 := h.vert hg
  have h1 := h.vert (hg.double hy)
  rw [vertical_move] at h1
  have h2 : Spent D (P * diff y (moved x (vertical G))) (d+1) 3 := by
    rw [show diff y (moved x (vertical G)) = moved x (diff y (vertical G)) by
      ext z; simp [moved,add_right_comm z x y]]
    exact (h1.move x).affine hP hI
  have eq : vertical G = diff y (diff x (G ∘ graph q)) +
      (diff y (diff (x,b) G ∘ graph q) + P * diff y (moved x (vertical G)) +
      diff (y+x) (vertical G)) := by
    rw [graph_der x b]
    change _ = diff y (_ + P * _) + _
    ext z
    have hp : P (z+y) = P z + 1 := by unfold P; simp only [Pi.add_apply,he]; abel
    simp only [Pi.add_apply,diff_apply,Pi.mul_apply,hp,moved,add_assoc,sub_eq_add_neg,
      ZMod.neg_eq_self_mod_two,add_mul,one_mul,mul_add]
    abel_nf
    simp [two_smul]
  rw [eq]
  exact .add (.pair _ _) (.small ((((h.pull (hg.double hx)).der y).add h2).add (h0.der _)))

private theorem LiftData.represent (h : LiftData A D q) (hh : Horizontal A q)
    (hg : Spent A G d 0) (hr : Represents A G d)
    (hv : Generated D (G ∘ graph q) (d+1) (vertical G)) :
    Represents D (G ∘ graph q) (d+1) := by
  intro x hx
  obtain ⟨b,hb⟩ := h.lift x hx
  have he := h.transfer hh hg (hr _ hb)
  rw [graph_der x b,show diff x q = 0 by ext; simp [h.inv _ hx],zero_add]
  rcases bit_cases b with rfl|rfl
  · rw [show (fun _ : V => (0:Bit)) = 0 from rfl,zero_mul,add_zero]
    exact he
  rw [show (fun _ : V => (1:Bit)) = 1 from rfl,one_mul,
    show moved x (vertical G) = diff x (vertical G) + vertical G by ext; simp [moved]]
  exact he.add (.add (.small ((h.vert hg).der x)) hv)

variable [FiniteDimensional Bit V]

/- Exact codimension forces both control cuts to be independent on T. -/
private theorem surj_controls (T : Submodule Bit V) (L M : Dual Bit V)
    (hd : finrank Bit (T ⊓ L.ker ⊓ M.ker : Submodule Bit V) + 2 ≤ finrank Bit T) :
    ∀ a b : Bit, ∃ x ∈ T, L x = a ∧ M x = b := by
  let E := (L.prod M).comp T.subtype
  have hs : E.range = ⊤ := by
    have hk : E.ker.map T.subtype ≤ T ⊓ L.ker ⊓ M.ker := by
      rintro _ ⟨x,hx,rfl⟩
      have he : (L x.val,M x.val) = (0,0) := hx
      exact ⟨⟨x.property,(Prod.mk.inj he).1⟩,(Prod.mk.inj he).2⟩
    have h1 := finrank_mono hk
    rw [← (E.ker.equivMapOfInjective T.subtype T.subtype_injective).finrank_eq] at h1
    have h2 := E.finrank_range_add_finrank_ker
    apply eq_top_of_finrank_eq
    have h3 := E.range.finrank_le
    rw [Module.finrank_prod,Module.finrank_self] at h3 ⊢
    omega
  intro a b
  obtain ⟨x,hx⟩ := LinearMap.range_eq_top.mp hs (a,b)
  exact ⟨x,x.property,Prod.mk.inj hx⟩

omit [FiniteDimensional Bit V] in
private theorem gate_representation {l m : BoolFn V} (hl : l ∈ RM _ 1) (hm : m ∈ RM _ 1)
    (hg : Spent A G d 0) (hr : Represents A G d)
    (T : Submodule Bit V) (hT : ∀ x ∈ T, ∃ b, (x,b) ∈ A)
    (hs : ∀ a b : Bit, ∃ x ∈ T, linearPart l hl x = a ∧ linearPart m hm x = b)
    (h : LiftData A D (l*m)) : Represents D (G ∘ graph (l*m)) (d+1) := by
  have affine (f : BoolFn V) (hf : f ∈ RM _ 1) (x z : V) :
      f (z+x) = linearPart f hf x + f z := by
    apply eq_add_of_sub_eq
    simpa [cube,linearPart] using hf (fun _ => x) z
  have hh : Horizontal A (l*m) := by
    intro a
    obtain ⟨x,hx,h₁,h₂⟩ := hs (linearPart l hl a.1) (linearPart m hm a.1)
    refine ⟨a.1-x,fun z => ?_,by simpa using hT _ hx⟩
    rw [Pi.mul_apply,Pi.mul_apply,affine l hl,affine m hm,map_sub,map_sub,h₁,h₂]
    simp
  apply h.represent hh hg hr
  obtain ⟨x,hx,hxl,hxm⟩ := hs 1 0
  obtain ⟨y,hy,hyl,hym⟩ := hs 0 1
  obtain ⟨b,hb⟩ := hT x hx
  obtain ⟨c,hc⟩ := hT y hy
  apply h.vertical_generated hg x y b c hb hc
  intro z
  have eq (w : V) : diff x (l*m) w = m w := by
    rw [diff_apply,Pi.mul_apply,Pi.mul_apply,affine l hl,affine m hm,hxl,hxm]
    ring
  rw [eq,eq,affine m hm,hym,add_comm]

private theorem cut_one (D : Submodule Bit V) (L : Dual Bit V) :
    finrank Bit D ≤ finrank Bit (D ⊓ L.ker : Submodule Bit V) + 1 := by
  have hi := finrank_sup_add_finrank_inf_eq D L.ker
  have hh := (D ⊔ L.ker : Submodule Bit V).finrank_le
  have he := L.finrank_range_add_finrank_ker
  have hr := L.range.finrank_le
  rw [Module.finrank_self] at hr
  omega

private theorem saturated_space (l : List (Gate V)) (hl : Legal l) (ho : f ∈ wires l)
    (hs : f ∉ RM V l.length) :
    ∃ U : Submodule Bit V, finrank Bit V ≤ finrank Bit U + (l.length+1) ∧
      Weighted U f (l.length+1) ∧ Represents U f (l.length+1) := by
  generalize hlen : l.length = m at *
  induction m using Nat.strong_induction_on generalizing V with
  | ind m ih =>
  subst m
  cases l using List.reverseRecOn with
  | nil =>
    let L := linearPart f ho
    have he := L.finrank_range_add_finrank_ker
    have hr := L.range.finrank_le
    rw [Module.finrank_self] at hr
    refine ⟨L.ker,by simp only [List.length_nil]; omega,?_,?_⟩
    case refine_2 =>
      intro x hx
      have hz : diff x f = 0 := by
        funext y
        have h := (rm_succ.mp (show f ∈ RM _ (0+1) from ho) x) Fin.elim0 y
        have h0 : f x - f 0 = 0 := hx
        simpa [cube,h0] using h
      rw [hz]
      exact .small (fun k us _ => Or.inl (map_zero _))
    intro k us hu
    cases k with
    | zero => exact Or.inr ⟨1,ho,le_rfl⟩
    | succ k =>
      have hz : diff (us 0) f = 0 := by
        funext x
        have h := (rm_succ.mp (show f ∈ RM _ (0+1) from ho) (us 0)) Fin.elim0 x
        have h0 : f (us 0) - f 0 = 0 := hu 0
        simpa [cube,h0] using h
      left
      change cube k _ (diff (us 0) _) = _
      rw [hz,map_zero]
  | append_singleton l a =>
    have ha : Legal [a] := by simpa using drop_legal _ hl l.length
    have hx : a.1 ∈ RM _ 1 := ha.2.1
    have hy : a.2 ∈ RM _ 1 := ha.2.2
    have hq := RM_mul hx hy
    obtain ⟨t,ht,he,hg⟩ := replace_first l a hl
    obtain ⟨G,hG,rfl⟩ := hg _ ho
    simp only [List.length_append,List.length_singleton,← he] at hs ⊢
    have hlow := wire_degree _ ht hG
    have he' : ¬ Budget (diff (0,1) G) (t.length+1) 2 :=
      fun h => hs (substitute hq hlow h)
    have hs' : G ∉ RM _ t.length := by
      intro h
      have hb : Budget G t.length 0 := Or.inr ⟨_,h,le_rfl⟩
      apply he'
      rcases hb.der (0,1) with hz|⟨j,hj,hh⟩
      · exact Or.inl hz
      exact Or.inr ⟨_,hj,by omega⟩
    obtain ⟨U,hu,hw,hr⟩ := ih t.length (by simp [he]) t ht hG rfl hs'
    let P := LinearMap.fst Bit V Bit
    have hv : (0,1) ∉ U := fun h => he' (hw 1 (fun _ => (0,1)) (fun _ => h))
    have hi : Function.Injective (P.comp U.subtype) := by
      apply LinearMap.ker_eq_bot.mp
      apply eq_bot_iff.mpr
      rintro ⟨⟨x,y⟩,h⟩ hh
      change x = 0 at hh
      subst x
      rcases bit_cases y with rfl|rfl
      · exact Subtype.ext rfl
      exact (hv h).elim
    let T := U.map P
    have hT : finrank Bit T = finrank Bit U := by
      rw [← LinearMap.finrank_range_of_inj hi,LinearMap.range_comp,Submodule.range_subtype]
    let L := linearPart _ hx
    let M := linearPart _ hy
    let D := T ⊓ L.ker ⊓ M.ker
    rw [Module.finrank_prod,Module.finrank_self] at hu
    have lift (x : V) (hx : x ∈ T) : ∃ b, (x,b) ∈ U := by
      obtain ⟨⟨z,y⟩,h,e⟩ := hx
      change z = x at e
      exact ⟨y,e ▸ h⟩
    have data : LiftData U D (a.1*a.2) := by
      refine ⟨hq,fun x h => lift x h.1.1,?_⟩
      intro u h x
      have zero (g : BoolFn V) (hg : g ∈ RM _ 1) (hl : linearPart g hg u = 0) :
          g (x+u) = g x := by
        apply sub_eq_zero.mp
        have hh : g (x+u) - g x = g u - g 0 := by simpa [cube] using hg (fun _ => u) x
        exact hh.trans hl
      simp only [Pi.mul_apply,zero _ hx h.1.2,zero _ hy h.2]
    have wg : Spent U G (t.length+1) 0 := hw
    have wf : Weighted D (G ∘ graph (a.1*a.2)) (t.length+1+1) := data.pull wg
    refine ⟨D,?_,wf,gate_representation hx hy wg hr T lift (surj_controls T L M ?_) data⟩
    · have h₁ := cut_one T L
      have h₂ := cut_one (T ⊓ L.ker) M
      unfold D
      omega
    have hf := (wf 0 Fin.elim0 (fun i => i.elim0)).low
      (j := t.length+1+1) (by omega)
    change G ∘ graph (a.1*a.2) ∈ RM _ (t.length+1+1) at hf
    have hle : D ≤ topAnnihilator _ hf :=
      fun x h => (top_iff hf x).mpr (wf 1 (fun _ => x) (fun _ => h))
    have hd := top_codim hf hs
    have hiD := finrank_mono hle
    change finrank Bit D + 2 ≤ finrank Bit T
    omega

def Sharp (U : Submodule Bit V) (f : BoolFn V) (d : ℕ) :=
  ∀ a ∈ U, Budget (diff a f) d 3 → ∀ k (us : Fin k → V),
    (∀ i, us i ∈ U) → Budget (cube k us (diff a f)) d (2*k+3)

theorem saturated_properties (C : Circuit V) (ho : f ∈ wires C.gates)
    (hc : C.mcSize ≤ s) (hf : f ∈ RM V (s+1)) (hs : f ∉ RM V s) :
    finrank Bit (topAnnihilator f hf) + (s+1) = finrank Bit V ∧
      Weighted (topAnnihilator f hf) f (s+1) ∧ Sharp (topAnnihilator f hf) f (s+1) := by
  have hh : C.gates.length = s := by
    unfold Circuit.mcSize at hc
    by_contra h
    exact hs (RM_mono (by omega) (wire_degree _ C.legal ho))
  obtain ⟨U,hU,hw,hb⟩ := saturated_space _ C.legal ho (by rwa [hh])
  rw [hh] at hU hw hb
  have he : U = topAnnihilator f hf := by
    apply eq_of_le_of_finrank_le
    · intro a ha
      exact (top_iff hf a).mpr (hw 1 (fun _ => a) (fun _ => ha))
    have ht := top_codim hf hs
    omega
  rw [← he]
  have ht := top_codim hf hs
  rw [← he] at ht
  exact ⟨by omega,hw,fun a ha hl _ => improve_one hb a ha hl⟩

theorem saturated_kfold_annihilator_diff_deg_le (C : Circuit V) (ho : f ∈ wires C.gates)
    (hc : C.mcSize ≤ s) (hf : f ∈ RM V (s+1)) (hs : f ∉ RM V s)
    (us : Fin k → V) (hu : ∀ i, us i ∈ topAnnihilator f hf) :
    Budget (cube k us f) (s+1) (2*k) := by
  exact (saturated_properties C ho hc hf hs).2.1 k us hu

/-- A single extra degree drop persists under all subsequent annihilator
differences. The initial direction need not be specified as an annihilator. -/
theorem saturated_one_extra_drop (C : Circuit V) (ho : f ∈ wires C.gates)
    (hc : C.mcSize ≤ s) (hf : f ∈ RM V (s+1)) (hs : f ∉ RM V s)
    (a : V) (hl : Budget (diff a f) (s+1) 3)
    (us : Fin k → V) (hu : ∀ i, us i ∈ topAnnihilator f hf) :
    Budget (cube k us (diff a f)) (s+1) (2*k+3) := by
  refine (saturated_properties C ho hc hf hs).2.2 a ((top_iff hf a).mpr ?_) hl k us hu
  rcases hl with hz|⟨j,hj,hh⟩
  · exact Or.inl hz
  exact Or.inr ⟨_,hj,by omega⟩

theorem saturated_zero_top_diff (C : Circuit V) (ho : f ∈ wires C.gates)
    (hc : C.mcSize ≤ s) (hf : f ∈ RM V (s+1)) (hs : f ∉ RM V s)
    (hk : 0 < k) (us : Fin k → V) (hu : ∀ i, us i ∈ topAnnihilator f hf)
    (hl : ∀ i, Budget (diff (us i) f) (s+1) 3) :
    Budget (cube k us f) (s+1) (2*k+1) := by
  cases k with
  | zero => omega
  | succ k =>
    rw [show 2*(k+1)+1 = 2*k+3 by omega]
    exact saturated_one_extra_drop C ho hc hf hs _ (hl 0) (Fin.tail us) (fun i => hu i.succ)

theorem saturated_boundary_zero (C : Circuit V) (ho : f ∈ wires C.gates)
    (hc : C.mcSize ≤ s) (hf : f ∈ RM V (s+1)) (hs : f ∉ RM V s)
    (hd : 3 ≤ s+1) (hk : 2*k = s+1) (us : Fin k → V)
    (hu : ∀ i, us i ∈ topAnnihilator f hf)
    (hl : ∀ i, Budget (diff (us i) f) (s+1) 3) : cube k us f = 0 := by
  rcases saturated_zero_top_diff C ho hc hf hs (by omega) us hu hl with hz|⟨j,_,hj⟩
  · exact hz
  omega

theorem saturated_coset_deg_le (C : Circuit V) (ho : f ∈ wires C.gates)
    (hc : C.mcSize ≤ s) (hf : f ∈ RM V (s+1)) (hs : f ∉ RM V s)
    (x : V) :
    (fun a : topAnnihilator f hf => f (x+a.val)) ∈ RM _ ((s+1)/2) := by
  let U := topAnnihilator f hf
  have shift (m : ℕ) (y : Fin m → U) (g : BoolFn V) :
      cube m y (fun a : U => g (x+a.val)) =
        fun a : U => cube m (fun i => (y i).val) g (x+a.val) := by
    induction m generalizing g with
    | zero => rfl
    | succ m ih =>
      have he : diff (y 0) (fun a : U => g (x+a.val)) =
          fun a : U => diff (y 0).val g (x+a.val) := by
        ext a; simp [add_assoc]
      change cube m _ (diff (y 0) _) = _
      rw [he,ih]
      rfl
  intro y a
  rw [shift]
  let v : Fin ((s+1)/2+1) → U := Fin.cons a y
  rcases saturated_kfold_annihilator_diff_deg_le C ho hc hf hs
    (fun i => (v i).val) (fun i => (v i).property) with hz|⟨j,_,hj⟩
  · have h := congrFun hz x
    change cube ((s+1)/2) (fun i => (y i).val) (diff a.val f) x = 0 at h
    rw [cube_diff,diff_apply,sub_eq_zero] at h
    simpa using h
  omega

/-- Boolean ANF coefficient via the mixed coordinate difference at zero.
The two lists select respectively the ordinary and weight-two coordinates. -/
def anfMixed {a b : ℕ} (w : Fin a → V) (y : Fin b → V) (f : BoolFn V) :=
  cube a w (cube b y f) 0

theorem saturated_weighted_deg_le (C : Circuit V) (ho : f ∈ wires C.gates)
    (hc : C.mcSize ≤ s) (hf : f ∈ RM V (s+1)) (hs : f ∉ RM V s)
    {a b : ℕ} (w : Fin a → V) (y : Fin b → V) (hy : ∀ i, y i ∈ topAnnihilator f hf)
    (hne : anfMixed w y f ≠ 0) : a + 2*b ≤ s+1 := by
  rcases saturated_kfold_annihilator_diff_deg_le C ho hc hf hs y hy with hz|⟨i,hi,hh⟩
  · exact (hne (by simp [anfMixed,hz])).elim
  by_contra h
  cases a with
  | zero => omega
  | succ a =>
    apply hne
    unfold anfMixed
    rw [cube_vanish (RM_mono (by omega : i ≤ a) hi) w]; rfl

end
end RhoFloor.Track64
