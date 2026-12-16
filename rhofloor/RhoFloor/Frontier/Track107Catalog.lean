module
public import RhoFloor.Frontier.Track107Cycles
public import RhoFloor.Frontier.Track107Additive

@[expose] public section
noncomputable section
namespace RhoFloor.Track107
open Finset Module Track104
open scoped Classical

variable {F K : Type} [Field F] [Fintype F] [AddCommGroup K] {l q : ℕ}
    (π : F →+ K) (edge : Fin q ↪ F)

def graphHash (z : Twin F l) (i : Fin q) (b : Bool) := hashed π (z b) (edge i)

def openEvent (a : Bool × (Fin l → Fin q)) : Finset (Twin F l) :=
  univ.filter fun z => Function.Injective a.2 ∧ ∀ i : Fin (l-1),
    let j := i.castLE (Nat.sub_le l 1)
    graphHash π edge z (a.2 j) (side a.1 j.val) =
      graphHash π edge z (a.2 (afterEdge j)) (side a.1 j.val)

theorem open_record (pos : 0 < l) (a : Bool × (Fin l → Fin q)) :
    recorded π (l-1) (openEvent π edge a) := by
  by_cases h : Function.Injective a.2
  · refine Or.inr ⟨Fin l,Fin (l-1),inferInstance,inferInstance,by simp; nlinarith,by simp,
      (⟨a.2,h⟩ : Fin l ↪ Fin q).trans edge,
      ⟨port a.1 (Nat.sub_le l 1),port_injective _ _ (by omega)⟩,?_⟩
    exact fun z hz j => (mem_filter.mp hz).2.2 j
  exact .inl (by simp [openEvent,h])

def cycleFamily (z : Twin F l) := univ.filter (cycleSet (graphHash π edge z))

theorem short_cycles (z : Twin F l) (ok : z ∉ univ.biUnion (openEvent π edge (l := l)))
    (C : Finset (Fin q)) (mem : C ∈ cycleFamily π edge z) :
    C.Nonempty ∧ #C < l := by
  obtain ⟨k,hk,_,b,e,rfl,pair⟩ := (mem_filter.mp mem).2
  have card : #(univ.image e) = k := by rw [card_image_of_injective _ e.injective,card_univ,Fintype.card_fin]
  refine ⟨card_pos.mp (by omega),?_⟩
  by_contra! bad
  have le : l ≤ k := by omega
  let f : Fin l → Fin q := fun i => e (i.castLE le)
  have inj : Function.Injective f := fun i j h => Fin.ext (congrArg (Fin.val (n := k)) (e.injective h))
  apply ok
  refine mem_biUnion.mpr ⟨(b,f),mem_univ _,mem_filter.mpr ⟨mem_univ _,inj,?_⟩⟩
  intro i j
  have lt : j.val+1 < l := by unfold j; simp; omega
  have eq : (afterEdge j).castLE le = afterEdge (j.castLE le) := by
    unfold afterEdge
    rw [dite_eq_left lt,dite_eq_left (by simp; omega)]
    rfl
  change graphHash π edge z (e (j.castLE le)) _ =
    graphHash π edge z (e ((afterEdge j).castLE le)) _
  rw [eq]
  exact pair _

abbrev Slots (s : Shape l) := Σ i, Fin ((s i).val+2)

def naming (s : Shape l) (a : Starts s q) (w : Slots s) := (a w.1).2 w.2

def loopPort (s : Shape l) (a : Starts s q) (x : Slots s × Bool) : Slots s × Bool :=
  let p := port (a x.1.1).1 le_rfl (x.1.2,x.2)
  (⟨x.1.1,p.1⟩,p.2)

theorem loop_port_inj (s : Shape l) (a : Starts s q) (even : ∀ i, ((s i).val+2)%2 = 0) :
    Function.Injective (loopPort s a) := by
  rintro ⟨⟨i,x⟩,b⟩ ⟨⟨j,y⟩,c⟩ eq
  have ij : i = j := congrArg (fun t : Slots s × Bool => t.1.1) eq
  subst j
  obtain ⟨e,f⟩ := Prod.mk.inj eq
  have u := (Sigma.mk.inj e).2
  have v := port_injective (a i).1 (le_refl ((s i).val+2)) (fun _ => even i)
  have h : (x,b) = (y,c) := v (Prod.ext (eq_of_heq u) f)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  rfl

def loopEvent (s : Shape l) (a : Starts s q) : Finset (Twin F l) :=
  univ.filter fun z => Function.Injective (naming s a) ∧ (∀ i, ((s i).val+2)%2 = 0) ∧
    ∀ i j, graphHash π edge z ((a i).2 j) (side (a i).1 j.val) =
      graphHash π edge z ((a i).2 (afterEdge j)) (side (a i).1 j.val)

theorem loop_record (s : Shape l) (a : Starts s q) :
    recorded π (∑ i, ((s i).val+2)) (loopEvent π edge s a) := by
  by_cases ne : (loopEvent π edge s a).Nonempty
  · obtain ⟨z,hz⟩ := ne
    obtain ⟨inj,even,_⟩ := (mem_filter.mp hz).2
    have card : Fintype.card (Slots s) = ∑ i, ((s i).val+2) := by simp [Slots,Fintype.card_sigma]
    have size : Fintype.card (Slots s) ≤ l^2 := by
      rw [card,sq]
      apply (sum_le_card_nsmul univ _ l (fun i _ => by have := (s i).isLt; omega)).trans
      simp
    refine Or.inr ⟨Slots s,Slots s,inferInstance,inferInstance,size,card,
      (⟨naming s a,inj⟩ : Slots s ↪ Fin q).trans edge,
      ⟨loopPort s a,loop_port_inj _ _ even⟩,?_⟩
    exact fun w hw j => (mem_filter.mp hw).2.2.2 j.1 j.2
  exact .inl (not_nonempty_iff_eq_empty.mp ne)

theorem few_cycles (z : Twin F l) (short : ∀ C ∈ cycleFamily π edge z, #C < l)
    (ok : z ∉ univ.biUnion (fun s : Shape l => univ.biUnion (loopEvent π edge s)))
    (P : Finset (Finset (Fin q))) (dis : packing (cycleFamily π edge z) P) :
    #P < l := by
  by_contra! big
  obtain ⟨pick⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin l) ≤ Fintype.card ↥P by simpa using big)
  have rep (i : Fin l) :
      ∃ (j : Fin (l-2)) (b : Bool) (e : Fin (j.val+2) ↪ Fin q),
        (pick i).val = univ.image e ∧ (j.val+2)%2 = 0 ∧ ∀ x,
          graphHash π edge z (e x) (side b x.val) =
            graphHash π edge z (e (afterEdge x)) (side b x.val) := by
    have mem := dis.1 (pick i).property
    obtain ⟨k,hk,even,b,e,eq,pair⟩ := (mem_filter.mp mem).2
    have small := short _ mem
    rw [eq,card_image_of_injective _ e.injective,card_univ,Fintype.card_fin] at small
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact ⟨⟨j,by omega⟩,b,e,eq,even,pair⟩
  choose s b e spec using rep
  let a : Starts s q := fun i => (b i,e i)
  have mem (i x) : e i x ∈ (pick i).val := by rw [(spec i).1]; exact mem_image_of_mem _ (mem_univ x)
  have inj : Function.Injective (naming s a) := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    change e i x = e j y at eq
    by_cases same : i = j
    · subst j; rw [(e i).injective eq]
    have ne : (pick i).val ≠ (pick j).val := fun h => same (pick.injective (Subtype.ext h))
    have d := dis.2 (pick i).property (pick j).property ne
    exact (disjoint_left.mp d (mem i x) (by rw [eq]; exact mem j y)).elim
  exact ok (mem_biUnion.mpr ⟨s,mem_univ _,mem_biUnion.mpr ⟨a,mem_univ _,
    mem_filter.mpr ⟨mem_univ _,inj,fun i => (spec i).2.1,fun i => (spec i).2.2⟩⟩⟩)

theorem two_hash_obstruction [Fintype K] {H T W Δ : ℕ}
    (onto : Function.Surjective π) (chunks : Fin H × Fin T → Fin q ↪ F)
    (pos : 0 < l) (fit : l^2 ≤ q) (small : 4*q ≤ Fintype.card K)
    (room : 8*Fintype.card K*(H*T) ≤ 2^l) (saving : Δ ≤ q*T)
    (labels : Fin H → Fin T → Endpoint W → Finset (Fin q → Bit))
    (cover : ∀ z : Twin F l, Covers
      (fun i j => edgeXor (graphHash π (chunks (i,j)) z)) labels (2^(q*T-Δ))) :
    Δ ≤ T*(2*W+l^2+Nat.clog 2 (H*T)) := by
  apply finite_additive π onto chunks (fun j => openEvent π (chunks j))
    (fun j => loopEvent π (chunks j)) (fun j => open_record _ _ pos)
    (fun j => loop_record _ _) (fun z j => cycleFamily π (chunks j) z)
    (fun j => short_cycles _ _) (fun j => few_cycles _ _) pos fit small room Δ saving labels _ cover
  intro j z S _ bad
  obtain ⟨C,sub,cycle⟩ := cycle_extract _ S bad
  exact ⟨C,mem_filter.mpr ⟨mem_univ _,cycle⟩,sub⟩

end RhoFloor.Track107
