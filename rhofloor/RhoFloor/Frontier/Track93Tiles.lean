module

public import RhoFloor.Frontier.Track93Means

@[expose] public section
noncomputable section
namespace RhoFloor.Track93
open Track67 Finset Submodule

variable {m l n d a : ℕ}
abbrev Order (m l a n : ℕ) := (Fin m × Fin l ⊕ Fin a) ≃ Fin n

def readBlock (e : Order m l a n) (i : Fin m) : Cube n →ₗ[B] Cube l :=
  LinearMap.funLeft B B (fun j => e (.inl (i,j)))

def readTail (e : Order m l a n) : Cube n →ₗ[B] Cube a :=
  LinearMap.funLeft B B (fun j => e (.inr j))

theorem pieces (e : Order m l a n) : Layout (readBlock e) (readTail e) := by
  intro x y hb ht
  funext j
  obtain ⟨ij,rfl⟩ := e.surjective j
  rcases ij with ⟨i,j⟩|j
  · exact congrFun (hb i) j
  exact congrFun ht j

def pack (e : Order m l a n) (v : Fin m → Cube l) : Cube n :=
  fun j => Sum.elim (fun ij => v ij.1 ij.2) (fun _ => 0) (e.symm j)

theorem read_pack (e : Order m l a n) (v : Fin m → Cube l) (i : Fin m) :
    readBlock e i (pack e v) = v i := by
  ext j
  change pack e v (e (.inl (i,j))) = _
  simp [pack]

theorem tile_weight (e : Order m l a n) (x : Cube n) :
    (support x).card = (∑ i, (support (readBlock e i x)).card) + (support (readTail e x)).card := by
  simp only [support,card_filter]
  rw [← e.sum_comp (fun j => if x j = 1 then (1:ℕ) else 0),
    Fintype.sum_sum_type,Fintype.sum_prod_type]
  rfl

def tiles (e : Order m l a n) (A : Fin m → Finset (Cube l)) :=
  (Fintype.piFinset A).image (pack e)

theorem tile_size (e : Order m l a n) (A : Fin m → Finset (Cube l)) :
    (tiles e A).card = ∏ i, (A i).card := by
  have inj : Function.Injective (pack e) := by
    intro x y eq
    exact funext fun i => by rw [← read_pack e x i,eq,read_pack]
  rw [tiles,card_image_of_injective _ inj,Fintype.card_piFinset]

theorem tile_mem {e : Order m l a n} {A : Fin m → Finset (Cube l)}
    {x : Cube n} (hx : x ∈ tiles e A) :
    (∀ i, readBlock e i x ∈ A i) ∧ readTail e x = 0 := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  refine ⟨fun i => by rw [read_pack]; exact Fintype.mem_piFinset.mp hv i,?_⟩
  ext j
  change pack e v (e (.inr j)) = 0
  simp [pack]

theorem lift_degree (e : Order m l a n) (i : Fin m) {f : Word (Cube l)}
    (hf : f ∈ Poly l d) : f ∘ readBlock e i ∈ Poly n d := by
  refine degree_induction (C := fun g => g ∘ readBlock e i ∈ Poly n d) hf
    (zero_mem _) (fun _ _ h k => add_mem h k) ?_
  intro s hs
  let idx := fun j : Fin l => e (.inl (i,j))
  have eq : mon (coords id) s ∘ readBlock e i =
      mon (coords (id : Cube n → Cube n)) (s.image idx) := by
    rw [mon_image]
    ext x
    simp only [Function.comp_apply,mon_apply,Finset.prod_apply]
    rfl
  rw [eq]
  exact mon_mem _ (card_image_le.trans hs)

def positions (e : Order m l a n) (A : Fin m → Finset (Fin l)) :=
  (univ.filter fun ij : Fin m × Fin l => ij.2 ∈ A ij.1).image (fun ij => e (.inl ij))

theorem position_sum {R : Type} [AddCommMonoid R] (e : Order m l a n)
    (A : Fin m → Finset (Fin l)) (f : Fin n → R) :
    ∑ j ∈ positions e A, f j = ∑ i, ∑ j ∈ A i, f (e (.inl (i,j))) := by
  rw [positions,sum_image (by
    intro x _ y _ h
    exact Sum.inl.inj (e.injective h)),sum_filter,Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => by simp

theorem positions_weight (e : Order m l a n) (A : Fin m → Finset (Fin l))
    (x u v : Cube n) (xt : readTail e x = 0) (ut : readTail e u = 0) (vt : readTail e v = 0)
    (eq : ∀ i, (support (readBlock e i x + readBlock e i u + readBlock e i v)).card =
      (support (readBlock e i x)).card +
      ((A i).filter fun j => readBlock e i u j ≠ readBlock e i v j).card) :
    (support (x+u+v)).card = (support x).card +
      ((positions e A).filter fun j => u j ≠ v j).card := by
  rw [tile_weight e (x+u+v),tile_weight e x,card_filter,position_sum]
  simp only [map_add,xt,ut,vt,add_zero,eq,sum_add_distrib]
  rw [show support (0 : Cube a) = ∅ by simp [support],card_empty,add_zero,add_zero]
  congr 1
  exact sum_congr rfl fun i _ => by rw [card_filter]; rfl

end RhoFloor.Track93
