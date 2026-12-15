module

public import RhoFloor.Frontier.Track90Cube
public import RhoFloor.Frontier.Track67Cleanup

@[expose] public section
noncomputable section
namespace RhoFloor.Track90
open Track67 Finset Module Submodule

def readBool (b : Bool) : B := if b then 1 else 0

def asFive (i : ℕ) : Cube 5 := fun j => readBool (i.testBit j)

def placeFive (x : Cube 5) : ℕ :=
  (x 0).val + 2*((x 1).val + 2*((x 2).val + 2*((x 3).val + 2*(x 4).val)))

def unpack (a : ℕ) (x : Cube 5) := readBool (a.testBit (placeFive x))

theorem five_codec :
    (∀ x : Cube 5, placeFive x < 32 ∧ asFive (placeFive x) = x) ∧
    ∀ i : Fin 32, placeFive (asFive i) = i.val := by
  decide +kernel

def cubePerm : Equiv.Perm (Cube 5) where
  toFun x := asFive (fieldCube5 (placeFive x))
  invFun y := asFive (decode5 inverseMasks (placeFive y))
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private theorem unpack_xor (a b : ℕ) : unpack (a ^^^ b) = unpack a + unpack b := by
  ext x
  simp only [unpack,Nat.testBit_xor,Pi.add_apply]
  exact (show ∀ i j, readBool (i ^^ j) = readBool i + readBool j by decide) _ _

private theorem unpack_and (a b : ℕ) : unpack (a &&& b) = unpack a * unpack b := by
  ext x
  simp only [unpack,Nat.testBit_and,Pi.mul_apply]
  exact (show ∀ i j, readBool (i && j) = readBool i * readBool j by decide) _ _

private theorem unpack_inj {a b : ℕ} (ha : a < 2^32) (hb : b < 2^32)
    (he : unpack a = unpack b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < 32
  · have ht := congrFun he (asFive i)
    simp only [unpack,show placeFive (asFive i) = i from five_codec.2 ⟨i,h⟩] at ht
    exact (show ∀ i j, readBool i = readBool j → i = j by decide) _ _ ht
  have hi : 2^32 ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.testBit_lt_two_pow (ha.trans_le hi),Nat.testBit_lt_two_pow (hb.trans_le hi)]

variable {V : Finset ℕ} {k : ℕ}

def unpacked (V : Finset ℕ) (h : closedXor V) : Space (Cube 5) where
  carrier := Set.image unpack (V : Set ℕ)
  zero_mem' := ⟨0,h.1,by ext; simp [unpack,readBool]⟩
  add_mem' := by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨_,h.2 _ ha _ hb,unpack_xor a b⟩
  smul_mem' := by
    rintro c _ ⟨a,ha,rfl⟩
    rcases bit c with rfl|rfl
    · exact ⟨0,h.1,by ext; simp [unpack,readBool]⟩
    exact ⟨_,ha,by simp⟩

private theorem unpack_affine : unpacked affinePool affine_spec.1 = inputs 5 := by
  let V := unpacked affinePool affine_spec.1
  have he : inputs 5 ≤ V := by
    apply aff_le
    · exact one_le.mpr ⟨_,affine_spec.2.2,funext (by decide +kernel : ∀ x, unpack 4294967295 x = 1)⟩
    have h : ∀ i : Fin 5, ∃ a ∈ affinePool, ∀ x, unpack a x = x i := by decide +kernel
    intro i
    obtain ⟨a,ha,he⟩ := h i
    exact ⟨a,ha,funext he⟩
  let _ : Fintype V := Fintype.ofFinite _
  let f : ↥affinePool → V := fun a => ⟨unpack a,_,a.property,rfl⟩
  have hs : Function.Surjective f := by
    rintro ⟨_,a,ha,rfl⟩
    exact ⟨⟨a,ha⟩,rfl⟩
  have hc := Fintype.card_le_of_surjective f hs
  rw [Module.card_fintype (finBasis B V),ZMod.card,Fintype.card_fin,Fintype.card_coe,
    affine_spec.2.1] at hc
  apply Eq.symm
  apply eq_of_le_of_finrank_le he
  change dim V ≤ dim (inputs 5)
  rw [inputs,aff_dim Function.surjective_id,Fintype.card_fin]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc

private theorem unpack_join (h : closedXor V) (a b : ℕ) :
    unpacked _ (joined_closed h (a &&& b)) = plus (unpacked V h) (unpack a * unpack b) := by
  rw [← unpack_and]
  refine le_antisymm ?_ (plus_le ?_ ⟨_,joined_new h _,rfl⟩)
  · rintro _ ⟨x,hx,rfl⟩
    rcases joined_mem.mp hx with hx|⟨y,hy,rfl⟩
    · exact mem_sup_left ⟨_,hx,rfl⟩
    rw [unpack_xor]
    exact add_mem (mem_sup_left ⟨_,hy,rfl⟩) (new_mem _ _)
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,joined_sub _ _ hx,rfl⟩

theorem unpack_program (h : XorGates affinePool k V) :
    Program (inputs 5) k (unpacked V (gates_spec affine_spec.1 h).2.1) ∧
      ∀ x ∈ V, x < 2^32 := by
  induction h with
  | start =>
    rw [unpack_affine]
    exact ⟨.start,by decide +kernel⟩
  | @step k V a b hg ha hb ih =>
    rw [unpack_join (gates_spec affine_spec.1 hg).2.1 a b]
    refine ⟨ih.1.gate ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩,?_⟩
    intro x hx
    rcases joined_mem.mp hx with h|⟨y,hy,rfl⟩
    · exact ih.2 _ h
    exact Nat.xor_lt_two_pow (ih.2 _ hy) (Nat.and_lt_two_pow a (ih.2 _ hb))

theorem repack_program {W : Space (Cube 5)} (h : Program (inputs 5) k W) :
    ∃ V, ∃ p : XorGates affinePool k V, W = unpacked V (gates_spec affine_spec.1 p).2.1 := by
  induction h with
  | start => exact ⟨_,.start,unpack_affine.symm⟩
  | @gate k W a b h ha hb ih =>
    obtain ⟨V,p,rfl⟩ := ih
    obtain ⟨x,hx,rfl⟩ := ha
    obtain ⟨y,hy,rfl⟩ := hb
    exact ⟨_,p.step hx hy,(unpack_join _ x y).symm⟩

theorem exact_tables (F : Cube 5 → Cube 5) (l : List ℕ)
    (ho : ∀ i, ∃ a ∈ l, ∀ x, unpack a x = F x i)
    (hi : ∀ a ∈ l, a < 2^32 ∧ ∃ i, ∀ x, unpack a x = F x i) :
    Cost (inputs 5) (aff (coords F)) k ↔ tableCost affinePool k l := by
  constructor
  · rintro ⟨W,hp,hw⟩
    obtain ⟨V,p,rfl⟩ := repack_program hp
    refine ⟨V,p,fun a ha => ?_⟩
    obtain ⟨hb,i,he⟩ := hi a ha
    obtain ⟨b,hb',eb⟩ := hw (aff_mem _ i)
    have := unpack_inj (unpack_program p |>.2 _ hb') hb (eb.trans (funext he).symm)
    exact this ▸ hb'
  rintro ⟨V,p,h⟩
  have hp := (unpack_program p).1
  refine ⟨_,hp,aff_le ((aff_one _).trans hp.le) (fun i => ?_)⟩
  obtain ⟨a,ha,he⟩ := ho i
  exact ⟨a,h _ ha,funext he⟩

theorem cubing_MC : MC cubePerm = 7 ∧ 8 ≤ MC cubePerm.symm := by
  classical
  have forward (k : ℕ) := exact_tables (k := k) cubePerm cubeMasks
    (by decide +kernel) (by decide +kernel)
  have inverse (k : ℕ) := exact_tables (k := k) cubePerm.symm inverseMasks
    (by decide +kernel) (by decide +kernel)
  exact ⟨le_antisymm (Nat.find_min' (cost_exists _) ((forward 7).mpr cube_exact.1))
    (cube_exact.2 _ ((forward _).mp (MC_spec _))),inverse_vector_lower ((inverse _).mp (MC_spec _))⟩

end RhoFloor.Track90
