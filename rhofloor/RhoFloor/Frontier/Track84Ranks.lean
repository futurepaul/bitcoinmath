module

public import RhoFloor.Frontier.Track84Prefixes

@[expose] public section
noncomputable section
namespace RhoFloor.Track84
open RhoFloor.Track67 Finset Module Submodule

variable {I J K : Type} {e : Side I J K} {a b c f g : SignalOn K}


variable {L M R : Type}

def residue (F : Word I → Word L) := (aff (coords F)).map (vars I ^ 2).mkQ

def cubicRank (F : Word I → Word L) := finrank B (residue F)

theorem increment [Fintype K] [Fintype I] {U V : Space (Word K)} (hu : U ≤ V)
    (h : U ≤ (vars I ^ 2).comap (here e)) (F : Word I → Word L)
    (hv : ∀ i, ∃ f ∈ V, here e f = coords F i) :
    dim U + cubicRank F ≤ dim V := by
  classical
  let D := ((vars I ^ 2).mkQ.comp (here e)).comp V.subtype
  have hk : U.submoduleOf V ≤ D.ker := fun _ hx =>
    (Submodule.Quotient.mk_eq_zero _).mpr (h hx)
  have hr : residue F ≤ D.range := by
    apply Submodule.map_le_iff_le_comap.mpr
    apply aff_le
    · rw [Submodule.one_le,mem_comap]
      have ho : (1 : SignalOn I) ∈ vars I ^ 2 := by
        rw [sq]; simpa using mul_mem_mul (one_le.mp (aff_one (coords (id : Word I → _))))
          (one_le.mp (aff_one (coords (id : Word I → _))))
      rw [show (vars I ^ 2).mkQ 1 = 0 from (Submodule.Quotient.mk_eq_zero _).mpr ho]
      exact zero_mem _
    intro i
    obtain ⟨f,hf,he⟩ := hv i
    exact ⟨⟨f,hf⟩,congrArg (vars I ^ 2).mkQ he⟩
  have hd := finrank_mono hk
  rw [(U.submoduleOfEquivInf V).finrank_eq,inf_eq_right.mpr hu] at hd
  rw [add_comm]
  exact (Nat.add_le_add (finrank_mono hr) hd).trans D.finrank_range_add_finrank_ker.le

theorem rank_witness [Fintype I] [Fintype R] [DecidableEq R]
    (F : Word I → Word L) (D : SignalOn I →ₗ[B] Word R)
    (hl : ∀ f ∈ vars I ^ 2, D f = 0)
    (hf : ∀ i, ∃ f ∈ aff (coords F), ∀ j, D f j = if j = i then 1 else 0) :
    Fintype.card R ≤ cubicRank F := by
  classical
  let E := ((vars I ^ 2).liftQ D (fun _ h => hl _ h)).comp (residue F).subtype
  have hs : Function.Surjective E := by
    choose f h he using hf
    intro y
    let z (i) : residue F := ⟨_,Submodule.mem_map_of_mem (h i)⟩
    have hz (i j) : E (z i) j = if j = i then 1 else 0 := he _ _
    refine ⟨∑ i, y i • z i,?_⟩
    rw [map_sum]
    ext j
    simp [hz]
  have hd := E.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_pi] at hd
  exact (Nat.le_add_right _ _).trans hd.le

def duo (F : Word I → Word L) (G : Word J → Word M) (z : Word (I ⊕ J)) :
    Word (L ⊕ M) := Sum.elim (F (z ∘ Sum.inl)) (G (z ∘ Sum.inr))

def leftOut (F : Word I → Word L) (J : Type) :=
  lin (coords (fun z : Word (I ⊕ J) => F (z ∘ Sum.inl)))

def rightOut (G : Word J → Word M) (I : Type) :=
  lin (coords (fun z : Word (I ⊕ J) => G (z ∘ Sum.inr)))

theorem constant_aff (c : B) : (fun _ : Word I => c) ∈ vars I := by
  rcases bit c with rfl|rfl
  · exact zero_mem _
  exact one_le.mp (aff_one _)

theorem pure_left (F : Word I → Word L) (J : Type) :
    leftOut F J ≤ separated (across I J) ⊓
    (vars J ^ 2).comap (here (reverseSide (across I J))) := by
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  refine ⟨⟨fun y => ?_,fun x => ?_⟩,?_⟩
  · change coords F i + coords F i ∈ vars I
    rw [double]; exact zero_mem _
  · exact constant_aff (F x i + F 0 i)
  change (fun _ : Word J => F 0 i) ∈ vars J ^ 2
  rw [sq]
  simpa using mul_mem_mul (constant_aff (I := J) (F 0 i))
    (one_le.mp (aff_one (coords (id : Word J → _))))

theorem pure_right (G : Word J → Word M) (I : Type) :
    rightOut G I ≤ separated (across I J) := by
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  refine ⟨fun x => constant_aff (G x i + G 0 i),fun y => ?_⟩
  change coords G i + coords G i ∈ vars J
  rw [double]; exact zero_mem _

theorem duo_lower [Fintype I] [Fintype J] {F : Word I → Word L} {G : Word J → Word M}
    (hf : 0 < cubicRank F) (hg : 0 < cubicRank G) {k : ℕ} (h : Computes (duo F G) k) :
    cubicRank F + cubicRank G + 2 ≤ k := by
  classical
  obtain ⟨P,p,hp⟩ := h
  let e := across I J
  have hr : Regular e := by
    rintro (i|i)
    · exact Or.inl ⟨i,fun _ _ => rfl⟩
    exact Or.inr ⟨i,fun _ _ => rfl⟩
  have l : leftOut F J ≤ P := span_le.mpr (by
    rintro _ ⟨i,rfl⟩; exact hp (aff_mem (coords (duo F G)) (Sum.inl i)))
  have r : rightOut G I ≤ P := span_le.mpr (by
    rintro _ ⟨i,rfl⟩; exact hp (aff_mem (coords (duo F G)) (Sum.inr i)))
  have hx : ¬ P ≤ (vars I ^ 2).comap (here e) := by
    intro hx
    have := increment le_rfl hx F (fun i => ⟨_,l (lin_mem _ i),rfl⟩)
    omega
  have hy : ¬ P ≤ (vars J ^ 2).comap (here (reverseSide e)) := by
    intro hy
    have := increment le_rfl hy G (fun i => ⟨_,r (lin_mem _ i),rfl⟩)
    omega
  let A := P ⊓ low e
  let U := A ⊔ leftOut F J
  let V := U ⊔ rightOut G I
  have hv : V ≤ P := sup_le (sup_le inf_le_left l) r
  have hw : V ≤ separated e := sup_le
    (sup_le (fun _ hh => hh.2.1) ((pure_left F J).trans inf_le_left)) (pure_right G I)
  have dx : dim A + cubicRank F ≤ dim U :=
    increment (U := A) (V := U) le_sup_left (e := e) (fun _ hh => hh.2.2.1) F
      (fun i => ⟨_,mem_sup_right (lin_mem _ i),rfl⟩)
  have dy : dim U + cubicRank G ≤ dim V :=
    increment (U := U) (V := V) le_sup_left (e := reverseSide e)
      (sup_le (fun _ hh => hh.2.2.2) ((pure_left F J).trans inf_le_right)) G
      (fun i => ⟨_,mem_sup_right (lin_mem _ i),rfl⟩)
  change dim (P ⊓ low e) + cubicRank F ≤ dim U at dx
  have hcost := p.cost
  rcases separated_prefix hr p hx hy with h₁|⟨h₁,h₂⟩
  · have hdim : dim V ≤ dim P := finrank_mono hv
    omega
  have hdim : dim V < dim P :=
    finrank_lt_finrank_of_lt (lt_of_le_not_ge hv (fun he => h₂ (he.trans hw)))
  omega

end RhoFloor.Track84
