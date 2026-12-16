module
public import RhoFloor.Frontier.Track114Lower

@[expose] public section
namespace RhoFloor.Track114
open Finset Module Track105
open scoped Classical
noncomputable section

variable {V : Type} [AddCommGroup V] [Module Bit V]

def det (a b : Bit × Bit) := a.1*b.2+a.2*b.1

theorem inverse_pair : ∀ a b c : Bit × Bit, det a b ≠ 0 →
    det c b • a + det a c • b = c := by
  unfold Bit det
  decide +kernel

theorem plane_criterion (P : V →ₗ[Bit] Bit × Bit) (a b : Bit) :
    Degree 1 (fun x => ((P x).1+a)*((P x).2+b)) ↔ finrank Bit P.range ≤ 1 := by
  have dim2 : finrank Bit (Bit × Bit) = 2 := by simp
  have nonzero (x y : V) (e : det (P x) (P y) ≠ 0) : P.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro c
    refine ⟨det c (P y) • x+det (P x) c • y,?_⟩
    rw [map_add,map_smul,map_smul,inverse_pair _ _ _ e]
  have eq (x y : V) :
      derivBit (fun z => ((P z).1+a)*((P z).2+b)) y x =
      det (P x) (P y) + derivBit (fun z => ((P z).1+a)*((P z).2+b)) y 0 := by
    simp only [derivBit,map_add,map_zero,Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero,det]
    ring
  constructor
  · intro h
    have ne : P.range ≠ ⊤ := by
      intro top
      have onto := LinearMap.range_eq_top.mp top
      obtain ⟨x,hx⟩ := onto (1,0)
      obtain ⟨y,hy⟩ := onto (0,1)
      have bad := eq x y
      rw [(degree_base _).mp ((degree_step 0 _).mp h y) x 0,hx,hy] at bad
      have e := add_right_cancel (bad.symm.trans (zero_add _).symm)
      exact (show det (1,0) (0,1) ≠ 0 by decide) e
    have := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr ne)
    rw [finrank_top,dim2] at this
    omega
  intro h
  have zero (x y : V) : det (P x) (P y) = 0 := by
    by_contra e
    rw [nonzero _ _ e,finrank_top,dim2] at h
    omega
  rw [degree_step]
  intro y
  rw [degree_base]
  intro x z
  rw [eq x,eq z,zero,zero]

theorem rank_deficit {N j d : ℕ} {Y : Type} [Fintype Y] (T : Cube N → Y)
    (inj : Function.Injective T) (cap : Fintype.card Y ≤ 2^(2*j-d)) (hd : d ≤ 2*j) :
    N+d ≤ 2*j := by
  have h := (Fintype.card_le_of_injective T inj).trans cap
  rw [show Fintype.card (Cube N) = 2^N by simp [Cube,Bit,ZMod.card]] at h
  have := (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp h
  omega

theorem collision_pin [FiniteDimensional Bit V] {A : Set (V → Bit)} {t k : ℕ}
    (cone : Cone V t A) (room : k+t ≤ finrank Bit V)
    {I : Type} (T : I → V → Bit) (rows : ∀ i, Read A (T i)) (c : V → Bit) (hc : Read A c)
    (suffix : (I → Bit) → Bit)
    (hard : ∀ S : Slice V, k ≤ dim S → ∀ v ∈ S.2, v ≠ 0 →
      ¬ small S 0 (derivBit (fun x => c x+suffix (fun i => T i x)) v)) :
    Function.Injective (fun x i => T i x) := by
  intro x y e
  by_contra ne
  obtain ⟨S,d,hx,hy,w⟩ := linearize cone x y
  have mem : y-x ∈ S.2 := by simpa using S.2.sub_mem hy hx
  apply hard S (by omega) (y-x) mem (sub_ne_zero.mpr (Ne.symm ne))
  have translate (g : V → Bit) (hg : Read A g) (z : V) (hz : z ∈ pts S) :
      g (z+(y-x))-g z = g y-g x := by
    obtain ⟨G,h,r⟩ := read_small hg le_rfl w
    have inside : z+(y-x) ∈ pts S := by
      change z+(y-x)-S.1 ∈ S.2
      rw [add_sub_right_comm]; exact S.2.add_mem hz mem
    rw [r _ inside,r _ hz,r _ hy,r _ hx]
    have step := (degree_base _).mp ((degree_step _ _).mp h (y-x)) z x
    simpa [derivBit] using step
  apply constant_on (c y-c x)
  intro z hz
  have same : (fun i => T i (z+(y-x))) = fun i => T i z := by
    funext i
    exact sub_eq_zero.mp ((translate _ (rows i) z hz).trans (sub_eq_zero.mpr (congrFun e i).symm))
  simp only [derivBit,same,add_sub_add_right_eq_sub,translate c hc z hz]

theorem cubic_kernel {I : Type} (Q : I → I → Bit) (i j : I) (pivot : Q i j = 1)
    (c : I → Bit) (S : Finset (I → Bit))
    (eq : ∀ x ∈ S, ∀ k, Q i j*x k+Q i k*x j+Q j k*x i = c k) : S.card ≤ 4 := by
  have inj : Set.InjOn (fun x : I → Bit => (x i,x j)) S := by
    intro x hx y hy e
    obtain ⟨a,b⟩ := Prod.mk.inj e
    funext k
    have h := (eq x hx k).trans (eq y hy k).symm
    simpa only [pivot,one_mul,a,b,add_left_inj] using h
  rw [← card_image_of_injOn inj]
  exact (card_le_univ _).trans (by simp [Bit,ZMod.card])

theorem six_bases : #{p : (Bit × Bit) × (Bit × Bit) | det p.1 p.2 = 1} = 6 := by
  unfold Bit
  decide +kernel

theorem wedge_count {I : Type} (Q : I → I → Bit) (i j : I) (pivot : Q i j = 1)
    (S : Finset (I → Bit × Bit)) (eq : ∀ x ∈ S, ∀ k l, det (x k) (x l) = Q k l) :
    S.card ≤ 6 := by
  have inj : Set.InjOn (fun x : I → Bit × Bit => (x i,x j)) S := by
    intro x hx y hy h
    obtain ⟨a,b⟩ := Prod.mk.inj h
    funext k
    have rep (z) (hz : z ∈ S) :
        Q k j • z i+Q i k • z j = z k := by
      rw [← eq z hz,← eq z hz]
      exact inverse_pair _ _ _ (by rw [eq z hz,pivot]; decide)
    exact (rep _ hx).symm.trans (by rw [a,b,rep y hy])
  rw [← card_image_of_injOn inj,← six_bases]
  apply card_le_card
  intro p hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  exact mem_filter.mpr ⟨mem_univ _,(eq _ hx i j).trans pivot⟩

theorem restore_bit {X : Type} (last : X → Bit) :
    Function.Injective (fun x : Bit × X => (x.1+last x.2,x.2)) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ h
  obtain ⟨e,rfl⟩ := Prod.mk.inj h
  exact Prod.ext (add_right_cancel e) rfl

theorem projection_loss [FiniteDimensional Bit V] (P : V →ₗ[Bit] V)
    (drop : finrank Bit P.ker ≤ 1) (U : Submodule Bit V) :
    finrank Bit U ≤ finrank Bit (P.comp U.subtype).range+1 := by
  have h := (P.comp U.subtype).finrank_range_add_finrank_ker
  let T := (P.comp U.subtype).ker
  have le : finrank Bit T ≤ finrank Bit P.ker := by
    let R : T →ₗ[Bit] P.ker := (U.subtype.comp T.subtype).codRestrict _ (fun x => x.property)
    exact LinearMap.finrank_le_finrank_of_injective (f := R)
      (fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun z : P.ker => z.val) he)))
  unfold T at le
  omega

end
end RhoFloor.Track114
