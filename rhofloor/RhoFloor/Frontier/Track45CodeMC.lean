module

public import RhoFloor.Frontier.Track45WalshUpgrade

/-!
# Track 45. Directional coding in multiplicative depth two

The slice-rank coding idea is inspired by J. Quesnelle / NousResearch,
PALOMAR-2026-12-11-000067. Here the coordinates come from Boolean AND
operands. The final two circuits illustrate the limits of this transfer.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset Module RhoFloor.Frontier.Track38
namespace RhoFloor.Frontier.Track45
noncomputable section
variable {n m k : ℕ}

open scoped Classical

/-! Shortening and column counting over the binary field. -/
section Coding
variable {I X Y : Type} [Fintype I] [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y] {d b : ℕ}

def wt {A : Type} [Zero A] (v : I → A) := (univ.filter fun i => v i ≠ 0).card

lemma wt_sum {A : Type} [Zero A] (v : I → A) :
    wt v = ∑ i, if v i ≠ 0 then 1 else 0 := by rw [wt, sum_boole, Nat.cast_id]

lemma rank_bound (L : X →ₗ[F] Y) : finrank F X ≤ finrank F Y + finrank F L.ker := by
  have := L.finrank_range_add_finrank_ker
  have := L.range.finrank_le
  omega

lemma dim_prod (I Y : Type) [Fintype I] [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y] :
    finrank F (I → Y) = Fintype.card I * finrank F Y := by
  rw [finrank_pi_fintype]; simp

lemma cardF (X : Type) [AddCommGroup X] [Module F X] [FiniteDimensional F X] [Fintype X] :
    Fintype.card X = 2 ^ finrank F X := by
  rw [Module.card_eq_pow_finrank (K := F), ZMod.card]

lemma column_bound [Fintype X] (L : X →ₗ[F] Y) (hb : finrank F Y = b) :
    2^b * (∑ x, if L x ≠ 0 then 1 else 0) ≤ (2^b-1) * Fintype.card X := by
  let : Fintype L.ker := Subtype.fintype (fun x => L x = 0)
  have hk : Fintype.card X ≤ 2^b * Fintype.card L.ker := by
    rw [cardF, cardF, ← pow_add, ← hb]
    exact Nat.pow_le_pow_right (by decide) (rank_bound L)
  have hc := card_filter_add_card_filter_not (s := univ) fun x => L x = 0
  have hc' : Fintype.card L.ker = (univ.filter fun x => L x = 0).card :=
    Fintype.card_subtype (fun x => L x = 0)
  rw [card_univ, ← hc'] at hc
  rw [sum_boole, Nat.cast_id, Nat.sub_mul, one_mul]
  have hh := congrArg (2^b * ·) hc
  rw [Nat.mul_add] at hh
  simp only [ne_eq]
  omega

omit [Fintype I] in
/-- Double counting on any set of active columns. -/
lemma plotkin (L : I → X →ₗ[F] Y) (hb : finrank F Y = b) (s : Finset I)
    (hd : ∀ x ≠ 0, d ≤ ∑ i ∈ s, if L i x ≠ 0 then 1 else 0) :
    2 ^ finrank F X * (2^b*d - (2^b-1)*s.card) ≤ 2^b*d := by
  let : Finite X := Module.finite_of_finite F
  let := Fintype.ofFinite X
  rw [← cardF]
  let q := 2^b
  let M := Fintype.card X
  have lo : M * d ≤ d + ∑ x, ∑ i ∈ s, if L i x ≠ 0 then 1 else 0 := by
    calc
      _ = ∑ _ : X, d := by simp [M]
      _ ≤ ∑ x, ((if x = (0 : X) then d else 0) +
          ∑ i ∈ s, if L i x ≠ 0 then 1 else 0) := by
        refine sum_le_sum fun x _ => ?_
        by_cases h : x = 0
        · simp [h]
        · simpa [h] using hd x h
      _ = _ := by rw [sum_add_distrib]; simp
  have hi : q * (∑ x, ∑ i ∈ s, if L i x ≠ 0 then 1 else 0) ≤
      s.card * ((q-1)*M) := by
    rw [sum_comm, mul_sum]
    simpa using sum_le_sum (s := s) (fun i _ => column_bound (L i) hb)
  rw [Nat.mul_sub, Nat.sub_le_iff_le_add]
  calc
    M * (q*d) = q * (M*d) := by ring
    _ ≤ q * (d + ∑ x, ∑ i ∈ s, if L i x ≠ 0 then 1 else 0) := Nat.mul_le_mul_left q lo
    _ ≤ q*d + s.card * ((q-1)*M) := by rw [mul_add]; exact Nat.add_le_add_left hi _
    _ = _ := by change _ = q*d + M*((q-1)*s.card); ring

lemma shorten (L : I → X →ₗ[F] Y) (hb : finrank F Y = b)
    (hd : ∀ x ≠ 0, d ≤ wt (fun i => L i x)) (a : ℕ) (ha : a ≤ Fintype.card I) :
    2^(finrank F X - b * (Fintype.card I - a)) * (2^b*d - (2^b-1)*a) ≤ 2^b*d := by
  obtain ⟨s, hs, hcard⟩ := exists_subset_card_eq (s := (univ : Finset I)) (by simpa using ha)
  let t := univ \ s
  let P : X →ₗ[F] (↥t → Y) := LinearMap.pi fun i => L i
  have hr := rank_bound P
  rw [dim_prod, hb, Fintype.card_coe, show t.card = _ from card_sdiff_of_subset hs,
    card_univ, hcard, mul_comm _ b] at hr
  have he (x : P.ker) (hx : x ≠ 0) :
      d ≤ ∑ i ∈ s, if L i x.val ≠ 0 then 1 else 0 := by
    have hl := hd x (fun h => hx (Subtype.ext h))
    rw [wt_sum] at hl
    refine hl.trans (le_of_eq (sum_subset hs ?_).symm)
    intro i hi hn
    have h : L i x.val = 0 := congrFun (LinearMap.mem_ker.mp x.property)
      (⟨i, mem_sdiff.mpr ⟨hi, hn⟩⟩ : ↥t)
    simp [h]
  have hp := plotkin (fun i => (L i).domRestrict P.ker) hb s he
  rw [hcard] at hp
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show finrank F X - b*(Fintype.card I-a) ≤ finrank F P.ker by omega))).trans hp

theorem shortened_additive_plotkin (C : Submodule F (Fin m → V b)) (_hb : 1 ≤ b) (_hd : 1 ≤ d)
    (h : ∀ x ∈ C, x ≠ 0 → d ≤ wt x) :
    let q := 2^b
    let a := min m ((q*d-1)/(q-1))
    2^(finrank F C - b*(m-a)) * (q*d - (q-1)*a) ≤ q*d := by
  let L := fun i : Fin m => (LinearMap.proj i : (Fin m → V b) →ₗ[F] V b).domRestrict C
  simpa only [Fintype.card_fin] using shorten L (dimV b)
    (fun x hx => h x x.property (fun he => hx (Subtype.ext he)))
    (min m ((2^b*d-1)/(2^b-1))) (by simp)

lemma shorten_log (L : I → X →ₗ[F] Y) (hb : finrank F Y = b)
    (hd : ∀ x ≠ 0, d ≤ wt (fun i => L i x)) (a : ℕ) (ha : a ≤ Fintype.card I)
    (hp : (2^b-1)*a < 2^b*d) :
    finrank F X - b*(Fintype.card I-a) ≤ Nat.log 2 (2^b*d) := by
  apply Nat.le_log_of_pow_le (by decide)
  exact (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hp)).trans (shorten L hb hd a ha)

lemma binary_two (L : I → X →ₗ[F] F) (h : ∀ x ≠ 0, d ≤ wt (fun i => L i x))
    (hx : 2 ≤ finrank F X) : 3*d ≤ 2*Fintype.card I := by
  have hp := shorten L (finrank_self F) h (Fintype.card I) le_rfl
  simp only [Nat.sub_self, mul_zero, Nat.sub_zero, pow_one, Nat.reduceSub, one_mul] at hp
  have := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hx)).trans hp
  omega

end Coding

/-! Restricted rank and equality in the isotropic dimension bound. -/
abbrev Bil (X : Type) [AddCommGroup X] [Module F X] := X →ₗ[F] X →ₗ[F] F
section Rank
variable {X Y : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]

def altRank (B : Bil X) := finrank F B.range

def pullBilin (L : X →ₗ[F] Y) (B : Bil Y) : Bil X :=
  L.dualMap.comp (B.comp L)

lemma rank_via_kernel (B : Bil X) (L : X →ₗ[F] Y)
    (h : ∀ x, L x = 0 → ∀ y, B x y = 0) : altRank B ≤ finrank F Y := by
  have hle : L.ker ≤ B.ker := fun x hx => LinearMap.mem_ker.mpr (LinearMap.ext (h x hx))
  have := Submodule.finrank_mono hle
  have := B.finrank_range_add_finrank_ker
  have := rank_bound L
  unfold altRank
  omega

def CostTwo (g : X → X → F) := ∃ a b : X →ₗ[F] F, ∀ x, a x = 0 → b x = 0 → ∀ y, g x y = 0

lemma rank_weight {I A : Type} [Fintype I] [Zero A] (B : Bil X) (v : I → A)
    (g : I → X → X → F) (hg : ∀ x y, B x y = ∑ i, g i x y)
    (hz : ∀ i, v i = 0 → ∀ x y, g i x y = 0)
    (hc : ∀ i, CostTwo (g i)) : altRank B ≤ 2 * wt v := by
  unfold CostTwo at hc
  choose a b hab using hc
  let s := univ.filter fun i => v i ≠ 0
  let L : X →ₗ[F] (↥s → F × F) := LinearMap.pi fun i => (a i).prod (b i)
  have he : finrank F (↥s → F × F) = 2 * wt v := by
    rw [dim_prod, finrank_prod, finrank_self, Fintype.card_coe, mul_comm]; rfl
  rw [← he]
  refine rank_via_kernel B L fun x hx y => ?_
  rw [hg]
  refine sum_eq_zero fun i hi => ?_
  by_cases h : v i = 0
  · exact hz i h x y
  · have he' : (a i x, b i x) = (0,0) := congrFun hx (⟨i, mem_filter.mpr ⟨hi,h⟩⟩ : ↥s)
    exact hab i x (congrArg Prod.fst he') (congrArg Prod.snd he') y

lemma iso_bound (B : Bil X) (U : Submodule F X)
    (hi : ∀ x ∈ U, ∀ y ∈ U, B x y = 0) :
    2 * finrank F U + altRank B ≤ 2 * finrank F X := by
  let L := B.domRestrict U
  have h1 : L.range ≤ U.dualAnnihilator := by
    rintro _ ⟨x,rfl⟩
    exact (Submodule.mem_dualAnnihilator _).mpr (hi _ x.property)
  have h2 : L.ker.map U.subtype ≤ B.ker := by rintro _ ⟨x,hx,rfl⟩; exact hx
  have hr := Submodule.finrank_mono h1
  have hk := Submodule.finrank_mono h2
  rw [Submodule.finrank_map_subtype_eq] at hk
  have := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  have := B.finrank_range_add_finrank_ker
  have := L.finrank_range_add_finrank_ker
  unfold altRank
  linarith!
end Rank

abbrev sliceBilin (T : V n → Bil (V n)) (w : V n) := T w

theorem maximal_isotropic_rigidity (T : V (3*k) → Bil (V (3*k)))
    (hs : ∀ x y z, T x y z = T y x z) (ht : ∀ x y z, T x y z = T x z y)
    (ha : ∀ x y, T x y y = 0) (hr : ∀ w ≠ 0, 2*k ≤ altRank (sliceBilin T w))
    (U : Submodule F (V (3*k))) (hi : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, T x y z = 0) :
    finrank F U ≤ 2*k ∧ (finrank F U = 2*k → ∀ w ∉ U,
      altRank (pullBilin U.subtype (sliceBilin T w)) = 2*k) := by
  have bound (x : V (3*k)) (hx : x ≠ 0) (S : Submodule F (V (3*k)))
      (h : ∀ y ∈ S, ∀ z ∈ S, T x y z = 0) : finrank F S ≤ 2*k := by
    have hl := iso_bound (T x) S h
    rw [dimV] at hl
    have hh : 2*k ≤ altRank (T x) := hr x hx
    omega
  constructor
  · by_cases h : U = ⊥
    · rw [h, finrank_bot]; omega
    obtain ⟨x,hx,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    exact bound x hn U (hi x hx)
  intro hu w hw
  let B := pullBilin U.subtype (T w)
  suffices h : B.ker = ⊥ from (LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp h)).trans hu
  by_contra h
  obtain ⟨x,hx,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have hz (y) (hy : y ∈ U) : T x.val w y = 0 := by
    rw [hs]
    exact DFunLike.congr_fun (LinearMap.mem_ker.mp hx) ⟨y,hy⟩
  let S := U ⊔ Submodule.span F {w}
  have he : U < S := lt_of_le_not_ge le_sup_left (fun hh =>
    hw (hh ((show Submodule.span F {w} ≤ S from le_sup_right) (Submodule.subset_span (Set.mem_singleton w)))))
  have hl := Submodule.finrank_lt_finrank_of_lt he
  refine (show ¬finrank F S ≤ 2*k by omega) (bound x (fun h => hn (Subtype.ext h)) S ?_)
  intro y hy z hz'
  obtain ⟨a,ha',_,hb,rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨b,hb',_,hc,rfl⟩ := Submodule.mem_sup.mp hz'
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hb
  obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp hc
  simp [map_add, hi _ x.property _ ha' _ hb', hz _ hb', ht x.val a w, hz _ ha', ha]

def diff (w : V n) (f : V n → F) (x : V n) := f (x+w) + f x
def pol (f : V n → F) (u v : V n) := f (u+v) + f u + f v + f 0
def cube (f : V n → F) (w u v : V n) := pol (diff w f) u v

/-- The third differences at zero are bilinear in their last two slots and every
nonzero direction has polar rank at least twice the block size. -/
def High (k : ℕ) (f : V (3*k) → F) : Prop :=
  ∃ T : V (3*k) → Bil (V (3*k)), (∀ w x y, T w x y = cube f w x y) ∧
    ∀ w ≠ 0, 2*k ≤ altRank (T w)

lemma cube_swap (f : V n → F) (w x y : V n) : cube f w x y = cube f x w y := by
  simp only [cube, pol, diff, add_zero, add_assoc, add_comm, add_left_comm]

lemma cube_swap' (f : V n → F) (w x y : V n) : cube f w x y = cube f w y x := by
  simp only [cube, pol, add_comm x y]; ring

lemma add_self_v (x : V n) : x+x = 0 := by funext i; simp

lemma cube_diag (f : V n → F) (w x : V n) : cube f w x x = 0 := by
  simp only [cube, pol, add_self_v]; grind

lemma mk_bil (g : V n → V n → F)
    (hs : ∀ x y, g x y = g y x)
    (ha : ∀ x y z, g (x+y) z = g x z + g y z) : ∃ B : Bil (V n), ∀ x y, B x y = g x y := by
  have hm (c : F) (x y : V n) : g (c • x) y = c • g x y := by
    rcases z2_eq_zero_or_one c with rfl | rfl
    · simpa using (ha 0 0 y)
    · simp
  refine ⟨LinearMap.mk₂ F g ha hm (fun x y z => ?_) (fun c x y => ?_), fun _ _ => rfl⟩
  · rw [hs, ha, hs y x, hs z x]
  · rw [hs, hm, hs]

/-! Tripartite inputs. Nonzero pairs are separated in each of the three slots. -/
abbrev Tri (k : ℕ) := V k →ₗ[F] V k →ₗ[F] Form k

def Division (t : Tri k) : Prop :=
  (∀ x ≠ 0, ∀ y ≠ 0, ∃ z, t x y z ≠ 0) ∧
  (∀ x ≠ 0, ∀ z ≠ 0, ∃ y, t x y z ≠ 0) ∧
  (∀ y ≠ 0, ∀ z ≠ 0, ∃ x, t x y z ≠ 0)

lemma separate_dual {B : Bil (V k)}
    (h : ∀ x ≠ 0, ∃ z, B x z ≠ 0) (z : V k) (hz : z ≠ 0) : ∃ x, B x z ≠ 0 := by
  have hi : B.ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun x hx => ?_
    by_contra hn
    obtain ⟨v,hv⟩ := h x hn
    exact hv (DFunLike.congr_fun hx v)
  let E := LinearEquiv.ofInjectiveOfFinrankEq (V' := Dual F (V k)) B
    (LinearMap.ker_eq_bot.mp hi) Subspace.dual_finrank_eq.symm
  obtain ⟨j,hj⟩ : ∃ j, z j ≠ 0 := by
    by_contra! hh; exact hz (funext hh)
  obtain ⟨x,hx⟩ := E.surjective (LinearMap.proj j)
  exact ⟨x,fun he => hj ((DFunLike.congr_fun hx z).symm.trans he)⟩

def NoZeroPairs (t : Tri k) := ∀ x ≠ 0, ∀ y ≠ 0, ∃ z, t x y z ≠ 0

lemma division_iff {t : Tri k} : Division t ↔ NoZeroPairs t := by
  refine ⟨fun h => h.1,fun h => ⟨h,fun x hx => separate_dual (B := t x) (h x hx),?_⟩⟩
  exact fun y hy => separate_dual (B := t.flip y) (fun x hx => h x hx y hy)

def triple (t : Tri k) (w : V (3*k)) : F :=
  let p := blocks k w
  t p.1 p.2.1 p.2.2

def cross (t : Tri k) (w u v : V k × V k × V k) : F :=
  t w.1 u.2.1 v.2.2 + t w.1 v.2.1 u.2.2 +
  t u.1 w.2.1 v.2.2 + t v.1 w.2.1 u.2.2 +
  t u.1 v.2.1 w.2.2 + t v.1 u.2.1 w.2.2

lemma cube_triple (t : Tri k) (w u v : V (3*k)) :
    cube (triple t) w u v = cross t (blocks k w) (blocks k u) (blocks k v) := by
  simp only [cube, pol, diff, triple, map_add, map_zero, Prod.fst_add, Prod.snd_add,
    Prod.fst_zero, Prod.snd_zero, LinearMap.add_apply, zero_add, cross]
  grind only

lemma ker_dim {X : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    (L : X →ₗ[F] V k) (h : ∀ x, L x = 0 → x = 0) : finrank F X ≤ k := by
  have hi := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr h)
  rw [← LinearMap.finrank_range_of_inj hi]
  exact L.range.finrank_le.trans (dimV k).le

lemma cross_radical {t : Tri k} (ht : Division t) (w u : V k × V k × V k)
    (h : ∀ v, cross t w u v = 0) :
    (w.1 ≠ 0 → u.1 = 0 → u = 0) ∧ (w.2.1 ≠ 0 → u.2.1 = 0 → u = 0) ∧
      (w.2.2 ≠ 0 → u.2.2 = 0 → u = 0) := by
  have hx (x) : t x w.2.1 u.2.2 + t x u.2.1 w.2.2 = 0 := by simpa [cross] using h (x,0,0)
  have hy (y) : t w.1 y u.2.2 + t u.1 y w.2.2 = 0 := by simpa [cross] using h (0,y,0)
  have hz (z) : t w.1 u.2.1 z + t u.1 w.2.1 z = 0 := by simpa [cross] using h (0,0,z)
  refine ⟨fun hw hu => Prod.ext hu (Prod.ext ?_ ?_), fun hw hu => Prod.ext ?_ (Prod.ext hu ?_),
    fun hw hu => Prod.ext ?_ (Prod.ext ?_ hu)⟩
  · by_contra hn
    obtain ⟨z,hz'⟩ := ht.1 _ hw _ hn
    exact hz' (by simpa [hu] using hz z)
  · by_contra hn
    obtain ⟨y,hy'⟩ := ht.2.1 _ hw _ hn
    exact hy' (by simpa [hu] using hy y)
  · by_contra hn
    obtain ⟨z,hz'⟩ := ht.1 _ hn _ hw
    exact hz' (by simpa [hu] using hz z)
  · by_contra hn
    obtain ⟨x,hx'⟩ := ht.2.2 _ hw _ hn
    exact hx' (by simpa [hu] using hx x)
  · by_contra hn
    obtain ⟨y,hy'⟩ := ht.2.1 _ hn _ hw
    exact hy' (by simpa [hu] using hy y)
  · by_contra hn
    obtain ⟨x,hx'⟩ := ht.2.2 _ hn _ hw
    exact hx' (by simpa [hu] using hx x)

theorem tripartite_high {t : Tri k} (ht : Division t) : High k (triple t) := by
  have ex (w) := mk_bil (cube (triple t) w) (cube_swap' _ _) (by
    intro x y z
    simp only [cube_triple, map_add, cross, Prod.fst_add, Prod.snd_add, LinearMap.add_apply]
    ring)
  choose T he using ex
  refine ⟨T, he, fun w hw => ?_⟩
  let L := (blocks k).toLinearMap.domRestrict (T w).ker
  have hrad (x : (T w).ker) := cross_radical ht (blocks k w) (L x) (by
    intro v
    obtain ⟨y,rfl⟩ := (blocks k).surjective v
    rw [← show blocks k x.val = L x from rfl, ← cube_triple, ← he]
    exact DFunLike.congr_fun (LinearMap.mem_ker.mp x.property) y)
  have hin (x) (h : L x = 0) : x = 0 :=
    Subtype.ext ((blocks k).injective (h.trans (map_zero _).symm))
  suffices h : finrank F (T w).ker ≤ k by
    have hd := (T w).finrank_range_add_finrank_ker
    rw [dimV] at hd
    unfold altRank
    omega
  by_cases hx : (blocks k w).1 = 0
  · by_cases hy : (blocks k w).2.1 = 0
    · have hz : (blocks k w).2.2 ≠ 0 := fun h => hw ((blocks k).injective
        ((Prod.ext hx (Prod.ext hy h) : blocks k w = 0).trans (map_zero _).symm))
      exact ker_dim ((LinearMap.snd F (V k) (V k)).comp ((LinearMap.snd _ _ _).comp L))
        fun x h => hin x ((hrad x).2.2 hz h)
    · exact ker_dim ((LinearMap.fst F (V k) (V k)).comp ((LinearMap.snd _ _ _).comp L))
        fun x h => hin x ((hrad x).2.1 hy h)
  · exact ker_dim ((LinearMap.fst _ _ _).comp L) fun x h => hin x ((hrad x).1 hx h)

def trTensor (hk : 1 ≤ k) : Tri k where
  toFun x := LinearMap.mk₂ F (trProd hk x)
    (by intros; simp [trProd, mul_add, add_mul])
    (by intros; simp [trProd])
    (by intros; simp [trProd, mul_add])
    (by intros; simp [trProd])
  map_add' x y := by
    refine LinearMap.ext fun u => LinearMap.ext fun v => ?_
    change trProd hk (x+y) u v = trProd hk x u v + trProd hk y u v
    simp [trProd, add_mul]
  map_smul' a x := by
    refine LinearMap.ext fun u => LinearMap.ext fun v => ?_
    change trProd hk (a • x) u v = a • trProd hk x u v
    simp [trProd]

lemma trace_division (hk : 1 ≤ k) : Division (trTensor hk) := by
  have h (x : V k) (hx : x ≠ 0) (y : V k) (hy : y ≠ 0) : ∃ z, trProd hk x y z ≠ 0 :=
    field_separates hk (Algebra.trace_ne_zero F (GF k))
      (mul_ne_zero (by simpa using hx) (by simpa using hy))
  exact division_iff.mpr h

def output (C : MCCircuit n m) (i : Fin m) (x : V n) := boolToZ2 (C.eval (encode _ x) i)

lemma trace_output (hk : 1 ≤ k) {C : MCCircuit (3*k) 1}
    (h : C.computes (trGF2kTripleMul k hk)) :
    output C 0 = triple (trTensor hk) := by
  funext x
  rw [output, h]
  simp only [trGF2kTripleMul, Equiv.symm_apply_apply, boolToZ2_z2ToBool]
  rfl

theorem trace_high (hk : 1 ≤ k) {C : MCCircuit (3*k) 1}
    (h : C.computes (trGF2kTripleMul k hk)) : High k (output C 0) :=
  trace_output hk h ▸ tripartite_high (trace_division hk)

/-! Multiplicative depth and the two layers. -/
def affDepth {d : ℕ} (dep : Fin d → ℕ) (L : MCAffine d) : ℕ :=
  (univ.filter fun i => L.mask i = true).sup dep

def progWireDepth {n : ℕ} : {m : ℕ} → MCProgram n m → Fin (n+m) → ℕ
  | 0, .nil => fun _ => 0
  | _+1, .snoc P g => Fin.snoc (α := fun _ => ℕ) (progWireDepth P)
      (1 + max (affDepth (progWireDepth P) g.left) (affDepth (progWireDepth P) g.right))

def mcCircuit_multDepth (C : MCCircuit n m) := univ.sup (progWireDepth C.prog)

abbrev Layer (P : MCProgram n m) (j : ℕ) :=
  {i : Fin m // progWireDepth P (i.natAdd n) = j}

def progLayerCount (P : MCProgram n m) (j : ℕ) :=
  (univ.filter fun i : Fin m => progWireDepth P (i.natAdd n) = j).card

lemma layer_card (P : MCProgram n m) (j : ℕ) :
    Fintype.card (Layer P j) = progLayerCount P j := Fintype.card_subtype _

def oneLinear : {m : ℕ} → MCProgram n m → Prop
  | 0, .nil => True
  | _+1, .snoc P g => oneLinear P ∧
      (affDepth (progWireDepth P) g.left = 0 ∨ affDepth (progWireDepth P) g.right = 0)

def BilinearLinearDepth2 (C : MCCircuit n m) := mcCircuit_multDepth C ≤ 2 ∧ oneLinear C.prog

def wire (P : MCProgram n m) (i : Fin (n+m)) (x : V n) := wires P x i
def layerFun (P : MCProgram n m) (j : ℕ) (i : Layer P j) := wire P (i.val.natAdd n)

lemma dep_old (P : MCProgram n m) (g : MCGate (n+m)) (i : Fin (n+m)) :
    progWireDepth (P.snoc g) i.castSucc = progWireDepth P i := by
  simp [progWireDepth]

lemma dep_last (P : MCProgram n m) (g : MCGate (n+m)) :
    progWireDepth (P.snoc g) (Fin.last (n+m)) =
      1 + max (affDepth (progWireDepth P) g.left) (affDepth (progWireDepth P) g.right) := by
  rw [progWireDepth, Fin.snoc_last (α := fun _ => ℕ) (n := n+m)]

lemma dep_pos (P : MCProgram n m) (i : Fin (n+m)) (h : n ≤ i.val) : 1 ≤ progWireDepth P i := by
  induction P with
  | nil => omega
  | @snoc m P g ih =>
    change Fin (n+m+1) at i
    cases i using Fin.lastCases with
    | last => rw [dep_last]; omega
    | cast j => rw [dep_old]; exact ih j h

lemma dep_le {C : MCCircuit n m} (h : mcCircuit_multDepth C ≤ 2) (i) :
    progWireDepth C.prog i ≤ 2 := (le_sup (f := progWireDepth C.prog) (mem_univ i)).trans h

lemma dep_cases {C : MCCircuit n m} (h : mcCircuit_multDepth C ≤ 2) (i : Fin C.mcSize) :
    progWireDepth C.prog (i.natAdd n) = 1 ∨ progWireDepth C.prog (i.natAdd n) = 2 := by
  have := dep_pos C.prog (i.natAdd n) (by simp)
  have := dep_le h (i.natAdd n)
  omega

lemma split_layers {C : MCCircuit n m} (h : mcCircuit_multDepth C ≤ 2)
    {A : Type} [AddCommMonoid A] (g : Fin C.mcSize → A) :
    ∑ i, g i = (∑ i : Layer C.prog 1, g i.val) + ∑ i : Layer C.prog 2, g i.val := by
  rw [← sum_subtype (univ.filter fun i : Fin C.mcSize => progWireDepth C.prog (i.natAdd n) = 1)
    (fun i => by simp) g, ← sum_subtype (univ.filter fun i : Fin C.mcSize =>
      progWireDepth C.prog (i.natAdd n) = 2) (fun i => by simp) g]
  rw [← sum_filter_add_sum_filter_not univ (fun i => progWireDepth C.prog (i.natAdd n) = 1) g]
  congr 2
  ext i
  simp
  have := dep_cases h i
  omega

lemma size_layers {C : MCCircuit n m} (h : mcCircuit_multDepth C ≤ 2) :
    C.mcSize = Fintype.card (Layer C.prog 1) + Fintype.card (Layer C.prog 2) := by
  simpa using split_layers h (fun _ => (1:ℕ))

lemma depth_bound {d : ℕ} (dep : Fin d → ℕ) (L : MCAffine d) (a : ℕ) :
    affDepth dep L ≤ a ↔ ∀ i, L.mask i = true → dep i ≤ a := by
  simp [affDepth]

def pad {d : ℕ} (L : MCAffine d) : MCAffine (d+1) :=
  ⟨L.const, Fin.snoc (α := fun _ => Bool) L.mask false⟩

lemma pad_depth (P : MCProgram n m) (g : MCGate (n+m)) (L : MCAffine (n+m)) :
    affDepth (progWireDepth (P.snoc g)) (pad L) = affDepth (progWireDepth P) L := by
  apply le_antisymm
  · rw [depth_bound]
    intro i
    cases i using Fin.lastCases with
    | last => simp [pad]
    | cast i =>
      rw [dep_old]
      simpa [pad] using (depth_bound _ L _).mp le_rfl i
  · rw [depth_bound]
    intro i hi
    rw [← dep_old P g i]
    exact (depth_bound _ (pad L) _).mp le_rfl _ (by simp [pad, hi])

lemma pad_aff (P : MCProgram n m) (g : MCGate (n+m)) (L : MCAffine (n+m)) (x : V n) :
    aff (pad L) (wires (n := n) (m := m+1) (P.snoc g) x) = aff L (wires P x) := by
  simp only [aff, lin, dot_apply, pad, encode, Equiv.coe_fn_symm_mk]
  rw [Fin.sum_univ_castSucc]
  simp [wire_old]

lemma gate_access (P : MCProgram n m) (i : Fin (n+m)) (hi : 0 < progWireDepth P i) :
    ∃ L R : MCAffine (n+m),
      progWireDepth P i = 1 + max (affDepth (progWireDepth P) L) (affDepth (progWireDepth P) R) ∧
      (oneLinear P → affDepth (progWireDepth P) R = 0) ∧
      ∀ x, wires P x i = aff L (wires P x) * aff R (wires P x) := by
  induction P with
  | nil => simp [progWireDepth] at hi
  | @snoc m P g ih =>
    change Fin (n+m+1) at i
    cases i using Fin.lastCases with
    | cast i =>
      rw [dep_old] at hi ⊢
      obtain ⟨L,R,h₁,h₂,h₃⟩ := ih i hi
      refine ⟨pad L,pad R,?_,?_,?_⟩
      · rw [pad_depth,pad_depth,h₁]
      · intro h; rw [pad_depth]; exact h₂ h.1
      · intro x; rw [wire_old,pad_aff,pad_aff,h₃]
    | last =>
      by_cases h : affDepth (progWireDepth P) g.left = 0
      · exact ⟨pad g.right,pad g.left, by rw [dep_last,pad_depth,pad_depth,max_comm],
          fun _ => by rw [pad_depth,h],fun x => by rw [wire_last,pad_aff,pad_aff,mul_comm]⟩
      · exact ⟨pad g.left,pad g.right,by rw [dep_last,pad_depth,pad_depth],
          fun a => by rw [pad_depth]; exact a.2.resolve_left h,
          fun x => by rw [wire_last,pad_aff,pad_aff]⟩

structure Aff (n : ℕ) where
  c : F
  l : Form n

instance affCoe : CoeFun (Aff n) (fun _ => V n → F) := ⟨fun a x => a.c + a.l x⟩

def mixing {I : Type} [Fintype I] (g : I → V n → F) (a : Aff n) (c : I → F) (x : V n) :=
  a x + ∑ i, c i * g i x

def part (P : MCProgram n m) (j : ℕ) (L : MCAffine (n+m)) (i : Layer P j) :=
  boolToZ2 (L.mask (i.val.natAdd n))

def baseAff (L : MCAffine (n+m)) : Aff n :=
  ⟨boolToZ2 L.const, dot (fun i => boolToZ2 (L.mask (i.castAdd m)))⟩

lemma expand_aff {C : MCCircuit n m} (h : mcCircuit_multDepth C ≤ 2)
    (L : MCAffine (n+C.mcSize)) (x : V n) :
    aff L (wires C.prog x) =
      mixing (layerFun C.prog 1) (baseAff L) (part C.prog 1 L) x +
      ∑ j, part C.prog 2 L j * layerFun C.prog 2 j x := by
  have hw (i : Fin n) : wires C.prog x (i.castAdd _) = x i := by
    change boolToZ2 (C.prog.evalWires (encode _ x) (i.castAdd _)) = _
    rw [mcProgram_input_wire]
    exact boolToZ2_z2ToBool _
  rw [aff, lin, dot_apply, Fin.sum_univ_add, split_layers h]
  simp only [hw, ← add_assoc]
  rfl

lemma part_zero {P : MCProgram n m} {j : ℕ} {L : MCAffine (n+m)}
    (h : affDepth (progWireDepth P) L < j) : part P j L = 0 := by
  funext i
  unfold part
  cases he : L.mask (i.val.natAdd n) with
  | false => rfl
  | true =>
    have hl := (depth_bound (progWireDepth P) L _).mp le_rfl _ he
    rw [i.property] at hl
    omega

lemma low_aff {C : MCCircuit n m} (h : mcCircuit_multDepth C ≤ 2)
    {L : MCAffine (n+C.mcSize)} (hL : affDepth (progWireDepth C.prog) L ≤ 1) (x : V n) :
    aff L (wires C.prog x) = mixing (layerFun C.prog 1) (baseAff L) (part C.prog 1 L) x := by
  rw [expand_aff h, part_zero (j := 2) (L := L) (by omega)]
  simp

lemma layer_one {C : MCCircuit n m} (h : mcCircuit_multDepth C ≤ 2) (i : Layer C.prog 1) :
    ∃ a b : Aff n, ∀ x, layerFun C.prog 1 i x = a x * b x := by
  obtain ⟨L,R,he,_,hf⟩ := gate_access C.prog _ (by rw [i.property]; decide)
  rw [i.property] at he
  refine ⟨baseAff L,baseAff R,fun x => ?_⟩
  rw [layerFun, wire, hf, low_aff h (by omega), low_aff h (by omega),
    part_zero (P := C.prog) (j := 1) (L := L) (by omega),
    part_zero (P := C.prog) (j := 1) (L := R) (by omega)]
  simp [mixing]

lemma layer_two {C : MCCircuit n m} (h : mcCircuit_multDepth C ≤ 2) (j : Layer C.prog 2) :
    ∃ (a b : Aff n) (c d : Layer C.prog 1 → F), (oneLinear C.prog → d = 0) ∧
      ∀ x, layerFun C.prog 2 j x = mixing (layerFun C.prog 1) a c x *
        mixing (layerFun C.prog 1) b d x := by
  obtain ⟨L,R,he,hl,hf⟩ := gate_access C.prog _ (by rw [j.property]; decide)
  rw [j.property] at he
  exact ⟨baseAff L,baseAff R,part C.prog 1 L,part C.prog 1 R,
    fun h' => part_zero (by rw [hl h']; decide),
    fun x => by rw [layerFun, wire, hf, low_aff h (by omega), low_aff h (by omega)]⟩

lemma out_expand {C : MCCircuit n m} (h : mcCircuit_multDepth C ≤ 2) (o : Fin m) (x : V n) :
    output C o x =
      mixing (layerFun C.prog 1) (baseAff (C.outputs o)) (part C.prog 1 (C.outputs o)) x +
      ∑ j, part C.prog 2 (C.outputs o) j * layerFun C.prog 2 j x :=
  (aff_eval _ _).trans (expand_aff h _ _)

/-! Differences and quadratics. All degrees are Boolean degrees. -/
/-- Vanishing third differences at zero. Equivalently, the polar is bilinear. -/
def Quad (f : V n → F) := ∀ w u v, cube f w u v = 0
/-- The fourth differences vanish everywhere. Varying the first direction
translates the other three differences away from zero. -/
def Cubic (f : V n → F) := ∀ w, Quad (diff w f)
def IsDeg3Program (P : MCProgram n m) := ∀ i, Cubic (wire P i)

lemma pol_add (f g : V n → F) (x y) :
    pol (fun z => f z + g z) x y = pol f x y + pol g x y := by unfold pol; ring

lemma pol_scale (a : F) (f : V n → F) (x y) :
    pol (fun z => a * f z) x y = a * pol f x y := by unfold pol; ring

lemma pol_sum {I : Type} [Fintype I] (g : I → V n → F) (x y) :
    pol (fun z => ∑ i, g i z) x y = ∑ i, pol (g i) x y := by simp [pol, sum_add_distrib]

lemma cube_add (f g : V n → F) (w x y) :
    cube (fun z => f z + g z) w x y = cube f w x y + cube g w x y := by
  unfold cube pol diff; ring

lemma cube_scale (a : F) (f : V n → F) (w x y) :
    cube (fun z => a * f z) w x y = a * cube f w x y := by unfold cube pol diff; ring

lemma cube_sum {I : Type} [Fintype I] (g : I → V n → F) (w x y) :
    cube (fun z => ∑ i, g i z) w x y = ∑ i, cube (g i) w x y := by
  simp [cube, pol, diff, sum_add_distrib]

lemma pol_aff (a : Aff n) (x y) : pol (fun z => a z) x y = 0 := by
  simp only [pol, map_add, map_zero]; grind only

lemma cube_aff (a : Aff n) : Quad (fun z => a z) := by
  intro w x y
  simp only [cube, pol, diff, map_add, map_zero]; grind only

def wedge (a b : Form n) (x y : V n) := a x * b y + a y * b x

lemma pol_prod (a b : Aff n) (x y) :
    pol (fun z => a z * b z) x y = wedge a.l b.l x y := by
  simp only [pol, wedge, map_add, map_zero]; grind only

lemma quad_prod (a b : Aff n) : Quad (fun z => a z * b z) := by
  intro w x y
  simp only [cube, pol, diff, map_add, map_zero]; grind only

lemma quad_mix {I : Type} [Fintype I] {g : I → V n → F} (hg : ∀ i, Quad (g i))
    (a : Aff n) (c : I → F) : Quad (mixing g a c) := by
  intro w x y
  unfold mixing
  rw [cube_add, cube_aff, cube_sum]
  simp only [cube_scale, hg _ _ _ _, mul_zero, sum_const_zero, add_zero]

lemma first_quad {C : MCCircuit n m} (h : mcCircuit_multDepth C ≤ 2) (i : Layer C.prog 1) :
    Quad (layerFun C.prog 1 i) := by
  obtain ⟨a,b,he⟩ := layer_one h i
  rw [funext he]; exact quad_prod a b

lemma of_pol_zero {f : V n → F} (h : ∀ x y, pol f x y = 0) :
    ∃ a : Aff n, ∀ x, f x = a x := by
  have ha (x y) : f (x+y) + f 0 = (f x + f 0) + (f y + f 0) := by
    have := h x y; unfold pol at this; grind only
  let l : Form n := { toFun := fun x => f x + f 0, map_add' := ha
                      map_smul' := fun c x => by rcases z2_eq_zero_or_one c with rfl | rfl <;> simp }
  refine ⟨⟨f 0,l⟩,fun x => ?_⟩
  change f x = f 0 + (f x + f 0)
  grind only

lemma polar_bil {f : V n → F} (h : Quad f) :
    ∃ B : Bil (V n), ∀ x y, B x y = pol f x y := by
  apply mk_bil
  · intro x y; rw [pol, pol, add_comm x y]; ring
  · intro x y z
    have := h z x y
    simp only [cube, pol, diff, zero_add] at this
    unfold pol
    grind only

lemma diff_repr {f : V n → F} (h : Quad f) (w : V n) :
    ∃ a : Aff n, (∀ x, diff w f x = a x) ∧ ∀ x, a.l x = pol f w x := by
  obtain ⟨a,ha⟩ := of_pol_zero (h w)
  refine ⟨a,ha,fun x => ?_⟩
  have h₁ := ha x
  have h₂ := ha 0
  simp only [pol, diff, add_comm x w, zero_add, map_zero] at h₁ h₂ ⊢
  grind only

lemma diff_prod (f g : V n → F) (w : V n) :
    diff w (fun x => f x * g x) = fun x =>
      f x * diff w g x + g x * diff w f x + diff w f x * diff w g x := by
  funext x; unfold diff; grind only

def wed3 (p : V n → V n → F) (l : V n → F) (w x y : V n) :=
  l w * p x y + l x * p w y + l y * p w x

lemma cube_qa {f : V n → F} (h : Quad f) (a : Aff n) (w x y) :
    cube (fun z => f z * a z) w x y = wed3 (pol f) a.l w x y := by
  obtain ⟨b,hb,he⟩ := diff_repr h w
  have hd : diff w (fun z => a z) = fun _ => a.l w := by
    funext z; simp only [diff, map_add]; grind only
  rw [cube, diff_prod f (fun z => a z), hd, funext hb, pol_add, pol_add, pol_prod]
  have h₁ : pol (fun z => f z * a.l w) x y = a.l w * pol f x y := by unfold pol; ring
  have h₂ : pol (fun z => b z * a.l w) x y = 0 := by
    simp only [pol, map_add, map_zero]; grind only
  rw [h₁, h₂, wedge, he, he, wed3]; ring

lemma cube_ql {f : V n → F} (h : Quad f) (l : Form n) (w x y) :
    cube (fun z => f z * l z) w x y = wed3 (pol f) l w x y := by
  simpa using cube_qa h ⟨0,l⟩ w x y

lemma cube_mix {I : Type} [Fintype I] {g : I → V n → F}
    (a : Aff n) (c : I → F) (l : Form n) (w x y) :
    cube (fun z => mixing g a c z * l z) w x y =
      ∑ i, c i * cube (fun z => g i z * l z) w x y := by
  simp only [mixing, add_mul, sum_mul, mul_assoc, cube_add, cube_sum, cube_scale]
  have h : Quad (fun z => a.l z * l z) := by simpa using quad_prod ⟨0,a.l⟩ ⟨0,l⟩
  have h' : Quad (fun z => l z) := by simpa using cube_aff ⟨0,l⟩
  rw [h, h', mul_zero, zero_add, zero_add]

lemma cube_top {C : MCCircuit n 1} (h : mcCircuit_multDepth C ≤ 2) (w x y) :
    cube (output C 0) w x y = ∑ j, part C.prog 2 (C.outputs 0) j * cube (layerFun C.prog 2 j) w x y := by
  rw [funext (out_expand h 0), cube_add, quad_mix (first_quad h) _ _, zero_add, cube_sum]
  simp only [cube_scale]

/-- A trilinear decomposition at the level of third differences.
See also the function identity modulo quadratics in trilinear_mod_quad. -/
def Collapse {I : Type} [Fintype I] (g : I → V n → F) (f : V n → F) (c : I → Form n) : Prop :=
  ∀ w x y, cube f w x y = ∑ i, wed3 (pol (g i)) (c i) w x y

lemma collect_terms {I J : Type} [Fintype I] [Fintype J] (g : I → V n → F)
    (f : V n → F) (d : J → F) (c : J → I → Form n)
    (h : ∀ w x y, cube f w x y = ∑ j, d j * ∑ i, wed3 (pol (g i)) (c j i) w x y) :
    Collapse g f (fun i => ∑ j, d j • c j i) := by
  intro w x y
  simp only [h, wed3, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, sum_mul, mul_sum]
  rw [sum_comm]
  simp only [mul_add, mul_assoc, sum_add_distrib]

lemma bilinear_collapse {C : MCCircuit n 1} (h : BilinearLinearDepth2 C) :
    ∃ (c : Layer C.prog 1 → Form n) (U : Submodule F (V n)),
      Collapse (layerFun C.prog 1) (output C 0) c ∧ n ≤ Fintype.card (Layer C.prog 2) + finrank F U ∧
      ∀ w ∈ U, ∀ i, c i w = 0 := by
  choose a b p q hq he using layer_two h.1
  let L := LinearMap.pi (fun j => (b j).l)
  let d := part C.prog 2 (C.outputs 0)
  refine ⟨_,L.ker,collect_terms _ _ d (fun j i => p j i • (b j).l) ?_,?_,?_⟩
  · intro w x y
    rw [cube_top h.1]
    refine sum_congr rfl fun j _ => congrArg (d j * ·) ?_
    rw [funext (he j), hq j h.2]
    have h0 : mixing (layerFun C.prog 1) (b j) 0 = fun z => b j z := by funext; simp [mixing]
    simp only [h0]
    rw [cube_qa (quad_mix (first_quad h.1) _ _), ← cube_ql (quad_mix (first_quad h.1) _ _),
      cube_mix]
    refine sum_congr rfl fun i _ => ?_
    rw [cube_ql (first_quad h.1 i)]
    simp [wed3]; ring
  · simpa only [finrank_pi, Fintype.card_fin] using rank_bound L
  · intro w hw i
    have hl (j) : (b j).l w = 0 := congrFun (LinearMap.mem_ker.mp hw) j
    simp [LinearMap.sum_apply, hl]

/-! The common kernel of the first layer permits arbitrary quartic cancellation. -/
lemma wedge_cost {X : Type} [AddCommGroup X] [Module F X] (a b : X →ₗ[F] F) (c : F) :
    CostTwo (fun x y => c * (a x * b y + a y * b x)) :=
  ⟨a,b,fun _ hx hy _ => by simp [hx, hy]⟩

lemma det_cost (a b l : Form n) (w : V n) : CostTwo (wed3 (wedge a b) l w) := by
  by_cases h : l w = 0
  · refine ⟨l, a w • b + b w • a, fun x hx he y => ?_⟩
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at he
    simp [wed3, wedge, h, hx, mul_comm (a x), he]
  have hl := (z2_eq_zero_or_one _).resolve_left h
  refine ⟨a + a w • l,b + b w • l,fun x hx hy y => ?_⟩
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hx hy
  unfold wed3 wedge
  grind only

lemma pol_mix {I : Type} [Fintype I] (g : I → V n → F) (a : Aff n) (c : I → F) (x y) :
    pol (mixing g a c) x y = ∑ i, c i * pol (g i) x y := by
  unfold mixing
  rw [pol_add, pol_aff, zero_add, pol_sum]
  simp only [pol_scale]

lemma constant_diff {I : Type} [Fintype I] {g : I → V n → F} (a : Aff n) (c : I → F)
    (w : V n) (h : ∀ i z, g i (z+w) = g i z) :
    diff w (mixing g a c) = fun _ => a.l w := by
  funext z
  simp only [diff, mixing, h, map_add]; grind only

lemma still_cube {I : Type} [Fintype I] {g : I → V n → F} (a b : Aff n) (p q : I → F)
    (w : V n) (h : ∀ i z, g i (z+w) = g i z) (x y) :
    cube (fun z => mixing g a p z * mixing g b q z) w x y =
    ∑ i, (b.l w * p i + a.l w * q i) * pol (g i) x y := by
  rw [cube, diff_prod, constant_diff a p w h, constant_diff b q w h, pol_add, pol_add]
  have hs (f : V n → F) (c : F) : pol (fun z => f z * c) x y = c * pol f x y := by
    unfold pol; ring
  have h0 (c : F) : pol (fun _ : V n => c) x y = 0 := by simp [pol]
  rw [hs, hs, h0, add_zero, pol_mix, pol_mix, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma pair_dim (I : Type) [Fintype I] : finrank F (I → F × F) = 2 * Fintype.card I := by
  rw [dim_prod, finrank_prod, finrank_self, mul_comm]

theorem general_layer_code {C : MCCircuit (3*k) 1} (h : mcCircuit_multDepth C ≤ 2)
    (hf : High k (output C 0)) :
    ∃ (U : Submodule F (V (3*k))) (L : Layer C.prog 1 → U →ₗ[F] F),
      3*k ≤ 2*Fintype.card (Layer C.prog 1) + finrank F U ∧
      ∀ w ≠ 0, k ≤ wt (fun i => L i w) := by
  obtain ⟨T,hT,hr⟩ := hf
  choose a b hab using layer_one h
  choose l r p q _ he using layer_two h
  let A := LinearMap.pi fun i => (a i).l.prod (b i).l
  let d := part C.prog 2 (C.outputs 0)
  let L := fun i => (∑ j, d j • (p j i • (r j).l + q j i • (l j).l)).domRestrict A.ker
  refine ⟨A.ker,L,by simpa only [dimV, pair_dim] using rank_bound A,fun w hw => ?_⟩
  have hs (i) (z) : layerFun C.prog 1 i (z+w.val) = layerFun C.prog 1 i z := by
    have hp : ((a i).l w.val,(b i).l w.val) = (0,0) :=
      congrFun (LinearMap.mem_ker.mp w.property) i
    simp at hp
    simp [hab,hp.1,hp.2]
  let G := fun i x y => L i w * wedge (a i).l (b i).l x y
  have heq (x y) : T w.val x y = ∑ i, G i x y := by
    rw [hT, cube_top h]
    simp_rw [funext (he _), still_cube _ _ _ _ _ hs, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    unfold G L
    rw [funext (hab i), pol_prod]
    simp only [LinearMap.domRestrict_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, LinearMap.add_apply, sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  have hu := rank_weight (T w.val) (fun i => L i w) G heq
    (fun i hi x y => by simp [G, hi]) (fun i => wedge_cost (a i).l (b i).l (L i w))
  have hl := hr w.val (fun h => hw (Subtype.ext h))
  omega

theorem general_depth2_layer1_ge_three_halves_k {C : MCCircuit (3*k) 1}
    (h : mcCircuit_multDepth C ≤ 2) (hf : High k (output C 0)) :
    3*k - 1 ≤ 2 * progLayerCount C.prog 1 := by
  rw [← layer_card]
  obtain ⟨U,L,hd,hw⟩ := general_layer_code h hf
  by_cases hu : 2 ≤ finrank F U
  · have := binary_two L hw hu; omega
  · omega

lemma first_polar {C : MCCircuit n m} (h : mcCircuit_multDepth C ≤ 2) (i : Layer C.prog 1) :
    ∃ a b : Form n, ∀ x y, pol (layerFun C.prog 1 i) x y = wedge a b x y := by
  obtain ⟨a,b,he⟩ := layer_one h i
  exact ⟨a.l,b.l,by rw [funext he]; exact pol_prod a b⟩

theorem global_code {C : MCCircuit (3*k) 1} (h : mcCircuit_multDepth C ≤ 2)
    (hf : High k (output C 0)) {c : Layer C.prog 1 → Form (3*k)}
    (hc : Collapse (layerFun C.prog 1) (output C 0) c) :
    ∃ L : Layer C.prog 1 → V (3*k) →ₗ[F] F × F × F,
      ∀ w ≠ 0, k ≤ wt (fun i => L i w) := by
  obtain ⟨T,hT,hr⟩ := hf
  choose a b hab using first_polar h
  let L := fun i => (a i).prod ((b i).prod (c i))
  refine ⟨L, fun w hw => ?_⟩
  let G := fun i => wed3 (pol (layerFun C.prog 1 i)) (c i) w
  have h0 (i) (hi : L i w = 0) (x y) : G i x y = 0 := by
    simp [L, Prod.ext_iff] at hi
    simp [G, wed3, hab, wedge, hi.1, hi.2.1, hi.2.2]
  have h2 (i) : CostTwo (G i) := by
    have he : pol (layerFun C.prog 1 i) = wedge (a i) (b i) := funext fun x => funext (hab i x)
    unfold G
    rw [he]
    exact det_cost _ _ _ _
  have hu := rank_weight (T w) (fun i => L i w) G (fun x y => (hT _ _ _).trans (hc w x y)) h0 h2
  have := hr w hw
  omega

theorem trilinear_rank_ge_fifteen_sevenths_k (hk : 1 ≤ k) {C : MCCircuit (3*k) 1}
    (h : mcCircuit_multDepth C ≤ 2) (hf : High k (output C 0))
    {c : Layer C.prog 1 → Form (3*k)} (hc : Collapse (layerFun C.prog 1) (output C 0) c) :
    45*k ≤ 21 * progLayerCount C.prog 1 + 7 * Nat.log 2 (8*k) + 21 := by
  have hl := general_depth2_layer1_ge_three_halves_k h hf
  rw [← layer_card] at hl ⊢
  obtain ⟨L,hL⟩ := global_code h hf hc
  have hp := shorten_log L (show finrank F (F × F × F) = 3 by simp [finrank_prod]) hL
    ((8*k-1)/7) (by omega) (by norm_num; omega)
  rw [dimV] at hp
  norm_num at hp
  omega

/-! Two codes from the common kernel of the linear multipliers. -/
lemma rigid_collapse {C : MCCircuit (3*k) 1} (h : mcCircuit_multDepth C ≤ 2)
    (hf : High k (output C 0)) {c : Layer C.prog 1 → Form (3*k)}
    (hc : Collapse (layerFun C.prog 1) (output C 0) c)
    (U : Submodule F (V (3*k))) (hu : ∀ w ∈ U, ∀ i, c i w = 0) :
    finrank F U ≤ 2*k ∧
    (finrank F U = 2*k → ∀ w ∉ U, k ≤ wt (fun i => c i w)) := by
  obtain ⟨T,hT,hr⟩ := hf
  have hs (w x y) : T w x y = T x w y := by rw [hT,hT,cube_swap]
  have ht (w x y) : T w x y = T w y x := by rw [hT,hT,cube_swap']
  have ha (w x) : T w x x = 0 := by rw [hT,cube_diag]
  have hi : ∀ w ∈ U, ∀ x ∈ U, ∀ y ∈ U, T w x y = 0 := by
    intro w hw x hx y hy
    rw [hT,hc]
    simp [wed3,hu _ hw,hu _ hx,hu _ hy]
  obtain ⟨hd,he⟩ := maximal_isotropic_rigidity T hs ht ha hr U hi
  refine ⟨hd,fun heq w hw => ?_⟩
  choose a b hab using first_polar h
  let G := fun i (x y : U) => c i w * wedge (a i) (b i) x.val y.val
  have hh (x y : U) : (pullBilin U.subtype (T w)) x y = ∑ i, G i x y := by
    change T w x.val y.val = _
    rw [hT,hc]
    simp [G, wed3, hu _ x.property, hu _ y.property, hab]
  have hb := rank_weight _ (fun i => c i w) _ hh (fun i h x y => by simp [G, h])
    (fun i => wedge_cost ((a i).domRestrict U) ((b i).domRestrict U) (c i w))
  rw [show altRank (pullBilin U.subtype (T w)) = _ from he heq w hw] at hb
  omega

theorem bilinear_codes (hk : 1 ≤ k) {C : MCCircuit (3*k) 1}
    (h : BilinearLinearDepth2 C) (hf : High k (output C 0)) :
    k ≤ Fintype.card (Layer C.prog 2) ∧
    (∃ (U : Submodule F (V (3*k))) (L : Layer C.prog 1 → U →ₗ[F] F × F),
      3*k ≤ Fintype.card (Layer C.prog 2) + finrank F U ∧ ∀ w ≠ 0, k ≤ wt (fun i => L i w)) ∧
    (Fintype.card (Layer C.prog 2) = k →
      ∃ S : Submodule F (Layer C.prog 1 → F), finrank F S = k ∧ ∀ v ∈ S, v ≠ 0 → k ≤ wt v) := by
  obtain ⟨c,U,hc,hd,hu⟩ := bilinear_collapse h
  obtain ⟨hle,he⟩ := rigid_collapse h.1 hf hc U hu
  refine ⟨by omega,?_,fun h₂ => ?_⟩
  · obtain ⟨T,hT,hr⟩ := hf
    choose a b hab using first_polar h.1
    let L := fun i => ((a i).prod (b i)).domRestrict U
    refine ⟨U,L,hd,fun w hw => ?_⟩
    let G := fun i => wed3 (pol (layerFun C.prog 1 i)) (c i) w.val
    have h0 (i) (hi : L i w = 0) (x y) : G i x y = 0 := by
      simp [L] at hi
      simp [G,wed3,hab,wedge,hu _ w.property,hi.1,hi.2]
    have h2 (i) : CostTwo (G i) := by
      have eq : pol (layerFun C.prog 1 i) = wedge (a i) (b i) := funext fun x => funext (hab i x)
      unfold G
      rw [eq]
      exact det_cost _ _ _ _
    have hb := rank_weight (T w.val) (fun i => L i w) G
      (fun x y => (hT _ _ _).trans (hc w.val x y)) h0 h2
    have := hr w.val (fun h => hw (Subtype.ext h))
    omega
  · let P := LinearMap.pi c
    have heq : finrank F U = 2*k := by omega
    have hp (w) (hw : w ∉ U) : k ≤ wt (P w) := he heq w hw
    have hk' : P.ker = U := by
      apply le_antisymm
      · intro w hw
        by_contra hn
        have := hp w hn
        rw [LinearMap.mem_ker.mp hw] at this
        simp [wt] at this
        omega
      · exact fun w hw => LinearMap.mem_ker.mpr (funext (hu w hw))
    have hr := P.finrank_range_add_finrank_ker
    rw [hk', dimV] at hr
    refine ⟨P.range, by omega, ?_⟩
    rintro _ ⟨w,rfl⟩ hw
    exact hp w (fun h => hw (funext (hu w h)))

theorem bilinearLinearDepth2_codeMC_plotkin_all_k (hk : 1 ≤ k) {C : MCCircuit (3*k) 1}
    (h : BilinearLinearDepth2 C) (hf : High k (output C 0)) :
    20*k ≤ 6*C.mcSize + 3*Nat.log 2 (4*k) + 6 := by
  obtain ⟨h₂,⟨U,L,hd,hw⟩,_⟩ := bilinear_codes hk h hf
  have h₁ := general_depth2_layer1_ge_three_halves_k h.1 hf
  rw [← layer_card] at h₁
  have hp := shorten_log L (show finrank F (F × F) = 2 by simp [finrank_prod]) hw
    ((4*k-1)/3) (by omega) (by norm_num; omega)
  norm_num at hp
  rw [size_layers h.1]
  omega

theorem bilinearLinearDepth2_trGF2k (hk : 1 ≤ k) {C : MCCircuit (3*k) 1}
    (h : BilinearLinearDepth2 C) (he : C.computes (trGF2kTripleMul k hk)) :
    20*k ≤ 6*C.mcSize + 3*Nat.log 2 (4*k) + 6 :=
  bilinearLinearDepth2_codeMC_plotkin_all_k hk h (trace_high hk he)

theorem bilinearLinearDepth2_trF8_lower {C : MCCircuit (3*3) 1}
    (h : BilinearLinearDepth2 C) (hf : High 3 (output C 0)) : 9 ≤ C.mcSize := by
  have h₁ := general_depth2_layer1_ge_three_halves_k h.1 hf
  rw [← layer_card] at h₁
  have hs := size_layers h.1
  obtain ⟨h₂,⟨U,L,hd,hw⟩,he⟩ := bilinear_codes (by decide) h hf
  by_contra! hn
  by_cases ha : Fintype.card (Layer C.prog 2) = 3
  · obtain ⟨S,hdim,hdist⟩ := he ha
    have hp := shorten (fun i => (LinearMap.proj i : (Layer C.prog 1 → F) →ₗ[F] F).domRestrict S)
      (finrank_self F) (fun x hx => hdist x x.property (fun he => hx (Subtype.ext he)))
      (Fintype.card (Layer C.prog 1)) le_rfl
    rw [hdim] at hp
    norm_num at hp
    omega
  · have hp := shorten L (show finrank F (F × F) = 2 by simp [finrank_prod]) hw 3 (by omega)
    have he' := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 3 ≤ finrank F U - 2*(Fintype.card (Layer C.prog 1)-3) by omega)
    norm_num at hp he'
    omega

/-! Polarization of a product of quadratics. -/
abbrev Pairing (n : ℕ) := V n → V n → F

def Joined (A B : Pairing n) : Prop :=
  ∀ u x y z, wed3 A (B u) x y z + wed3 B (A u) x y z = 0

def Simple (A : Pairing n) := ∃ a b : Form n, A = wedge a b

lemma Joined.symm {A B : Pairing n} (h : Joined A B) : Joined B A := by
  intro u x y z; rw [add_comm]; exact h _ _ _ _

lemma Joined.add {A B : Pairing n} (h : Joined A B) : Joined A (fun x y => A x y + B x y) := by
  intro u x y z
  have := h u x y z
  unfold wed3 at *
  grind only

lemma joined_of_cubic {f g : V n → F} (hf : Quad f) (hg : Quad g)
    (h : Cubic (fun z => f z * g z)) : Joined (pol f) (pol g) := by
  intro u x y z
  obtain ⟨a,ha,ha'⟩ := diff_repr hf u
  obtain ⟨b,hb,hb'⟩ := diff_repr hg u
  have hh := h u x y z
  rw [diff_prod,funext ha,funext hb,cube_add,cube_add,quad_prod a b,
    cube_qa hf b,cube_qa hg a,add_zero] at hh
  simpa only [wed3,ha',hb'] using hh

lemma pol_symm (f : V n → F) (x y) : pol f x y = pol f y x := by
  rw [pol,pol,add_comm x y]; ring

lemma polar_row {f : V n → F} (h : Quad f) (u) : ∃ a : Form n, ∀ x, pol f u x = a x := by
  obtain ⟨B,hB⟩ := polar_bil h
  exact ⟨B u,fun x => (hB _ _).symm⟩

lemma simple_pivot {a b : Form n} {u v : V n} (h : wedge a b u v = 1) :
    wedge a b = wedge (a u • b + b u • a) (a v • b + b v • a) := by
  funext x y
  have hm : wedge a b x y = wedge a b u v * wedge a b x y := by rw [h,one_mul]
  rw [hm]
  simp only [wedge,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  grind only

lemma separate_rows {c d : Form n} (hc : c ≠ 0) (he : c ≠ d) :
    ∃ x, c x = 1 ∧ d x = 0 := by
  obtain ⟨u,hu⟩ : ∃ x, c x = 1 := by
    by_contra! h; exact hc (LinearMap.ext fun x => (z2_eq_zero_or_one _).resolve_right (h x))
  by_cases h : d u = 0
  · exact ⟨u,hu,h⟩
  have hd := (z2_eq_zero_or_one _).resolve_left h
  obtain ⟨v,hv⟩ : ∃ v, c v ≠ d v := by
    by_contra! hn; exact he (LinearMap.ext hn)
  rcases z2_eq_zero_or_one (c v) with h₁|h₁ <;>
    rcases z2_eq_zero_or_one (d v) with h₂|h₂
  · exact (hv (h₁.trans h₂.symm)).elim
  · exact ⟨u+v,by simp [hu,hd,h₁,h₂]⟩
  · exact ⟨v,h₁,h₂⟩
  · exact (hv (h₁.trans h₂.symm)).elim

lemma split_pair {c d : Form n} {P : Pairing n}
    (hc : ∀ x y z, wed3 P c x y z = 0) (hd : ∀ x y z, wed3 P d x y z = 0)
    (h₁ : c ≠ 0) (h₂ : d ≠ 0) (h₃ : c ≠ d) :
    (∀ x y, P x y = 0) ∨ P = wedge c d := by
  obtain ⟨u,hcu,hdu⟩ := separate_rows h₁ h₃
  obtain ⟨v,hdv,_⟩ := separate_rows h₂ (Ne.symm h₃)
  have he (x) : P u x = d x * P v u := by
    have h := hd v u x; rw [wed3, hdv, hdu] at h; grind only
  have he' (x y) : P x y = P v u * wedge c d x y := by
    have h := hc u x y; rw [wed3,hcu,he,he] at h; unfold wedge; grind only
  rcases z2_eq_zero_or_one (P v u) with h|h
  · exact Or.inl fun x y => by rw [he',h,zero_mul]
  · exact Or.inr (by funext x y; rw [he',h,one_mul])

lemma pivot_rows {f g : V n → F} (hf : Quad f) (hg : Quad g) (h : Joined (pol f) (pol g))
    {u v} (hp : pol f u v = 1) :
    ∃ a b c d : Form n, (∀ x, pol f u x = a x) ∧ (∀ x, pol f v x = b x) ∧
      (∀ x, pol g u x = c x) ∧ (∀ x, pol g v x = d x) ∧
      ∀ x y, pol g x y = wedge a d x y + wedge b c x y + pol g u v * pol f x y := by
  obtain ⟨a,ha⟩ := polar_row hf u
  obtain ⟨b,hb⟩ := polar_row hf v
  obtain ⟨c,hc⟩ := polar_row hg u
  obtain ⟨d,hd⟩ := polar_row hg v
  refine ⟨a,b,c,d,ha,hb,hc,hd,fun x y => ?_⟩
  have he := h u v x y
  simp only [wed3, hp, ha, hb, hc, hd] at he
  rw [hc]
  unfold wedge
  grind only

/-- Split off a pivot pair in the first polar. Two independent rows of the
second polar force the residual to vanish or to be their exterior product. -/
lemma pivot_simple {f g : V n → F} (hf : Quad f) (hg : Quad g) (h : Joined (pol f) (pol g))
    {u v} (hp : pol f u v = 1) (hz : pol g u v = 0) :
    Simple (pol f) ∨ Simple (pol g) ∨ Simple (pol (fun z => f z + g z)) := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,hg'⟩ := pivot_rows hf hg h hp
  simp only [hz,zero_mul,add_zero] at hg'
  by_cases h₁ : c = 0
  · exact Or.inr (Or.inl ⟨a,d,by funext x y; simp [hg',h₁,wedge]⟩)
  by_cases h₂ : d = 0
  · exact Or.inr (Or.inl ⟨b,c,by funext x y; simp [hg',h₂,wedge]⟩)
  by_cases h₃ : c = d
  · exact Or.inr (Or.inl ⟨a+b,d,by funext x y; simp [hg',h₃,wedge]; ring⟩)
  let P := fun x y => pol f x y + wedge a b x y
  have h₄ (x y z) : wed3 P c x y z = 0 := by
    have hh := h u x y z
    simp only [wed3, ha, hc, hg', wedge] at hh
    unfold wed3 P wedge
    grind only
  have h₅ (x y z) : wed3 P d x y z = 0 := by
    have hh := h v x y z
    simp only [wed3, hb, hd, hg', wedge] at hh
    unfold wed3 P wedge
    grind only
  rcases split_pair h₄ h₅ h₁ h₂ h₃ with hs|hs
  · exact Or.inl ⟨a,b,by funext x y; have := hs x y; unfold P at this; grind only⟩
  · refine Or.inr (Or.inr ⟨a+c,b+d,?_⟩)
    funext x y
    have hxy := congrFun (congrFun hs x) y
    simp only [P,wedge] at hxy
    simp only [pol_add,hg',wedge,LinearMap.add_apply]
    grind only

lemma quad_add {f g : V n → F} (hf : Quad f) (hg : Quad g) : Quad (fun x => f x + g x) := by
  intro w u v; rw [cube_add, hf, hg, add_zero]

theorem pfaffian_alternative {f g : V n → F} (hf : Quad f) (hg : Quad g) (h : Joined (pol f) (pol g)) :
    Simple (pol f) ∨ Simple (pol g) ∨ Simple (pol (fun z => f z + g z)) := by
  by_cases he : ∀ u v, pol f u v = 0
  · exact Or.inl ⟨0,0,by funext x y; simp [he,wedge]⟩
  push Not at he
  obtain ⟨u,v,hu⟩ := he
  have hp := (z2_eq_zero_or_one _).resolve_left hu
  rcases z2_eq_zero_or_one (pol g u v) with hz | hz
  · exact pivot_simple hf hg h hp hz
  · have hj : Joined (pol f) (pol (fun x => f x + g x)) := by
      simpa only [show pol (fun x => f x + g x) = _ from funext fun x => funext (pol_add f g x)] using h.add
    rcases pivot_simple hf (quad_add hf hg) hj hp (by rw [pol_add,hp,hz,z2_add_self]) with h'|h'|h'
    · exact Or.inl h'
    · exact Or.inr (Or.inr h')
    · have e : (fun x => f x + (f x + g x)) = g := by funext x; grind only
      rw [e] at h'
      exact Or.inr (Or.inl h')

/-! An affine correction on the support of a simple quadratic suffices. -/
/-- The four-vector Pfaffian vanishes on a simple form. -/
def pf (A : Pairing n) (u v x y : V n) :=
  A u v * A x y + A u x * A v y + A u y * A v x

theorem pfaffian_sum_zero {f g : V n → F} (hf : Quad f) (hg : Quad g)
    (hc : Cubic (fun x => f x*g x)) (ha : ¬ Simple (pol f)) (hb : ¬ Simple (pol g))
    (u v x y) : pf (pol (fun z => f z + g z)) u v x y = 0 := by
  obtain ⟨a,b,he⟩ := ((pfaffian_alternative hf hg (joined_of_cubic hf hg hc)).resolve_left ha).resolve_left hb
  rw [he]; unfold pf wedge; grind only

lemma pol_ll (a b : Form n) (x y) :
    pol (fun z => a z * b z) x y = wedge a b x y := by simpa using pol_prod ⟨0,a⟩ ⟨0,b⟩ x y

lemma simple_rep {f : V n → F} {a b : Form n} (h : pol f = wedge a b) :
    ∃ l : Aff n, ∀ x, f x = a x * b x + l x := by
  obtain ⟨l,hl⟩ := of_pol_zero (f := fun x => f x + a x * b x)
    (by intro x y; rw [pol_add,pol_ll,h,z2_add_self])
  exact ⟨l,fun x => by have := hl x; grind only⟩

lemma simple_contact {f g : V n → F} (hf : Quad f) (hg : Quad g)
    (h : Joined (pol f) (pol g)) (hs : Simple (pol f)) :
    ∃ l m : Aff n, ∀ x, f x * g x = f x * m x + g x * l x + l x * m x := by
  by_cases hz : ∀ u v, pol f u v = 0
  · obtain ⟨l,hl⟩ := of_pol_zero hz
    exact ⟨l,⟨0,0⟩,fun x => by simp [hl,mul_comm]⟩
  push Not at hz
  obtain ⟨u,v,hu⟩ := hz
  have hp := (z2_eq_zero_or_one _).resolve_left hu
  obtain ⟨a,b,c,d,ha,hb,_,_,hr⟩ := pivot_rows hf hg h hp
  have hab : pol f = wedge a b := by
    obtain ⟨s,t,he⟩ := hs
    have heq (w : V n) : pol f w = ⇑(s w • t + t w • s) := by
      funext x; rw [he]; simp [wedge,mul_comm]
    rw [show a = _ from LinearMap.ext (fun x => (ha x).symm.trans (congrFun (heq u) x)),
        show b = _ from LinearMap.ext (fun x => (hb x).symm.trans (congrFun (heq v) x)), he]
    exact simple_pivot (by rwa [← he])
  obtain ⟨l,hl⟩ := simple_rep hab
  let r := pol g u v
  obtain ⟨m,hm⟩ := of_pol_zero (f := fun x => g x + a x*d x + b x*c x + r*(a x*b x)) (by
    intro x y
    rw [pol_add,pol_add,pol_add,pol_scale,pol_ll,pol_ll,pol_ll,hr,hab]
    unfold r; grind only)
  refine ⟨l,⟨m.c+r,m.l+c+d⟩,fun x => ?_⟩
  have h₁ := hl x
  have h₂ := hm x
  simp only [LinearMap.add_apply]
  rcases z2_eq_zero_or_one (a x) with h₃ | h₃ <;>
    rcases z2_eq_zero_or_one (b x) with h₄ | h₄ <;> grind only

def GateCollapse (f g : V n → F) :=
  ∃ s t : Form n, ∀ w x y, cube (fun z => f z * g z) w x y =
    wed3 (pol f) s w x y + wed3 (pol g) t w x y

lemma contact_collapse {f g : V n → F} (hf : Quad f) (hg : Quad g)
    (h : Joined (pol f) (pol g)) (hs : Simple (pol f)) : GateCollapse f g := by
  obtain ⟨l,m,he⟩ := simple_contact hf hg h hs
  refine ⟨m.l,l.l,fun w x y => ?_⟩
  rw [funext he,cube_add,cube_add,quad_prod l m,add_zero,cube_qa hf m,cube_qa hg l]

lemma gate_collapse {f g : V n → F} (hf : Quad f) (hg : Quad g)
    (h : Joined (pol f) (pol g)) : GateCollapse f g := by
  rcases pfaffian_alternative hf hg h with hs|hs|hs
  · exact contact_collapse hf hg h hs
  · obtain ⟨s,t,he⟩ := contact_collapse hg hf h.symm hs
    exact ⟨t,s,fun w x y => by simpa [mul_comm,add_comm] using he w x y⟩
  · have hj : Joined (pol f) (pol (fun x => f x + g x)) := by
      simpa only [show pol (fun x => f x + g x) = _ from funext fun x => funext (pol_add f g x)] using h.add
    obtain ⟨s,t,he⟩ := contact_collapse (quad_add hf hg) hf hj.symm hs
    refine ⟨s+t,s,fun w x y => ?_⟩
    have hh := he w x y
    rw [show (fun z => (f z + g z)*f z) = (fun z => f z + f z*g z) by
      funext z; rw [add_mul,z2_mul_self,mul_comm (g z)],cube_add,hf,zero_add] at hh
    rw [hh]
    simp only [wed3,pol_add,LinearMap.add_apply]; ring

lemma collapse_top_gate {C : MCCircuit n 1} (h : mcCircuit_multDepth C ≤ 2)
    (j : Layer C.prog 2) (hj : Cubic (layerFun C.prog 2 j)) :
    ∃ c, Collapse (layerFun C.prog 1) (layerFun C.prog 2 j) c := by
  obtain ⟨a,b,p,q,_,he⟩ := layer_two h j
  rw [funext he] at hj ⊢
  have hf := quad_mix (first_quad h) a p
  have hg := quad_mix (first_quad h) b q
  obtain ⟨s,t,hh⟩ := gate_collapse hf hg (joined_of_cubic hf hg hj)
  refine ⟨fun i => p i • s + q i • t, fun w x y => ?_⟩
  rw [hh]
  simp only [wed3,pol_mix,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,mul_sum,
    ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem deg3_depth2_pfaffian_collapse {C : MCCircuit n 1} (h : mcCircuit_multDepth C ≤ 2)
    (h₃ : IsDeg3Program C.prog) :
    ∃ c, Collapse (layerFun C.prog 1) (output C 0) c := by
  choose c hc using fun j => collapse_top_gate h j (h₃ _)
  refine ⟨_,collect_terms _ _ (part C.prog 2 (C.outputs 0)) c ?_⟩
  intro w x y
  rw [cube_top h]
  exact sum_congr rfl fun j _ => by rw [hc j]

theorem deg3_depth2_trGF2k (hk : 1 ≤ k) {C : MCCircuit (3*k) 1}
    (h : mcCircuit_multDepth C ≤ 2) (h₃ : IsDeg3Program C.prog)
    (he : C.computes (trGF2kTripleMul k hk)) :
    45*k ≤ 21 * progLayerCount C.prog 1 + 7 * Nat.log 2 (8*k) + 21 := by
  obtain ⟨_,hc⟩ := deg3_depth2_pfaffian_collapse h h₃
  exact trilinear_rank_ge_fifteen_sevenths_k hk h (trace_high hk he) hc

theorem general_depth2_trGF2k (hk : 1 ≤ k) {C : MCCircuit (3*k) 1}
    (h : mcCircuit_multDepth C ≤ 2) (he : C.computes (trGF2kTripleMul k hk)) :
    3*k-1 ≤ 2*progLayerCount C.prog 1 :=
  general_depth2_layer1_ge_three_halves_k h (trace_high hk he)

/-! One second-layer gate cannot realize the six-variable tensor. -/
lemma quad_of_pol {f : V n → F} (B : Bil (V n)) (h : ∀ x y, B x y = pol f x y) : Quad f := by
  intro w x y
  have hh := DFunLike.congr_fun (map_add B x y) w
  simp only [LinearMap.add_apply,h,pol] at hh
  simp only [cube,pol,diff,zero_add]
  grind only

lemma single_obstruction {f : V (3*2) → F} {A B : Pairing (3*2)} {s t : Form (3*2)}
    (hf : High 2 f) (he : ∀ w x y, cube f w x y = wed3 A s w x y + wed3 B t w x y)
    (hs : Simple A ∨ Simple B ∨ Simple (fun x y => A x y + B x y)) : False := by
  obtain ⟨T,hT,hr⟩ := hf
  let U := (s.prod t).ker
  have hu (w) (hw : w ∈ U) : s w = 0 ∧ t w = 0 := by
    simpa [U, LinearMap.mem_ker] using hw
  have hi : ∀ w ∈ U, ∀ x ∈ U, ∀ y ∈ U, T w x y = 0 := by
    intro w hw x hx y hy
    rw [hT,he]
    simp [wed3,(hu _ hw).1,(hu _ hw).2,(hu _ hx).1,(hu _ hx).2,(hu _ hy).1,(hu _ hy).2]
  obtain ⟨hd,heq⟩ := maximal_isotropic_rigidity T
    (fun _ _ _ => by rw [hT,hT,cube_swap]) (fun _ _ _ => by rw [hT,hT,cube_swap'])
    (fun _ _ => by rw [hT,cube_diag]) hr U hi
  have hu' : finrank F U = 4 := by
    have := rank_bound (s.prod t)
    rw [dimV, finrank_prod,finrank_self] at this
    unfold U at *; omega
  have out (l : Form (3*2)) : ∃ w ∉ U, l w = 0 := by
    by_contra! hn
    have hle : l.ker ≤ U := fun x hx => by
      by_contra hh; exact hn x hh hx
    have := Submodule.finrank_mono hle
    have := rank_bound l
    rw [dimV,finrank_self] at this
    omega
  have bad (w) (hw : w ∉ U) (hh : Simple (fun x y => s w * A x y + t w * B x y)) : False := by
    obtain ⟨a,b,hab⟩ := hh
    have hle := rank_via_kernel (pullBilin U.subtype (T w)) ((a.prod b).domRestrict U)
      (fun x hx y => by
        change T w x.val y.val = 0
        rw [hT,he,wed3,wed3,(hu _ x.property).1,(hu _ x.property).2,
          (hu _ y.property).1,(hu _ y.property).2]
        have hxy : s w * A x.val y.val + t w * B x.val y.val = wedge a b x.val y.val :=
          congrFun (congrFun hab x.val) y.val
        simp at hx
        simpa [wedge,hx.1,hx.2] using hxy)
    rw [finrank_prod,finrank_self,show altRank (pullBilin U.subtype (T w)) = _ from heq hu' w hw] at hle
    omega
  rcases hs with h|h|h
  · obtain ⟨w,hw,ht⟩ := out t
    have h₁ : s w = 1 := (z2_eq_zero_or_one _).resolve_left (fun hh =>
      hw (LinearMap.mem_ker.mpr (Prod.ext hh ht)))
    exact bad w hw (by simpa [h₁,ht] using h)
  · obtain ⟨w,hw,hs⟩ := out s
    have h₁ : t w = 1 := (z2_eq_zero_or_one _).resolve_left (fun hh =>
      hw (LinearMap.mem_ker.mpr (Prod.ext hs hh)))
    exact bad w hw (by simpa [h₁,hs] using h)
  · obtain ⟨w,hw,hst⟩ := out (s+t)
    rw [LinearMap.add_apply] at hst
    have h₁ : s w = 1 := (z2_eq_zero_or_one _).resolve_left (fun hh =>
      hw (LinearMap.mem_ker.mpr (Prod.ext hh (by simpa [hh] using hst))))
    have h₂ : t w = 1 := by grind only
    exact bad w hw (by simpa [h₁,h₂] using h)

theorem general_depth2_trF4_lower {C : MCCircuit (3*2) 1}
    (h : mcCircuit_multDepth C ≤ 2) (hf : High 2 (output C 0)) : 5 ≤ C.mcSize := by
  have hs := size_layers h
  have h₁ := general_depth2_layer1_ge_three_halves_k h hf
  rw [← layer_card] at h₁
  by_contra! hn
  have hu : Subsingleton (Layer C.prog 2) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  let d := part C.prog 2 (C.outputs 0)
  obtain ⟨j,hj⟩ : ∃ j, d j = 1 := by
    by_contra! hz
    have hd (i) : d i = 0 := (z2_eq_zero_or_one _).resolve_right (hz i)
    obtain ⟨T,hT,hr⟩ := hf
    let w : V (3*2) := fun _ => 1
    have hl := hr w (fun h => one_ne_zero (congrFun h 0))
    have ht : T w = 0 := by
      refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
      rw [hT, cube_top h]
      exact sum_eq_zero (fun i _ => by rw [show part _ _ _ i = _ from hd i,zero_mul])
    rw [ht] at hl
    unfold altRank at hl
    have hz : (0 : Bil (V (3*2))).range = ⊥ := LinearMap.range_eq_bot.mpr rfl
    rw [hz,finrank_bot] at hl
    omega
  obtain ⟨a,b,p,q,_,he⟩ := layer_two h j
  have hc (w x y) : cube (output C 0) w x y = cube (layerFun C.prog 2 j) w x y := by
    rw [cube_top h, sum_eq_single_of_mem j (mem_univ _) (fun i _ hn => (hn (hu.elim _ _)).elim), show part _ _ _ j = _ from hj,one_mul]
  have h₃ : Cubic (layerFun C.prog 2 j) := by
    obtain ⟨T,hT,_⟩ := hf
    exact fun w => quad_of_pol (T w) (fun x y => (hT w x y).trans (hc w x y))
  rw [funext he] at h₃
  have ha := quad_mix (first_quad h) a p
  have hb := quad_mix (first_quad h) b q
  have hj' := joined_of_cubic ha hb h₃
  obtain ⟨s,t,ht⟩ := gate_collapse ha hb hj'
  refine single_obstruction hf (A := pol (mixing (layerFun C.prog 1) a p))
    (B := pol (mixing (layerFun C.prog 1) b q)) (s := s) (t := t) ?_ ?_
  · intro w x y; rw [hc,funext he,ht]
  · simpa only [show pol (fun z => mixing (layerFun C.prog 1) a p z +
        mixing (layerFun C.prog 1) b q z) = _ from
      funext fun x => funext (pol_add (mixing (layerFun C.prog 1) a p) (mixing (layerFun C.prog 1) b q) x)] using
        pfaffian_alternative ha hb hj'

/-! Constructive realizations. Free linear combinations are compiled into actual masks. -/
def Available (P : MCProgram n m) (d : ℕ) (f : V n → F) :=
  ∃ L : MCAffine (n+m), affDepth (progWireDepth P) L ≤ d ∧ ∀ x, aff L (wires P x) = f x

lemma available_linear (P : MCProgram n m) (l : Form n) : Available P 0 l := by
  induction P with
  | nil =>
    let L : MCAffine n := ⟨false,fun i => z2ToBool (l (Pi.single i 1))⟩
    refine ⟨L, by rw [depth_bound]; simp [progWireDepth],fun x => ?_⟩
    have he : ∑ i, x i • (Pi.single i 1 : V n) = x := by
      funext j; simp [Pi.single_apply]
    have hh := congrArg l he
    have hw : wires .nil x = x := (encode n).symm_apply_apply _
    rw [hw,aff,lin,dot_apply]
    simpa [L,encode,map_sum,mul_comm] using hh
  | snoc P g ih =>
    obtain ⟨L,hL,he⟩ := ih
    exact ⟨pad L,by rwa [pad_depth],fun x => by rw [pad_aff, he]⟩

lemma available_sum {I : Type} [Fintype I] {d : ℕ} {P : MCProgram n m}
    {f : I → V n → F} (h : ∀ i, Available P d (f i)) (c : I → F) :
    Available P d (fun x => ∑ i, c i * f i x) := by
  choose L hL he using h
  let A : MCAffine (n+m) := ⟨z2ToBool (∑ i, c i * boolToZ2 (L i).const),
    fun j => z2ToBool (∑ i, c i * boolToZ2 ((L i).mask j))⟩
  refine ⟨A,(depth_bound _ _ _).mpr ?_,fun x => ?_⟩
  · intro j hj
    by_contra hn
    have hz (i) : (L i).mask j = false :=
      Bool.eq_false_iff.mpr (fun h => hn ((depth_bound _ _ _).mp (hL i) j h))
    simp [A,hz,z2ToBool] at hj
  · simp_rw [← he]
    simp only [aff,lin,dot_apply,A,encode,Equiv.coe_fn_symm_mk,boolToZ2_z2ToBool,
      mul_add,sum_add_distrib,mul_sum,sum_mul,mul_assoc]
    rw [sum_comm (f := fun j i => c i * (boolToZ2 ((L i).mask j) * wires P x j))]

def Good (P : MCProgram n m) := oneLinear P ∧ ∀ i, progWireDepth P i ≤ 2

lemma extend_layer {t d : ℕ} {P : MCProgram n m} (hp : Good P) (hd : d ≤ 1)
    (f : Fin t → V n → F) (l : Fin t → Form n) (h : ∀ i, Available P d (f i)) :
    ∃ Q : MCProgram n (m+t), Good Q ∧
      (∀ a g, Available P a g → Available Q a g) ∧
      ∀ i, Available Q (d+1) (fun x => f i x * l i x) := by
  induction t with
  | zero => exact ⟨P,hp,fun _ _ h => h,fun i => i.elim0⟩
  | succ t ih =>
    obtain ⟨Q,hq,hs,he⟩ := ih (fun i => f i.castSucc) (fun i => l i.castSucc)
      (fun i => h i.castSucc)
    obtain ⟨L,hL,hl⟩ := hs _ _ (h (Fin.last t))
    obtain ⟨R,hR,hr⟩ := available_linear Q (l (Fin.last t))
    let g : MCGate (n+(m+t)) := ⟨L,R⟩
    have hlast : progWireDepth (Q.snoc g) (Fin.last (n+(m+t))) ≤ d+1 := by
      rw [dep_last]; unfold g; dsimp; omega
    have keep (a z) (hz : Available Q a z) : Available (Q.snoc g) a z := by
      obtain ⟨M,hM,hm⟩ := hz
      exact ⟨pad M,by rwa [pad_depth],fun x => by rw [pad_aff,hm]⟩
    refine ⟨Q.snoc g, ⟨⟨hq.1,Or.inr (Nat.eq_zero_of_le_zero hR)⟩,?_⟩,
      fun a z hz => keep _ _ (hs a z hz),?_⟩
    · intro i
      change Fin (n+(m+t)+1) at i
      cases i using Fin.lastCases with
      | last => omega
      | cast i => rw [dep_old]; exact hq.2 i
    intro i
    cases i using Fin.lastCases with
    | cast i => exact keep _ _ (he i)
    | last =>
      let j := Fin.last (n+(m+t))
      refine ⟨mcAffVar j, (depth_bound _ _ _).mpr ?_,fun x => ?_⟩
      · intro i hi
        simp [mcAffVar] at hi
        subst i; exact hlast
      · have ha {r} (u : Fin r) (v : V r) : aff (mcAffVar u) v = v u := by
          have h (i) : boolToZ2 (i == u) = if i = u then 1 else 0 := by
            by_cases h : i = u
            · simp [h]
            · rw [show (i == u) = false from Bool.eq_false_iff.mpr (by simpa using h)]
              simp [h]
          simp [aff,lin,dot_apply,mcAffVar,encode,h]
        rw [ha,wire_last]
        change aff L _ * aff R _ = _
        rw [hl,hr]

theorem compile_bilinear {t : ℕ} (a b : Fin m → Form n) (p : Fin t → Fin m → F)
    (l : Fin t → Form n) :
    ∃ C : MCCircuit n 1, C.mcSize = m+t ∧ BilinearLinearDepth2 C ∧
      ∀ x, output C 0 x = ∑ j, (∑ i, p j i * (a i x * b i x)) * l j x := by
  obtain ⟨P,hp,_,he⟩ := extend_layer (P := @MCProgram.nil n) (d := 0)
    ⟨trivial,by simp [progWireDepth]⟩ (by decide) (fun i => a i) b (fun i => available_linear _ _)
  obtain ⟨Q,hq,_,hh⟩ := extend_layer hp (by decide : 1 ≤ 1)
    (fun j x => ∑ i, p j i * (a i x * b i x)) l (fun j => available_sum he (p j))
  obtain ⟨A,_,hA⟩ := available_sum hh (fun _ => 1)
  let C : MCCircuit n 1 := ⟨_,Q,fun _ => A⟩
  refine ⟨C, by simp [C],⟨Finset.sup_le (fun i _ => hq.2 i),hq.1⟩, fun x => ?_⟩
  refine (aff_eval A _).trans ?_
  simpa [wires] using hA x

def coord1 (k : ℕ) : V (3*k) →ₗ[F] V k := (LinearMap.fst _ _ _).comp (blocks k).toLinearMap
def coord2 (k : ℕ) : V (3*k) →ₗ[F] V k :=
  (LinearMap.fst _ _ _).comp ((LinearMap.snd _ _ _).comp (blocks k).toLinearMap)
def coord3 (k : ℕ) : V (3*k) →ₗ[F] V k :=
  (LinearMap.snd _ _ _).comp ((LinearMap.snd _ _ _).comp (blocks k).toLinearMap)

lemma trace_expand (hk : 1 ≤ k) (x y z : V k) :
    trProd hk x y z =
    ∑ j, (∑ i, ∑ l, trProd hk (Pi.single i 1) (Pi.single l 1) (Pi.single j 1) *
      (x i * y l)) * z j := by
  have ex (u : V k) : ∑ i, u i • (Pi.single i 1 : V k) = u := by
    funext j; simp [Pi.single_apply]
  change trTensor hk x y z = _
  conv_lhs => rw [← ex z, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul,mul_comm]
  congr 1
  conv_lhs => rw [← ex x, map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  conv_lhs => rw [← ex y]
  simp only [map_smul,LinearMap.smul_apply, map_sum,LinearMap.sum_apply,smul_eq_mul]
  refine sum_congr rfl fun l _ => ?_
  change _ * (_ * trProd hk _ _ _) = _
  ring

/-! Symmetric bilinear forms in dimensions two and three. -/
def entry (hk : 1 ≤ k) (j i l : Fin k) :=
  trProd hk (Pi.single i 1) (Pi.single l 1) (Pi.single j 1)

lemma entry_symm (hk : 1 ≤ k) (j i l : Fin k) : entry hk j i l = entry hk j l i := by
  unfold entry trProd; rw [mul_comm (fieldVec hk (Pi.single i 1))]

lemma compile_trace (hk : 1 ≤ k) (a : Fin m → Form k) (p : Fin k → Fin m → F)
    (h : ∀ (j : Fin k) (x y : V k), (∑ i, p j i * (a i x * a i y)) =
      ∑ i, ∑ l, entry hk j i l * (x i * y l)) :
    ∃ C : MCCircuit (3*k) 1, C.mcSize = m+k ∧ BilinearLinearDepth2 C ∧
      C.computes (trGF2kTripleMul k hk) := by
  obtain ⟨C,hs,hd,he⟩ := compile_bilinear (fun i => (a i).comp (coord1 k))
    (fun i => (a i).comp (coord2 k)) p (fun j => (LinearMap.proj j).comp (coord3 k))
  refine ⟨C,hs,hd,fun u => ?_⟩
  obtain ⟨x,rfl⟩ := (encode _).surjective u
  funext i
  rw [Subsingleton.elim i 0]
  apply boolToZ2_injective
  change output C 0 x = _
  rw [he]
  simp only [trGF2kTripleMul, Equiv.symm_apply_apply, boolToZ2_z2ToBool,
    LinearMap.comp_apply, LinearMap.proj_apply,h]
  rw [trace_expand]
  rfl

def sixForms : Fin 6 → Form 3 :=
  let u : Fin 3 → Form 3 := fun i => LinearMap.proj i
  ![u 0,u 1,u 2,u 0 + u 1,u 0 + u 2,u 1 + u 2]

def sixCoeffs (M : Fin 3 → Fin 3 → F) : Fin 6 → F :=
  ![M 0 0 + M 0 1 + M 0 2, M 1 1 + M 0 1 + M 1 2, M 2 2 + M 0 2 + M 1 2,
    M 0 1, M 0 2, M 1 2]

lemma six_products (M : Fin 3 → Fin 3 → F) (hs : ∀ i j, M i j = M j i) (x y : V 3) :
    (∑ i, sixCoeffs M i * (sixForms i x * sixForms i y)) =
      ∑ i, ∑ j, M i j * (x i * y j) := by
  simp [Fin.sum_univ_succ,sixCoeffs,sixForms]
  rw [hs 1 0, hs 2 0, hs 2 1]
  grind only

def threeForms : Fin 3 → Form 2 :=
  let u : Fin 2 → Form 2 := fun i => LinearMap.proj i
  ![u 0,u 1,u 0 + u 1]

def threeCoeffs (M : Fin 2 → Fin 2 → F) : Fin 3 → F :=
  ![M 0 0 + M 0 1, M 1 1 + M 0 1, M 0 1]

lemma three_products (M : Fin 2 → Fin 2 → F) (hs : ∀ i j, M i j = M j i) (x y : V 2) :
    (∑ i, threeCoeffs M i * (threeForms i x * threeForms i y)) =
      ∑ i, ∑ j, M i j * (x i * y j) := by
  simp [Fin.sum_univ_succ,threeCoeffs,threeForms]
  rw [hs 1 0]
  grind only

theorem bilinearLinearDepth2_trF8_eq_9 :
    (∀ C : MCCircuit (3*3) 1, BilinearLinearDepth2 C →
      C.computes (trGF2kTripleMul 3 (by decide)) → 9 ≤ C.mcSize) ∧
    (∃ C : MCCircuit (3*3) 1, C.mcSize = 9 ∧ BilinearLinearDepth2 C ∧
      C.computes (trGF2kTripleMul 3 (by decide))) := by
  have hk : 1 ≤ 3 := by decide
  exact ⟨fun _ h he => bilinearLinearDepth2_trF8_lower h (trace_high hk he),
    compile_trace hk sixForms (fun j => sixCoeffs (entry hk j))
      (fun j => six_products _ (entry_symm hk j))⟩

theorem general_depth2_trF4_eq_5 :
    (∀ C : MCCircuit (3*2) 1, mcCircuit_multDepth C ≤ 2 →
      C.computes (trGF2kTripleMul 2 (by decide)) → 5 ≤ C.mcSize) ∧
    (∃ C : MCCircuit (3*2) 1, C.mcSize = 5 ∧ BilinearLinearDepth2 C ∧
      C.computes (trGF2kTripleMul 2 (by decide))) := by
  have hk : 1 ≤ 2 := by decide
  exact ⟨fun _ h he => general_depth2_trF4_lower h (trace_high hk he),
    compile_trace hk threeForms (fun j => threeCoeffs (entry hk j))
      (fun j => three_products _ (entry_symm hk j))⟩

/-! Connection to the coordinate ANF filtration of Track 38. -/
lemma peel_monom (s : Finset (Fin n)) (h : s.card ≤ m+1) :
    ∃ (a : Aff n) (t : Finset (Fin n)), t.card ≤ m ∧
      ∀ x, monom s (encode n x) = monom t (encode n x) * a x := by
  by_cases hn : s.Nonempty
  · obtain ⟨i,hi⟩ := hn
    exact ⟨⟨0,LinearMap.proj i⟩,s.erase i, by rw [card_erase_of_mem hi]; omega,
      fun x => by rw [monom,← mul_prod_erase _ _ hi]; simp [monom,encode,mul_comm]⟩
  · exact ⟨⟨1,0⟩,∅,by simp,fun x => by simp [not_nonempty_iff_eq_empty.mp hn,monom]⟩

theorem cubic_of_polyLe {f : F2Fun n} (hf : f ∈ PolyLe n 3) :
    Cubic (fun x => f (encode _ x)) := by
  unfold PolyLe at hf
  refine Submodule.span_induction (p := fun (f : F2Fun n) _ => Cubic (fun x : V n => f (encode n x))) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨s,hs,rfl⟩
    obtain ⟨a,t,ht,ha⟩ := peel_monom (m := 2) s hs
    obtain ⟨b,u,hu,hb⟩ := peel_monom (m := 1) t ht
    obtain ⟨c,v,hv,hc⟩ := peel_monom (m := 0) u hu
    have he : (fun x => monom s (encode _ x)) = fun x => c x * b x * a x := by
      funext x; rw [ha,hb,hc,show v = ∅ by simpa using hv]; simp [monom]
    rw [he]
    intro w
    obtain ⟨B,hB⟩ := mk_bil (cube (fun z => c z*b z*a z) w) (cube_swap' _ _)
      (by intro x y z; simp only [cube_qa (quad_prod c b),wed3,pol_prod,wedge,map_add];ring)
    exact quad_of_pol B hB
  · intro w x y z; simp [cube,pol,diff]
  · intro a b _ _ ha hb w
    simp only [Pi.add_apply]
    rw [show diff w (fun x => a (encode _ x) + b (encode _ x)) =
      fun x => diff w (fun x => a (encode _ x)) x + diff w (fun x => b (encode _ x)) x by
        funext; unfold diff; ring]
    exact quad_add (ha w) (hb w)
  · intro c a _ ha w x y z
    simp only [Pi.smul_apply,smul_eq_mul]
    have hh : diff w (fun t => c * a (encode n t)) = fun t => c * diff w (fun u => a (encode n u)) t :=
      by funext t; unfold diff; rw [mul_add]
    rw [hh,cube_scale]
    exact mul_eq_zero_of_right _ (ha w x y z)

lemma program_of_anf (P : MCProgram n m)
    (h : ∀ i, (fun x => boolToZ2 (P.evalWires x i)) ∈ PolyLe n 3) : IsDeg3Program P :=
  fun i => cubic_of_polyLe (n := n) (f := fun x => boolToZ2 (P.evalWires x i)) (h i)

/-! The integer bound crosses the n−1 threshold for every k ≥ 3
once equality in the isotropic dimension bound is used. -/
lemma log_estimate (hk : 5 ≤ k) : 3*Nat.log 2 (4*k) < 2*k+3 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases h : k ≤ 6
    · interval_cases k <;> decide
    have hi := ih (k-2) (by omega) (by omega)
    have hl := Nat.log_mono_right (b := 2) (show 4*k ≤ 4*(k-2)*2 by omega)
    rw [Nat.log_mul_base (by decide) (by omega)] at hl
    omega

lemma pow_twice (hk : 3 ≤ k) : 2*k < 2^k := by
  induction k,hk using Nat.le_induction with
  | base => decide
  | succ i hi ih => rw [pow_succ]; omega

theorem bilinearLinearDepth2_beyond (hk : 3 ≤ k) {C : MCCircuit (3*k) 1}
    (h : BilinearLinearDepth2 C) (hf : High k (output C 0)) : 3*k ≤ C.mcSize := by
  by_cases h3 : k = 3
  · subst k; exact bilinearLinearDepth2_trF8_lower h hf
  obtain ⟨h₂,⟨U,L,hd,hw⟩,he⟩ := bilinear_codes (by omega) h hf
  have h₁ := general_depth2_layer1_ge_three_halves_k h.1 hf
  rw [← layer_card] at h₁
  have hs := size_layers h.1
  by_contra! hn
  by_cases ha : Fintype.card (Layer C.prog 2) = k
  · obtain ⟨S,hdim,hdist⟩ := he ha
    have hp := shorten (fun i => (LinearMap.proj i : (Layer C.prog 1 → F) →ₗ[F] F).domRestrict S)
      (finrank_self F) (fun x hx => hdist x x.property (fun he => hx (Subtype.ext he)))
      (Fintype.card (Layer C.prog 1)) le_rfl
    rw [hdim] at hp
    norm_num at hp
    exact (pow_twice hk).not_ge ((Nat.le_mul_of_pos_right _ (by omega)).trans hp)
  have hp := shorten_log L (show finrank F (F × F) = 2 by simp [finrank_prod]) hw
    ((4*k-1)/3) (by omega) (by norm_num; omega)
  norm_num at hp
  by_cases h4 : k = 4
  · subst k
    norm_num at hp
    omega
  · have := log_estimate (k := k) (by omega); omega

/-! Concrete trilinear identity modulo quadratics. -/
theorem trilinear_mod_quad {C : MCCircuit n 1} (h : mcCircuit_multDepth C ≤ 2)
    (h₃ : IsDeg3Program C.prog) :
    ∃ a b c : Layer C.prog 1 → Form n,
      (∀ i, pol (layerFun C.prog 1 i) = wedge (a i) (b i)) ∧
      Quad (fun z => output C 0 z + ∑ i, a i z * b i z * c i z) := by
  obtain ⟨c,hc⟩ := deg3_depth2_pfaffian_collapse h h₃
  choose a b he using first_polar h
  have hp (i) : pol (layerFun C.prog 1 i) = wedge (a i) (b i) :=
    funext fun x => funext (he i x)
  refine ⟨a,b,c,hp,fun w x y => ?_⟩
  rw [cube_add,hc,cube_sum,← sum_add_distrib]
  refine sum_eq_zero fun i _ => ?_
  have hq : Quad (fun z => a i z * b i z) := by simpa using quad_prod ⟨0,a i⟩ ⟨0,b i⟩
  rw [cube_ql hq, hp, show pol (fun z => a i z * b i z) = wedge (a i) (b i) from
    funext fun x => funext (pol_ll _ _ x),z2_add_self]

theorem tripartite_codeMC (hk : 1 ≤ k) {t : Tri k} (ht : NoZeroPairs t)
    {C : MCCircuit (3*k) 1} (h : BilinearLinearDepth2 C) (he : output C 0 = triple t) :
    20*k ≤ 6*C.mcSize + 3*Nat.log 2 (4*k) + 6 ∧ (3 ≤ k → 3*k ≤ C.mcSize) := by
  have hf : High k (output C 0) := he.symm ▸ tripartite_high (division_iff.mpr ht)
  exact ⟨bilinearLinearDepth2_codeMC_plotkin_all_k hk h hf,fun h₃ => bilinearLinearDepth2_beyond h₃ h hf⟩

theorem trace_depth2_bounds (hk : 1 ≤ k) {C : MCCircuit (3*k) 1}
    (he : C.computes (trGF2kTripleMul k hk)) (h : mcCircuit_multDepth C ≤ 2) :
    3*k-1 ≤ 2*progLayerCount C.prog 1 ∧
    (IsDeg3Program C.prog → 45*k ≤ 21*progLayerCount C.prog 1 + 7*Nat.log 2 (8*k) + 21) ∧
    (oneLinear C.prog → 20*k ≤ 6*C.mcSize + 3*Nat.log 2 (4*k) + 6 ∧
      (3 ≤ k → 3*k ≤ C.mcSize)) :=
  ⟨general_depth2_trGF2k hk h he,fun h₃ => deg3_depth2_trGF2k hk h h₃ he,
    fun hl => tripartite_codeMC hk (trace_division hk).1 ⟨h,hl⟩ (trace_output hk he)⟩

/-! The pure-variable quotient. Evaluation on zero and the coordinate vectors
in each factor is a ring homomorphism. The four corners read the mixed entry. -/
def unitVec (i : Fin k) : V k := Pi.single i 1
def axis (i : Option (Fin k)) : V k := i.elim 0 unitVec
def join (x y : V k) : V (k+k) := (splitVec k k).symm (x,y)
def R11 (k : ℕ) : (V (k+k) → F) →+* (Option (Fin k) × Option (Fin k) → F) :=
  { toFun := fun f p => f (join (axis p.1) (axis p.2))
    map_add' := fun _ _ => rfl
    map_mul' := fun _ _ => rfl
    map_one' := rfl
    map_zero' := rfl }

def mixed (f : V (k+k) → F) (i j : Fin k) :=
  pol f (join (unitVec i) 0) (join 0 (unitVec j))

lemma mixed_grid (f : V (k+k) → F) (i j : Fin k) :
    mixed f i j = R11 k f (some i,some j) + R11 k f (some i,none) +
      R11 k f (none,some j) + R11 k f (none,none) := by
  change _ = f (join _ _) + f (join _ 0) + f (join 0 _) + f (join 0 0)
  simp [mixed,pol,join,← map_add,axis,show ((0,0) : V k × V k) = 0 from rfl]

def PureVariable (C : MCCircuit (k+k) k) : Prop :=
  ∀ i : Layer C.prog 1, (∃ a : V k → F, ∀ x y, layerFun C.prog 1 i (join x y) = a x) ∨
    (∃ b : V k → F, ∀ x y, layerFun C.prog 1 i (join x y) = b y)

lemma pure_zero {C : MCCircuit (k+k) k} (hp : PureVariable C)
    (u : Layer C.prog 1) (i j : Fin k) : mixed (layerFun C.prog 1 u) i j = 0 := by
  rw [mixed_grid]
  change layerFun _ _ _ (join _ _) + layerFun _ _ _ (join _ _) +
    layerFun _ _ _ (join _ _) + layerFun _ _ _ (join _ _) = _
  rcases hp u with ⟨a,ha⟩|⟨a,ha⟩ <;> simp only [ha] <;> grind only

lemma pure_mix {C : MCCircuit (k+k) k} (hp : PureVariable C) (a : Aff (k+k))
    (p : Layer C.prog 1 → F) (i j : Fin k) : mixed (mixing (layerFun C.prog 1) a p) i j = 0 := by
  rw [mixed,pol_mix]
  exact sum_eq_zero fun u _ => mul_eq_zero_of_right _ (pure_zero hp u i j)

lemma mixed_product {f g : V (k+k) → F} (hf : ∀ i j, mixed f i j = 0)
    (hg : ∀ i j, mixed g i j = 0) :
    ∃ a b c d : Form k, ∀ i j, mixed (fun x => f x * g x) i j =
      a (unitVec i) * b (unitVec j) + c (unitVec i) * d (unitVec j) := by
  let u := fun i => join (unitVec i) (0 : V k)
  let v := fun i => join (0 : V k) (unitVec i)
  refine ⟨dot (fun i => f (u i)+f 0), dot (fun i => g (v i)+g 0),
    dot (fun i => g (u i)+g 0),dot (fun i => f (v i)+f 0),fun i j => ?_⟩
  have h₁ := hf i j
  have h₂ := hg i j
  have he (x : V k) (t) : dot x (unitVec t) = x t := by simp [unitVec,dot_apply,Pi.single_apply]
  simp only [he,u,v,mixed,pol] at h₁ h₂ ⊢
  grind only

def maskForm (C : MCCircuit (k+k) k) (j : Layer C.prog 2) : Form k :=
  dot (fun o => part C.prog 2 (C.outputs o) j)

lemma output_mixed {C : MCCircuit (k+k) k} (h : mcCircuit_multDepth C ≤ 2) (hp : PureVariable C)
    (c : V k) (i j : Fin k) :
    mixed (fun x => dot c (fun o => output C o x)) i j =
      ∑ u, maskForm C u c * mixed (layerFun C.prog 2 u) i j := by
  simp only [dot_apply,mixed,pol_sum,pol_scale]
  have he (o) : pol (output C o) (join (unitVec i) 0) (join 0 (unitVec j)) =
      ∑ u, part C.prog 2 (C.outputs o) u * mixed (layerFun C.prog 2 u) i j := by
    rw [funext (out_expand h o),pol_add,pol_sum]
    rw [show pol _ _ _ = _ from pure_mix hp _ _ i j,zero_add]
    simp only [pol_scale,mixed]
  simp only [he,mul_sum,maskForm,dot_apply,sum_mul,mixed]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def gfMulBits (k : ℕ) (hk : 1 ≤ k) (x : Bits (k+k)) : Bits k :=
  let p := splitVec k k ((encode _).symm x)
  encode _ (fieldMul hk p.1 p.2)

lemma field_full (hk : 1 ≤ k) {c : V k} (hc : c ≠ 0) :
    ∃ B : Bil (V k), altRank B = k ∧ ∀ x y, B x y = dot c (fieldMul hk x y) := by
  obtain ⟨B,hB⟩ := mk_bil (fun x y => dot c (fieldMul hk x y))
    (by intro x y; unfold fieldMul; rw [mul_comm]) (by intros; simp [fieldMul,add_mul])
  refine ⟨B,?_,hB⟩
  have hin : B.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    by_contra hn
    obtain ⟨z,hz⟩ := field_separates hk (masked_field hk hc)
      (show fieldVec hk x ≠ 0 by simpa)
    exact hz ((hB x z).symm.trans (DFunLike.congr_fun hx z))
  exact (LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hin)).trans (dimV k)

lemma bil_ext {B D : Bil (V k)} (h : ∀ i j, B (unitVec i) (unitVec j) = D (unitVec i) (unitVec j)) :
    B = D := by ext i j; exact h i j

lemma pure_distance (hk : 1 ≤ k) {C : MCCircuit (k+k) k} (h : mcCircuit_multDepth C ≤ 2)
    (hp : PureVariable C) (he : C.computes (gfMulBits k hk)) {c : V k} (hc : c ≠ 0) :
    (k+1)/2 ≤ wt (fun u => maskForm C u c) := by
  have col (j : Layer C.prog 2) : ∃ a b d e : Form k, ∀ i l,
      mixed (layerFun C.prog 2 j) i l =
      a (unitVec i) * b (unitVec l) + d (unitVec i) * e (unitVec l) := by
    obtain ⟨a,b,p,q,_,h'⟩ := layer_two h j
    rw [funext h']
    exact mixed_product (pure_mix hp a p) (pure_mix hp b q)
  choose a b d e hcol using col
  obtain ⟨B,hr,hB⟩ := field_full hk hc
  let A : Layer C.prog 2 → Bil (V k) := fun u =>
    (a u).smulRight (b u) + (d u).smulRight (e u)
  have heq : B = ∑ u, maskForm C u c • A u := by
    apply bil_ext
    intro i j
    have ho (x y : V k) : dot c (fun o => output C o (join x y)) = dot c (fieldMul hk x y) := by
      unfold MCCircuit.computes at he
      simp [output,he,gfMulBits,join]
      exact congrArg (dot c) (funext fun _ => boolToZ2_z2ToBool _)
    have hh := output_mixed h hp c i j
    rw [mixed_grid] at hh
    simp only [R11,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,axis,Option.elim,ho] at hh
    rw [hB]
    simp only [fieldMul,map_zero,mul_zero,zero_mul,add_zero,hcol] at hh
    simpa only [fieldMul,LinearMap.sum_apply,LinearMap.add_apply,LinearMap.smul_apply,
      A, LinearMap.smulRight_apply,smul_eq_mul] using hh
  have hbound := rank_weight B (fun u => maskForm C u c)
    (fun u x y => maskForm C u c * (a u x*b u y + d u x*e u y))
    (by intro x y; rw [heq]; simp [LinearMap.sum_apply,A,mul_add])
    (fun u hu x y => by simp [hu])
    (fun u => ⟨a u,d u,fun _ ha hd _ => by simp [ha,hd]⟩)
  omega

theorem pureVariableIdealQuotient (hk : 1 ≤ k) {C : MCCircuit (k+k) k}
    (h : mcCircuit_multDepth C ≤ 2) (hp : PureVariable C) (he : C.computes (gfMulBits k hk)) :
    let S := (LinearMap.pi (maskForm C)).range
    finrank F S = k ∧ (∀ v ∈ S, v ≠ 0 → (k+1)/2 ≤ wt v) ∧
      2*k - Nat.clog 2 k - 1 ≤ progLayerCount C.prog 2 := by
  let L := LinearMap.pi (maskForm C)
  have hd (c) (hc : c ≠ 0) := pure_distance hk h hp he hc
  have hi : L.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro c hc
    by_contra hn
    have ht : (k+1)/2 ≤ wt (L c) := hd c hn
    rw [hc] at ht; simp [wt] at ht; omega
  have heq := (LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hi)).trans (dimV k)
  refine ⟨heq,?_,?_⟩
  · rintro _ ⟨c,rfl⟩ hc
    exact hd c (fun h => hc (by simp [h]))
  rw [← layer_card]
  have hl := L.range.finrank_le
  rw [heq,finrank_pi] at hl
  by_cases h₁ : k = 1
  · omega
  have hb := shorten_log (maskForm C) (finrank_self F) hd (2*((k+1)/2)-1) (by omega)
    (by norm_num; omega)
  rw [dimV] at hb
  have hc := Nat.le_pow_clog (by decide : 1 < 2) k
  have hh : Nat.log 2 (2*((k+1)/2)) < Nat.clog 2 k + 1 :=
    Nat.log_lt_of_lt_pow (by omega) (by rw [pow_succ]; omega)
  norm_num at hb
  omega

/-! Binary residual codes. The recursion charges the ceiling of half the
previous distance after deleting the support of a minimum word. -/
def griesmer : ℕ → ℕ → ℕ
  | 0, _ => 0
  | r+1, d => d + griesmer r ((d+1)/2)

section Residual
variable {I : Type} [Fintype I]

def puncture (v : I → F) (S : Submodule F (I → F)) : S →ₗ[F] ({i // v i = 0} → F) :=
  LinearMap.pi fun i => (LinearMap.proj i.val).domRestrict S

lemma residual_identity (S : Submodule F (I → F)) (v x : S) :
    wt x.val + wt (x.val+v.val) = wt v.val + 2 * wt (puncture v.val S x) := by
  have h (u v : F) :
      (if u ≠ 0 then 1 else 0) + (if u+v ≠ 0 then 1 else 0) =
      (if v ≠ 0 then 1 else 0) + 2 * (if v = 0 then (if u ≠ 0 then 1 else 0) else 0) := by
    rcases z2_eq_zero_or_one u with rfl|rfl <;> rcases z2_eq_zero_or_one v with rfl|rfl <;> decide
  rw [wt_sum,wt_sum,← sum_add_distrib]
  have hres : wt (puncture v.val S x) =
      ∑ i, if v.val i = 0 then (if x.val i ≠ 0 then 1 else 0) else 0 := by
    rw [wt_sum,← sum_filter, sum_subtype _ (p := fun i => v.val i = 0) (by simp)]
    refine sum_congr rfl fun i _ => ?_
    by_cases hn : x.val i = 0 <;> simp [puncture,hn]
  rw [hres,wt_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  convert h (x.val i) (v.val i) using 1 <;> congr!

lemma residual_distance (S : Submodule F (I → F)) (v : S)
    (h : ∀ x : S, x ≠ 0 → wt v.val ≤ wt x.val) (x : S) (hx : x ≠ 0) (hy : x+v ≠ 0) :
    wt v.val ≤ 2*wt (puncture v.val S x) := by
  have h₁ := h x hx
  have h₂ : wt v.val ≤ wt (x.val + v.val) := h (x+v) hy
  have := residual_identity S v x
  omega

lemma residual_ker (S : Submodule F (I → F)) (v : S)
    (h : ∀ x : S, x ≠ 0 → wt v.val ≤ wt x.val) (hv : v ≠ 0) (hp : 1 ≤ wt v.val) :
    finrank F (puncture v.val S).ker ≤ 1 := by
  have hle : (puncture v.val S).ker ≤ Submodule.span F {v} := by
    intro x hx
    by_cases h₀ : x = 0
    · rw [h₀]; exact Submodule.zero_mem _
    by_cases hy : x+v = 0
    · exact Submodule.mem_span_singleton.mpr ⟨-1, by rw [neg_one_smul]; exact
        (eq_neg_of_add_eq_zero_left hy).symm⟩
    have hd := residual_distance S v h x h₀ hy
    rw [LinearMap.mem_ker.mp hx,show wt (0 : {i // v.val i = 0} → F) = 0 by simp [wt]] at hd
    omega
  exact (Submodule.finrank_mono hle).trans (finrank_span_singleton hv).le

theorem binary_griesmer (S : Submodule F (I → F)) {r d : ℕ} (hr : r ≤ finrank F S)
    (hd : 1 ≤ d) (hw : ∀ x ∈ S, x ≠ 0 → d ≤ wt x) : griesmer r d ≤ Fintype.card I := by
  induction r generalizing I d with
  | zero => simp [griesmer]
  | succ r ih =>
    have hs : S ≠ ⊥ := Submodule.one_le_finrank_iff.mp (by omega)
    obtain ⟨u,hu,h₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hs
    have hn : (univ.erase (0 : S)).Nonempty :=
      ⟨⟨u,hu⟩,mem_erase.mpr ⟨fun h => h₀ (congrArg Subtype.val h),mem_univ _⟩⟩
    obtain ⟨v,hv,hmin⟩ := exists_min_image _ (fun x : S => wt x.val) hn
    have hv' := (mem_erase.mp hv).1
    have h (x : S) (hx : x ≠ 0) : wt v.val ≤ wt x.val := hmin _ (mem_erase.mpr ⟨hx,mem_univ _⟩)
    have hp := hw v.val v.property (fun hh => hv' (Subtype.ext hh))
    let P := puncture v.val S
    have hh := P.finrank_range_add_finrank_ker
    have hk : finrank F P.ker ≤ 1 := residual_ker S v h hv' (hd.trans hp)
    have hr' : r ≤ finrank F P.range := by omega
    have hrec := ih P.range hr' (show 1 ≤ (d+1)/2 by omega) (by
      rintro _ ⟨x,rfl⟩ hx
      have hy : x + v ≠ 0 := by
        intro he
        apply hx
        have hz := congrArg P he
        have hpv : P v = 0 := funext fun i => i.property
        rwa [map_add,hpv,add_zero,map_zero] at hz
      have := residual_distance S v h x (fun he => hx (he ▸ map_zero P)) hy
      change (d+1)/2 ≤ wt (puncture v.val S x)
      omega)
    have hcard : Fintype.card {i // v.val i = 0} + wt v.val = Fintype.card I := by
      rw [Fintype.card_subtype,wt]
      simpa only [ne_eq,card_univ] using card_filter_add_card_filter_not (s := univ) (fun i => v.val i = 0)
    rw [griesmer]
    omega

end Residual

theorem pureVariable_griesmer (hk : 1 ≤ k) {C : MCCircuit (k+k) k}
    (h : mcCircuit_multDepth C ≤ 2) (hp : PureVariable C) (he : C.computes (gfMulBits k hk)) :
    griesmer k ((k+1)/2) ≤ progLayerCount C.prog 2 := by
  obtain ⟨hd,hw,_⟩ := pureVariableIdealQuotient hk h hp he
  rw [← layer_card]
  exact binary_griesmer _ hd.ge (by omega) hw

/-! Mixed gates. The Gram form on a subspace of the dual is expressed without a basis. -/
def gram (E : V n ≃ₗ[F] Dual F (V n)) (W : Submodule F (Dual F (V n))) : Bil W :=
  (pullBilin (X := ↥W) (Y := V n) (E.symm.toLinearMap.comp W.subtype) E.toLinearMap).flip

lemma gram_apply (E : V n ≃ₗ[F] Dual F (V n)) (W : Submodule F (Dual F (V n))) (a b : W) :
    gram E W a b = b.val (E.symm a.val) := by
  change E (E.symm b.val) (E.symm a.val) = _
  rw [LinearEquiv.apply_symm_apply]

theorem gram_interlacing (E : V n ≃ₗ[F] Dual F (V n)) (W : Submodule F (Dual F (V n))) :
    altRank (pullBilin W.dualCoannihilator.subtype E.toLinearMap) + 2*finrank F W =
      n + altRank (gram E W) := by
  let U := W.dualCoannihilator
  let B := pullBilin U.subtype E.toLinearMap
  let G := gram E W
  have hB (x : U) : x ∈ B.ker ↔ E x.val ∈ W := by
    have hh : U.dualAnnihilator = W := Subspace.dualCoannihilator_dualAnnihilator_eq
    rw [← hh, Submodule.mem_dualAnnihilator]
    exact ⟨fun hx y hy => DFunLike.congr_fun (LinearMap.mem_ker.mp hx) ⟨y,hy⟩,
      fun hx => LinearMap.mem_ker.mpr (LinearMap.ext fun y => hx y.val y.property)⟩
  have hG (a : W) : a ∈ G.ker ↔ E.symm a.val ∈ U := by
    rw [Submodule.mem_dualCoannihilator]
    constructor
    · intro ha b hb
      rw [← show gram E W a ⟨b,hb⟩ = _ from gram_apply _ _ _ _]
      exact DFunLike.congr_fun (LinearMap.mem_ker.mp ha) _
    · exact fun ha => LinearMap.mem_ker.mpr (LinearMap.ext fun b =>
        (gram_apply E W a b).trans (ha b.val b.property))
  have he : (B.ker.map U.subtype).map E.toLinearMap = G.ker.map W.subtype := by
    ext a
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      refine ⟨⟨_,(hB x).mp hx⟩,(hG _).mpr ?_,rfl⟩
      simp
    · rintro ⟨b,hb,rfl⟩
      refine ⟨_,⟨⟨_,(hG b).mp hb⟩,(hB _).mpr ?_,rfl⟩,E.apply_symm_apply _⟩
      simp
  have hd := (E.ofSubmodules _ _ he).finrank_eq
  rw [Submodule.finrank_map_subtype_eq, Submodule.finrank_map_subtype_eq] at hd
  have hu : finrank F W + finrank F U = n :=
    (Subspace.finrank_add_finrank_dualCoannihilator_eq W).trans (dimV _)
  have := B.finrank_range_add_finrank_ker
  have := LinearMap.finrank_range_add_finrank_ker (K := F) (V := ↥W) (V₂ := ↥W →ₗ[F] F) G
  change finrank F B.range + 2 * finrank F W = n + finrank F G.range
  linarith!

lemma restricted_cost (U : Submodule F (V n)) {f g : V n → F}
    (hf : ∀ x y : U, pol f x.val y.val = 0) (hg : ∀ x y : U, pol g x.val y.val = 0)
    (c : F) : CostTwo (fun x y : U => c * pol (fun z => f z*g z) x.val y.val) := by
  have row (a : V n → F) (ha : ∀ x y : U, pol a x.val y.val = 0) :
      ∃ L : U →ₗ[F] F, ∀ x : U, L x = a x.val + a 0 := by
    let l : U →ₗ[F] F :=
      { toFun := fun x => a x.val + a 0
        map_add' := fun x y => by
          have := ha x y; simp only [pol,Submodule.coe_add] at *; grind only
        map_smul' := fun t x => by rcases z2_eq_zero_or_one t with rfl|rfl <;> simp }
    exact ⟨l,fun _ => rfl⟩
  obtain ⟨a,ha⟩ := row f hf
  obtain ⟨b,hb⟩ := row g hg
  refine ⟨a,b,fun x hx hy y => ?_⟩
  rw [ha] at hx
  rw [hb] at hy
  have hf' := hf x y
  have hg' := hg x y
  unfold pol at *
  grind only

lemma mixed_mask_bound {C : MCCircuit (k+k) k} (h : mcCircuit_multDepth C ≤ 2)
    (U : Submodule F (V (k+k)))
    (ha : ∀ i, ∀ x y : U, pol (layerFun C.prog 1 i) x.val y.val = 0)
    (c : V k) (B : Bil (V (k+k))) (hb : ∀ x y, B x y = pol (fun z => dot c (fun o => output C o z)) x y) :
    altRank (pullBilin U.subtype B) ≤ 2 * wt (fun u => maskForm C u c) := by
  have hz (a p) (x y : U) : pol (mixing (layerFun C.prog 1) a p) x.val y.val = 0 := by
    rw [pol_mix]; simp [ha _ x y]
  apply rank_weight _ _ (fun j (x y : U) => maskForm C j c * pol (layerFun C.prog 2 j) x.val y.val)
  · intro x y
    change B x.val y.val = _
    rw [hb]
    simp only [dot_apply,pol_sum,pol_scale]
    have he (o) : pol (output C o) x.val y.val =
        ∑ u, part C.prog 2 (C.outputs o) u * pol (layerFun C.prog 2 u) x.val y.val := by
      rw [funext (out_expand h o),pol_add,pol_sum,hz,zero_add]
      simp only [pol_scale]
    simp only [he,mul_sum,maskForm,dot_apply,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · intro i hi _ _; simp [hi]
  · intro j
    obtain ⟨a,b,p,q,_,he⟩ := layer_two h j
    rw [funext he]
    exact restricted_cost U (hz _ _) (hz _ _) _

/-- Self-dual diagonal obstruction. The two diagonal masks can independently
select the first variable, the second variable, or both at each position. -/
theorem gram_zero_diagonal (a b : V k) :
    let P := (Matrix.diagonal a).transpose * (1 : Matrix (Fin k) (Fin k) F) * Matrix.diagonal b
    P + P.transpose = 0 := by
  dsimp
  have h (v : V k) : (Matrix.diagonal v).transpose = Matrix.diagonal v := by
    ext i j; by_cases h : i = j <;> simp [h,Ne.symm]
  rw [h,Matrix.mul_one,Matrix.diagonal_mul_diagonal,h]
  ext i j; exact z2_add_self _

lemma field_polar (hk : 1 ≤ k) {C : MCCircuit (k+k) k} (he : C.computes (gfMulBits k hk))
    {c : V k} (hc : c ≠ 0) :
    ∃ E : V (k+k) ≃ₗ[F] Dual F (V (k+k)), ∀ x y,
      E x y = pol (fun z => dot c (fun o => output C o z)) x y := by
  obtain ⟨B,hr,hB⟩ := field_full hk hc
  have hin : B.ker = ⊥ := by
    have h := B.finrank_range_add_finrank_ker
    unfold altRank at hr
    rw [dimV,hr] at h
    by_contra hn
    have := Submodule.one_le_finrank_iff.mpr hn
    omega
  have hs (x y) : B x y = B y x := by rw [hB,hB,fieldMul,fieldMul,mul_comm]
  let p := splitVec k k
  let g := fun z => dot c (fun o => output C o z)
  have hg (z) : g z = B (p z).1 (p z).2 := by
    unfold MCCircuit.computes at he
    rw [hB]
    simp [g,output,he,gfMulBits,p]
    exact congrArg (dot c) (funext fun _ => boolToZ2_z2ToBool _)
  have hp (x y) : pol g x y = B (p x).1 (p y).2 + B (p x).2 (p y).1 := by
    simp only [pol,hg,map_add,Prod.fst_add,Prod.snd_add,map_zero,Prod.fst_zero,Prod.snd_zero,
      LinearMap.add_apply]
    rw [hs (p y).1 (p x).2]
    grind only
  obtain ⟨A,hA⟩ := mk_bil (pol g) (pol_symm g) (by
    intro x y z; simp only [hp,map_add,Prod.fst_add,Prod.snd_add,LinearMap.add_apply]; ring)
  have ha : A.ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun x hx => ?_
    have hh (y) := DFunLike.congr_fun hx (p.symm y)
    simp only [hA,hp,LinearEquiv.apply_symm_apply,LinearMap.zero_apply] at hh
    have h₁ : B (p x).1 = 0 := LinearMap.ext fun y => by simpa using hh (0,y)
    have h₂ : B (p x).2 = 0 := LinearMap.ext fun y => by simpa using hh (y,0)
    exact p.injective ((Prod.ext (LinearMap.ker_eq_bot'.mp hin _ h₁)
      (LinearMap.ker_eq_bot'.mp hin _ h₂) : p x = 0).trans (map_zero _).symm)
  exact ⟨LinearEquiv.ofInjectiveOfFinrankEq (V' := Dual F (V (k+k))) A
    (LinearMap.ker_eq_bot.mp ha) Subspace.dual_finrank_eq.symm,hA⟩

def OperandChoices (C : MCCircuit (k+k) k) (W : Submodule F (Dual F (V (k+k)))) :=
  ∀ i, ∃ a b : Form (k+k), pol (layerFun C.prog 1 i) = wedge a b ∧
    (a ∈ W ∨ b ∈ W ∨ a+b ∈ W)

theorem mixed_gram_code (hk : 1 ≤ k) {C : MCCircuit (k+k) k} (h : mcCircuit_multDepth C ≤ 2)
    (he : C.computes (gfMulBits k hk)) {W : Submodule F (Dual F (V (k+k)))}
    (hw : OperandChoices C W) {c : V k} (hc : c ≠ 0) :
    ∃ E : V (k+k) ≃ₗ[F] Dual F (V (k+k)),
      (∀ x y, E x y = pol (fun z => dot c (fun o => output C o z)) x y) ∧
      altRank (pullBilin W.dualCoannihilator.subtype E.toLinearMap) + 2*finrank F W =
        2*k + altRank (gram E W) ∧
      2*k + altRank (gram E W) ≤ 2*(wt (fun u => maskForm C u c) + finrank F W) := by
  obtain ⟨E,hE⟩ := field_polar hk he hc
  have hd := gram_interlacing E W
  have hb := mixed_mask_bound h W.dualCoannihilator (by
    intro i x y
    obtain ⟨a,b,hab,ha⟩ := hw i
    rw [hab,wedge]
    have hx := (Submodule.mem_dualCoannihilator _).mp x.property
    have hy := (Submodule.mem_dualCoannihilator _).mp y.property
    rcases ha with ha|ha|ha
    · simp [hx _ ha,hy _ ha]
    · simp [hx _ ha,hy _ ha]
    · have h₁ := hx _ ha
      have h₂ := hy _ ha
      rw [LinearMap.add_apply] at h₁ h₂
      grind only) c E.toLinearMap hE
  exact ⟨E,hE,by omega,by omega⟩

/-! Two explicit obstructions to extending the coding argument to feedback circuits. -/
/-- Three ANDs with successive depths one, two and three. -/
def chain : MCCircuit 5 1 :=
  ⟨3, .snoc (.snoc (.snoc .nil ⟨mcAffVar 0,mcAffVar 1⟩)
      ⟨mcAffVar 2,mcAffAdd (mcAffVar 5) (mcAffVar 3)⟩)
      ⟨mcAffAdd (mcAffVar 4) (mcAffVar 6),mcAffAdd (mcAffVar 0)
        (mcAffAdd (mcAffVar 3) (mcAffVar 5))⟩,fun _ => mcAffVar 7⟩

/-- The last AND outputs the quadratic carried by wires 5 and 6 together. -/
def hidden : MCCircuit 5 1 :=
  ⟨4, .snoc (.snoc (.snoc (.snoc .nil ⟨mcAffVar 1,mcAffVar 4⟩) ⟨mcAffVar 2,mcAffVar 3⟩)
    ⟨mcAffNot (mcAffAdd (mcAffVar 5) (mcAffVar 6)),mcAffVar 0⟩)
    ⟨mcAffAdd (mcAffAdd (mcAffVar 5) (mcAffVar 6)) (mcAffVar 7),mcAffNot (mcAffVar 7)⟩,
    fun _ => mcAffVar 8⟩

def outWeight (C : MCCircuit n 1) :=
  (univ.filter fun i : Fin C.mcSize => (C.outputs 0).mask (i.natAdd n) = true).card

def twoPairs (x : V 5) := x 1*x 4 + x 2*x 3

lemma chain_depth : mcCircuit_multDepth chain = 3 ∧ progLayerCount chain.prog 1 = 1 ∧
    progLayerCount chain.prog 2 = 1 ∧ progLayerCount chain.prog 3 = 1 := by decide +kernel

lemma hidden_depth : mcCircuit_multDepth hidden = 3 ∧ outWeight hidden = 1 := by decide +kernel

lemma eval_var (i : Fin n) (x : Bits n) : (mcAffVar i).eval x = x i := by
  apply boolToZ2_injective
  rw [mcAffine_eval_z2]
  simp only [mcAffVar, boolToZ2_false, zero_add]
  rw [sum_eq_single i]
  · simp
  · intro j _ hj; simp [beq_false_of_ne hj]
  · simp

lemma eval_add (L R : MCAffine n) (x : Bits n) :
    (mcAffAdd L R).eval x = xor (L.eval x) (R.eval x) := by
  apply boolToZ2_injective
  simp only [boolToZ2_xor, mcAffine_eval_z2, mcAffAdd, add_mul, sum_add_distrib]
  ring

lemma eval_not (L : MCAffine n) (x : Bits n) :
    (mcAffNot L).eval x = !(L.eval x) := by
  apply boolToZ2_injective
  simp only [boolToZ2_not, mcAffine_eval_z2, mcAffNot]; ring

lemma chain_eval (x : V 5) : output chain 0 x =
    (x 4 + x 2 * (x 0*x 1 + x 3)) * (x 0 + (x 3 + x 0*x 1)) := by
  simp only [output,chain,MCCircuit.eval,MCProgram.evalWires,eval_add,eval_var]
  change boolToZ2 (xor (encode 5 x 4) (encode 5 x 2 &&
    xor (encode 5 x 0 && encode 5 x 1) (encode 5 x 3)) &&
    xor (encode 5 x 0) (xor (encode 5 x 3) (encode 5 x 0 && encode 5 x 1))) = _
  simp [boolToZ2_and,boolToZ2_xor,encode]

lemma chain_anf (x : V 5) :
    output chain 0 x = x 0 * twoPairs x + x 4 * (x 0 + x 3) + x 2 * x 3 := by
  rw [chain_eval,twoPairs]
  have := z2_mul_self (x 0)
  have := z2_mul_self (x 1)
  have := z2_mul_self (x 3)
  grind only

lemma hide_identity (q z : Bool) :
    (xor q (( !q) && z) && !((!q) && z)) = q := by cases q <;> cases z <;> rfl

lemma hidden_eval : output hidden 0 = twoPairs := by
  funext x
  simp only [output,hidden,MCCircuit.eval,MCProgram.evalWires,eval_add,eval_var,eval_not]
  let q := xor (encode 5 x 1 && encode 5 x 4) (encode 5 x 2 && encode 5 x 3)
  let z := encode 5 x 0
  change boolToZ2 (xor q ((!q) && z) && !((!q) && z)) = _
  rw [hide_identity]
  simp [q,encode,boolToZ2_xor,boolToZ2_and,twoPairs]

lemma chain_deriv : diff (unitVec 0) (output chain 0) = fun x => twoPairs x + x 4 := by
  funext x
  simp [diff,chain_eval,unitVec,twoPairs]
  have := z2_mul_self (x 1)
  have := z2_mul_self (x 0)
  grind only

def sympRank (f : V n → F) : ℕ :=
  if h : Quad f then altRank (Classical.choose (polar_bil h)) else 0

lemma sympRank_eq {f : V n → F} (B : Bil (V n)) (h : ∀ x y, B x y = pol f x y) :
    sympRank f = altRank B := by
  have hf := quad_of_pol B h
  rw [sympRank,dite_eq_left hf]
  congr 1
  exact LinearMap.ext fun x => LinearMap.ext fun y =>
    ((polar_bil hf).choose_spec x y).trans (h x y).symm

lemma pairs_quad : Quad twoPairs := by
  intro w x y
  simp only [twoPairs,cube,pol,diff,Pi.add_apply,Pi.zero_apply]
  grind only

lemma pairs_rank : sympRank twoPairs = 4 := by
  obtain ⟨B,hB⟩ := polar_bil pairs_quad
  rw [sympRank_eq B hB]
  have hp (x y) : B x y = x 1*y 4 + y 1*x 4 + x 2*y 3 + y 2*x 3 := by
    rw [hB]; simp [pol,twoPairs]; grind only
  have h₁ : finrank F B.ker ≤ 1 := by
    apply ker_dim ((LinearMap.pi (fun _ : Fin 1 => LinearMap.proj (0 : Fin 5))).domRestrict B.ker)
    intro x hx
    have h0 : x.val 0 = 0 := congrFun hx 0
    have hh (i : Fin 5) : B x.val (unitVec i) = 0 :=
      DFunLike.congr_fun (LinearMap.mem_ker.mp x.property) _
    simp only [hp] at hh
    apply Subtype.ext
    funext i
    fin_cases i
    · exact h0
    · simpa [unitVec,Pi.single_apply] using hh 4
    · simpa [unitVec,Pi.single_apply] using hh 3
    · simpa [unitVec,Pi.single_apply] using hh 2
    · simpa [unitVec,Pi.single_apply] using hh 1
  have h₂ : 1 ≤ finrank F B.ker := by
    apply Submodule.one_le_finrank_iff.mpr
    intro h
    have h0 : unitVec 0 ∈ B.ker := LinearMap.mem_ker.mpr
      (LinearMap.ext fun y => by simp [hp,unitVec])
    rw [h,Submodule.mem_bot] at h0
    simpa [unitVec] using congrFun h0 0
  have hr := B.finrank_range_add_finrank_ker
  rw [dimV] at hr
  unfold altRank; omega

theorem depth3_chain_obstruction :
    chain.mcSize = 3 ∧ mcCircuit_multDepth chain = 3 ∧ progLayerCount chain.prog 1 = 1 ∧
    progLayerCount chain.prog 2 = 1 ∧ progLayerCount chain.prog 3 = 1 ∧
    sympRank (diff (unitVec 0) (output chain 0)) = 4 := by
  obtain ⟨hd,h₁,h₂,h₃⟩ := chain_depth
  refine ⟨rfl,hd,h₁,h₂,h₃,?_⟩
  obtain ⟨B,hB⟩ := polar_bil pairs_quad
  rw [chain_deriv]
  refine Eq.trans ?_ ((sympRank_eq B hB).symm.trans pairs_rank)
  exact sympRank_eq B (fun x y => by rw [pol_add,hB]; simp [pol]; grind only)

lemma pairs_bias : bias twoPairs = 8 := by decide +kernel


theorem output_weight_one_obstruction :
    hidden.mcSize = 4 ∧ mcCircuit_multDepth hidden = 3 ∧ outWeight hidden = 1 ∧
    output hidden 0 = twoPairs ∧ sympRank (output hidden 0) = 4 ∧
    ∀ C : MCCircuit 5 1, output C 0 = twoPairs → 2 ≤ C.mcSize := by
  refine ⟨rfl,hidden_depth.1,hidden_depth.2,hidden_eval,by rw [hidden_eval,pairs_rank],?_⟩
  intro C h
  have hd : (2:ℤ)^(5-C.mcSize) ∣ bias (output C 0) := zero_mask C
  rw [h,pairs_bias] at hd
  by_contra! hn
  have hh := (pow_dvd_pow (2:ℤ) (show 4 ≤ 5-C.mcSize by omega)).trans hd
  norm_num at hh

end
end RhoFloor.Frontier.Track45
