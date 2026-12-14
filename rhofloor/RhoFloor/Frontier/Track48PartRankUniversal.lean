module

public import RhoFloor.Frontier.Track44

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.Frontier.Track48

open scoped BigOperators Matrix
open Module Submodule AlternatingMap
open RhoFloor.Frontier.Track23 RhoFloor.Frontier.Track30 RhoFloor.Frontier.Track35
open RhoFloor.Frontier.Track36 RhoFloor.Frontier.Track39 RhoFloor.Frontier.Track42
open RhoFloor.Frontier.Track44

noncomputable section

local notation "F" => ZMod 2
local notation "dim" => Module.finrank F
variable {E : Type*} [AddCommGroup E] [Module F E]
private lemma part_sum {k r : ℕ} {ι : Type*} (f : ι → AltFormOn E k) (S : Finset ι)
    (h : ∀ i, HasPartRankLe (f i) r) : HasPartRankLe (∑ i ∈ S, f i) (S.card*r) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp; exact ⟨Fin.elim0,fun i => Fin.elim0 i,by simp⟩
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi,add_mul,one_mul,add_comm (_*r)]
    exact part_add (h i) ih


/-- Contractions in tuple order. -/
def curryIter {n : ℕ} : ∀ {m : ℕ}, (Fin m → E) → AltFormOn E (n+m) →ₗ[F] AltFormOn E n
  | 0, _ => LinearMap.id
  | m+1, v => (curryIter (n:=n) (Fin.tail v)).comp
    ({ toFun := fun f : AltFormOn E (n+m+1) => f.curryLeft (v 0)
       map_add' := fun _ _ => by ext; rfl
       map_smul' := fun _ _ => by ext; rfl } : AltFormOn E (n+m+1) →ₗ[F] AltFormOn E (n+m))

variable [FiniteDimensional F E]

private lemma splitCurry {a b : ℕ} (A : AltFormOn E (a+1)) (B : AltFormOn E (b+1)) (x : E) :
    (wedgeAlt A B).curryLeft x =
      (wedgeAlt (A.curryLeft x) B).domDomCongr (finCongr (by omega)) +
      wedgeAlt A (B.curryLeft x) := by
  ext w
  exact wedge_deriv A B x w

theorem curryIter_wedge_all_products {n m a b : ℕ} (ha : m < a) (hb : m < b)
    (h : a+b = n+m) (A : AltFormOn E a) (B : AltFormOn E b) (v : Fin m → E) :
    HasPartRankLe (curryIter v ((wedgeAlt A B).domDomCongr (finCongr h))) (2^m) := by
  induction m generalizing a b with
  | zero =>
    rw [pow_zero,curryIter,LinearMap.id_apply]
    exact product_one ⟨_,_,h,A,B,ha,hb,rfl⟩
  | succ m ih =>
    cases a with
    | zero => omega
    | succ a =>
    cases b with
    | zero => omega
    | succ b =>
    have e : a+1+b = n+m := by omega
    have he : ((wedgeAlt A B).domDomCongr (finCongr h)).curryLeft (v 0) =
        (wedgeAlt (A.curryLeft (v 0)) B).domDomCongr (finCongr (by omega)) +
        (wedgeAlt A (B.curryLeft (v 0))).domDomCongr (finCongr e) := by
      have aux (t : ℕ) (et : a+1+b = t) :
          ((wedgeAlt A B).domDomCongr (finCongr (congrArg Nat.succ et))).curryLeft (v 0) =
          (wedgeAlt (A.curryLeft (v 0)) B).domDomCongr (finCongr (by omega)) +
          (wedgeAlt A (B.curryLeft (v 0))).domDomCongr (finCongr et) := by
        subst t
        exact splitCurry A B _
      exact aux _ e
    rw [curryIter,LinearMap.comp_apply]
    change HasPartRankLe (curryIter (Fin.tail v)
      (((wedgeAlt A B).domDomCongr (finCongr h)).curryLeft (v 0))) _
    rw [he,map_add,pow_succ,mul_two]
    exact part_add (ih (by omega) (by omega) (by omega) (A.curryLeft _) B _)
      (ih (by omega) (by omega) e A (B.curryLeft _) _)

theorem leibniz_partRank_lt {p k : ℕ} (hp : 1 ≤ p) (hk : p < k)
    (B : AltFormOn E k) (A : AltFormOn E p) (v : Fin p → E) :
    HasPartRankLe (curryIter v (wedgeAlt B A) + A v • B) (2^p-1) := by
  induction p, hp using Nat.le_induction with
  | base =>
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    rw [curryIter,LinearMap.comp_apply,curryIter,LinearMap.id_apply]
    change HasPartRankLe ((wedgeAlt B A).curryLeft (v 0) + _) _
    have e : wedgeAlt B (A.curryLeft (v 0)) = A v • B := by
      ext w
      rw [wedge_const_right]
      exact congrArg (fun t => A t * B w) (show Matrix.vecCons (v 0) Fin.elim0 = v by
        funext i; fin_cases i; rfl)
    rw [splitCurry,e,add_assoc,mod2_add_self,add_zero]
    exact product_one ⟨a,1,by omega,B.curryLeft _,A,by omega,by decide,rfl⟩
  | succ p hp ih =>
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    rw [curryIter,LinearMap.comp_apply]
    change HasPartRankLe (curryIter (Fin.tail v) ((wedgeAlt B A).curryLeft (v 0)) + _) _
    have ev : A v = A.curryLeft (v 0) (Fin.tail v) := congrArg A (Fin.cons_self_tail v).symm
    have : 0 < 2^p := by positivity
    rw [splitCurry,map_add,add_assoc,ev,
      show 2^(p+1)-1 = 2^p + (2^p-1) by rw [pow_succ]; omega]
    exact part_add (curryIter_wedge_all_products (by omega) (by omega) (by omega)
      (B.curryLeft _) A _) (ih (by omega) (A.curryLeft _) _)

theorem leibniz_partRank_eq {k : ℕ} (hk : 2 ≤ k) (B U : AltFormOn E k) (v : Fin k → E) :
    HasPartRankLe (curryIter v (wedgeAlt B U) + B v • U + U v • B) (2^k-2) := by
  cases k with
  | zero => omega
  | succ p =>
  have e : (wedgeAlt B U).curryLeft (v 0) =
      wedgeAlt U (B.curryLeft (v 0)) + wedgeAlt B (U.curryLeft (v 0)) := by
    rw [splitCurry,wedgeAlt_comm_eq U]
  have ev (A : AltFormOn E (p+1)) : A v = A.curryLeft (v 0) (Fin.tail v) :=
    congrArg A (Fin.cons_self_tail v).symm
  rw [curryIter,LinearMap.comp_apply]
  change HasPartRankLe (curryIter (Fin.tail v) ((wedgeAlt B U).curryLeft (v 0)) + _ + _) _
  rw [e,map_add,add_assoc (_+_),add_add_add_comm,ev B,ev U,
    show 2^(p+1)-2 = (2^p-1)+(2^p-1) by rw [pow_succ]; omega]
  exact part_add (leibniz_partRank_lt (by omega) (by omega) U _ _)
    (leibniz_partRank_lt (by omega) (by omega) B _ _)

/-- Each extra summand may use its own pair of degrees. -/
theorem universal_mixed_bidegree_partRank_decoupling {s r p k : ℕ}
    (hp : 1 ≤ p) (hk : p < k) (B : Fin s → AltFormOn E k)
    (hr : ∀ c : Fin s → F, c ≠ 0 → (2^p-1)*s+2^p*r+1 ≤ partRank (∑ i, c i • B i))
    (A : Fin s → AltFormOn E p) (D : Fin r → AltFormOn E (p+k))
    (hd : ∀ i, ∃ (a b : ℕ) (h : a+b=p+k) (X : AltFormOn E a) (Y : AltFormOn E b),
      p < a ∧ p < b ∧ D i = (wedgeAlt X Y).domDomCongr (finCongr h))
    (h : ∑ i, wedgeAlt (A i) (B i) + ∑ i, D i = 0) : ∀ i, A i = 0 := by
  let G := fun i => (D i).domDomCongr (finCongr (Nat.add_comm p k))
  have hz : ∑ i, wedgeAlt (B i) (A i) + ∑ i, G i = 0 := by
    ext v
    have he := congrArg (fun f : AltFormOn E (p+k) => f (v ∘ finCongr (Nat.add_comm p k))) h
    simp only [add_apply,altFormOn_sum_apply,zero_apply] at he ⊢
    refine Eq.trans (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) rfl) he
    exact congrArg (fun f : AltFormOn E (k+p) => f v) (wedgeAlt_comm_eq _ _)
  intro i
  ext v
  let c := fun j => A j v
  suffices c = 0 from congrFun this i
  by_contra hn
  have h₁ := part_sum _ Finset.univ (fun j => leibniz_partRank_lt hp hk (B j) (A j) v)
  have h₂ : ∀ j, HasPartRankLe (curryIter v (G j)) (2^p) := by
    intro j
    obtain ⟨a,b,e,X,Y,hx,hy,he⟩ := hd j
    unfold G
    rw [he]
    exact curryIter_wedge_all_products hx hy (by omega) X Y v
  have hb := part_add h₁ (part_sum _ Finset.univ h₂)
  have he := congrArg (curryIter v) hz
  rw [map_add,map_sum,map_sum,_root_.map_zero] at he
  rw [Finset.sum_add_distrib,add_right_comm,he,zero_add,Finset.card_univ,
    Finset.card_univ,Fintype.card_fin,Fintype.card_fin] at hb
  have := (hr _ hn).trans (partRank_le hb)
  rw [mul_comm s,mul_comm r] at this
  omega

theorem all_s_p_k_lower_deg_partRank_rigidity {s p k : ℕ} (hp : 1 ≤ p) (hk : p < k)
    (B : Fin s → AltFormOn E k)
    (hr : ∀ c : Fin s → F, c ≠ 0 → (2^p-1)*s+1 ≤ partRank (∑ i, c i • B i))
    (A : Fin s → AltFormOn E p) (h : ∑ i, wedgeAlt (A i) (B i) = 0) : ∀ i, A i = 0 :=
  universal_mixed_bidegree_partRank_decoupling (r:=0) hp hk B (by simpa using hr)
    A Fin.elim0 (fun i => Fin.elim0 i) (by simp [h])

private lemma pow_two_ge {k : ℕ} (hk : 2 ≤ k) : 4 ≤ 2^k :=
  Nat.pow_le_pow_right (by decide : 0 < 2) hk

theorem single_form_all_k_partRank_rigidity {k : ℕ} (hk : 2 ≤ k) (B : AltFormOn E k)
    (hb : 2^k-1 ≤ partRank B) (U : AltFormOn E k) (h : wedgeAlt B U = 0) :
    U = 0 ∨ U = B := by
  apply form_collinear
  intro v hv
  rcases zmod2_eq_zero_or_one (U v) with h₀|h₁
  · exact h₀
  have he := leibniz_partRank_eq hk B U v
  rw [h,_root_.map_zero,hv,zero_smul,h₁,one_smul,zero_add,zero_add] at he
  have := partRank_le he
  have := pow_two_ge hk
  omega

omit [FiniteDimensional F E] in
private lemma pr_zero (k : ℕ) : partRank (0 : AltFormOn E k) = 0 :=
  Nat.eq_zero_of_le_zero (partRank_le ⟨Fin.elim0,fun i => Fin.elim0 i,by simp⟩)

theorem single_form_kernel_dim {k : ℕ} (hk : 2 ≤ k) (B : AltFormOn E k)
    (hb : 2^k-1 ≤ partRank B) : dim (LinearMap.ker (wedgeBy B k)) = 1 := by
  have hn : B ≠ 0 := by
    intro h
    rw [h,pr_zero] at hb
    have := pow_two_ge hk
    omega
  have he : LinearMap.ker (wedgeBy B k) = span F {B} := by
    refine le_antisymm (fun u hu => ?_) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (show B ∈ LinearMap.ker (wedgeBy B k) from wedgeAlt_self_eq_zero (by omega) B)))
    rcases single_form_all_k_partRank_rigidity hk B hb u hu with h|h
    · rw [h]; exact Submodule.zero_mem _
    · rw [h]; exact subset_span (by simp)
  rw [he,finrank_span_singleton hn]

private lemma one_slice (A : AltFormOn E 1) (B : AltFormOn E 2) :
    sliceRank (wedgeAlt A B) ≤ 1 := by
  obtain ⟨f,hf,rfl⟩ := exists_isDegLe_with_topFormOn _ A
  obtain ⟨l,c,hc⟩ := (isDegLe_one_iff_affine _).mp hf
  have heq : f = fun x => l x + c := funext hc
  subst f
  rw [topFormOn_one_eq_linear]
  exact sliceRank_le ((hasSliceRankLe_iff_hasKillCodimLe (m:=2) _).mp
    ⟨fun _ => l,fun _ => B,by rw [Fin.sum_univ_one]⟩)

lemma cubic_slice_eq_part (w : AltFormOn E 3) : sliceRank w = partRank w := by
  refine le_antisymm ?_ (partRank_le (partRank_le_sliceRank (by decide) _))
  obtain ⟨f,hf,he⟩ := partRank_spec (by decide) w
  have hh := sr_sum Finset.univ (r:=1) f fun i => by
    obtain ⟨a,b,h,A,B,ha,hb,hf'⟩ := hf i
    rw [hf']
    rcases (show a = 1 ∧ b = 2 ∨ a = 2 ∧ b = 1 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact one_slice A B
    · rw [wedgeAlt_comm_eq A B]; exact one_slice B A
  rwa [← he,Finset.card_univ,Fintype.card_fin,mul_one] at hh

theorem single_cubic_sliceRank_rigidity_7 (B : AltFormOn E 3) (hb : 7 ≤ sliceRank B)
    (U : AltFormOn E 3) (h : wedgeAlt B U = 0) : U = 0 ∨ U = B :=
  single_form_all_k_partRank_rigidity (by decide) B (by rwa [cubic_slice_eq_part] at hb) U h

def partRankKoszulBound (k s : ℕ) := (2^k-2)*s*(s+1)+1

def multiWedgeAlt {s k : ℕ} (B : Fin s → AltFormOn E k) :
    (Fin s → AltFormOn E k) →ₗ[F] AltFormOn E (k+k) where
  toFun U := ∑ i, wedgeAlt (B i) (U i)
  map_add' U V := by simp [wedgeAlt_add_right, Finset.sum_add_distrib]
  map_smul' c U := by simp [wedgeAlt_smul_right, Finset.smul_sum]

omit [FiniteDimensional F E] in
private lemma pr_independent {s k r : ℕ} (B : Fin s → AltFormOn E k) (hr : 0 < r)
    (h : ∀ c : Fin s → F, c ≠ 0 → r ≤ partRank (∑ i, c i • B i)) :
    LinearIndependent F B := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hz : c = 0 := by
    by_contra hn
    have := h c hn
    rw [hc,pr_zero] at this; omega
  exact fun i => congrFun hz i

private lemma pr_add {k : ℕ} (hk : 2 ≤ k) (a b : AltFormOn E k) :
    partRank (a+b) ≤ partRank a + partRank b :=
  partRank_le (part_add (partRank_spec hk a) (partRank_spec hk b))

omit [FiniteDimensional F E] in
private lemma pr_smul {k : ℕ} (c : F) (a : AltFormOn E k) : partRank (c • a) ≤ partRank a := by
  rcases zmod2_eq_zero_or_one c with h|h <;> simp [h,pr_zero]

private lemma pr_sum {ι : Type*} {k r : ℕ} (hk : 2 ≤ k) (S : Finset ι)
    (f : ι → AltFormOn E k) (hf : ∀ i, partRank (f i) ≤ r) : partRank (∑ i ∈ S, f i) ≤ S.card*r := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [pr_zero]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,add_mul,one_mul,add_comm (_*r)]
    exact (pr_add hk _ _).trans (Nat.add_le_add (hf _) ih)

lemma defect_bound {s k : ℕ} (hk : 2 ≤ k) (B U : Fin s → AltFormOn E k)
    (h : ∑ i, wedgeAlt (B i) (U i) = 0) (v : Fin k → E) :
    partRank (combine U (fun i => B i v) + combine B (fun i => U i v)) ≤ (2^k-2)*s := by
  have hs := part_sum _ Finset.univ (fun i => leibniz_partRank_eq hk (B i) (U i) v)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← map_sum,h,_root_.map_zero,zero_add,
    Finset.card_univ,Fintype.card_fin,mul_comm] at hs
  exact partRank_le hs

-- Generalize the Track 44 evaluation basis and triangular parametrization.
private lemma expand_vec {s : ℕ} (a : Fin s → F) : ∑ i, a i • Pi.single i (1 : F) = a := by
  ext j; simp [Finset.sum_apply,Pi.single_apply]

omit [FiniteDimensional F E] in
private lemma eval_span {s k : ℕ} (τ : Fin s → AltFormOn E k)
    (hli : LinearIndependent F τ) :
    span F (Set.range fun v : Fin k → E => fun i => τ i v) = ⊤ := by
  let W := span F (Set.range fun v : Fin k → E => fun i => τ i v)
  refine top_unique fun a _ => ?_
  apply (Submodule.Quotient.mk_eq_zero W).mp
  apply (Module.forall_dual_apply_eq_zero_iff F _).mp
  intro φ
  let L := φ.comp W.mkQ
  let c := fun i : Fin s => L (Pi.single i 1)
  have he : ∀ b, L b = ∑ i, b i * c i := by
    intro b
    conv_lhs => rw [← expand_vec b]
    simp [map_sum,c]
  have hz : ∑ i, c i • τ i = 0 := by
    ext v
    have hmem : (fun i => τ i v) ∈ W := subset_span ⟨v,rfl⟩
    have h0 := he (fun i => τ i v)
    have hq : W.mkQ (fun i => τ i v) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hmem
    rw [altFormOn_sum_apply]
    change ∑ i, c i * τ i v = 0
    simp only [L,LinearMap.comp_apply,hq,_root_.map_zero] at h0
    exact (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans h0.symm
  have hc := Fintype.linearIndependent_iff.mp hli c hz
  change L a = 0
  rw [he]; simp [hc]
omit [FiniteDimensional F E] in
private lemma symm_finish {s k : ℕ} (τ u : Fin s → AltFormOn E k)
    (hsr : ∀ c : Fin s → F, c ≠ 0 → (2^k-2)*s*(s+1)+1 ≤ partRank (∑ i, c i • τ i))
    (M : (Fin s → F) →ₗ[F] (Fin s → F))
    (hM : ∀ w, M (fun i => τ i w) = fun i => u i w)
    (hd : ∀ a, partRank (combine u a + combine τ (M a)) ≤ s*((2^k-2)*s)) :
    ∃ C : Fin s → Fin s → F, (∀ i j, C i j = C j i) ∧
      ∀ i, u i = ∑ j, C i j • τ j := by
  let T := fun v : Fin k → E => fun i => τ i v
  let U := fun v : Fin k → E => fun i => u i v
  let D := combine u + (combine τ).comp M
  change ∀ w, M (T w) = U w at hM
  let C : Fin s → Fin s → F := fun i j => M (Pi.single j 1) i
  have hu : ∀ i, u i = ∑ j, C i j • τ j := by
    intro i
    ext w
    change U w i = _
    rw [← hM,altFormOn_sum_apply]
    conv_lhs => rw [← expand_vec (T w), map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul]; exact mul_comm _ _
  refine ⟨C,fun i j => ?_,hu⟩
  have hz : (fun j => C i j + C j i) = 0 := by
    by_contra hn
    have he := hsr _ hn
    have hid : ∑ k, (C i k + C k i) • τ k = D (Pi.single i 1) := by
      have h1 : combine u (Pi.single i 1) = u i := by
        simp [combine,Pi.single_apply]
      dsimp only [D,LinearMap.add_apply,LinearMap.comp_apply]
      rw [h1,hu i]
      simp only [add_smul,Finset.sum_add_distrib]
      rfl
    rw [hid] at he
    have : partRank (D (Pi.single i 1)) ≤ s*((2^k-2)*s) := hd (Pi.single i 1)
    nlinarith
  have he : C i j + C j i = 0 := congrFun hz j
  calc C i j = C i j + (C j i + C j i) := by rw [zmod2_add_self,add_zero]
       _ = C j i := by rw [← add_assoc,he,zero_add]

private lemma pr_relation {s k : ℕ} (hk : 2 ≤ k) (τ : Fin s → AltFormOn E k)
    (hsr : ∀ c : Fin s → F, c ≠ 0 → (2^k-2)*s*(s+1)+1 ≤ partRank (∑ i, c i • τ i))
    (u : Fin s → AltFormOn E k) (h : ∑ i, wedgeAlt (τ i) (u i) = 0) :
    ∃ C : Fin s → Fin s → F, (∀ i j, C i j = C j i) ∧
      ∀ i, u i = ∑ j, C i j • τ j := by
  classical
  let T := fun v : Fin k → E => fun i => τ i v
  let U := fun v : Fin k → E => fun i => u i v
  have hli := pr_independent τ (by omega) hsr
  obtain ⟨I,hI,hspan,hind⟩ := exists_linearIndependent F (Set.range T)
  have htop : span F (Set.range ((↑) : I → (Fin s → F))) = ⊤ := by
    rw [Subtype.range_coe,hspan]
    exact eval_span τ hli
  let b : Module.Basis I F (Fin s → F) := Module.Basis.mk hind htop.ge
  have : Fintype I := Fintype.ofFinite _
  have hcard : Fintype.card I = s := by
    rw [← Module.finrank_eq_card_basis b,Module.finrank_fin_fun]
  choose v hv using fun i : I => hI i.property
  have hb : ∀ i, T (v i) = b i := fun i => by simpa [b] using hv i
  let M : (Fin s → F) →ₗ[F] (Fin s → F) := b.constr F (fun i => U (v i))
  have hm : ∀ i, M (b i) = U (v i) := fun i => b.constr_basis F _ _
  let D := combine u + (combine τ).comp M
  have hd : ∀ a, partRank (D a) ≤ s*((2^k-2)*s) := by
    intro a
    have hd' : ∀ i, partRank (b.repr a i • D (b i)) ≤ (2^k-2)*s := by
      intro i
      refine (pr_smul _ _).trans ?_
      change partRank (combine u (b i) + combine τ (M (b i))) ≤ _
      rw [hm,← hb]
      exact defect_bound hk τ u h (v i)
    have hh := pr_sum hk Finset.univ _ hd'
    rw [Finset.card_univ,hcard] at hh
    conv_lhs => rw [← b.sum_repr a, map_sum]
    simpa only [map_smul] using hh
  have hM : ∀ w, M (T w) = U w := by
    intro w
    have he : M (T w) + U w = 0 := by
      by_contra hn
      have he := hsr _ hn
      have hid : combine τ (M (T w) + U w) =
          D (T w) + (combine u (T w) + combine τ (U w)) := by
        rw [map_add]
        change _ = (combine u (T w) + combine τ (M (T w))) + _
        rw [add_add_add_comm,mod2_add_self,zero_add]
      change _ ≤ partRank (combine τ _) at he
      rw [hid] at he
      have hh := (pr_add hk _ _).trans
        (Nat.add_le_add (hd (T w)) (defect_bound hk τ u h w))
      exact (by nlinarith : ¬ (2^k-2)*s*(s+1)+1 ≤ s*((2^k-2)*s)+(2^k-2)*s) (he.trans hh)
    calc
      M (T w) = M (T w) + (U w + U w) := by rw [mod2_add_self,add_zero]
      _ = U w := by rw [← add_assoc,he,zero_add]
  exact symm_finish τ u hsr M hM hd

private lemma card_upper_tri (s : ℕ) :
    Fintype.card { p : Fin s × Fin s // p.1 ≤ p.2 } = s * (s + 1) / 2 := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hcard : Fintype.card { p : Fin (s + 1) × Fin (s + 1) // p.1 ≤ p.2 } =
        Fintype.card { p : Fin s × Fin s // p.1 ≤ p.2 } + (s + 1) := by
      let e : { p : Fin (s + 1) × Fin (s + 1) // p.1 ≤ p.2 } ≃
          Sum { p : Fin s × Fin s // p.1 ≤ p.2 } (Fin (s + 1)) :=
        { toFun := fun ⟨⟨a, b⟩, hab⟩ =>
            if hb : b.1 < s then
              Sum.inl ⟨⟨⟨a.1, lt_of_le_of_lt hab hb⟩, ⟨b.1, hb⟩⟩, hab⟩
            else Sum.inr a
          invFun := fun x => match x with
            | Sum.inl ⟨⟨a, b⟩, hab⟩ => ⟨⟨a.castSucc, b.castSucc⟩, hab⟩
            | Sum.inr a => ⟨⟨a, Fin.last s⟩, Fin.le_last a⟩
          left_inv := fun ⟨⟨a, b⟩, hab⟩ => by
            by_cases hb : b.1 < s
            · simp [hb]
            · have hbs : b = Fin.last s := Fin.ext (by dsimp [Fin.last]; omega)
              simp [hbs]
          right_inv := fun x => match x with
            | Sum.inl ⟨⟨a, b⟩, hab⟩ => by simp [b.isLt]
            | Sum.inr a => by simp [Fin.last] }
      rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin]
    rw [hcard, ih]
    have heven : 2 ∣ s * (s + 1) := Nat.even_mul_succ_self s |>.two_dvd
    rcases heven with ⟨k, hk⟩
    have h2 : (s + 1) * (s + 1 + 1) = 2 * (k + (s + 1)) := by linarith
    rw [hk, h2]; omega

/-- The triangular dimension computation follows the Track 42 construction,
with independence and surjectivity now coming from partition rank. -/
theorem universal_all_s_k_partRank_koszul_rigidity {s k : ℕ} (hk : 2 ≤ k) (τ : Fin s → AltFormOn E k)
    (hsr : ∀ c : Fin s → F, c ≠ 0 → (2^k-2)*s*(s+1)+1 ≤ partRank (∑ i, c i • τ i)) :
    (∀ u : Fin s → AltFormOn E k, ∑ i, wedgeAlt (τ i) (u i) = 0 →
      ∃ C : Fin s → Fin s → F, (∀ i j, C i j = C j i) ∧
        ∀ i, u i = ∑ j, C i j • τ j) ∧
    dim (LinearMap.ker (multiWedgeAlt τ)) = s*(s+1)/2 := by
  classical
  have : FiniteDimensional F (AltFormOn E k) := finiteDimensional_altFormOn k
  have hτ_li := pr_independent τ (by omega) hsr
  have hmain := pr_relation hk τ hsr
  refine ⟨hmain, ?_⟩
  -- Compute exact finrank (ker (multiWedgeAlt τ)) = s * (s + 1) / 2 via linear equivalence with upper-triangular matrices!
  let Φ : ({ p : Fin s × Fin s // p.1 ≤ p.2 } → ZMod 2) →ₗ[ZMod 2] LinearMap.ker (multiWedgeAlt τ) :=
    { toFun := fun a =>
        ⟨fun i => ∑ j : Fin s, (if h : i ≤ j then a ⟨(i, j), h⟩ else a ⟨(j, i), le_of_not_ge h⟩) • τ j, by
          change ∑ i : Fin s, wedgeAlt (τ i) (∑ j : Fin s, (if h : i ≤ j then a ⟨(i, j), h⟩ else a ⟨(j, i), le_of_not_ge h⟩) • τ j) = 0
          let c : Fin s → Fin s → ZMod 2 := fun i j => if h : i ≤ j then a ⟨(i, j), h⟩ else a ⟨(j, i), le_of_not_ge h⟩
          have hcsym : ∀ i j, c i j = c j i := fun i j => by
            dsimp only [c]; by_cases hij : i ≤ j
            · by_cases hji : j ≤ i
              · have := le_antisymm hij hji; subst this; simp
              · simp [hij, hji]
            · simp [hij, le_of_not_ge hij]
          simp_rw [wedgeAlt_sum_right, wedgeAlt_smul_right]
          rw [← Finset.sum_product', Finset.univ_product_univ]
          have hu : (Finset.univ : Finset (Fin s × Fin s)) =
              (Finset.univ.filter fun p : Fin s × Fin s => p.1 = p.2) ∪
              ((Finset.univ.filter fun p : Fin s × Fin s => p.1 < p.2) ∪
               (Finset.univ.filter fun p : Fin s × Fin s => p.2 < p.1)) := by
            ext p; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
            rcases lt_trichotomy p.1 p.2 with h | h | h <;> tauto
          have hd1 : Disjoint (Finset.univ.filter fun p : Fin s × Fin s => p.1 = p.2)
              ((Finset.univ.filter fun p : Fin s × Fin s => p.1 < p.2) ∪
               (Finset.univ.filter fun p : Fin s × Fin s => p.2 < p.1)) := by
            rw [Finset.disjoint_left]; intro p h1 h2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at h1 h2
            rcases h2 with h | h <;> omega
          have hd2 : Disjoint (Finset.univ.filter fun p : Fin s × Fin s => p.1 < p.2)
              (Finset.univ.filter fun p : Fin s × Fin s => p.2 < p.1) :=
            Finset.disjoint_left.mpr fun _ h1 h2 => lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
          conv_lhs => rw [hu]
          rw [Finset.sum_union hd1, Finset.sum_union hd2]
          have hdg : ∑ p ∈ Finset.univ.filter (fun p : Fin s × Fin s => p.1 = p.2),
              c p.1 p.2 • wedgeAlt (τ p.1) (τ p.2) = 0 :=
            Finset.sum_eq_zero fun p hp => by rw [(Finset.mem_filter.mp hp).2, wedgeAlt_self_eq_zero (by omega), smul_zero]
          have hsw : ∑ p ∈ Finset.univ.filter (fun p : Fin s × Fin s => p.2 < p.1),
              c p.1 p.2 • wedgeAlt (τ p.1) (τ p.2) =
              ∑ p ∈ Finset.univ.filter (fun p : Fin s × Fin s => p.1 < p.2),
              c p.1 p.2 • wedgeAlt (τ p.1) (τ p.2) :=
            Finset.sum_bij (fun p _ => (p.2, p.1))
              (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
              (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
              (fun p hp => ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
              (fun p _ => by
                dsimp only; rw [hcsym p.1 p.2]
                refine congrArg (c p.2 p.1 • ·) ?_
                have hcm := wedgeAlt_comm_eq (τ p.1) (τ p.2)
                ext v; exact congrArg (fun f : AltFormOn E (k+k) => f v) hcm)
          rw [hdg, zero_add, hsw]; ext v; simp only [add_apply, zero_apply]; exact zmod2_add_self _⟩
      map_add' := fun a₁ a₂ => Subtype.ext (funext fun i => by
        change ∑ j : Fin s, (if h : i ≤ j then a₁ ⟨(i, j), h⟩ + a₂ ⟨(i, j), h⟩ else a₁ ⟨(j, i), le_of_not_ge h⟩ + a₂ ⟨(j, i), le_of_not_ge h⟩) • τ j =
          (∑ j : Fin s, (if h : i ≤ j then a₁ ⟨(i, j), h⟩ else a₁ ⟨(j, i), le_of_not_ge h⟩) • τ j) +
          (∑ j : Fin s, (if h : i ≤ j then a₂ ⟨(i, j), h⟩ else a₂ ⟨(j, i), le_of_not_ge h⟩) • τ j)
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by split_ifs <;> rw [add_smul])
      map_smul' := fun r a => Subtype.ext (funext fun i => by
        change ∑ j : Fin s, (if h : i ≤ j then r * a ⟨(i, j), h⟩ else r * a ⟨(j, i), le_of_not_ge h⟩) • τ j =
          r • ∑ j : Fin s, (if h : i ≤ j then a ⟨(i, j), h⟩ else a ⟨(j, i), le_of_not_ge h⟩) • τ j
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ => by split_ifs <;> rw [mul_smul]) }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]; intro a ha
    ext ⟨⟨i, j⟩, hij⟩
    have hi : ∑ j' : Fin s, (if h : i ≤ j' then a ⟨(i, j'), h⟩ else a ⟨(j', i), le_of_not_ge h⟩) • τ j' = 0 :=
      congrFun (congrArg Subtype.val ha) i
    have hcoeff := Fintype.linearIndependent_iff.mp hτ_li _ hi j
    simpa [hij] using hcoeff
  have hΦ_surj : Function.Surjective Φ := by
    rintro ⟨u, hu⟩
    obtain ⟨c, hcsym, hcu⟩ := hmain u hu
    refine ⟨fun p => c p.1.1 p.1.2, Subtype.ext (funext fun i => ?_)⟩
    change ∑ j : Fin s, (if h : i ≤ j then c i j else c j i) • τ j = u i
    rw [hcu i]; refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · rfl
    · rw [hcsym j i]
  have heq_dim := (LinearEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩).finrank_eq
  rw [← heq_dim, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Module.finrank_self,
      smul_eq_mul, mul_one, card_upper_tri]

section Diagonal

variable {X I : Type*}

/-- Remove a minimum number of columns so that the others sum to zero.
The removed columns are independent, since a dependency could be put back. -/
private lemma many_zero_sum (S : Finset X) (J : Finset I) (a : I → X → F) :
    ∃ T ⊆ S, S.card ≤ T.card + J.card ∧ ∀ i ∈ J, ∑ x ∈ T, a i x = 0 := by
  classical
  let f : X → J → F := fun x i => a i.val x
  let L := S.powerset.filter fun T => ∑ x ∈ T, f x = 0
  obtain ⟨T,hT,ht⟩ := Finset.exists_max_image L Finset.card
    (show L.Nonempty from ⟨∅,by simp [L]⟩)
  obtain ⟨hS,hz⟩ := Finset.mem_filter.mp hT
  have hs := Finset.mem_powerset.mp hS
  refine ⟨T,hs,?_,fun i hi => by simpa [f,Finset.sum_apply] using congrFun hz ⟨i,hi⟩⟩
  let U := S \ T
  have hi : LinearIndependent F (fun x : U => f x.val) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    by_contra hn
    let V := Finset.univ.filter fun x : U => c x ≠ 0
    let W := V.map (Function.Embedding.subtype fun x => x ∈ U)
    have hw : ∑ x ∈ W, f x = 0 := by
      unfold W
      rw [Finset.sum_map,← hc]
      unfold V
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases zmod2_eq_zero_or_one (c i) with h|h <;> simp [h]
    have hwu : W ⊆ U := by
      intro x hx
      obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hx
      exact y.property
    have hd : Disjoint T W := Finset.disjoint_left.mpr fun _ h₁ h₂ =>
      (Finset.mem_sdiff.mp (hwu h₂)).2 h₁
    have hm := ht (T ∪ W) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.union_subset hs (hwu.trans Finset.sdiff_subset)), by rw [Finset.sum_union hd,hz,hw,zero_add]⟩)
    rw [Finset.card_union_of_disjoint hd] at hm
    have : 0 < W.card := Finset.card_pos.mpr
      ⟨j.val,Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩,rfl⟩⟩
    omega
  have hle := hi.fintype_card_le_finrank
  rw [Module.finrank_pi, Fintype.card_coe, Fintype.card_coe] at hle
  dsimp [U] at hle
  rw [Finset.card_sdiff_of_subset hs] at hle
  omega

/-- A factor depends only on coordinates in S. -/
def ReadsOnly {k : ℕ} (S : Set (Fin k)) (f : (Fin k → X) → F) : Prop :=
  ∀ x y, Set.EqOn x y S → f x = f y

def TensorSplit {k : ℕ} (f : (Fin k → X) → F) : Prop :=
  ∃ (S : Set (Fin k)) (a b : (Fin k → X) → F),
    S.Nonempty ∧ Sᶜ.Nonempty ∧ ReadsOnly S a ∧ ReadsOnly Sᶜ b ∧ ∀ x, f x = a x * b x

private lemma orient {k : ℕ} {f : (Fin (k+1) → X) → F} (h : TensorSplit f) :
    ∃ (S : Set (Fin (k+1))) (a b : (Fin (k+1) → X) → F),
    0 ∈ S ∧ Sᶜ.Nonempty ∧ ReadsOnly S a ∧ ReadsOnly Sᶜ b ∧ ∀ x, f x = a x * b x := by
  obtain ⟨S,a,b,hs,ht,ha,hb,he⟩ := h
  by_cases h₀ : 0 ∈ S
  · exact ⟨S,a,b,h₀,ht,ha,hb,he⟩
  exact ⟨Sᶜ,b,a,h₀,by simpa, hb,by simpa, fun x => (he x).trans (mul_comm _ _)⟩

open Classical in
def diagonalTensor {k : ℕ} (S : Finset X) (x : Fin k → X) : F :=
  if ∃ j ∈ S, ∀ i, x i = j then 1 else 0

private lemma contract_diag {k : ℕ} (hk : 1 ≤ k) (S T : Finset X) (ht : T ⊆ S) (x : Fin k → X) :
    ∑ j ∈ T, diagonalTensor S (Fin.cons j x) = diagonalTensor T x := by
  classical
  have hc (j : X) : (∃ a ∈ S, ∀ i, (Fin.cons j x : Fin (k+1) → X) i = a) ↔ j ∈ S ∧ ∀ i, x i = j := by
    constructor
    · rintro ⟨a,ha,h⟩
      obtain rfl : j = a := h 0
      exact ⟨ha,fun i => h i.succ⟩
    · rintro ⟨ha,h⟩
      exact ⟨j,ha,Fin.cases rfl h⟩
  unfold diagonalTensor
  split_ifs with h
  · obtain ⟨a,ha,hx⟩ := h
    rw [Finset.sum_eq_single_of_mem a ha]
    · exact ite_eq_left ((hc _).mpr ⟨ht ha,hx⟩)
    · intro b _ hn
      exact ite_eq_right (fun hb => hn (((hc _).mp hb).2 ⟨0,hk⟩ |>.symm.trans (hx _)))
  · exact Finset.sum_eq_zero fun b hb => ite_eq_right (fun he => h ⟨b,hb,((hc b).mp he).2⟩)

/-- Naslund's bound, on arbitrary finite coordinate alphabets. -/
theorem naslund_diag_tensor_partRank {k : ℕ} (hk : 1 ≤ k) (S : Finset X) (J : Finset I)
    (f : I → (Fin k → X) → F) (hf : ∀ i ∈ J, TensorSplit (f i))
    (he : ∀ x, ∑ i ∈ J, f i x = diagonalTensor S x) : S.card ≤ J.card := by
  classical
  induction k, hk using Nat.le_induction generalizing S J with
  | base =>
    have hJ : J = ∅ := by
      by_contra hn
      obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hn
      obtain ⟨U,_,_,⟨a,ha⟩,⟨b,hb⟩,_⟩ := hf i hi
      exact hb (Subsingleton.elim a b ▸ ha)
    subst J
    by_contra! h
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by simpa using h : 0 < S.card)
    have e := he (fun _ => x)
    simp [diagonalTensor,hx] at e
  | succ k hk ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨d,_⟩ := hs
      choose! U a b hu hv ha hb hab using fun i hi => orient (hf i hi)
      let R := fun i => Fin.succ ⁻¹' U i
      let A := J.filter fun i => ¬(R i).Nonempty
      let B := J.filter fun i => (R i).Nonempty
      obtain ⟨T,ht,htc,hz⟩ := many_zero_sum S A (fun i j => a i (Fin.cons j (fun _ => d)))
      let g := fun i (x : Fin k → X) => ∑ j ∈ T, f i (Fin.cons j x)
      have hg (i : I) (hi : i ∈ J) (x : Fin k → X) :
          g i x = (∑ j ∈ T, a i (Fin.cons j x)) * b i (Fin.cons d x) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => (hab i hi _).trans ?_
        congr 1
        apply hb i hi
        intro t
        cases t using Fin.cases with
        | zero => exact fun h => (h (hu i hi)).elim
        | succ t => exact fun _ => rfl
      have hgB : ∀ i ∈ B, TensorSplit (g i) := by
        intro i hi
        obtain ⟨hij,hR⟩ := Finset.mem_filter.mp hi
        refine ⟨R i,_,_,hR,?_,?_,?_,hg i hij⟩
        · obtain ⟨t,ht'⟩ := hv i hij
          cases t using Fin.cases with
          | zero => exact (ht' (hu i hij)).elim
          | succ t => exact ⟨t,ht'⟩
        · intro x y hxy
          refine Finset.sum_congr rfl fun j _ => ha i hij _ _ ?_
          intro t
          cases t using Fin.cases with
          | zero => exact fun _ => rfl
          | succ t => exact fun h => hxy (show t ∈ R i from h)
        · intro x y hxy
          apply hb i hij
          intro t
          cases t using Fin.cases with
          | zero => exact fun _ => rfl
          | succ t => exact fun h => hxy (show t ∈ (R i)ᶜ from h)
      have heB : ∀ x, ∑ i ∈ B, g i x = diagonalTensor T x := by
        intro x
        rw [← contract_diag hk S T ht,show (∑ j ∈ T, diagonalTensor S (Fin.cons j x)) =
          ∑ i ∈ J, g i x by unfold g; rw [Finset.sum_comm]; simp_rw [he]]
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro i hi hin
        have hR : ¬(R i).Nonempty := fun h => hin (Finset.mem_filter.mpr ⟨hi,h⟩)
        rw [hg i hi]
        suffices (∑ j ∈ T, a i (Fin.cons j x)) = 0 by rw [this,zero_mul]
        refine Eq.trans (Finset.sum_congr rfl fun j _ => ha i hi _ _ ?_)
          (hz i (Finset.mem_filter.mpr ⟨hi,hR⟩))
        intro t
        cases t using Fin.cases with
        | zero => exact fun _ => rfl
        | succ t => exact fun h => (hR ⟨t,h⟩).elim
      have hle := ih T B g hgB heB
      have : B.card + A.card = J.card := Finset.card_filter_add_card_filter_not ..
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

end Diagonal

omit [FiniteDimensional F E] in
private lemma splitProduct {X : Type*} {k : ℕ} {w : AltFormOn E k} (h : ProductForm w)
    (e : Fin k → X → E) :
    ∃ (I : Type) (_ : Fintype I) (f : I → (Fin k → X) → F),
      Fintype.card I ≤ k.choose (k/2) ∧ (∀ i, TensorSplit (f i)) ∧
      ∀ x, ∑ i, f i x = w (fun j => e j (x j)) := by
  classical
  obtain ⟨p,q,rfl,A,B,hp,hq,rfl⟩ := h
  let L := Finset.powersetCard p (Finset.univ : Finset (Fin (p+q)))
  let u := fun S : L => S.val.orderEmbOfFin (Finset.mem_powersetCard.mp S.property).2
  let v := fun S : L => S.valᶜ.orderEmbOfFin
    (card_compl_of_card_eq (p:=p) (q:=q) (Finset.mem_powersetCard.mp S.property).2)
  let a := fun (S : L) (x : Fin (p+q) → X) => A (fun i => e (u S i) (x (u S i)))
  let b := fun (S : L) (x : Fin (p+q) → X) => B (fun i => e (v S i) (x (v S i)))
  refine ⟨L,inferInstance,fun S x => a S x * b S x,?_,?_,fun x => (wedgeAlt_apply A B (fun j => e j (x j))).symm⟩
  · simp only [Fintype.card_coe,L,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
    exact Nat.choose_le_middle _ _
  · intro S
    have hu (i) : u S i ∈ S.val := S.val.orderEmbOfFin_mem _ i
    have hv (i) : v S i ∉ S.val := Finset.mem_compl.mp (S.valᶜ.orderEmbOfFin_mem _ i)
    refine ⟨↑S.val,a S,b S,⟨_,hu ⟨0,hp⟩⟩,⟨_,hv ⟨0,hq⟩⟩,?_,?_,fun _ => rfl⟩
    · exact fun _ _ he => congrArg A (funext fun i => congrArg (e _) (he (hu i)))
    · exact fun _ _ he => congrArg B (funext fun i => congrArg (e _) (he (hv i)))

theorem diagonal_partRank_bound {X : Type*} {k : ℕ} (hk : 2 ≤ k) (w : AltFormOn E k)
    (S : Finset X) (e : Fin k → X → E)
    (h : ∀ x, w (fun j => e j (x j)) = diagonalTensor S x) :
    S.card ≤ partRank w * k.choose (k/2) := by
  classical
  obtain ⟨a,ha,he⟩ := partRank_spec hk w
  choose I inst f hc hf hh using fun i => splitProduct (ha i) e
  let : ∀ i, Fintype (I i) := inst
  have hle := naslund_diag_tensor_partRank (k:=k) (by omega) S (Finset.univ : Finset (Σ i, I i))
    (fun t => f t.1 t.2) (fun t _ => hf t.1 t.2) (fun x => by
      rw [Fintype.sum_sigma,← h]
      conv_rhs => rw [he,altFormOn_sum_apply]
      exact Finset.sum_congr rfl fun i _ => hh i x)
  rw [Finset.card_univ,Fintype.card_sigma] at hle
  exact hle.trans ((Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hc i)).trans (by simp))

/-- Each block has one determinant. The label of a block is its simplex column. -/
def simplexBlade {Y : Type} [Fintype Y] {k : ℕ}
    (u : Y × Fin k ≃ Fin (Fintype.card (Y × Fin k))) (a : Y) :
    AltFormOn (Fin (Fintype.card (Y × Fin k)) → F) k :=
  Matrix.detRowAlternating.compLinearMap
    { toFun := fun v j => v (u (a,j))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private lemma blade_eval {Y : Type} [Fintype Y] [DecidableEq Y] {k : ℕ}
    (u : Y × Fin k ≃ Fin (Fintype.card (Y × Fin k))) (a : Y) (x : Fin k → Y) :
    simplexBlade u a (fun i => Pi.single (u (x i,i)) 1) = if ∀ i, x i = a then 1 else 0 := by
  change (Matrix.of fun i j : Fin k => (Pi.single (u (x i,i)) (1 : F) :
    Fin (Fintype.card (Y × Fin k)) → F) (u (a,j))).det = _
  have he : (Matrix.of fun i j : Fin k => (Pi.single (u (x i,i)) (1 : F) :
      Fin (Fintype.card (Y × Fin k)) → F) (u (a,j))) =
      Matrix.diagonal (fun i => if x i = a then (1 : F) else 0) := by
    ext i j
    by_cases h : i = j
    · subst j; simp [Pi.single_apply,eq_comm]
    · simp [Pi.single_apply,Ne.symm h,h]
  rw [he,Matrix.det_diagonal]
  split_ifs with h
  · simp [h]
  · push Not at h
    obtain ⟨i,hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem nonvacuity_all_s_k_partRank (s k T : ℕ) (_hs : 1 ≤ s) (hk : 2 ≤ k) :
    ∃ (N : ℕ) (B : Fin s → AltFormOn (Fin N → F) k),
      ∀ c : Fin s → F, c ≠ 0 → T ≤ partRank (∑ i, c i • B i) := by
  classical
  let M := k.choose (k/2)
  let Y := (Fin s → F) × Fin (T*M)
  let u := Fintype.equivFin (Y × Fin k)
  let B := fun i : Fin s => ∑ a : Y, a.1 i • simplexBlade u a
  refine ⟨_,B,fun c hc => ?_⟩
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hc
  have hj' := (zmod2_eq_zero_or_one (c j)).resolve_left hj
  let col := fun a : Y => ∑ i, c i * a.1 i
  let S := Finset.univ.filter fun a : Y => col a = 1
  have hs : T*M ≤ S.card := by
    let b : Fin (T*M) ↪ Y := ⟨fun q => (Pi.single j 1,q),fun _ _ he => congrArg Prod.snd he⟩
    have hsub : Finset.univ.map b ⊆ S := by
      intro a ha
      obtain ⟨q,_,rfl⟩ := Finset.mem_map.mp ha
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      change ∑ i, c i * (Pi.single j (1 : F) : Fin s → F) i = 1
      simp [Pi.single_apply,hj']
    simpa using Finset.card_le_card hsub
  have hdiag (x : Fin k → Y) :
      (∑ i, c i • B i) (fun i => Pi.single (u (x i,i)) 1) = diagonalTensor S x := by
    simp only [B,altFormOn_sum_apply,smul_apply,smul_eq_mul,blade_eval,Finset.mul_sum]
    rw [Finset.sum_comm]
    let i₀ : Fin k := ⟨0,by omega⟩
    rw [Finset.sum_eq_single (x i₀)]
    · simp only [← mul_assoc,← Finset.sum_mul]
      change col (x i₀) * _ = _
      unfold diagonalTensor
      by_cases h₁ : ∀ i, x i = x i₀
      · have hh : (∃ a ∈ S, ∀ i, x i = a) ↔ col (x i₀) = 1 := by
          constructor
          · rintro ⟨a,ha,h⟩
            rw [h i₀]; exact (Finset.mem_filter.mp ha).2
          · exact fun h => ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,h₁⟩
        rw [ite_eq_left h₁,mul_one]
        rcases zmod2_eq_zero_or_one (col (x i₀)) with h|h <;> simp [hh,h]
      · have hh : ¬∃ a ∈ S, ∀ i, x i = a := by
          rintro ⟨a,_,ha⟩
          exact h₁ fun i => (ha i).trans (ha i₀).symm
        simp [hh,h₁]
    · intro a _ hn
      simp [show ¬∀ i, x i = a from fun h => hn (h i₀).symm]
    · simp
  have hle := diagonal_partRank_bound hk (∑ i, c i • B i) S (fun i a => Pi.single (u (a,i)) 1) hdiag
  exact Nat.le_of_mul_le_mul_right (hs.trans hle) (Nat.choose_pos (by omega))

private lemma wedge11 (a b : AltFormOn E 1) (x y : E) :
    wedgeAlt a b ![x,y] = a ![x] * b ![y] + a ![y] * b ![x] := by
  rw [wedge_deriv,wedge_const,wedge_const_right,mul_comm (a ![y])]
  rfl

private lemma wedge22 (A B : AltFormOn E 2) (x y z w : E) :
    wedgeAlt A B ![x,y,z,w] =
      A ![x,y] * B ![z,w] + (A ![x,z]*B ![y,w] + A ![x,w]*B ![y,z]) +
      ((A ![y,z]*B ![x,w] + A ![y,w]*B ![x,z]) + B ![x,y] * A ![z,w]) := by
  rw [wedge_deriv]
  change wedgeAlt (A.curryLeft x) B ![y,z,w] + wedgeAlt A (B.curryLeft x) ![y,z,w] = _
  rw [wedge_deriv (A.curryLeft x) B,wedge_deriv A (B.curryLeft x),wedge_const,wedge_const_right]
  change _ + wedgeAlt (A.curryLeft x) (B.curryLeft y) ![z,w] +
    (wedgeAlt (A.curryLeft y) (B.curryLeft x) ![z,w] + _) = _
  rw [wedge11,wedge11]
  rfl

private lemma gamma_add (A B : AltFormOn E 2) :
    gammaTwo (altFormToAlt2 (A+B)) = gammaTwo (altFormToAlt2 A) +
      gammaTwo (altFormToAlt2 B) + wedgeAlt A B := by
  ext v
  rw [show v = ![v 0,v 1,v 2,v 3] by funext i; fin_cases i <;> rfl,add_apply,wedge22]
  have eg (P : AltFormOn E 2) (a b c d : E) :
      gammaTwo (altFormToAlt2 P) ![a,b,c,d] =
        P ![a,b]*P ![c,d]+P ![a,c]*P ![b,d]+P ![a,d]*P ![b,c] := rfl
  simp only [eg,add_apply]
  ring

private lemma plucker (a b c d e f g h : F) :
    (a*f+b*e)*(c*h+d*g) + (a*g+c*e)*(b*h+d*f) + (a*h+d*e)*(b*g+c*f) = 0 := by
  have h₂ : (2 : F) = 0 := by decide
  ring_nf
  simp [h₂]

private lemma gamma_blade (a b : AltFormOn E 1) :
    gammaTwo (altFormToAlt2 (wedgeAlt a b)) = 0 := by
  ext v
  let P := wedgeAlt a b
  change P ![v 0,v 1] * P ![v 2,v 3] + P ![v 0,v 2] * P ![v 1,v 3] +
    P ![v 0,v 3] * P ![v 1,v 2] = 0
  simp only [P,wedge11]
  exact plucker ..

/-- The divided square of any sum of m blades, including the standard symplectic sum. -/
theorem gammaTwo_partRank_le_half_m (m : ℕ) (a b : Fin m → AltFormOn E 1) :
    partRank (gammaTwo (altFormToAlt2 (∑ i, wedgeAlt (a i) (b i)))) ≤ m/2 := by
  induction m using Nat.twoStepInduction with
  | zero =>
    rw [Finset.univ_eq_empty,Finset.sum_empty,show gammaTwo (altFormToAlt2 (0 : AltFormOn E 2)) = 0 by
      ext; change (0:F)*0+0*0+0*0=0; simp,pr_zero]
  | one => rw [Fin.sum_univ_one,gamma_blade,pr_zero]
  | more m ih _ =>
    let A := wedgeAlt (a 0) (b 0)
    let B := wedgeAlt (a 1) (b 1)
    let C := ∑ i : Fin m, wedgeAlt (a i.succ.succ) (b i.succ.succ)
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
    change partRank (gammaTwo (altFormToAlt2 (A+(B+C)))) ≤ _
    have he : gammaTwo (altFormToAlt2 (A+(B+C))) =
        gammaTwo (altFormToAlt2 C) + wedgeAlt (A+C) (B+C) := by
      rw [gamma_add A,gamma_add B,gamma_blade,gamma_blade,zero_add,zero_add,
        wedgeAlt_add_left,wedgeAlt_add_right C,wedgeAlt_self_eq_zero (by decide),add_zero,
        show wedgeAlt C B = wedgeAlt B C by rw [wedgeAlt_comm_eq]; rfl]
      abel
    rw [he]
    refine (pr_add (by decide) _ _).trans ((Nat.add_le_add
      (ih (fun i => a i.succ.succ) (fun i => b i.succ.succ))
      (partRank_le (product_one (product_wedge (by decide) (by decide) (A+C) (B+C))))).trans ?_)
    omega

local notation "V₄" => (Fin 4 → F)

private def edge (i j : Fin 4) : AltFormOn V₄ 2 :=
  wedgeAlt (linToAlt1 (LinearMap.proj i)) (linToAlt1 (LinearMap.proj j))

private lemma edge_eval (i j : Fin 4) (x y : V₄) :
    edge i j ![x,y] = x i * y j + y i * x j := by
  unfold edge
  rw [wedge11]
  rfl

/-- A Plücker relation forces one extra common zero. -/
theorem pointwise_vanishing_span_counterexample_gr24 :
    ∃ (B : Fin 3 → AltFormOn V₄ 2) (U : AltFormOn V₄ 2), LinearIndependent F B ∧
      (∀ v, (∀ i, B i v = 0) → U v = 0) ∧ U ∉ span F (Set.range B) := by
  let B := ![edge 0 3 + edge 1 2,edge 0 2 + edge 0 3 + edge 1 3,edge 2 3]
  have ht (c : Fin 3 → F) (d : F)
      (he : ∑ i, c i • B i = d • edge 0 2) :
      (∀ i, c i = 0) ∧ d = 0 := by
    have h (i j : Fin 4) := congrArg (fun f : AltFormOn V₄ 2 =>
      f ![Pi.single i 1,Pi.single j 1]) he
    have h₀ := h 1 2
    have h₁ := h 1 3
    have h₂ := h 2 3
    have h₃ := h 0 2
    norm_num [B,Fin.sum_univ_three,edge_eval,Pi.single_apply] at h₀ h₁ h₂ h₃
    exact ⟨by intro i; fin_cases i <;> assumption,h₃.symm.trans h₁⟩
  refine ⟨B,edge 0 2,Fintype.linearIndependent_iff.mpr (fun c hc =>
    (ht c 0 (by rw [hc,zero_smul])).1),?_,?_⟩
  · intro v
    rw [show v = ![v 0,v 1] by funext i; fin_cases i <;> rfl]
    intro h
    have hp : edge 0 1 ![v 0,v 1] * edge 2 3 ![v 0,v 1] +
        edge 0 2 ![v 0,v 1] * edge 1 3 ![v 0,v 1] +
        edge 0 3 ![v 0,v 1] * edge 1 2 ![v 0,v 1] = 0 := by
      simp only [edge_eval]
      have h₂ : (2 : F) = 0 := by decide
      ring_nf
      simp [h₂]
    have hh : ∀ a b c d e f : F, a*f+b*e+c*d = 0 → c+d = 0 →
        b+c+e = 0 → f = 0 → b = 0 := by decide
    exact hh _ _ _ _ _ _ hp (h 0) (h 1) (h 2)
  · intro h
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp h
    exact one_ne_zero (ht c 1 (by rwa [one_smul])).2

end
end RhoFloor.Frontier.Track48
