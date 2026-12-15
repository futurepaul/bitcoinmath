module

public import RhoFloor.Frontier.Track61ComplexFermatAndHessAlg

@[expose] public section

namespace RhoFloor.Track64
noncomputable section
open Module Submodule Finset Equiv RhoFloor.Track58 RhoFloor.Track61

open Polynomial Filter Topology

theorem trinomial_TN_add_T_add_one_separable (n : ℕ) (hn : 2 ≤ n) :
    (X^n + X + 1 : ℂ[X]).Separable := by
  rw [separable_def,isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
  intro z
  simp [derivative_X_pow]
  by_contra! h
  obtain ⟨h,k⟩ := h
  have h₁ : (n:ℂ)*z^(n-1) = -1 := eq_neg_of_add_eq_zero_left k
  have h₂ : ((n:ℂ)-1)*z = -(n:ℂ) := by
    rw [show z^n = z^(n-1)*z by rw [← pow_succ,Nat.sub_add_cancel (by omega)]] at h
    linear_combination (n:ℂ)*h - z*h₁
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have ha := congrArg norm h₁
  have hb := congrArg norm h₂
  rw [norm_mul,norm_pow,Complex.norm_natCast,norm_neg,norm_one] at ha
  rw [norm_mul,norm_neg,Complex.norm_natCast,
    show ‖(n:ℂ)-1‖ = (n:ℝ)-1 by
      rw [← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_sub,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]] at hb
  have hz : 1 ≤ ‖z‖ := by nlinarith
  nlinarith [show 1 ≤ ‖z‖^(n-1) from one_le_pow₀ hz]

variable {n d : ℕ}
abbrev Vec (n : ℕ) := Fin n → ℂ
def subPower (S : Finset (Fin n)) (d : ℕ) (p : Vec n) := ∑ i ∈ S, p i ^ d

def jetMap (d : ℕ) (S : Finset (Fin n)) (p : Vec n) : Vec d × ℂ :=
  (fun j => fermat (j.val+1) p, subPower S d p)

private theorem jet_column (S : Finset (Fin n)) (p : Vec n) (i : Fin n) :
    fderiv ℂ (jetMap d S) p (Pi.single i 1) =
      (fun j => ((j.val:ℂ)+1)*p i^j.val, if i ∈ S then (d:ℂ)*p i^(d-1) else 0) := by
  let v : Vec n := Pi.single i 1
  have hd (k : ℕ) (T : Finset (Fin n)) :
      HasDerivAt (fun t : ℂ => subPower T k (p + t • v))
        (if i ∈ T then (k:ℂ)*p i^(k-1) else 0) 0 := by
    have hx (j : Fin n) : HasDerivAt (fun t : ℂ => (p j + t*v j)^k)
        ((k:ℂ)*p j^(k-1)*v j) 0 := by
      simpa [Pi.pow_def] using ((((hasDerivAt_id' (0:ℂ)).mul_const (v j)).const_add (p j)).pow k)
    have hh := HasDerivAt.fun_sum (u := T) (fun j _ => hx j)
    simpa [subPower,v,Pi.single_apply] using hh
  have hh : HasDerivAt (fun t : ℂ => jetMap d S (p+t • v))
      ((fun j => ((j.val:ℂ)+1)*p i^j.val : Vec d),if i ∈ S then (d:ℂ)*p i^(d-1) else 0) 0 := by
    refine HasDerivAt.prodMk ?_ (hd d S)
    apply hasDerivAt_pi.mpr
    intro j
    simpa [jetMap,fermat,subPower] using hd (j.val+1) univ
  have hf : Differentiable ℂ (jetMap d S) := by unfold jetMap subPower fermat; fun_prop
  have hv : HasDerivAt (fun t : ℂ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℂ)).smul_const v).const_add p
  apply HasDerivAt.unique _ hh
  simpa [Function.comp_def] using (hf _).hasFDerivAt.comp_hasDerivAt 0 hv

private theorem vanish_many (p : Vec n) (hi : Function.Injective p)
    (T : Finset (Fin n)) (ht : d ≤ T.card) (v : Vec d)
    (h : ∀ i ∈ T, (∑ j, v j * p i^j.val) = 0) : v = 0 := by
  let e : Fin d ↪ T := Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using ht))
  exact Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero
    (hi.comp (Subtype.val_injective.comp e.injective)) (fun j => h _ (e j).property)

/-- Full row rank is expressed as surjectivity of the actual derivative. -/
theorem vandermonde_subsetSum_jacobian_fullRank (hd : 3 ≤ d) (hn : 2*d-1 ≤ n)
    (p : Vec n) (hi : Function.Injective p) (hp : ∀ i, p i ≠ 0)
    (S : Finset (Fin n)) (hs : S.Nonempty) (ht : S ≠ univ) :
    (fderiv ℂ (jetMap d S) p).toLinearMap.range = ⊤ := by
  classical
  let L := (fderiv ℂ (jetMap d S) p).toLinearMap
  by_contra h
  obtain ⟨y,_,hy⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr h)
  obtain ⟨l,hz,he⟩ := LinearMap.exists_extend_of_notMem (0 : L.range →ₗ[ℂ] ℂ) hy 1
  let a : Vec d := fun j => l (Pi.single j 1,0)
  let b := l (0,1)
  have rep (x : Vec d × ℂ) : l x = (∑ j, a j * x.1 j) + b*x.2 := by
    have hrep : x = (∑ j, x.1 j • ((Pi.single j 1,0) : Vec d × ℂ)) +
        x.2 • ((0,1) : Vec d × ℂ) := by
      ext i <;> simp [Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,Pi.single_apply]
    exact (congrArg l hrep).trans (by simp only [map_add,map_sum,map_smul,smul_eq_mul,a,b,mul_comm])
  let v : Vec d := fun j => a j * ((j.val:ℂ)+1)
  have col (i : Fin n) : (∑ j, v j * p i^j.val) +
      b*(if i ∈ S then (d:ℂ)*p i^(d-1) else 0) = 0 := by
    have h0 : l (fderiv ℂ (jetMap d S) p (Pi.single i 1)) = 0 :=
      DFunLike.congr_fun hz ⟨_,LinearMap.mem_range_self L _⟩
    rw [jet_column,rep] at h0
    simpa [v,mul_assoc] using h0
  obtain ⟨i,his⟩ := hs
  obtain ⟨j,hjs⟩ := not_forall.mp (mt Finset.eq_univ_of_forall ht)
  have hb : b = 0 := by
    by_cases hh : d ≤ Sᶜ.card
    · have hv := vanish_many p hi Sᶜ hh v (fun k hk => by
        simpa [mem_compl.mp hk] using col k)
      simpa [hv,his,hp,show d ≠ 0 by omega] using col i
    rw [card_compl,Fintype.card_fin] at hh
    let t : Fin d := ⟨d-1,by omega⟩
    let w : Vec d := v + Pi.single t (b*d)
    have hw (k : Fin n) : (∑ j, w j*p k^j.val) =
        (∑ j, v j*p k^j.val) + b*((d:ℂ)*p k^(d-1)) := by
      simp [w,add_mul,sum_add_distrib,Pi.single_apply,t,mul_assoc]
    have hw0 := vanish_many p hi S (by omega : d ≤ S.card) w (fun k hk => by
      rw [hw]; simpa [hk] using col k)
    have hj := col j
    simp [hjs] at hj
    have he' := hw j
    rw [hw0,hj] at he'
    simpa [hp,show d ≠ 0 by omega] using he'.symm
  have hv := vanish_many p hi univ (by simp; omega : d ≤ (univ : Finset (Fin n)).card) v
    (fun i _ => by simpa [hb] using col i)
  have ha (j) : a j = 0 := by
    have ht : (j.val:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero j.val)
    exact (mul_eq_zero.mp (congrFun hv j)).resolve_right ht
  rw [rep] at he
  simp [ha,hb] at he


def BasePoint (d : ℕ) (p : Vec n) :=
  Function.Injective p ∧ (∀ i, p i ≠ 0) ∧ ∀ k, 1 ≤ k → k ≤ d → fermat k p = 0

private theorem seed (h : d < n) : ∃ p : Vec n, BasePoint d p := by
  let z := Complex.exp (2 * Real.pi * Complex.I / n)
  have hz : IsPrimitiveRoot z n := Complex.isPrimitiveRoot_exp _ (by omega)
  refine ⟨fun i => z^i.val,fun i j he => Fin.ext (hz.pow_inj i.isLt j.isLt he),
    fun i => pow_ne_zero _ (hz.ne_zero (by omega)),?_⟩
  intro k hk hl
  have hm (i : ℕ) : (z^i)^k = (z^k)^i := by rw [← pow_mul,mul_comm,pow_mul]
  simp only [fermat,hm,Fin.sum_univ_eq_sum_range]
  apply mul_right_cancel₀ (sub_ne_zero.mpr (hz.pow_ne_one_of_pos_of_lt (by omega) (by omega) :
    z^k ≠ 1))
  rw [geom_sum_mul,← hm,hz.pow_eq_one,one_pow,sub_self,zero_mul]

def FreePoint (d : ℕ) (p : Vec n) :=
  BasePoint d p ∧ ∀ S : Finset (Fin n), S.Nonempty → S ≠ univ → subPower S d p ≠ 0

theorem free_point_exists (hd : 3 ≤ d) (hn : 2*d-1 ≤ n) :
    ∃ p : Vec n, FreePoint d p := by
  classical
  suffices ∀ T : Finset (Finset (Fin n)), ∃ p : Vec n, BasePoint d p ∧
      ∀ S ∈ T, S.Nonempty → S ≠ univ → subPower S d p ≠ 0 by
    obtain ⟨p,hp,ht⟩ := this univ
    exact ⟨p,hp,fun S => ht S (mem_univ S)⟩
  intro T
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨p,hp⟩ := seed (by omega : d < n)
    exact ⟨p,hp,by simp⟩
  | @insert S T _ ih =>
    obtain ⟨p,hp,ht⟩ := ih
    by_cases hs : S.Nonempty ∧ S ≠ univ
    · let f := jetMap d S
      have hc : ContDiff ℂ 1 f := by unfold f jetMap fermat subPower; fun_prop
      have hmap : Filter.map f (𝓝 p) = 𝓝 (f p) :=
        (hc.hasStrictFDerivAt one_ne_zero).map_nhds_eq_of_surj
          (vandermonde_subsetSum_jacobian_fullRank hd hn p hp.1 hp.2.1 S hs.1 hs.2)
      let A := {q : Vec n | Function.Injective q ∧ (∀ i, q i ≠ 0) ∧
        ∀ R ∈ T, R.Nonempty → R ≠ univ → subPower R d q ≠ 0}
      have ha : A ∈ 𝓝 p := by
        change ∀ᶠ q in 𝓝 p, Function.Injective q ∧ _ ∧ _
        refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_)
        · suffices ∀ᶠ q in 𝓝 p, ∀ i j, i ≠ j → q i ≠ q j from
            this.mono fun _ h i j he => by_contra fun hij => h i j hij he
          refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
          by_cases he : i = j
          · simp [he]
          have hne := (ContinuousAt.ne_iff_eventually_ne
            (show ContinuousAt (fun x => x i) p from (continuous_apply i).continuousAt) (show ContinuousAt (fun x => x j) p from (continuous_apply j).continuousAt)).mp
              (hp.1.ne he)
          exact hne.mono fun _ h _ => h
        · exact eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually_ne (hp.2.1 i)
        refine eventually_all.mpr fun R => ?_
        by_cases hR : R ∈ T ∧ R.Nonempty ∧ R ≠ univ
        · have hcont : Continuous (subPower R d) := by unfold subPower; fun_prop
          exact (hcont.continuousAt.eventually_ne (ht R hR.1 hR.2.1 hR.2.2)).mono
            fun _ h _ _ _ => h
        exact Eventually.of_forall fun _ a b c => (hR ⟨a,b,c⟩).elim
      have him : f '' A ∈ 𝓝 (f p) := hmap ▸ image_mem_map ha
      have hm : ∀ᶠ z in 𝓝[≠] (f p).2, ((f p).1,z) ∈ f '' A :=
        (tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)).eventually him
      obtain ⟨z,⟨q,⟨hi,hq,hh⟩,he⟩,hz⟩ := (hm.and (show ∀ᶠ z in 𝓝[≠] (f p).2, z ≠ (f p).2 from self_mem_nhdsWithin)).exists
      by_cases hz' : subPower S d p = 0
      · refine ⟨q,⟨hi,hq,?_⟩,?_⟩
        · intro k hk hl
          have he' := congrFun (congrArg Prod.fst he) (⟨k-1,by omega⟩ : Fin d)
          change fermat (k-1+1) q = fermat (k-1+1) p at he'
          rwa [Nat.sub_add_cancel hk,hp.2.2 k hk hl] at he'
        intro R hR
        rcases mem_insert.mp hR with rfl|hR
        · intro _ _ hzero
          exact hz (((congrArg Prod.snd he).symm.trans hzero).trans hz'.symm)
        exact hh R hR
      exact ⟨p,hp,fun R hR => by
        rcases mem_insert.mp hR with rfl|hR
        · exact fun _ _ => hz'
        exact ht R hR⟩
    refine ⟨p,hp,fun R hR => ?_⟩
    rcases mem_insert.mp hR with rfl|hR
    · exact fun a b => (hs ⟨a,b⟩).elim
    exact ht R hR

end
end RhoFloor.Track64
