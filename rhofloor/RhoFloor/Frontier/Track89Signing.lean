module

public import RhoFloor.Frontier.Track89Schur

@[expose] public section
namespace RhoFloor.Track89
open Track73 Matrix Finset
open scoped Matrix
noncomputable section

variable {ι J X : Type} [Fintype ι] [DecidableEq ι]

def gateCost (u v : Vec ι) : Mat ι := vecMulVec u u + pinPrice • vecMulVec v v

omit [Fintype ι] [DecidableEq ι] in
private theorem gate_psd (u v : Vec ι) : (gateCost u v).PosSemidef := by
  have pos (x : Vec ι) : (vecMulVec x x).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star x
  exact (pos u).add ((pos v).smul (by norm_num [pinPrice]))

private theorem gate_phi (S : Mat ι) (u v : Vec ι) :
    phi (gateCost u v) S = u ⬝ᵥ S⁻¹ *ᵥ u + pinPrice*(v ⬝ᵥ S⁻¹ *ᵥ v) := by
  rw [phi,trace_mul_comm,gateCost,mul_add,mul_smul_comm,trace_add,trace_smul,
    smul_eq_mul,mul_vecMulVec,mul_vecMulVec,trace_vecMulVec,trace_vecMulVec,
    dotProduct_comm _ u,dotProduct_comm _ v]

omit [DecidableEq ι] in
private theorem hit_change (S : Mat ι) (u v z : Vec ι) {q s : ℚ}
    (hq : 0 < q) (hs : s^2 = 1) (hu : (u ⬝ᵥ z)^2 = 1)
    (ht : s*(u ⬝ᵥ z)*(v ⬝ᵥ z) = 1 ∨ s*(u ⬝ᵥ z)*(v ⬝ᵥ z) = 3) :
    let b := tailPrice q
    let a := grid (optimum b q)
    z ⬝ᵥ updateForm S u v a b (s*(2*(pinPrice+b))) *ᵥ z + z ⬝ᵥ gateCost u v *ᵥ z ≤
      z ⬝ᵥ S *ᵥ z + 943/100*q - (2189/1000-1/10000) := by
  obtain ⟨e,h⟩ := equal_loss hq ht
  rw [mul_pow,mul_pow,hs,hu,one_mul,one_mul] at e
  dsimp only
  rw [update_eval,gateCost,add_mulVec,smul_mulVec,vecMulVec_mulVec,vecMulVec_mulVec,
    op_smul_eq_smul,op_smul_eq_smul,dotProduct_add,dotProduct_smul,dotProduct_smul,
    dotProduct_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,dotProduct_comm z u,dotProduct_comm z v]
  linarith only [e,h,hu,congrArg (grid (optimum (tailPrice q) q) * ·) hu]

theorem price_signing (G : X → J → Bool) (z : X → Vec ι) (u v : J → Vec ι)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (hz : ∀ x i, (u i ⬝ᵥ z x)^2 = 1)
    (hm : ∀ x i, let t := sign (G x i)*(u i ⬝ᵥ z x)*(v i ⬝ᵥ z x)
                 t = 1 ∨ t = 3)
    (L : Finset J) (S : Mat ι) (hs : S.PosDef)
    (h : ∀ x, let D := ∑ i ∈ L, gateCost (u i) (v i)
              z x ⬝ᵥ S *ᵥ z x - z x ⬝ᵥ D *ᵥ z x + 943/100*phi D S -
                (2189/1000-1/10000)*L.card < 0) :
    ∃ y : J → Bool, ∀ x, ∃ i ∈ L, G x i ≠ y i := by
  classical
  induction L using Finset.induction_on generalizing X S with
  | empty =>
    refine ⟨fun _ => false,fun x => ?_⟩
    have e := h x
    simp [phi] at e
    exact False.elim ((qnn hs.posSemidef _).not_gt e)
  | @insert i L hi ih =>
    let D := ∑ j ∈ L, gateCost (u j) (v j)
    let B := gateCost (u i) (v i)
    let q := phi B S
    let b := tailPrice q
    let a := grid (optimum b q)
    have hd : D.PosSemidef := posSemidef_sum _ fun _ _ => gate_psd _ _
    have hq : 0 < q := by
      unfold q B
      rw [gate_phi]
      exact add_pos (qpos hs.inv (hu i)) (mul_pos (by norm_num [pinPrice]) (qpos hs.inv (hv i)))
    obtain ⟨pd,s,he,hp⟩ := signing_step hs hd (hu i) (hv i) (gate_phi S (u i) (v i))
    let T := updateForm S (u i) (v i) a b (s*(2*(pinPrice+b)))
    let bit := decide (s ≠ 1)
    have hb : sign bit = s := by
      unfold bit
      rcases sq_eq_one_iff.mp he with e|e <;> norm_num [sign,e]
    let H := {x : X // G x i = bit}
    have hh (x : H) : z x ⬝ᵥ T *ᵥ z x - z x ⬝ᵥ D *ᵥ z x + 943/100*phi D T -
        (2189/1000-1/10000)*L.card < 0 := by
      have eq := hm x i
      rw [x.property,hb] at eq
      have hc := hit_change S (u i) (v i) (z x) hq he (hz x i) eq
      change z x ⬝ᵥ T *ᵥ z x + z x ⬝ᵥ B *ᵥ z x ≤ _ at hc
      have hx := h x
      simp only [sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
        add_mulVec,dotProduct_add,phi,add_mul,trace_add] at hx
      change phi D T ≤ phi D S at hp
      unfold q at hc
      simp only [B,D,phi] at hc hp ⊢
      linarith only [hx,hc,hp]
    obtain ⟨y,hy⟩ := ih (X := H) (fun x => G x.val) (fun x => z x.val)
      (fun x => hz x.val) (fun x => hm x.val) T (pd s he) hh
    refine ⟨Function.update y i bit, fun x => ?_⟩
    by_cases e : G x i = bit
    · obtain ⟨j,hj,hne⟩ := hy ⟨x,e⟩
      exact ⟨j,mem_insert_of_mem hj,by rw [Function.update_of_ne (by rintro rfl; contradiction)]; exact hne⟩
    exact ⟨i,mem_insert_self ..,by simpa using e⟩

theorem price_avoid [Fintype J] [Nonempty ι] (G : X → J → Bool) (z : X → Vec ι) (u v : J → Vec ι)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (hnorm : ∀ x, z x ⬝ᵥ z x = Fintype.card ι)
    (hz : ∀ x i, (u i ⬝ᵥ z x)^2 = 1)
    (hm : ∀ x i, let t := sign (G x i)*(u i ⬝ᵥ z x)*(v i ⬝ᵥ z x)
                 t = 1 ∨ t = 3)
    (hn : 4309*Fintype.card ι ≤ 1000*Fintype.card J) : Avoid G := by
  let D := ∑ i, gateCost (u i) (v i)
  let E := (1/10000 : ℚ) • (1 : Mat ι)
  let S := E + D
  have he : E.PosDef := PosDef.one.smul (by norm_num)
  have hs : S.PosDef := he.add_posSemidef (posSemidef_sum _ fun _ _ => gate_psd _ _)
  have h₀ : phi D S ≤ Fintype.card ι := by
    have h := weighted_nonneg he.posSemidef (qnn hs.inv.posSemidef)
    have e : phi S S = Fintype.card ι := by simpa using start_phi hs (u := 1) (by norm_num)
    rw [phi,show S = E + D from rfl,add_mul,trace_add] at e
    unfold phi at *
    unfold S at h ⊢
    linarith only [e,h]
  obtain ⟨y,hy⟩ := price_signing G z u v hu hv hz hm univ S hs (by
    intro x
    simp only [card_univ]
    change z x ⬝ᵥ (E+D) *ᵥ z x - z x ⬝ᵥ D *ᵥ z x + 943/100*phi D S - _ < _
    rw [add_mulVec,dotProduct_add]
    unfold E
    rw [smul_mulVec,one_mulVec,dotProduct_smul,smul_eq_mul,hnorm]
    linarith only [h₀,price_budget Fintype.card_pos hn])
  refine ⟨y,fun x e => ?_⟩
  obtain ⟨i,_,hi⟩ := hy x
  exact hi (congrFun e i)


def signedGate {m : ℕ} (a b c : Fin m) (p q t : Bool) (x : Fin m → Bool) :=
  (((x a ^^ p) && (x b ^^ q)) ^^ (x c ^^ t))

private theorem gate_margin (a b c p q t : Bool) :
    let z := sign ((((a ^^ p) && (b ^^ q)) ^^ (c ^^ t))) * (sign t*sign c) *
      (1+sign p*sign a+sign q*sign b)
    z = 1 ∨ z = 3 := by decide +revert +kernel

theorem signed_avoid {m : ℕ} [Fintype J] (a b c : J → Fin m) (p q t : J → Bool)
    (hn : 4309*(m+1) ≤ 1000*Fintype.card J) :
    Avoid (fun x i => signedGate (a i) (b i) (c i) (p i) (q i) (t i) x) := by
  let z (x : Fin m → Bool) : Vec (Option (Fin m)) := fun j => j.elim 1 (fun k => sign (x k))
  let u (i : J) : Vec (Option (Fin m)) := Pi.single (some (c i)) (sign (t i))
  let v (i : J) : Vec (Option (Fin m)) := Pi.single none 1 +
    Pi.single (some (a i)) (sign (p i)) + Pi.single (some (b i)) (sign (q i))
  have sq (w : Bool) : sign w ^ 2 = 1 := by cases w <;> norm_num [sign]
  refine price_avoid _ z u v ?_ ?_ ?_ ?_ ?_ (by simpa using hn)
  · intro i hi
    have h := congrFun hi (some (c i))
    simp [u,sign] at h
    split at h <;> norm_num at h
  · intro i hi
    have h := congrFun hi none
    simp [v] at h
  · intro x
    have one (j) : z x j * z x j = 1 := by
      cases j with
      | none => exact one_mul _
      | some k => rw [← pow_two]; exact sq _
    simp [dotProduct,one]
  · intro x i
    simp only [u,single_dotProduct,mul_pow,sq,one_mul]
    exact sq _
  intro x i
  simp only [u,v,add_dotProduct,single_dotProduct]
  simpa only [z,signedGate,one_mul,Option.elim_some,Option.elim_none] using gate_margin (x (a i)) (x (b i)) (x (c i)) (p i) (q i) (t i)

/-- Even arbitrary additional Boolean outputs can be handled by the count split. -/
theorem mixed_avoid {m : ℕ} {K : Type} [Fintype J] [Fintype K]
    (a b c : J → Fin m) (p q t : J → Bool) (L : (Fin m → Bool) → K → Bool)
    (hn : 1000*m + 4309*(m+1) ≤ 1000*(Fintype.card J + Fintype.card K)) :
    Avoid (fun x => Sum.elim (fun i => signedGate (a i) (b i) (c i) (p i) (q i) (t i) x) (L x)) := by
  classical
  by_cases hk : Fintype.card K ≤ m
  · have hcount : 4309*(m+1) ≤ 1000*Fintype.card J := by linarith
    exact project_avoid _ Sum.inl Sum.inl_injective (signed_avoid a b c p q t hcount)
  apply project_avoid _ Sum.inr Sum.inr_injective
  change Avoid L
  by_contra h
  have surj : Function.Surjective L := by
    unfold Avoid at h
    push Not at h
    exact h
  have ht := Fintype.card_le_of_surjective L surj
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at ht
  exact (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) (lt_of_not_ge hk)).not_ge ht

theorem six_inputs (a b c : Fin 31 → Fin 6) (p q t : Fin 31 → Bool) :
    Avoid (fun x i => signedGate (a i) (b i) (c i) (p i) (q i) (t i) x) :=
  signed_avoid a b c p q t (by simp)
