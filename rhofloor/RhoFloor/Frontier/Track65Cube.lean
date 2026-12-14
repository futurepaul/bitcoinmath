module
public import RhoFloor.Frontier.Track65Field

@[expose] public section
namespace RhoFloor.Track65
open Track59 Module Equiv Equiv.Perm Frontier.Track38 Frontier.Track51 Finset
noncomputable section
variable {n a k : ℕ} {K : Type} [Field K] [Fintype K]

/-- Multiplication by three on inverse pairs of exponents modulo 6k+1. -/
def tripleIndex (i : Fin (3*k)) : Fin (3*k) :=
  ⟨if i.val < k then 3*i.val+2 else
    if i.val < 2*k then 6*k-(3*i.val+3) else 3*i.val+1-6*k,by split_ifs <;> omega⟩

lemma triple_inj : Function.Injective (tripleIndex (k := k)) := by
  intro i j h
  have := congrArg Fin.val h
  simp only [tripleIndex] at this
  split_ifs at this <;> exact Fin.ext (by omega)

def pairFlip (i : Fin (3*k)) : Perm Bool :=
  if k ≤ i.val ∧ i.val < 2*k then swap true false else 1

def pairCube (k : ℕ) : Perm (Fin (3*k) × Bool) :=
  prodCongrLeft (fun _ => ofBijective tripleIndex (⟨triple_inj,Finite.surjective_of_injective triple_inj⟩)) *
    prodCongrRight pairFlip

lemma pair_sign (hk : Odd k) : sign (pairCube k) = -1 := by
  have hc : (univ.filter (fun i : Fin (3*k) => k ≤ i.val ∧ i.val < 2*k)).card = k := by
    apply Eq.trans _ (card_range k)
    apply card_bij (fun i _ => i.val-k)
    · simp; intros; omega
    · intro i hi j hj he
      simp at hi hj
      exact Fin.ext (by omega)
    · intro i hi
      rw [mem_range] at hi
      exact ⟨⟨i+k,by omega⟩,by simp; omega, by simp⟩
  rw [pairCube,map_mul,sign_prodCongrLeft,sign_prodCongrRight,prod_const,
    card_univ,Fintype.card_bool,sq]
  have hsg (p : Perm (Fin (3*k))) : sign p * sign p = 1 := by
    conv_lhs => lhs; rw [← sign_inv p]
    rw [← map_mul, inv_mul_cancel,map_one]
  simp only [pairFlip,apply_ite sign,sign_swap (by decide : true ≠ false),map_one,
    ← prod_filter,prod_const,hc,hk.neg_one_pow,hsg,one_mul]

def exponent (i : Fin (3*k)) (b : Bool) := if b then 6*k-i.val else i.val+1

omit [Fintype K] in
lemma pair_pow (g : Kˣ) (hg : orderOf g = 6*k+1) (i : Fin (3*k)) (b : Bool) :
    g ^ exponent (tripleIndex i) (pairFlip i b) = (g ^ exponent i b)^3 := by
  rw [← pow_mul,pow_eq_pow_iff_modEq,hg]
  have he (x y : ℕ) (h : y = x ∨ y = x+(6*k+1) ∨ y = x+2*(6*k+1)) :
      x ≡ y [MOD 6*k+1] := by
    rcases h with rfl | rfl | rfl <;> simp [Nat.ModEq,Nat.add_mod]
  apply he
  unfold pairFlip
  split <;> cases b <;> simp [exponent,tripleIndex] <;> split_ifs <;> omega

def unpack (g : Kˣ) : Bool ⊕ (Fin (3*k) × Bool) → K
  | .inl b => if b then 1 else 0
  | .inr (i,b) => ↑(g ^ exponent i b)

omit [Fintype K] in
lemma unpack_inj (g : Kˣ) (hg : orderOf g = 6*k+1) : Function.Injective (unpack (k := k) g) := by
  have h (i : Fin (3*k)) (b : Bool) : exponent i b ∈ Set.Iio (orderOf g) := by
    rw [Set.mem_Iio,hg]; unfold exponent; split <;> omega
  have h1 (i : Fin (3*k)) (b : Bool) : (↑(g ^ exponent i b) : K) ≠ 1 := by
    intro he
    have eq := pow_injOn_Iio_orderOf (h i b) (show 0 < orderOf g by omega)
      (show g ^ exponent i b = g^0 by rw [pow_zero]; exact Units.ext he)
    unfold exponent at eq; split at eq <;> omega
  rintro (a|⟨i,b⟩) (c|⟨j,d⟩) he
  · cases a <;> cases c <;> simp_all [unpack]
  · cases a
    · exact False.elim ((g ^ exponent j d).ne_zero he.symm)
    · exact False.elim (h1 j d he.symm)
  · cases c
    · exact False.elim ((g ^ exponent i b).ne_zero he)
    · exact False.elim (h1 i b he)
  · have eq := pow_injOn_Iio_orderOf (h i b) (h j d) (Units.ext he)
    cases b <;> cases d <;> simp [exponent] at eq <;> simp <;> omega

lemma cube_odd (hn : 5 ≤ n) (ho : Odd n) (hc : Fintype.card K = 2^n) [DecidableEq K] :
    ∃ P : Perm K, sign P = -1 ∧ ∀ x, P x = x^3 := by
  have hm : 2^n % 12 = 8 := by
    obtain ⟨t,ht⟩ := ho
    have he : n = 3 + (t-1)*2 := by omega
    rw [he]
    generalize t-1 = r
    induction r with
    | zero => decide
    | succ r ih =>
      rw [Nat.succ_mul,← add_assoc,pow_add,Nat.mul_mod,ih]; decide
  let k := (2^n-2)/6
  have hk : Odd k := by rw [Nat.odd_iff]; unfold k; omega
  have he : Fintype.card K = 6*k+2 := by unfold k; omega
  obtain ⟨g,hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic Kˣ)
  rw [Nat.card_eq_fintype_card,Fintype.card_units,he] at hg
  let e := ofBijective (unpack (k := k) g) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨unpack_inj g hg,by simp [he]; omega⟩)
  refine ⟨e.permCongr (Perm.sumCongr 1 (pairCube k)),by
    rw [sign_permCongr,sign_sumCongr,map_one,one_mul,pair_sign hk],?_⟩
  intro x
  obtain ⟨x,rfl⟩ := e.surjective x
  rw [permCongr_apply,e.symm_apply_apply]
  rcases x with b | ⟨i,b⟩
  · change (if b then (1:K) else 0) = (if b then 1 else 0)^3
    cases b <;> simp
  · exact congrArg (fun u : Kˣ => (u : K)) (pair_pow g hg i b)

variable [Algebra Bit K]

lemma affine_null (R : MCCircuit k 1) (hr : R.mcSize ≤ 0) (u v : Input k) :
    let f := fun x => boolToZ2 (R.eval (asBool x) 0)
    f (u+v) + f 0 = f u + f v := by
  rcases R with ⟨m,P,o⟩
  change m ≤ 0 at hr
  obtain rfl := Nat.eq_zero_of_le_zero hr
  cases P
  simp [MCCircuit.eval,MCProgram.evalWires,mcAffine_eval_z2,asBool,mul_add,sum_add_distrib]
  abel

theorem gf2n_cube_mc (hn : 5 ≤ n) (_ho : Odd n) (b : Basis (Fin n) Bit K) :
    ∀ C : MCCircuit n n, C.computes (onBits (fieldFunc b (·^3))) → (3*n-3)/2 ≤ C.mcSize := by
  rw [show (3*n-3)/2 = (n-3)/2+n by omega]
  refine (prefix_lower_bound (by omega : 1 ≤ n) _ ?_).1
  intro c hc R hr he
  let k := n-(n-3)/2
  obtain ⟨E,Q,hi,hq,hf⟩ := restrict_spare_gates (n := k) (D := 0) (t := (n-3)/2)
    R (by omega) (by unfold k; omega)
  let T := b.equivFun.symm.toLinearMap.comp E
  let L := basisFunctional b c
  have eq (x : Input k) : boolToZ2 (Q.eval (asBool x) 0) = L (T x ^ 3) := by
    rw [hf,congrFun he]
    simp only [onBits,asBool,fieldFunc,bits_pull,bits_asBool,boolToZ2_z2ToBool]
    rfl
  have h := moorePair_dimension L (basisFunctional_ne b hc) (LinearMap.range T) (by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    have hp := affine_null Q hq x y
    dsimp only at hp
    simp only [eq,map_add,map_zero,zero_pow (by decide : 3 ≠ 0),add_zero] at hp
    have hp' : (T x+T y)^3 = T x^3+T y^3+moorePair (T x) (T y) := by
      have : CharP K 2 := charP_of_injective_algebraMap (algebraMap Bit K).injective 2
      rw [pow_succ,CharTwo.add_sq]; unfold moorePair; ring
    rw [hp',map_add,map_add] at hp
    exact add_left_cancel (hp.trans (add_zero _).symm))
  rw [LinearMap.finrank_range_of_inj (f := T) (b.equivFun.symm.injective.comp hi),
    finrank_pi,Fintype.card_fin,finrank_eq_card_basis b,Fintype.card_fin] at h
  unfold k at h
  omega

theorem gf2n_cube_cleanToffoli_lb (hn : 5 ≤ n) (ho : Odd n) (b : Basis (Fin n) Bit K)
    (T : CleanToffoliCircuit n a) (ht : T.computesClean (fieldFunc b (·^3))) :
    (3*n-1)/2 ≤ T.toffoliCount := by
  classical
  obtain ⟨P,hp,he⟩ := cube_odd hn ho (field_card b)
  have e : (fun x : K => x^3) = P := funext fun x => (he x).symm
  have h := gf2n_cube_mc hn ho b
  rw [e] at ht h
  have := oddPerm_cleanToffoli_ge_mc_succ (by omega) (b.equivFun.toEquiv.permCongr P)
    (by rwa [sign_permCongr]) _ h T ht
  omega
end
end RhoFloor.Track65
