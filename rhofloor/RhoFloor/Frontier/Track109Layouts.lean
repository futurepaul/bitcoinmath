module
public import RhoFloor.Frontier.Track109Volume

@[expose] public section
noncomputable section
namespace RhoFloor.Track109

open Finset Matrix
open scoped Classical

theorem enough_rows {K I J : Type} [Field K] [Fintype I] (M : Matrix I J K)
    (k : ℕ) (card : Fintype.card I ≤ 2^k) : Factors K k M := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Fin k → Bool) by simpa)
  let B : (Fin k → Bool) → J → K := Function.extend f (fun i => M i) (fun _ _ => 0)
  refine ⟨of (fun i z => if z = f i then 1 else 0),of B,?_⟩
  ext i j
  simp [Matrix.mul_apply,B,ite_mul,Function.Injective.extend_apply f.injective]

-- Only the threshold d ≤ 3 is needed. Values above it can be clipped to four.
theorem layout_model {K : Type} [Field K] {t n m : ℕ} [NeZero n] (P : Prop)
    (x : Fin n → ℕ) (W : Fin n → Fin n → ℕ)
    (tot : ∑ i, x i = 4*t) (bin : ∀ i, x i ≤ 1)
    (cubic : ∀ i, x i + ∑ j, W i j = 3) (cost : 3*n = 4*t+2*m)
    (sym : ∀ i j, W i j = W j i) (none : ∀ i, W i i = 0) (cap : ∀ i j, W i j ≤ 1)
    (chain : P → ∀ i j k, j ≠ k → x i = 1 → x j = 1 → x k = 1 →
      0 < W i j → 0 < W i k → False) : Diagrams K t n m P := by
  let d := fun p : Finset (Fin n) => if #p = 1 then 3 else 4
  let idp := fun i : Fin n => ({i} : Finset (Fin n))
  have inj : Function.Injective idp := fun _ _ h => singleton_inj.mp h
  let idx := Function.invFun idp
  have get (i) : idx {i} = i := Function.leftInverse_invFun inj i
  refine ⟨d,x ∘ idx,fun p q => W (idx p) (idx q),by simp [d],fun _ _ => sym ..,
    fun _ => none _,?_⟩
  intro s fit
  have one (p) (hp : p ∈ s) : #p = 1 := by
    have := fit.2.2 _ hp
    unfold d at this
    split at this <;> omega
  have eq : s = univ.image idp := by
    ext p
    constructor
    · intro hp
      obtain ⟨i,hi⟩ := card_eq_one.mp (one p hp)
      exact mem_image.mpr ⟨i,mem_univ _,hi.symm⟩
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      obtain ⟨q,hq,hi⟩ := fit.1 i
      obtain ⟨j,rfl⟩ := card_eq_one.mp (one q hq)
      rw [mem_singleton.mp hi]
      exact hq
  have push (f : Fin n → ℕ) : (∑ p ∈ s, f (idx p)) = ∑ i, f i := by
    rw [eq,sum_image inj.injOn]
    simp [idp,get]
  have row (p) (hp : p ∈ s) : x (idx p) + ∑ q ∈ s, W (idx p) (idx q) = d p := by
    rw [push (W _),cubic]; simp [d,one p hp]
  have de (p) (hp : p ∈ s) : d p = 3 := by simp [d,one _ hp]
  refine ⟨push x |>.trans tot,⟨m,le_rfl,?_⟩,row,?_,?_,?_,?_,?_⟩
  · have h := sum_congr (s₁ := s) (s₂ := s) rfl row
    rw [sum_add_distrib,push x,tot,sum_congr rfl de,sum_const,smul_eq_mul] at h
    have sz : #s = n := by rw [eq,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
    change (∑ p ∈ s, ∑ q ∈ s, W (idx p) (idx q)) = 2*m
    omega
  · intro p hp q hq _
    rw [de _ hp,de _ hq]
    have := cap (idx p) (idx q)
    unfold d
    dsimp only
    split <;> omega
  · intro p hp he
    change x (idx p) = 1 ∨ x (idx p) = 3 at he
    have := bin (idx p)
    refine ⟨0,enough_rows _ _ ?_⟩
    simp [de _ hp,show x (idx p) = 1 by omega]
  · intro p _ h
    exact False.elim ((show x (idx p) ≠ 2 by have := bin (idx p); omega) h)
  · intro p _ q _ _ _ _
    refine .inl ⟨0,enough_rows _ _ ?_⟩
    rw [Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 2 ≤ 4-2*W (idx p) (idx q) by have := cap (idx p) (idx q); omega)
  · intro yes p _ q hq r hr ne a b c u v
    have back (z) (hz : z ∈ s) : z = {idx z} := by
      obtain ⟨i,rfl⟩ := card_eq_one.mp (one z hz)
      rw [get]
    have diff : idx q ≠ idx r := by
      intro e
      exact ne ((back q hq).trans ((congrArg idp e).trans (back r hr).symm))
    exact (chain yes _ _ _ diff a b c u v).elim

def squareEdges (i j : Fin 4) := if (i.val+j.val)%2 = 1 then 1 else 0

def thetaEdges (i j : Fin 6) : ℕ :=
  if i = j then 0 else if i.val/2 = j.val/2 then 1
  else if (4 ≤ i.val ∨ 4 ≤ j.val) ∧ i.val%2 = j.val%2 then 1 else 0

theorem batch_layout {K : Type} [Field K] {n m t : ℕ} (hn : 0 < n) (ht : 0 < t)
    (P : Prop) (x : Fin n → ℕ) (W : Fin n → Fin n → ℕ)
    (tot : ∑ i, x i = 4) (bin : ∀ i, x i ≤ 1)
    (cubic : ∀ i, x i + ∑ j, W i j = 3) (cost : 3*n = 4+2*m)
    (sym : ∀ i j, W i j = W j i) (none : ∀ i, W i i = 0) (cap : ∀ i j, W i j ≤ 1)
    (chain : P → ∀ i j k, j ≠ k → x i = 1 → x j = 1 → x k = 1 →
      0 < W i j → 0 < W i k → False) : Diagrams K t (n*t) (m*t) P := by
  let e : Fin (n*t) ≃ Fin n × Fin t := Fintype.equivOfCardEq (by simp)
  let w := fun (a b : Fin n × Fin t) => if a.2 = b.2 then W a.1 b.1 else 0
  let : NeZero (n*t) := ⟨Nat.ne_of_gt (Nat.mul_pos hn ht)⟩
  apply layout_model P (fun i => x (e i).1) (fun i j => w (e i) (e j))
  · rw [e.sum_comp (fun p => x p.1), Fintype.sum_prod_type]
    simp [← mul_sum,tot,mul_comm]
  · exact fun i => bin _
  · intro i
    rw [e.sum_comp (w (e i)), Fintype.sum_prod_type]
    simpa [w] using cubic (e i).1
  · nlinarith
  · intro i j
    unfold w
    rw [sym (e i).1 (e j).1]
    split_ifs <;> grind
  · simp [w,none]
  · intro i j
    unfold w
    split
    · exact cap _ _
    · decide
  · intro h i j k ne a b c u v
    unfold w at u v
    split at u <;> [skip; omega]
    split at v <;> [skip; omega]
    exact chain h _ _ _ (fun eq => ne (e.injective (Prod.ext eq (by grind)))) a b c u v

theorem signed_layout {t : ℕ} (ht : 0 < t) : Diagrams ℂ t (4*t) (4*t) False := by
  apply batch_layout (by decide) ht False (fun _ => 1) squareEdges
  · simp
  · decide
  · intro i; rw [Fin.sum_univ_four]; fin_cases i <;> decide
  · decide
  · decide
  · decide
  · decide
  · exact False.elim

theorem positive_layout {t : ℕ} (ht : 0 < t) : Diagrams ℝ t (6*t) (7*t) True := by
  apply batch_layout (by decide) ht True (fun i => if i.val < 4 then 1 else 0) thetaEdges
  · simp only [Fin.sum_univ_succ]; decide
  · decide
  · intro i; rw [Fin.sum_univ_succ]; fin_cases i <;> decide
  · decide
  · decide
  · decide
  · decide
  · decide +kernel

def costs (K : Type) [Field K] (t : ℕ) (P : Prop) : Set ℕ :=
  {v | ∃ n m, Diagrams K t n m P ∧ v = volume n m (4*t)}

theorem attained {t : ℕ} (ht : 0 < t) :
    IsLeast (costs ℂ t False) (12*t) ∧
    ∃ v, IsLeast (costs ℝ t True) v ∧ lower t ≤ v ∧ v ≤ 17*t ∧
      (23:ℚ)/18 ≤ (v:ℚ)/(12*t) := by
  have upper : 17*t ∈ costs ℝ t True := ⟨_,_,positive_layout ht, by unfold volume; omega⟩
  have ne : ∃ v, v ∈ costs ℝ t True := ⟨_,upper⟩
  let v := Nat.find ne
  have hv : IsLeast (costs ℝ t True) v :=
    ⟨Nat.find_spec ne,fun _ h => Nat.find_min' ne h⟩
  refine ⟨⟨⟨_,_,signed_layout ht,by unfold volume; omega⟩,?_⟩,v,hv,?_,hv.2 upper,?_⟩
  · rintro _ ⟨n,m,h,rfl⟩
    exact volume_bounds ht h
  · obtain ⟨n,m,h,e⟩ := hv.1
    rw [e]
    exact (positive_volume ht h).1
  · obtain ⟨n,m,h,e⟩ := hv.1
    rw [e,div_le_div_iff₀ (by norm_num) (by positivity),mul_comm _ (18:ℚ)]
    exact_mod_cast (positive_volume ht h).2

theorem exact_minima : IsLeast (costs ℂ 1 False) 12 ∧
    IsLeast (costs ℝ 1 True) 17 ∧ IsLeast (costs ℝ 2 True) 34 := by
  obtain ⟨c,p,hp,lo,hi,_⟩ := attained (t := 1) (by decide)
  obtain ⟨_,q,hq,l,u,_⟩ := attained (t := 2) (by decide)
  unfold lower at lo l
  rw [show p = 17 by omega] at hp
  rw [show q = 34 by omega] at hq
  exact ⟨c,hp,hq⟩

end RhoFloor.Track109
