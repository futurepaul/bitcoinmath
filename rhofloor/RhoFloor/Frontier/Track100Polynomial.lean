module

public import RhoFloor.Frontier.Track100Flags

@[expose] public section
noncomputable section
open Module RhoFloor.Track67 Submodule
namespace RhoFloor.Track100

open Finset
variable {m k R H t : ℕ} {K : Type} [Field K] [Algebra B K] [FiniteDimensional B K]

variable [CharP K 2]

theorem determinant_space (q d : ℕ) (Y : Submodule B K) (hd : 0 < d)
    (big : q+d ≤ finrank B Y) :
    ∃ V : Submodule B K, q+1 ≤ finrank B V ∧ ∀ z ∈ V,
      ∃ w : Fin d → Y, (Matrix.of (fun j k : Fin d => (w j).val ^ (2^k.val))).det = z := by
  cases d with
  | zero => omega
  | succ d =>
    let e := finBasis B Y
    have n : d ≤ finrank B Y := by omega
    let v := e ∘ Fin.castLEEmb n
    have hi : LinearIndependent B v := e.linearIndependent.comp _ (Fin.castLEEmb n).injective
    refine ⟨LinearMap.range (mooreMap Y v),by have := moore_image Y v hi; unfold B at *; omega,?_⟩
    rintro _ ⟨x,rfl⟩
    refine ⟨Fin.cons x v,?_⟩
    have he : Y.subtype ∘ Fin.cons x v =
        Function.update (Fin.cons (0 : K) (Y.subtype ∘ v) : Fin (d+1) → K) 0 (Y.subtype x) := by
      ext i
      cases i using Fin.cases <;> simp
    change Track90.consecutive K _ (Y.subtype ∘ Fin.cons x v) = _
    rw [he]; rfl

theorem select_rows (E : Cube m →ₗ[B] (Fin R → K)) (U : Submodule B (Cube m))
    (I : Finset (Fin R)) (Y : Fin R → Submodule B K) (q : ℕ) (hr : 2 ≤ R)
    (rich : ∀ i ∈ I, q+4*R ≤ finrank B (Y i) ∧
      ∀ z ∈ Y i, ∃ v ∈ U, E v i = z ∧ ∀ j < i, E v j = 0)
    (hp : (finrank B K).Prime) (room : finrank B K ≤ I.card*q+1)
    (L : K →ₗ[B] B) (ne : L ≠ 0) :
    ∃ v : Slots I → Cube m, (∀ i, v i ∈ U) ∧ (∀ i, ∀ j < i.1.val, E (v i) j = 0) ∧
      L (∏ i : I, (Matrix.of (fun j k : Fin (orderAt i.val) =>
        E (v ⟨i,j⟩) i.val ^ (2^k.val))).det) ≠ 0 := by
  classical
  have each (i : Fin R) : ∃ V : Submodule B K, i ∈ I →
      q+1 ≤ finrank B V ∧ ∀ z ∈ V, ∃ w : Fin (orderAt i) → Y i,
      (Matrix.of (fun j k : Fin (orderAt i) => (w j).val ^ (2^k.val))).det = z := by
    by_cases hi : i ∈ I
    · obtain ⟨V,hV⟩ := determinant_space q (orderAt i) (Y i)
        (by unfold orderAt; omega)
        ((Nat.add_le_add_left (by unfold orderAt; omega : orderAt i ≤ 4*R) q).trans (rich i hi).1)
      exact ⟨V,fun _ => hV⟩
    exact ⟨⊥,fun h => (hi h).elim⟩
  choose V hv using each
  obtain ⟨z,hz,nz⟩ := trace_product hp V I q (fun i hi => (hv i hi).1) room L ne
  obtain ⟨g,mem,rfl⟩ := (Set.mem_finsetProd ..).mp hz
  choose w hw using fun i : I => (hv _ i.property).2 _ (mem i.property)
  choose v hu e he using fun s : Slots I => (rich _ s.1.property).2 _ (w s.1 s.2).property
  refine ⟨v,hu,he,?_⟩
  convert nz using 2
  conv_rhs => rw [← prod_attach,attach_eq_univ]
  refine prod_congr rfl fun i _ => ?_
  simp_rw [e]
  exact hw i


omit [FiniteDimensional B K] in
theorem derivative_sum [NeZero R] (E : Cube m →ₗ[B] (Fin R → K))
    (tr : K →ₗ[B] B) (x h : Cube m) (I : Finset (Fin R)) (hr : 2 ≤ R)
    (v : Slots I → Cube m) (early : ∀ i, ∀ j < i.1.val, E (v i) j = 0)
    (fixed : ∀ i, E (v i) (∑ j ∈ I, j) = 0) :
    let f := fun z => tr (directionalPolynomial I.card (E z))
    let y := fun a : Slots I → Bool => x + ∑ i, if a i then v i else 0
    (∑ a, (f (y a+h) + f (y a))) =
      tr (E h (∑ j ∈ I, j) * ∏ i : I, (Matrix.of (fun j k : Fin (orderAt i.val) =>
        E (v ⟨i,j⟩) i.val ^ (2^k.val))).det) := by
  intro f y
  let u := fun i => E (v i)
  have right (a) : E (y a) = switched (E x) u a := by
    simp [y,switched,u,map_sum,apply_ite E]
  have left (a) : E (y a+h) = switched (E (x+h)) u a := by
    rw [map_add,right,map_add]
    exact add_right_comm ..
  unfold f
  simp_rw [left,right]
  rw [sum_add_distrib,← map_sum,← map_sum,← map_add,full_mixed hr _ u early fixed,
    full_mixed hr _ u early fixed,← add_mul,map_add,Pi.add_apply,add_comm (E x _),
    add_assoc,CharTwo.add_self_eq_zero,add_zero]

theorem explicit_directional [Fact R.Prime] {p : ℕ}
    (E : Cube m →ₗ[B] (Fin R → K)) (inj : Function.Injective E) (dim : finrank B K = p)
    (prime : p.Prime) (cost : (p+t-1)/t+4*R ≤ p) (ht : 0 < t) (htH : t ≤ H)
    (hH : H < R) (room : R-1 ≤ t*(H-t)) (hk : k = H*p+(R-H)*((p+t-1)/t+4*R)+1)
    (tr : K →ₗ[B] B) (one : tr 1 = 1) :
    directional k (fun x => tr (directionalPolynomial t (E x))) := by
  intro F cl size h nz b
  have hr := (Fact.out : R.Prime).two_le
  obtain ⟨a,ha⟩ := Function.ne_iff.mp (show E h ≠ 0 by rw [← map_zero E]; exact inj.ne nz)
  change E h a ≠ 0 at ha
  obtain ⟨x,U,I,Y,fix,card,eq,rich⟩ := dense_blocks E inj dim cost ht htH hH room hk F cl size a
  let L := tr.comp (LinearMap.mulLeft B (E h a))
  have ne : L ≠ 0 := by
    intro zero
    have e : tr (E h a * (E h a)⁻¹) = 0 := DFunLike.congr_fun zero (E h a)⁻¹
    rw [mul_inv_cancel₀ ha,one] at e
    exact one_ne_zero e
  have large : finrank B K ≤ I.card*((p+t-1)/t)+1 := by
    rw [card,dim]
    have e := Nat.mod_add_div (p+t-1) t
    have mod := Nat.mod_lt (p+t-1) ht
    omega
  obtain ⟨v,hu,early,out⟩ := select_rows E U I Y _ hr rich (dim.symm ▸ prime) large L ne
  have calcEq := derivative_sum E tr x h I hr v early (fun i => eq.symm ▸ (fix _ (hu i)).2)
  dsimp only at calcEq
  rw [eq] at calcEq
  by_contra! const
  apply out
  change tr (E h a * _) = _
  rw [← calcEq]
  obtain ⟨i,hi⟩ := card_pos.mp (ht.trans_eq card.symm)
  have pos : 0 < orderAt i := by unfold orderAt; omega
  apply switch_cancel _ (⟨⟨i,hi⟩,⟨0,pos⟩⟩ : Slots I)
  have inc (s : Slots I → Bool) : x + (∑ i, if s i then v i else 0) ∈ F := by
    apply (fix _ _).1
    exact U.sum_mem fun i _ => by split; exact hu i; exact U.zero_mem
  intro s t' _
  rw [card,const _ (inc s),const _ (inc t')]

end RhoFloor.Track100
