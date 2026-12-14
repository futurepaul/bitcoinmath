module

public import RhoFloor.Frontier.Track68Rank

/-! The reverse direction via accepting and rejecting certificates. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track68
open Matrix

namespace Program
variable {n : ℕ} {I J : Type} [Fintype I] (S : Program n I J) {f : Input n → Bit}

theorem certificates (h : ∀ x, S.accepts x ↔ f x = 1) (x : Input n) :
    ∃ c : I → Bit, ∃ d : (J → Bit) →ₗ[Bit] Bit,
      c ᵥ* S.rows = f x • (1 : J → Bit) ∧ d 1 = 1 + f x ∧
      (∀ i, x (S.coord i) ≠ S.label i → c i = 0) ∧
      ∀ i, x (S.coord i) = S.label i → d (S.rows i) = 0 := by
  classical
  rcases bit_cases (f x) with hx | hx
  · let M := of fun i j => if x (S.coord i) = S.label i then S.rows i j else 0
    have hn : (1 : J → Bit) ∉ LinearMap.range M.vecMulLinear := by
      rintro ⟨v,hv⟩
      have ha : S.accepts x := by
        refine ⟨fun i => if x (S.coord i) = S.label i then v i else 0,
          fun i hi => ite_eq_right hi,fun j => ?_⟩
        simpa [M, vecMul, dotProduct, mul_ite, ite_mul] using congrFun hv j
      exact zero_ne_one (hx.symm.trans ((h x).mp ha))
    obtain ⟨d,hd,he⟩ := Submodule.exists_le_ker_of_notMem hn
    refine ⟨0,d,by simp [hx],by rw [hx,add_zero]; exact (bit_cases _).resolve_left hd,
      fun _ _ => rfl,?_⟩
    intro i hi
    apply LinearMap.mem_ker.mp
    apply he
    exact ⟨Pi.single i 1, by rw [vecMulLinear_apply,single_one_vecMul]; ext; simp [M,hi]⟩
  · obtain ⟨c,hc,he⟩ := (h x).mpr hx
    exact ⟨c,0,by rw [hx,one_smul]; exact funext he,by simp [hx,CharTwo.add_self_eq_zero],
      hc,fun _ _ => rfl⟩

theorem span_converse (h : ∀ x, S.accepts x ↔ f x = 1) : rkKW f ≤ 2 * Fintype.card I := by
  choose c d hc hd hpos hneg using S.certificates h
  let w := fun x i => d x (S.rows i)
  let Q : Kernel n := fun k x y => ∑ i, if S.coord i = k then c x i * w y i else 0
  have val : ∀ x y, ∑ k, (x k + y k) * Q k x y = f x * (1 + f y) := by
    intro x y
    have e := congrArg (d y) (hc x)
    rw [vecMul_eq_sum,map_sum,map_smul,smul_eq_mul,hd] at e
    simp only [Q, Finset.mul_sum]
    rw [← e, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_smul,smul_eq_mul,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    by_cases he : x (S.coord i) = S.label i
    · by_cases hy : y (S.coord i) = S.label i
      · simp [w,hneg y i hy]
      · rw [bit_diff (show x (S.coord i) ≠ y (S.coord i) from fun e => hy (e.symm.trans he)),
          one_mul]
    · simp [hpos x i he]
  let P : Kernel n := fun k x y => Q k x y + Q k y x
  have mem : P ∈ MKW f := by
    intro x y
    simp only [P,mul_add,Finset.sum_add_distrib,val]
    have eq : ∑ k, (x k + y k) * Q k y x = f y * (1 + f x) := by
      simp_rw [add_comm (x _) (y _)]
      exact val y x
    simp only [eq,mul_add,mul_one]
    rw [mul_comm (f y),add_add_add_comm,
      CharTwo.add_self_eq_zero,add_zero]
  have bound := rank_bound (stack P)
    (fun x => Sum.elim (c x) (w x) : Input n → I ⊕ I → Bit)
    (Sum.elim (fun i (j : Fin n × Input n) => if S.coord i = j.1 then w j.2 i else 0)
      (fun i j => if S.coord i = j.1 then c j.2 i else 0))
    (by
      rintro x ⟨k,y⟩
      simp [stack,P,Q,Fintype.sum_sum_type,mul_ite,mul_comm])
  exact (rkKW_le mem).trans (by simpa [two_mul] using bound)

end Program
end RhoFloor.Track68
