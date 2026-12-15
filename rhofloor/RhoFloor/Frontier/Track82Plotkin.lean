module

public import RhoFloor.Frontier.Track82Power

@[expose] public section
noncomputable section
namespace RhoFloor.Track82
open Track67 Finset Module Submodule

variable {K I : Type} [Field K] [Algebra B K] [Fintype I] {j k : ℕ}
abbrev Pairs (K : Type) (j : ℕ) := Fin j → K × K

/-- Polar normal form. The two operands can each mix both halves of all blocks. -/
structure Quadratic (K I : Type) [Field K] [Algebra B K] [Fintype I] (j : ℕ) where
  a : I → Pairs K j →ₗ[B] B
  b : I → Pairs K j →ₗ[B] B
  c : I → Fin j → K
  correct : ∀ (x y : Pairs K j) l, (x l).1*(y l).2 + (x l).2*(y l).1 =
    ∑ i, (a i x * b i y + b i x * a i y) • c i l

def probe (f : K →ₗ[B] B) (w v : Fin j → K) := f (∑ i, w i * v i)

theorem probe_add (f : K →ₗ[B] B) (w z v : Fin j → K) :
    probe f (w+z) v = probe f w v + probe f z v := by
  simp [probe,add_mul,sum_add_distrib]

theorem polar_read (C : Quadratic K I j) (f : K →ₗ[B] B) (w : Fin j → K)
    (x y : Pairs K j) : f (∑ l, w l * ((x l).1*(y l).2 + (x l).2*(y l).1)) =
      ∑ i, (C.a i x*C.b i y + C.b i x*C.a i y) * probe f w (C.c i) := by
  simp_rw [C.correct,mul_sum]
  rw [sum_comm,map_sum]
  apply sum_congr rfl
  intro i _
  rcases bit (C.a i x*C.b i y+C.b i x*C.a i y) with h|h <;> simp [h,probe]

variable [Fintype K]
open scoped Classical

theorem polar_weight (C : Quadratic K I j) (f : K →ₗ[B] B) (t : K) (ht : f t = 1)
    (hk : Fintype.card K = 2^k) (w : Fin j → K) :
    k * (univ.filter (fun l => w l ≠ 0)).card ≤
      (univ.filter (fun i => probe f w (C.c i) ≠ 0)).card := by
  let D := univ.filter (fun l => w l ≠ 0)
  let E := univ.filter (fun i => probe f w (C.c i) ≠ 0)
  let code (x : Pairs K j) : (↥Dᶜ → K × K) × (↥E → B × B) :=
    (fun l => x l,fun i => (C.a i x,C.b i x))
  have inj : Function.Injective code := by
    intro x y h
    have he (z : Pairs K j) :
        f (∑ l, w l * ((x l).1*(z l).2 + (x l).2*(z l).1)) =
        f (∑ l, w l * ((y l).1*(z l).2 + (y l).2*(z l).1)) := by
      rw [polar_read C,polar_read C]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : probe f w (C.c i) = 0
      · simp [hi]
      have v := congrFun (congrArg Prod.snd h) (⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩ : E)
      exact congrArg (fun p : B × B => (p.1*C.b i z + p.2*C.a i z) * probe f w (C.c i)) v
    funext l
    by_cases hl : w l = 0
    · exact congrFun (congrArg Prod.fst h) ⟨l,by simp [D,hl]⟩
    have sep (a b : K) (h : ∀ u, f (w l*(a*u)) = f (w l*(b*u))) : a = b := by
      by_contra hn
      let u := t/(w l*(a-b))
      have h0 : f (w l*((a-b)*u)) = 0 := by
        rw [sub_mul,mul_sub,map_sub,h,sub_self]
      rw [← mul_assoc,mul_div_cancel₀ _ (mul_ne_zero hl (sub_ne_zero.mpr hn)),ht] at h0
      contradiction
    apply Prod.ext
    · apply sep; intro u
      simpa [Pi.single_apply,apply_ite Prod.snd,apply_ite Prod.fst] using he (Pi.single l (0,u))
    · apply sep; intro u
      simpa [Pi.single_apply,apply_ite Prod.snd,apply_ite Prod.fst] using he (Pi.single l (u,0))
  have hc := Fintype.card_le_of_injective _ inj
  simp only [Pairs,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,card_compl,
    Fintype.card_fin,hk,ZMod.card,← pow_add,← pow_mul] at hc
  have hd : D.card ≤ j := by simpa using D.card_le_univ
  rw [show (2:ℕ)*2 = 2^2 by decide,← pow_mul,← pow_add] at hc
  have hv := (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).le_iff_le.mp hc
  have hd' : (k+k)*j = (k+k)*(j-D.card)+(k+k)*D.card := by rw [← mul_add,Nat.sub_add_cancel hd]
  change k*D.card ≤ E.card
  nlinarith [Nat.mul_le_mul_left k hd]

theorem half_active (f : K →ₗ[B] B) (v : Fin j → K) :
    2*(∑ w : Fin j → K, if probe f w v ≠ 0 then 1 else 0 : ℕ) ≤ Fintype.card (Fin j → K) := by
  by_cases h : ∀ z, probe f z v = 0
  · simp [h]
  push Not at h
  obtain ⟨z,hz⟩ := h
  let a (w) : ℕ := if probe f w v ≠ 0 then 1 else 0
  change 2*(∑ w, a w) ≤ _
  rw [two_mul]
  nth_rw 2 [← Equiv.sum_comp (Equiv.addRight z) a]
  rw [← sum_add_distrib,← card_univ]
  apply le_trans (b := ∑ _ : Fin j → K, (1:ℕ)) _ (by simp)
  refine sum_le_sum fun w _ => ?_
  change a w + a (w+z) ≤ 1
  rcases bit (probe f w v) with hw|hw <;> simp [a,probe_add,hw,(bit _).resolve_left hz]

omit [Algebra B K] in
theorem block_total (l : Fin j) :
    Fintype.card K * (∑ w : Fin j → K, if w l ≠ 0 then 1 else 0 : ℕ) =
      Fintype.card (Fin j → K) * (Fintype.card K-1) := by
  let a (w : Fin j → K) : ℕ := if w l ≠ 0 then 1 else 0
  calc
    _ = ∑ z : K, ∑ w : Fin j → K, a (w+fun _ => z) := by
      simp_rw [show ∀ z : K, (∑ w : Fin j → K, a (w+fun _ => z)) = ∑ w, a w from
        fun z => Equiv.sum_comp (Equiv.addRight (fun _ => z)) a]
      simp [a]
    _ = _ := by
      rw [sum_comm]
      have he (w : Fin j → K) : (∑ z : K, a (w+fun _ => z)) = Fintype.card K - 1 := by
        change (∑ z : K, if w l + z ≠ 0 then 1 else 0 : ℕ) = _
        apply (Equiv.sum_comp (Equiv.addLeft (w l)) (fun z => if z ≠ 0 then (1:ℕ) else 0)).trans
        rw [← card_filter,filter_ne',card_erase_of_mem (mem_univ _),card_univ]
      simp [he]

theorem plotkin (C : Quadratic K I j) (e : K ≃ₗ[B] Cube k) (hk : 0 < k) :
    2*k*(2^k-1)*j ≤ 2^k * Fintype.card I := by
  let f := (LinearMap.proj (⟨0,hk⟩ : Fin k)).comp e.toLinearMap
  have hc : Fintype.card K = 2^k := (Fintype.card_congr e.toEquiv).trans (cube_card _)
  have ht : f (e.symm 1) = 1 := by simp [f]
  let D (w : Fin j → K) := (univ.filter fun l => w l ≠ 0).card
  let E (w : Fin j → K) := (univ.filter fun i => probe f w (C.c i) ≠ 0).card
  have hw : k * ∑ w, D w ≤ ∑ w, E w := by
    rw [mul_sum]; exact sum_le_sum fun w _ => polar_weight C f _ ht hc w
  have ha : 2 * ∑ w, E w ≤ Fintype.card I * Fintype.card (Fin j → K) := by
    simp only [E,card_filter]
    rw [sum_comm,mul_sum]
    exact (sum_le_sum fun i _ => half_active f (C.c i)).trans (by simp)
  have hb : 2^k * ∑ w, D w = j * (Fintype.card (Fin j → K) * (2^k-1)) := by
    simp only [D,card_filter]
    rw [← hc,sum_comm,mul_sum]
    simp_rw [block_total]
    simp
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos : 0 < Fintype.card (Fin j → K))
  calc
    _ = 2*k*(2^k * ∑ w, D w) := by rw [hb]; ring
    _ = 2^k * (2*(k*∑ w, D w)) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left 2 hw).trans ha)).trans
      (by rw [mul_assoc])

omit [Fintype K] in
theorem f4_product (e : K ≃ₗ[B] Cube 2) (x y : K) :
    let a := e.symm (Pi.single 0 1)
    let b := e.symm (Pi.single 1 1)
    x*y = (e x 0*e y 0) • (a*a-a*b) + (e x 1*e y 1) • (b*b-a*b) +
      ((e x 0+e x 1)*(e y 0+e y 1)) • (a*b) := by
  let a := e.symm (Pi.single 0 1)
  let b := e.symm (Pi.single 1 1)
  have hx (x : K) : x = e x 0 • a + e x 1 • b := by
    apply e.injective; ext i; fin_cases i <;> simp [a,b]
  dsimp only
  conv_lhs => rw [hx x,hx y]
  dsimp [a,b]
  simp only [Algebra.smul_def,map_mul,map_add]
  ring

def f4Circuit (e : K ≃ₗ[B] Cube 2) (j : ℕ) : Quadratic K (Fin j × Fin 3) j := by
  classical
  let a := e.symm (Pi.single 0 1)
  let b := e.symm (Pi.single 1 1)
  let c : Fin 3 → K := ![a*a-a*b,b*b-a*b,a*b]
  let u : K →ₗ[B] B := (LinearMap.proj 0).comp e.toLinearMap
  let v : K →ₗ[B] B := (LinearMap.proj 1).comp e.toLinearMap
  let t := ![u,v,u+v]
  refine ⟨fun i => (t i.2).comp ((LinearMap.fst B K K).comp (LinearMap.proj i.1)),
    fun i => (t i.2).comp ((LinearMap.snd B K K).comp (LinearMap.proj i.1)),
    fun i l => if i.1 = l then c i.2 else 0,?_⟩
  intro x y l
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single l]
  · rw [f4_product e (x l).1 (y l).2,f4_product e (x l).2 (y l).1,Fin.sum_univ_three]
    simp [t,u,v,c,a,b,add_smul]
    abel
  · intro i hi; simp [hi]

omit [Fintype K] in
theorem quadratic_four (e : K ≃ₗ[B] Cube 2) (j : ℕ) :
    Nonempty (Quadratic K (Fin j × Fin 3) j) ∧
    ∀ (I : Type) [Fintype I], Quadratic K I j → 3*j ≤ Fintype.card I := by
  let : Fintype K := Fintype.ofEquiv _ e.symm.toEquiv
  refine ⟨⟨f4Circuit e j⟩,fun _ _ C => ?_⟩
  have := plotkin C e (by decide)
  omega

end RhoFloor.Track82
