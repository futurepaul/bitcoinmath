module

public import RhoFloor.Frontier.Track72Counting

/-! Four saved bits per AND. Independently shear and translate the
two operands, preserving the cumulative space after the product. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track72
open Track67 Submodule
variable {X A I J : Type} {S P Q : Space X} {n m j k b : ℕ}

open Finset
open scoped Classical

def shear (a b : Word X) (s : B × B) : Word X := a + (s.1 • b + fun _ => s.2)

theorem shear_mem {a b : Word X} (ho : 1 ≤ S) (ha : a ∈ S) (hb : b ∈ S) (s : B × B) :
    shear a b s ∈ S := add_mem ha (add_mem (smul_mem _ _ hb) (constant ho _))

theorem shear_space {a b : Word X} (hb : b ∈ S) (s : B × B) :
    plus S (shear a b s * b) = plus S (a*b) := by
  have he : shear a b s * b = a*b + (s.1+s.2) • b := by
    rw [shear,add_mul,add_mul,smul_mul_assoc,idem,add_smul]
    rfl
  rw [he]
  have hl : (s.1+s.2) • b ∈ S := smul_mem _ _ hb
  refine le_antisymm (plus_le le_sup_left (add_mem (new_mem S _) (mem_sup_left hl)))
    (plus_le le_sup_left ?_)
  have h := add_mem (new_mem S (a*b + (s.1+s.2) • b)) (mem_sup_left hl)
  simpa only [add_assoc,double,add_zero] using h

theorem shear_inj {a b : Word X} (ha : a ∈ S) (h : a*b ∉ S) :
    Function.Injective (shear a b) := by
  rintro ⟨s,t⟩ ⟨u,v⟩ he
  have he' : s • b + (fun _ => t) = u • b + (fun _ => v) := add_left_cancel he
  have eq : s = u := by
    by_contra ne
    have hc : b = fun _ => t+v := by
      funext x
      have hx := congrFun he' x
      rcases bit s with rfl|rfl <;> rcases bit u with rfl|rfl <;> try contradiction
      · simp only [zero_smul,one_smul,Pi.add_apply,Pi.zero_apply,zero_add] at hx
        rw [hx,add_assoc,twice,add_zero]
      simp only [zero_smul,one_smul,Pi.add_apply,Pi.zero_apply,zero_add] at hx
      rw [← hx,add_comm t,add_assoc,twice,add_zero]
    apply h
    rw [hc,mul_comm]
    exact smul_mem _ (t+v) ha
  subst u
  have hv : (fun _ : X => t) = fun _ => v := add_left_cancel he'
  have ne : Nonempty X := by
    by_contra! emp
    exact h (Subsingleton.elim (a*b) (0 : Word X) ▸ zero_mem S)
  exact Prod.ext rfl (congrFun hv (Classical.choice ne))


def movePair (ho : 1 ≤ S) (a b : S) (p : (B × B) × (B × B)) : S × S :=
  let c : S := ⟨_,shear_mem ho a.property b.property p.1⟩
  (c,⟨_,shear_mem ho b.property c.property p.2⟩)

theorem pair_space (ho : 1 ≤ S) (a b : S) (p : (B × B) × (B × B)) :
    plus S ((movePair ho a b p).1.val * (movePair ho a b p).2.val) = plus S (a.val*b.val) := by
  simp only [movePair]
  rw [mul_comm,shear_space (shear_mem ho a.property b.property p.1),mul_comm,
    shear_space b.property]

theorem pair_inj (ho : 1 ≤ S) (a b : S) (h : a.val*b.val ∉ S) :
    Function.Injective (movePair ho a b) := by
  rintro ⟨s,t⟩ ⟨u,v⟩ he
  have eq : s = u := shear_inj a.property h (congrArg (fun p => p.1.val) he)
  subst u
  have ne : b.val * shear a.val b.val s ∉ S := by
    intro hc
    rw [mul_comm] at hc
    have hh := shear_space (a := a.val) b.property s
    rw [plus_absorb hc] at hh
    have hh' := new_mem S (a.val * b.val)
    rw [← hh] at hh'
    exact h hh'
  exact Prod.ext rfl (shear_inj b.property ne (congrArg (fun p => p.2.val) he))

variable [Fintype X]
theorem normalized (ho : 1 ≤ P) (hd : 4 ≤ dim P) :
    #(choices P) * 16 ≤ 2^(2*dim P) := by
  let g : P × P → Space X := fun a => plus P (a.1.val*a.2.val)
  have hc : Fintype.card P = 2^dim P := by
    rw [Module.card_eq_pow_finrank (K := B)]
    simp [B,dim,ZMod.card]
  have size (Q : Space X) (hq : Q ∈ choices P) : 16 ≤ #{x | g x = Q} := by
    obtain ⟨⟨a,b⟩,_,rfl⟩ := mem_image.mp hq
    change 16 ≤ #{x | g x = plus P (a.val*b.val)}
    by_cases h : a.val*b.val ∈ P
    · rw [plus_absorb h]
      let f : P → P × P := fun x => (x,0)
      have inj : Function.Injective f := fun _ _ e => congrArg Prod.fst e
      have le : 16 ≤ Fintype.card P := hc.ge.trans' (Nat.pow_le_pow_right
        (n := 2) (by decide) hd)
      rw [← card_univ] at le
      refine le.trans (card_le_card_of_injOn f ?_ inj.injOn)
      intro x _
      exact mem_filter.mpr ⟨mem_univ _,plus_absorb (by simp [f])⟩
    have he : #(univ : Finset ((B × B) × (B × B))) = 16 := by
      simp [B,ZMod.card]
    rw [← he]
    refine card_le_card_of_injOn _ ?_ (pair_inj ho a b h).injOn
    exact fun p _ => mem_filter.mpr ⟨mem_univ _,pair_space ho a b p⟩
  have le := sum_le_sum size
  rw [sum_card_fiberwise_eq_card_filter] at le
  have h := le.trans (card_filter_le ..)
  simpa [hc,two_mul,pow_add] using h

theorem prefix_bound (hn : 3 ≤ n) (k : ℕ) :
    #(spaces (inputs n) k) * 2^(4*k) ≤ 2^(k*(2*n+k+1)) := by
  induction k with
  | zero => simpa using space_bound (inputs n) 0
  | succ k ih =>
    let s := spaces (inputs n) k
    have sub := prefix_subset (inputs n) k
    have step : #(spaces (inputs n) (k+1))*16 ≤ #s * 2^(2*(n+1+k)) := by
      have bound (P : Space (Cube n)) (hp : P ∈ s) : #(choices P)*16 ≤ 2^(2*(n+1+k)) := by
        change P ∈ spaces (inputs n) k at hp
        have g : Program (inputs n) k P := mem_spaces.mp hp
        have lo := finrank_mono g.le
        change dim (inputs n) ≤ dim P at lo
        have hi := g.cost
        rw [input_dim] at hi lo
        exact (normalized ((aff_one _).trans g.le) (by omega)).trans
          (Nat.pow_le_pow_right (by decide) (by omega))
      have hh := Nat.mul_le_mul_right 16 ((card_le_card sub).trans card_biUnion_le)
      rw [sum_mul] at hh
      simpa using hh.trans (sum_le_sum bound)
    calc
      _ = #(spaces (inputs n) (k+1))*16 * 2^(4*k) := by
        rw [show 4*(k+1) = 4+4*k by omega,pow_add,← mul_assoc,show (2 : ℕ)^4 = 16 by decide]
      _ ≤ (#s * 2^(2*(n+1+k))) * 2^(4*k) := Nat.mul_le_mul_right _ step
      _ = (#s * 2^(4*k)) * 2^(2*(n+1+k)) := by ring
      _ ≤ 2^(k*(2*n+k+1))*2^(2*(n+1+k)) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [← pow_add]; congr 1; ring

theorem hard_normal (hn : 3 ≤ n) (h : bits n 1 k < 2^n+4*k) :
    ∃ f : Cube n → B, k < MC₁ f := by
  by_contra! bad
  let e : (Cube n → B) → ↥(descriptions n 1 k) := fun f => ⟨scalar f, covered (bad f)⟩
  have inj : Function.Injective e := fun _ _ he =>
    funext fun x => congrArg (fun z => z.val x 0) he
  have q := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fun,cube_card,Fintype.card_coe,show Fintype.card B = 2 from ZMod.card 2] at q
  have le : #(descriptions n 1 k) ≤ #(spaces (inputs n) k)*2^(1*(n+k+1)) := by
    apply card_biUnion_le_card_mul
    intro P hp
    have hl := (mem_spaces.mp hp).cost
    rw [input_dim] at hl
    exact (output_bound ..).trans (Nat.pow_le_pow_right (by decide) (by omega))
  apply (Nat.pow_lt_pow_right (a := 2) (by decide) h).not_ge
  rw [pow_add,bits,pow_add]
  refine (Nat.mul_le_mul_right _ (q.trans le)).trans ?_
  rw [mul_right_comm]
  exact Nat.mul_le_mul_right _ (prefix_bound hn k)

theorem normalized27 : ∃ f : Cube 27 → B, 11560 ≤ MC₁ f :=
  hard_normal (k := 11559) (by decide) (by decide)

theorem normalized40 : ∃ f : Cube 40 → B, 1048538 ≤ MC₁ f :=
  hard_normal (k := 1048537) (by decide) (by decide)

end RhoFloor.Track72
