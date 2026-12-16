module
public import RhoFloor.Frontier.Track104Hole

@[expose] public section
noncomputable section
namespace RhoFloor.Track104
open Finset Module
open scoped Classical

theorem coefficient_count (n k : ℕ) :
    #(smallSets n k) = ∑ i ∈ range (k+1), n.choose i := by
  have u := sum_fiberwise_of_maps_to (s := smallSets n k) (t := range (k+1))
    (g := Finset.card) (by intro i hi; exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hi).2))
    (fun _ => (1 : ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at u
  rw [← u]
  apply sum_congr rfl
  intro i hi
  have e : (smallSets n k).filter (fun s => #s = i) = (univ : Finset (Fin n)).powersetCard i := by
    ext s
    have le := mem_range.mp hi
    simp [smallSets,mem_powersetCard]; omega
  rw [e,card_powersetCard,card_univ,Fintype.card_fin]

theorem central_upper (r : ℕ) : (r+1)*r.centralBinom^2 ≤ (4^r)^2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    apply le_of_mul_le_mul_left _ (show 0 < (r+1)^2 by positivity)
    calc
      _ = (r+2)*((r+1)*(r+1).centralBinom)^2 := by ring
      _ = ((r+2)*(2*(2*r+1))^2)*r.centralBinom^2 := by
        rw [Nat.succ_mul_centralBinom_succ]; ring
      _ ≤ (16*(r+1)^2*(r+1))*r.centralBinom^2 := by
        apply Nat.mul_le_mul_right
        nlinarith
      _ = 16*(r+1)^2*((r+1)*r.centralBinom^2) := by ring
      _ ≤ 16*(r+1)^2*(4^r)^2 := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ]; ring

theorem odd_layers (r i : ℕ) : (2*r+1).choose i ≤ 2*r.centralBinom := by
  cases i with
  | zero =>
    rw [Nat.choose_zero_right]
    have := Nat.centralBinom_pos r
    omega
  | succ i =>
    rw [Nat.choose_succ_succ]
    have := Nat.choose_le_centralBinom i r
    have := Nat.choose_le_centralBinom i.succ r
    omega

theorem strip (r t : ℕ) (gap : (32*t)^2 ≤ r) :
    32*t*r.centralBinom < 4^r := by
  have h : (32*t*r.centralBinom)^2 < (4^r)^2 := by
    rw [mul_pow]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le gap)
      (pow_pos (Nat.centralBinom_pos _) _)) (central_upper r)
  exact lt_of_not_ge fun e => h.not_ge (Nat.pow_le_pow_left e 2)

theorem majority_tail (r d : ℕ) (gap : (32*(d+1))^2 ≤ r) :
    let k := (2*r-d)/2
    k+k+d < 2*r+1 ∧ 15*2^(2*r+1) < 32*#(smallSets (2*r+1) k) := by
  intro k
  have le : d ≤ r := by nlinarith
  have ku : k ≤ r := by unfold k; omega
  refine ⟨by unfold k; omega,?_⟩
  have h := strip r (d+1) gap
  have b := sum_le_card_nsmul (Ico (k+1) (r+1)) (fun i => (2*r+1).choose i)
    (2*r.centralBinom) (fun i _ => odd_layers r i)
  rw [Nat.card_Ico,smul_eq_mul] at b
  have e := sum_range_add_sum_Ico (fun i => (2*r+1).choose i) (Nat.succ_le_succ ku)
  rw [Nat.sum_range_choose_halfway] at e
  have q := Nat.mul_le_mul_right (2*r.centralBinom)
    (show r+1-(k+1) ≤ d+1 by unfold k; omega)
  rw [coefficient_count,pow_succ,pow_mul,show (2:ℕ)^2 = 4 by decide]
  linarith only [b,e,q,h]

theorem low_rate (r d : ℕ) (gap : (32*(d+1))^2 ≤ r) :
    32 * (8*#(smallSets (2*r+1) d)) ≤ 8*2^(2*r+1) := by
  have b := sum_le_card_nsmul (range (d+1)) (fun i => (2*r+1).choose i)
    (2*r.centralBinom) (fun i _ => odd_layers r i)
  rw [card_range,smul_eq_mul] at b
  rw [coefficient_count,pow_succ,pow_mul,show (2:ℕ)^2 = 4 by decide]
  linarith only [b,strip r (d+1) gap]

def subsetWord {n : ℕ} (s : Finset (Fin n)) : Bits n :=
  fun i => if i ∈ s then 1 else 0

theorem basis_complete {n k : ℕ} (f : Bits n → Bit) (deg : Degree k f) :
    ∃ c : ↥(smallSets n k) → Bit, evaluate _ c = f := by
  let B := smallSets n k
  let E (c : ↥B → Bit) (s : ↥B) := evaluate B c (subsetWord s.val)
  have eq (c : ↥B → Bit) (g : Bits n → Bit) (d : Degree k g)
      (h : E c = fun s => g (subsetWord s.val)) : evaluate B c = g := by
    have step : Degree k (fun x => evaluate B c x + g x) := degree_sum _ _ _ (eval_degree c) d
    have zero := ball_test (LinearMap.id (R := Bit)) Function.surjective_id k _ step (by
      intro x hx
      let s := univ.filter fun i => x i ≠ 0
      have a : subsetWord s = x := by
        funext i
        rcases (show ∀ b : Bit, b = 0 ∨ b = 1 by decide) (x i) with e|e <;> simp [s,subsetWord,e]
      have t : evaluate B c (subsetWord s) = g (subsetWord s) :=
        congrFun h ⟨s,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
      rw [a] at t
      rw [t,CharTwo.add_self_eq_zero])
    funext x
    exact sub_eq_zero.mp (by rw [CharTwo.sub_eq_add]; exact zero x)
  have inj : Function.Injective E := by
    intro c b h
    have e := eq c (evaluate B b) (eval_degree _) h
    by_contra ne
    obtain ⟨x,hx⟩ := triangular B _ (sub_ne_zero.mpr ne)
    exact hx (by simpa [evaluate,sub_mul,sum_sub_distrib,sub_eq_zero] using congrFun e x)
  obtain ⟨c,h⟩ := Finite.surjective_of_injective inj (fun s => f (subsetWord s.val))
  exact ⟨c,eq c f deg h⟩

theorem cube_root_regime (j d : ℕ) (large : 16384 ≤ d) (cut : d^3 ≤ 4*j+15) :
    let r := j+3
    let k := (2*r-d)/2
    2*(2*r+1) ≤ 4*j+15 ∧ k+k+d < 2*r+1 ∧
    15*2^(2*r+1) < 32*#(smallSets (2*r+1) k) ∧
    32*(8*#(smallSets (4*j+15) d)) ≤ 8*2^(4*j+15) := by
  intro r k
  have gap : (32*(d+1))^2 ≤ r := by
    unfold r
    nlinarith [Nat.mul_le_mul_right (d^2) large]
  have e := majority_tail r d gap
  refine ⟨by unfold r; omega,e.1,e.2,?_⟩
  rw [show 4*j+15 = 2*(2*j+7)+1 by omega]
  exact low_rate _ _ (gap.trans (by unfold r; omega))

theorem degree_restrict {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {f : X → Bit} {d : ℕ} (h : Degree d f) (u : Y → X)
    (aff : ∀ v, ∃ w, ∀ y, u (y+v) = u y + w) : Degree d (fun y => f (u y)) := by
  induction d generalizing f with
  | zero => exact (degree_base _).mpr fun _ _ => (degree_base _).mp h _ _
  | succ d ih =>
    rw [degree_step]
    intro v
    obtain ⟨w,hw⟩ := aff v
    convert ih ((degree_step ..).mp h w) using 1
    funext y
    simp [derivBit,hw]

abbrev Blocks (n : ℕ) := Bits n × Bits n × Bit

def targetWord {I : Type} {n : ℕ} (E : Blocks n ≃ Row I) : Table I :=
  fun x i => if i = 0 then maj (E.symm x).1 else
    if i = 1 then maj (E.symm x).2.1 else 0

theorem deterministic_hole {I : Type} [Fintype I] {n k d : ℕ} (E : Blocks n ≃ Row I)
    (odd : n%2 = 1) (room : k+k+d < n) (tail : 15*2^n < 32*#(smallSets n k))
    (P : Table I) (low : ∀ i, Degree d (fun t => P (E t) i))
    (c : I → Byte) (zeros : 16*#{i | c i = 0} ≤ 5*Fintype.card I) (v : Table I)
    (z : Row I → Fin 8 → Post)
    (clean : ∀ x : Row I, ∀ i, checks (c x.1) x.2 (v x i) (P x i) (z x i) = 0) :
    readout P z ≠ targetWord E := by
  let r := fun x => targetWord E x 0 - P x 0
  let s := fun x => targetWord E x 1 - P x 1
  let swap : Blocks n ≃ Blocks n :=
    ⟨fun t => (t.2.1,t.1,t.2.2),fun t => (t.2.1,t.1,t.2.2),fun _ => rfl,fun _ => rfl⟩
  have fixL (i : Fin 8) (y : Bits n × Bit) :
      Degree d (fun x => P (E (x,y)) i) := by
    apply degree_restrict (low i) (fun x => (x,y))
    exact fun a => ⟨(a,0),fun x => by simp⟩
  have cancel (a b : Bit) : a + (a + b) = b := by rw [← add_assoc,CharTwo.add_self_eq_zero,zero_add]
  have a : 7*Fintype.card (Row I) < 16*distance r 0 := by
    apply slices E r _ odd room tail
    intro y
    simpa [r,targetWord,CharTwo.sub_eq_add,cancel,add_comm,add_assoc,add_left_comm] using fixL 0 y
  have b : 7*Fintype.card (Row I) < 16*distance s 0 := by
    apply slices (swap.trans E) s _ odd room tail
    intro y
    have e := degree_restrict (low 1) (fun x : Bits n => (y.1,x,y.2))
      (fun a => ⟨(0,a,0),fun x => by simp⟩)
    simpa [s,targetWord,swap,CharTwo.sub_eq_add,cancel,add_comm,add_assoc,add_left_comm] using e
  have both : 7*Fintype.card (Row I) < 16*distance (r+s) 0 := by
    apply slices E (r+s) _ odd room tail
    intro y
    have e := degree_sum _ _ _ (fixL 0 y) (degree_sum _ _ _ (degree_const d (maj y.1)) (fixL 1 y))
    simpa [r,s,targetWord,CharTwo.sub_eq_add,cancel,add_comm,add_assoc,add_left_comm] using e
  have eq : readout P z = raw P c v := by
    funext x i
    have q := post_value (c x.1) x.2 (v x i) (P x i) 0 (z x i)
    simpa [clean,readout,raw,ite_apply] using q
  rw [eq]
  exact two_column_hole P _ r s (fun _ => rfl) (fun _ => rfl) a b both c zeros v

theorem tower_hole {I : Type} [Fintype I] (j d : ℕ) (large : 16384 ≤ d) (cut : d^3 ≤ 4*j+15)
    (E : Blocks (2*(j+3)+1) ≃ Row I)
    (P : Table I) (low : ∀ i, Degree d (fun t => P (E t) i))
    (c : I → Byte) (zeros : 16*#{i | c i = 0} ≤ 5*Fintype.card I) (v : Table I)
    (z : Row I → Fin 8 → Post)
    (clean : ∀ x : Row I, ∀ i, checks (c x.1) x.2 (v x i) (P x i) (z x i) = 0) :
    readout P z ≠ targetWord E := by
  obtain ⟨_,room,tail,_⟩ := cube_root_regime j d large cut
  exact deterministic_hole E (by omega) room tail P low c zeros v z clean

theorem hole_example :
    ∃ E : Blocks 5 ≃ Row (Fin 8), ∀ v : Table (Fin 8),
      ∃ z : Row (Fin 8) → Fin 8 → Post,
        (∀ x : Row (Fin 8), ∀ i, checks 1 x.2 (v x i) 0 (z x i) = 0) ∧
          readout 0 z ≠ targetWord E := by
  have sz : Fintype.card (Blocks 5) = Fintype.card (Row (Fin 8)) := by
    simp [Blocks,Row,Byte,Bit,ZMod.card,Bits]
  let E := Fintype.equivOfCardEq sz
  refine ⟨E,fun v => ?_⟩
  choose z hz using fun (x : Row (Fin 8)) i => product_surjective 1 x.2 (v x i) 0 0
  have tail : 15*2^5 < 32*#(smallSets 5 2) := by rw [coefficient_count]; decide
  refine ⟨z,hz,deterministic_hole E (by decide) (by decide : 2+2+0 < 5) tail 0
    (fun _ => degree_const _ 0) (fun _ => 1) ?_ v z hz⟩
  simp

end RhoFloor.Track104
