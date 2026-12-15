module

public import RhoFloor.Frontier.Track81Pins

@[expose] public section
namespace RhoFloor.Track81
open Track73 Track73.Atlas
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

theorem seven_paired (r : Record) (hr : r ∈ core) (hs : singlePin r = true) :
    ∃ k : Fin 4, ∀ (w v : J → Fin 4 → I) (z t : J → Four),
    (∀ j, w j k = v j k ∧ z j k ≠ t j k) →
    108 * 14^2 * (Fintype.card I + 1) ≤ 2 * Fintype.card J →
    Avoid (fun x => (fun j => table r.t (wires (w j) (z j) x),
      fun j => table r.t (wires (v j) (t j) x))) := by
  obtain ⟨k,q,hq,h⟩ := pin_data r hr hs
  exact ⟨k,paired_pins _ _ _ _ (L := 14) (by decide) (by simpa using hq) h⟩

theorem six_unsigned [DecidableEq I] (r : Record) (hr : r ∈ core) (ht : r.tier = 1) :
    ∃ k : Fin 4, ∀ (w v : J → Fin 4 → I) (Λ : ℚ), 0 < Λ →
    (∀ i, uses w i + uses v i ≤ Λ * (pins w k i + pins v k i)) →
    (864*(2*14)*Λ)^2 * (Fintype.card I + 1 : ℚ) ≤ Fintype.card J →
    Avoid (fun x : Cube I => (fun j => table r.t (x ∘ w j),fun j => table r.t (x ∘ v j))) := by
  have he : core.all (fun u => u.tier != 1 || singlePin u) = true := by decide +kernel
  have hp : singlePin r = true := by simpa [ht] using List.all_eq_true.mp he r hr
  obtain ⟨k,q,hq,h⟩ := pin_data r hr hp
  simp only [ht,Nat.cast_one,one_mul] at h
  exact ⟨k,fun w v _ hΛ => bounded_ratio _ _ _ (L := 14) (by norm_num) hΛ hq h w v⟩

omit [Fintype I] [Fintype J] in
theorem split_code (r : Record) (hr : r ∈ core) (hp : singlePin r = true) :
    ∃ k : Fin 4, ∀ (w : J → Fin 4 → I) (x : Cube I), (∀ j, x (w j k) = false) →
      ∀ j, table r.t (x ∘ w j) = (r.t.testBit 0 ^^ table (character 15) (x ∘ w j)) := by
  have he : core.all (fun u => !singlePin u || decide (∃ k : Fin 4, ∀ v : Four,
      v k = false → table u.t v = (u.t.testBit 0 ^^ table (character 15) v))) = true :=
    by decide +kernel
  have hh := List.all_eq_true.mp he r hr
  simp only [hp,Bool.not_true,Bool.false_or,decide_eq_true_eq] at hh
  obtain ⟨k,hk⟩ := hh
  exact ⟨k,fun w x hx j => hk _ (hx j)⟩

omit [Fintype I] in
theorem tier_three_bound (G : Cube I → Cube J) (q : J → Poly I)
    (p : Cube I → J → ℚ) (h : ∀ x j, 1 ≤ sign (G x j) * evalQ (q j) x + 3*(1 - 2*p x j))
    (x : Cube I) :
    -2*(Fintype.card J:ℚ) + 6*∑ j, p x j ≤ ∑ j, sign (G x j)*evalQ (q j) x ∧
    (-2*(Fintype.card J:ℚ) + 6*∑ j, p x j ≤ 0 ↔ ∑ j, p x j ≤ (Fintype.card J:ℚ)/3) := by
  have e := Finset.sum_le_sum (s := Finset.univ) fun j _ => h x j
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at e
  constructor
  · linarith only [e]
  constructor <;> intro he <;> linarith only [he]

theorem eleven_weighted (r : J → Record) (hr : ∀ j, r j ∈ core) (ht : ∀ j, (r j).tier ≠ 0)
    (v : J → Fin 4 → I) (z : J → Four) (w : J → ℚ) {W : ℚ} (hW : 1 ≤ W)
    (hw : ∀ j, 0 ≤ w j ∧ w j ≤ W) (hs : ∑ j, w j = Fintype.card J)
    (hc : ∀ x : Cube I, ∑ j, w j *
      evalQ (decode (r j).den (r j).a) (wires (v j) (z j) x) = 0)
    (hn : (864*(14*W))^2 * (Fintype.card I + 1 : ℚ) ≤ Fintype.card J) :
    (∀ j, IsLin (decode (r j).den (r j).a)) ∧
    Avoid (fun x => fun j => table (r j).t (wires (v j) (z j) x)) := by
  have good (j) := List.all_eq_true.mp certificates.2.2.2 _ (hr j)
  constructor
  · intro j
    have e : core.all (fun c => c.tier == 0 || linearOK c) = true := by decide +kernel
    have hl : linearOK (r j) = true := by simpa [ht j] using List.all_eq_true.mp e _ (hr j)
    exact decoded_is_linear _ hl
  refine weighted_avoid _ id (fun j => pullQ (v j) (z j) (decode (r j).den (r j).q)) w
    (fun x j => evalQ (decode (r j).den (r j).a) (wires (v j) (z j) x)) (L := 14*W)
    (by linarith) (fun j => (hw j).1) hs ?_ ?_ hc (by simpa using hn)
  · intro j
    rw [(pull_spec _ _ _ (fun _ => false)).1,mul_comm]
    exact mul_le_mul (decode_offset _ (good j)).2.1 (hw j).2 (hw j).1 (by norm_num)
  intro x j
  rw [id_eq,(pull_spec ..).2]
  exact (decode_offset _ (good j)).1 _

theorem forced_pin (f : Four → Bool) (q : Poly (Fin 4)) (k : Fin 4)
    (hm : ∀ x, 1 ≤ sign (f x) * evalQ q x + sign (x k))
    {d : Law Four} {t : ℚ} (hd : Dual f d t) :
    d.e (spins k) = 1 := by
  have hl := d.mono hm
  rw [d.add,d.const,dual_annihilation hd,zero_add] at hl
  have hh : d.e (spins k) ≤ d.e (fun _ => 1) := by
    apply d.mono
    intro x
    unfold spins; cases x k <;> norm_num [sign]
  rw [d.const] at hh
  exact le_antisymm hh hl
