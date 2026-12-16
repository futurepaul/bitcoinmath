module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RhoFloor.Track104
open Finset Module
open scoped Classical

abbrev Bit := ZMod 2
abbrev Bits (n : ℕ) := Fin n → Bit

theorem bits_card (n : ℕ) : Fintype.card (Bits n) = 2^n := by
  simp [Bits, Bit, ZMod.card]

theorem uniform_fiber {V W : Type} [AddCommGroup V] [AddCommGroup W] [Fintype V] [Fintype W]
    (f : V → W) (lin : ∀ a b, f (a+b) = f a + f b) (onto : Function.Surjective f) (y : W) :
    Fintype.card W * #{x | f x = y} = Fintype.card V := by
  have same (z : W) : #{x | f x = z} = #{x | f x = y} := by
    obtain ⟨a, ha⟩ := onto (y-z)
    apply card_bij' (fun x _ => x+a) (fun x _ => x-a)
    · simp only [mem_filter, mem_univ, true_and]
      intro x hx
      rw [lin, ha, hx]
      abel
    · simp only [mem_filter, mem_univ, true_and]
      intro x hx
      have hh := lin (x-a) a
      rw [sub_add_cancel, hx, ha] at hh
      rw [← add_right_cancel_iff (a := y-z), ← hh]
      abel
    · intros; simp
    · intros; simp
  have hh := sum_fiberwise univ f (fun _ => (1 : ℕ))
  simpa [same] using hh

abbrev Hashes (m k : ℕ) := (Bits m →ₗ[Bit] Bits k) × Bits k

instance hashFinite (m k : ℕ) : Fintype (Hashes m k) := by
  let f : Hashes m k → (Bits m → Bits k) × Bits k := fun a => (a.1,a.2)
  exact Fintype.ofInjective f fun a b h =>
    Prod.ext (LinearMap.ext fun x => congrFun (congrArg Prod.fst h) x) (show (f a).2 = (f b).2 from congrArg Prod.snd h)

def bucket {m k : ℕ} (w : Bits m) (a : Hashes m k) := a.1 w + a.2

theorem affine_pair {m k : ℕ} (x y : Bits m) (h : x ≠ y) :
    Function.Surjective (fun a : Hashes m k => (bucket x a, bucket y a)) := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := Function.ne_iff.mp h
  rintro ⟨u,v⟩
  let f : Bits m →ₗ[Bit] Bits k :=
    (LinearMap.proj i : Bits m →ₗ[Bit] Bit).smulRight ((x i-y i)⁻¹ • (u-v))
  have eq : f x - f y = u-v := by
    rw [← map_sub]
    simp [f, smul_smul, sub_ne_zero.mpr hi]
  exact ⟨(f,v-f y), Prod.ext (by
      change f x + (v-f y) = u
      calc
        _ = f x - f y + v := by abel
        _ = _ := by rw [eq]; abel)
    (by change f y + (v-f y) = v; abel)⟩

def hits {m k : ℕ} (S : Finset (Bits m)) (a : Hashes m k) :=
  #{w ∈ S | bucket w a = 0}

theorem singleton_bound {m k : ℕ} (S : Finset (Bits m)) :
    #S * (2^k) * Fintype.card (Hashes m k) ≤
      (2^k)^2 * #{a : Hashes m k | hits S a = 1} +
      #S * (#S-1) * Fintype.card (Hashes m k) := by
  let q := 2^k
  let N := Fintype.card (Hashes m k)
  let I (w : Bits m) (a : Hashes m k) := if bucket w a = 0 then 1 else 0
  have one (w : Bits m) : q * ∑ a, I w a = N := by
    have h := uniform_fiber (bucket (k := k) w)
      (by intros; simp [bucket]; abel) (fun y => ⟨(0,y), by simp [bucket]⟩) 0
    rw [bits_card, card_filter] at h
    unfold N q I
    rw [← h]
    congr! 4
  have two (w v : Bits m) (h : v ≠ w) : q^2 * ∑ a, I w a * I v a = N := by
    have hh := uniform_fiber _ (by intros; ext <;> simp [bucket] <;> abel)
      (affine_pair w v h.symm (k := k)) (0,0)
    simp only [Fintype.card_prod, bits_card, Prod.mk.injEq, card_filter] at hh
    unfold q N
    rw [sq, ← hh]
    congr 1
    apply sum_congr rfl
    intro a _
    by_cases e : bucket w a = 0 <;> by_cases z : bucket v a = 0 <;> simp [I,e,z]
  have pt (a : Hashes m k) :
      (∑ w ∈ S, I w a) ≤ (if hits S a = 1 then 1 else 0) +
        ∑ w ∈ S, ∑ v ∈ S.erase w, I w a * I v a := by
    by_cases e : hits S a = 1
    · have ha : ∑ w ∈ S, I w a = 1 := by simpa [I,hits] using e
      rw [ha,ite_eq_left e]; omega
    rw [ite_eq_right e, zero_add]
    apply sum_le_sum
    intro w hw
    by_cases z : bucket w a = 0
    · have ne : ∃ v ∈ S.erase w, bucket v a = 0 := by
        by_contra! no
        apply e
        apply card_eq_one.mpr
        refine ⟨w, ?_⟩
        ext v
        simp only [mem_filter, mem_singleton]
        exact ⟨fun t => by_contra fun h => no v (mem_erase.mpr ⟨h,t.1⟩) t.2,
          fun h => h.symm ▸ ⟨hw,z⟩⟩
      obtain ⟨v,hv,hz⟩ := ne
      exact le_trans (by simp [I,z,hz]) (single_le_sum (f := fun v => I w a * I v a)
        (fun _ _ => Nat.zero_le _) hv)
    · simp [I,z]
  have total := Nat.mul_le_mul_left (q^2) (sum_le_sum (s := univ) (fun a _ => pt a))
  rw [sum_comm, sum_add_distrib, mul_add, sum_boole, sum_comm (f := fun a w =>
      ∑ v ∈ S.erase w, I w a * I v a)] at total
  have first : q^2 * ∑ w ∈ S, ∑ a, I w a = #S*q*N := by
    rw [sq,mul_assoc, mul_sum]
    simp [one]; ring
  have second : q^2 * (∑ w ∈ S, ∑ a, ∑ v ∈ S.erase w, I w a * I v a) =
      #S*(#S-1)*N := by
    rw [mul_sum]
    trans ∑ _w ∈ S, (#S-1)*N
    · refine sum_congr rfl fun w hw => ?_
      rw [sum_comm, mul_sum]
      simpa [card_erase_of_mem hw] using
        sum_congr (s₁ := S.erase w) rfl (fun v hv => two w v (mem_erase.mp hv).1)
    · simp [mul_assoc]
  rw [first, second] at total
  exact total

theorem eighth {m k : ℕ} (S : Finset (Bits m)) (lo : 2*#S ≤ 2^k) (hi : 2^k ≤ 4*#S) :
    Fintype.card (Hashes m k) ≤ 8 * #{a : Hashes m k | hits S a = 1} := by
  have h := singleton_bound (k := k) S
  apply le_of_mul_le_mul_left _ (show 0 < (2^k)^2 by positivity)
  have l := Nat.mul_le_mul_right (#S * Fintype.card (Hashes m k))
    (show 2*(#S-1) ≤ 2^k by omega)
  have u := Nat.mul_le_mul_right (2^k * Fintype.card (Hashes m k)) hi
  linarith only [l,u,h]

theorem miss_bound (n : ℕ) :
    2^n * 7^(8*(n+1)) < (8 : ℕ)^(8*(n+1)) := by
  rw [pow_mul,pow_mul]
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ 2, pow_succ (7^8), pow_succ (8^8)]
    calc
      _ = 2^n * (7^8)^(n+1) * (2*7^8) := by ring
      _ < _ := Nat.mul_lt_mul_of_lt_of_le ih (by norm_num) (by positivity)

theorem common_list {X H : Type} [Fintype X] [Fintype H] [Nonempty H]
    (n : ℕ) (size : Fintype.card X ≤ 2^n) (good : X → H → Prop)
    (rate : ∀ x, Fintype.card H ≤ 8 * #{h | good x h}) :
    ∃ L : Fin (8*(n+1)) → H, ∀ x, ∃ i, good x (L i) := by
  let t := 8*(n+1)
  let bad (x : X) := univ.filter (fun h => ¬good x h)
  let failures (x : X) := univ.image (fun f : Fin t → ↥(bad x) => fun i => (f i).val)
  have row (x : X) : 8^t * #(failures x) ≤ (7*Fintype.card H)^t := by
    have e := card_filter_add_card_filter_not (s := univ) (good x)
    rw [card_univ] at e
    have u := rate x
    have eq : #{h | good x h} + #(bad x) = Fintype.card H := by convert e using 1
    have b : 8 * #(bad x) ≤ 7*Fintype.card H := by omega
    have c : #(failures x) ≤ #(bad x)^t := by
      simpa using (card_image_le (s := univ)
        (f := fun f : Fin t → ↥(bad x) => fun i => (f i).val))
    exact (Nat.mul_le_mul_left _ c).trans ((mul_pow 8 _ t).symm.le.trans (Nat.pow_le_pow_left b t))
  have bound : #(univ.biUnion failures) < Fintype.card (Fin t → H) := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 8^t)
    calc
      _ ≤ 8^t * ∑ x, #(failures x) := Nat.mul_le_mul_left _ card_biUnion_le
      _ ≤ ∑ _x : X, (7*Fintype.card H)^t := by
        rw [mul_sum]; exact sum_le_sum fun x _ => row x
      _ = Fintype.card X * 7^t * Fintype.card H^t := by simp [mul_pow, mul_assoc]
      _ < _ := by
        rw [Fintype.card_fun,Fintype.card_fin]
        exact Nat.mul_lt_mul_of_pos_right ((Nat.mul_le_mul_right _ size).trans_lt (miss_bound n))
          (pow_pos Fintype.card_pos _)
  obtain ⟨L, hl⟩ := exists_mem_notMem_of_card_lt_card (by rw [card_univ]; exact bound :
    #(univ.biUnion failures) < #(univ : Finset (Fin t → H)))
  refine ⟨L, fun x => ?_⟩
  by_contra! no
  exact hl.2 (mem_biUnion.mpr ⟨x,mem_univ _,mem_image.mpr
    ⟨fun i => ⟨L i, mem_filter.mpr ⟨mem_univ _, no i⟩⟩,mem_univ _,rfl⟩⟩)

theorem simultaneous {X : Type} [Fintype X] {n m : ℕ} (size : Fintype.card X ≤ 2^n)
    (S : X → Finset (Bits m)) :
    ∃ L : (k : Fin (m+1)) → Fin (8*(n+1)) → Hashes m (k.val+1),
      ∀ x, (S x).Nonempty → ∃ k i, hits (S x) (L k i) = 1 := by
  have each (k : Fin (m+1)) := common_list (H := Hashes m (k.val+1)) n size
    (fun x a => 2*#(S x) ≤ 2^(k.val+1) → 2^(k.val+1) ≤ 4*#(S x) → hits (S x) a = 1)
  have lists (k : Fin (m+1)) : ∃ L : Fin (8*(n+1)) → Hashes m (k.val+1),
      ∀ x, ∃ i, 2*#(S x) ≤ 2^(k.val+1) → 2^(k.val+1) ≤ 4*#(S x) → hits (S x) (L i) = 1 := by
    apply each
    intro x
    by_cases h : 2*#(S x) ≤ 2^(k.val+1) ∧ 2^(k.val+1) ≤ 4*#(S x)
    · exact (eighth (S x) h.1 h.2).trans (Nat.mul_le_mul_left _ (card_le_card
        (by intro a ha; simp only [mem_filter,mem_univ,true_and] at *; exact fun _ _ => ha)))
    · have em : ∀ a : Hashes m (k.val+1), 2*#(S x) ≤ 2^(k.val+1) →
          2^(k.val+1) ≤ 4*#(S x) → hits (S x) a = 1 := fun _ a b => (h ⟨a,b⟩).elim
      apply le_trans (show Fintype.card (Hashes m (k.val+1)) ≤ 8 * #(univ : Finset (Hashes m (k.val+1))) by rw [card_univ]; omega)
      exact Nat.mul_le_mul_left _ (card_le_card (by intro a _; simp only [mem_filter,mem_univ,true_and]; exact em a))
  choose L hL using lists
  refine ⟨L, fun x hx => ?_⟩
  let d := Nat.clog 2 #(S x)
  have hd : d ≤ m := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    ((card_le_univ _).trans_eq (bits_card m))
  have lo := Nat.le_pow_clog (by decide : 1 < 2) #(S x)
  have hi : 2^d ≤ 2*#(S x) := by
    cases e : d with
    | zero => simp only [pow_zero]; have := card_pos.mpr hx; omega
    | succ r =>
      have u : ¬ #(S x) ≤ 2^r := fun h =>
        Nat.not_succ_le_self r (e.ge.trans (show d ≤ r from (Nat.clog_le_iff_le_pow (by decide)).mpr h))
      rw [pow_succ]; omega
  let k : Fin (m+1) := ⟨d,by omega⟩
  obtain ⟨i,hi'⟩ := hL k x
  refine ⟨k,i,hi' ?_ ?_⟩ <;> simp only [k,pow_succ] <;> unfold d at * <;> omega

end RhoFloor.Track104
