module
public import RhoFloor.Frontier.Track92Binary
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section
noncomputable section
namespace RhoFloor.Track92
open Function Fintype

/-- The gateway is injective, so splitter copies of a source may be
unpacked before a gate. All four computed symbols have the link alphabet. -/
structure FreeCode (X Y : Type) where
  gateway : X ↪ Y
  U : X → X → Y
  V : X → X → Y
  S : X → X → X → Y
  W : X → X → X → Y
  recover : ∃ da db dc : Y → Y → X, ∀ a b c,
    da (S a b c) (W a b c) = a ∧ db (S a b c) (V a c) = b ∧ dc (S a b c) (U a b) = c

def FreeF {X Y : Type} (r : FreeCode X Y) : Prop :=
  (∃ f : Y → Y → Y, ∀ a b c, r.W a b c = f (r.U a b) (r.V a c)) ∧
  ∃ f g h : Y → X → X, ∀ a b c,
    f (r.W a b c) c = b ∧ g (r.U a b) a = b ∧ h (r.V a c) a = c

def FreeN {X Y : Type} (r : FreeCode X Y) : Prop :=
  (∃ f : X → X → Y, ∀ a b c, r.W a b c = f b c) ∧
  ∃ f : Y → Y → Y → X × X × X, ∀ a b c, f (r.U a b) (r.V a c) (r.W a b c) = (a,b,c)

variable {X Y T : Type} [Nonempty X] [AddCommGroup T]

def packed (e : X ↪ T) (p : T ↪ Y) : FreeCode X Y where
  gateway := e.trans p
  U a b := p (e a + e b)
  V a c := p (e a + e c)
  S a b c := p (e a + e b + e c)
  W _ b c := p (e b + e c)
  recover := by
    let d := fun s w => invFun e (invFun p s - invFun p w)
    refine ⟨d,d,d,fun a b c => ?_⟩
    have u := leftInverse_invFun p.injective
    have v := leftInverse_invFun e.injective
    unfold d
    simp only [u _]
    exact ⟨(congrArg (invFun e) (show e a + e b + e c - (e b + e c) = e a by abel)).trans
      (v _),by simpa using v b,by simpa using v c⟩

theorem pack_f (e : X ↪ T) (p : T ↪ Y) (two : ∀ a : T, a + a = 0) :
    FreeF (packed e p) := by
  have u := leftInverse_invFun p.injective
  have v := leftInverse_invFun e.injective
  constructor
  · refine ⟨fun x y => p (invFun p x + invFun p y),fun a b c => ?_⟩
    simp only [packed,u _]
    rw [add_add_add_comm (e a) (e b),two,zero_add]
  let d := fun y x => invFun e (invFun p y - e x)
  refine ⟨d,d,d,fun a b c => ?_⟩
  simp [packed,d,u _,v _]

theorem pack_n (e : X ↪ T) (p : T ↪ Y) (half : T → T) (two : ∀ a, half (a+a) = a) :
    FreeN (packed e p) := by
  refine ⟨⟨fun b c => p (e b + e c),fun _ _ _ => rfl⟩,?_⟩
  refine ⟨fun u v w =>
    let a := half (invFun p u + invFun p v - invFun p w)
    (invFun e a,invFun e (invFun p u - a),invFun e (invFun p v - a)),fun a b c => ?_⟩
  have u := leftInverse_invFun p.injective
  have v := leftInverse_invFun e.injective
  simp only [packed,u _]
  rw [add_add_add_comm,add_sub_cancel_right,two]
  simp [v _]

def trits (B : ℕ) := Nat.clog 3 (2^B)

theorem exact_length (B : ℕ) : trits B = ⌈(B : ℝ) / Real.logb 2 3⌉₊ := by
  unfold trits
  rw [← Real.natCeil_logb_natCast]
  push_cast
  rw [Real.logb,Real.logb,Real.log_pow,div_div_eq_mul_div]

theorem packing_size (B : ℕ) (pos : 0 < B) : 2^B ≤ 3^trits B ∧ 3^trits B ≤ 2^(B+2) := by
  refine ⟨Nat.le_pow_clog (by decide) _,?_⟩
  have x := one_lt_pow₀ (show (1 : ℕ) < 2 by decide) (show B ≠ 0 by omega)
  have u : 3^(trits B).pred < 2^B := Nat.pow_pred_clog_lt_self _ x
  have v : 0 < trits B := Nat.clog_pos (by decide) x
  have e : 3^trits B = 3^(trits B).pred * 3 := by rw [← pow_succ,show (trits B).pred + 1 = trits B from Nat.succ_pred_eq_of_pos v]
  rw [e,pow_add]; omega

def free_rate (r : ℝ) : Prop := ∃ B M : ℕ, 0 < B ∧
  ∃ f n : FreeCode (Word Bit B) (Word Bit M), FreeF f ∧ FreeN n ∧ r = (B : ℝ)/M

theorem packing (B : ℕ) (pos : 0 < B) : free_rate ((B : ℝ)/(B+2)) := by
  obtain ⟨lo,hi⟩ := packing_size B pos
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le
    (show card (Word Bit B) ≤ card (Word (ZMod 3) (trits B)) by
      simpa [Word,Bit,card_fun,ZMod.card] using lo)
  obtain ⟨p⟩ := Embedding.nonempty_of_card_le
    (show card (Word (ZMod 3) (trits B)) ≤ card (Word Bit (B+2)) by
      simpa [Word,Bit,card_fun,ZMod.card] using hi)
  let i := Embedding.refl (Word Bit B)
  refine ⟨B,B+2,pos,packed i (e.trans p),packed e p,pack_f _ _ ?_,pack_n e p (-·) ?_,by norm_num⟩
  · intro a; ext j; exact CharTwo.add_self_eq_zero _
  intro a
  ext j
  exact (show ∀ x : ZMod 3, -(x+x) = x by decide) (a j)

theorem nonlinear_capacity : IsLUB {r | free_rate r} 1 := by
  constructor
  · rintro _ ⟨B,M,hb,f,n,_,_,rfl⟩
    have u := card_le_of_embedding f.gateway
    simp only [Word,Bit,card_fun,ZMod.card,card_fin] at u
    have v := (Nat.pow_le_pow_iff_right (show 1 < (2 : ℕ) by decide)).mp u
    exact (div_le_one (by exact_mod_cast hb.trans_le v)).mpr (by exact_mod_cast v)
  intro r hr
  by_contra! bad
  obtain ⟨B,hB⟩ := exists_nat_gt (2/(1-r))
  have p : 0 < 1-r := by linarith
  have pos : 0 < B := by exact_mod_cast (lt_trans (by positivity) hB : (0 : ℝ) < ↑B)
  have u := (div_lt_iff₀ p).mp hB
  have v := (div_le_iff₀ (show 0 < (B : ℝ) + 2 by positivity)).mp (hr (packing B pos))
  nlinarith

end RhoFloor.Track92
