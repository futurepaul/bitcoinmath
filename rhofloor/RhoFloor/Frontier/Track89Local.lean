module

public import RhoFloor.Frontier.Track89Frame

@[expose] public section
namespace RhoFloor.Track89

open Module Finset
noncomputable section

variable {n r d : ℕ} (Y : Fin n → Fin n → Bit) (hr : 2*d ≤ r)

def localFrame (I J : Finset (Fin n)) (hi : I.card ≤ d) (hj : J.card ≤ d) (bound : 2*d ≤ r) :
    Frame r (fun i : I => fun j : J => Y i j) :=
  Classical.choice (sa_frames _ bound (by simpa using hi) (by simpa using hj))

variable [Fintype (Changes r)]

def localAverage (I J : Finset (Fin n)) (hi : I.card ≤ d) (hj : J.card ≤ d)
    (bound : 2*d ≤ r) (f : (I → Dual Bit (Ambient r)) → (J → Ambient r) → ℝ) :=
  frameLaw (localFrame Y I J hi hj bound) f

theorem local_normal (I J : Finset (Fin n)) (hi : I.card ≤ d) (hj : J.card ≤ d)
    (f : (I → Dual Bit (Ambient r)) → (J → Ambient r) → ℝ) (hf : ∀ a b, 0 ≤ f a b) :
    localAverage Y I J hi hj hr (fun _ _ => 1) = 1 ∧ 0 ≤ localAverage Y I J hi hj hr f :=
  frame_checks _ f fun a b _ => hf a b

def includeLabels {I K : Finset (Fin n)} (h : K ⊆ I) : K ↪ I :=
  ⟨fun i => ⟨i,h i.property⟩,fun _ _ e => Subtype.ext (congrArg (fun x : I => x.val) e)⟩

theorem local_consistent (I J K L : Finset (Fin n)) (hi : I.card ≤ d) (hj : J.card ≤ d)
    (u : K ⊆ I) (v : L ⊆ J)
    (f : (K → Dual Bit (Ambient r)) → (L → Ambient r) → ℝ) :
    localAverage Y I J hi hj hr (fun a b => f (a ∘ includeLabels u) (b ∘ includeLabels v)) =
    localAverage Y K L ((card_le_card u).trans hi) ((card_le_card v).trans hj) hr f :=
  frame_projection (localFrame Y I J hi hj hr) (includeLabels u) (includeLabels v)
    (localFrame Y K L _ _ hr) f

theorem local_lift (I J : Finset (Fin n)) (hi : I.card ≤ d) (hj : J.card ≤ d) (i : I) (j : J)
    (test : Dual Bit (Ambient r) → Ambient r → ℝ)
    (multiplier : (I → Dual Bit (Ambient r)) → (J → Ambient r) → ℝ)
    (h : ∀ a b, a b = Y i j → test a b = 0) :
    localAverage Y I J hi hj hr (fun x y => multiplier x y * test (x i) (y j)) = 0 := by
  unfold localAverage frameLaw
  have eq (g : Changes r) : test (g.symm.dualMap ((localFrame Y I J hi hj hr).row i))
      (g ((localFrame Y I J hi hj hr).col j)) = 0 := by
    apply h
    simp [(localFrame Y I J hi hj hr).eqn]
  simp only [eq,mul_zero,sum_const_zero,zero_div]

theorem label_budget {W : Type} (row col : W → Fin n) (i j : Fin n) (S : Finset W)
    (h : S.card+1 ≤ d) :
    (insert i (S.image row)).card ≤ d ∧ (insert j (S.image col)).card ≤ d := by
  have aux (f : W → Fin n) (k : Fin n) : (insert k (S.image f)).card ≤ d :=
    (card_insert_le _ _).trans ((Nat.add_le_add_right card_image_le 1).trans h)
  exact ⟨aux _ _,aux _ _⟩
