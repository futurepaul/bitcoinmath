module

public import RhoFloor.Frontier.Track93Failure

@[expose] public section
noncomputable section
namespace RhoFloor.Track93
open Track67 Finset Submodule

open scoped Classical
variable {l t w u count blue : ℕ} {b loss γ : ℝ}
  {C : Finset (Cube l)} {A : Cube l → Finset (Fin l)} {V : Cube l → Finset (Cube l)}
  {D : Cube l → Finset (Finset (Cube l))}

def riskSum (D : Finset (Finset (Cube l))) (γ : ℝ) :=
  ∑ F ∈ D, ((l:ℝ)+1)^F.card / (2:ℝ)^(⌊γ*brank F⌋₊+1)

def excess (D : Finset (Finset (Cube l))) (γ : ℝ) (x : Cube l) (Q : Lists l) :=
  ∃ F ∈ D, γ*brank F < ∑ v ∈ F, saving (score (LQ Q)) x v

theorem rank_failure (x : Cube l) (D : Finset (Finset (Cube l)))
    (small : ∀ F ∈ D, F.card ≤ 2*l^2) (pos : 0 ≤ γ) :
    chance (excess D γ x) ≤ riskSum D γ := by
  apply union_bound
  intro F hF
  let y (v : F) := x+v.val
  have inj : Function.Injective y := fun _ _ he => Subtype.ext (add_left_cancel he)
  have size : Fintype.card F ≤ 2*l^2 := by rw [Fintype.card_coe]; exact small _ hF
  have h := savings_tail y inj size (⌊γ*brank F⌋₊+1)
  rw [Fintype.card_coe] at h
  apply le_trans _ h
  apply chance_le
  intro Q hQ
  rw [Nat.succ_le_iff,Nat.floor_lt (by positivity)]
  push_cast
  apply hQ.trans_le
  rw [← sum_finset_coe]
  apply sum_le_sum
  intro i _
  unfold saving
  split
  · positivity
  rfl

def Shape (C : Finset (Cube l)) (A : Cube l → Finset (Fin l))
    (V : Cube l → Finset (Cube l)) (w u count : ℕ) (b : ℝ) :=
  0 ∉ C ∧ 0 < C.card ∧ ∀ x ∈ C,
    (support x).card = w ∧ (A x).card = u ∧ count ≤ (V x).card ∧
    (∀ i ∈ V x, (∑ j ∈ A x, if i j = 1 then (1:ℝ) else 0) = (u:ℝ)*b) ∧
    ∀ i ∈ V x, ∀ j ∈ V x,
      (support (x+i+j)).card = (support x).card + ((A x).filter (fun h => i h ≠ j h)).card ∧
      (i ≠ j → x+i+j ∉ C)

def Budget (C : Finset (Cube l)) (D : Cube l → Finset (Finset (Cube l))) (t : ℕ) (γ : ℝ) :=
  ∃ R : ℝ, (∀ x ∈ C, (∀ F ∈ D x, F.card ≤ 2*l^2) ∧ riskSum (D x) γ ≤ R) ∧
    flatRisk l t + (((l:ℝ)+1)/2^t + (1/2^t + 2*(1/2^t+R))) < 1

theorem select_table {raw : ℕ} {R : ℝ} (hl : 0 < l) (shape : Shape C A V w u raw b)
    (reject : Cube l → Lists l → Prop) (risk : ∀ x ∈ C, chance (reject x) ≤ R)
    (probability : flatRisk l t + (((l:ℝ)+1)/2^t + (1/2^t + 2*(1/2^t+R))) < 1)
    (rule : ∀ x ∈ C, ∀ Q, ¬reject x Q → ∃ W ⊆ V x, count ≤ W.card ∧
      Collision W (saving (score (LQ Q)) x) (blue+1) loss) :
    ∃ Q G, Table (l := l) Q G (Nat.clog 2 (2*l^2)) t w u count blue b loss ∧ C.card ≤ 2*G.card := by
  let bad (x : Cube l) (Q : Lists l) := t < l-score (LQ Q) x ∨ reject x Q
  have each (x) (hx : x ∈ C) : chance (bad x) ≤ 1/2^t+R :=
    (chance_or _ _).trans (add_le_add (long_zeroes hl t x) (risk x hx))
  have few := bad_fraction C shape.2.1 bad each
  have fail := (chance_or _ _).trans
    (add_le_add (miss_failure hl t) ((chance_or _ _).trans (add_le_add (volume_failure hl t)
      ((chance_or _ _).trans (add_le_add (long_zeroes hl t 0) few)))))
  obtain ⟨Q,h⟩ := outside (fail.trans_lt probability)
  simp only [not_or,not_lt] at h
  obtain ⟨hit,vol,zero,half⟩ := h
  let G := C.filter fun x => ¬bad x Q
  have gc : G ⊆ C := filter_subset ..
  have size : C.card ≤ 2*G.card := by
    have h' := card_filter_add_card_filter_not (s := C) (fun x => bad x Q)
    have hh : 2*(C.filter fun x => bad x Q).card ≤ C.card := by
      convert half using 2
      congr 1; ext i; simp
    have e : (C.filter fun x => bad x Q).card + G.card = C.card := by convert h' using 2
    omega
  refine ⟨LQ Q,G,⟨fun i => (Q i).property,not_not.mp hit,?_,fun h0 => shape.1 (gc h0),zero,?_⟩,size⟩
  · intro j hj
    exact le_of_not_gt fun he => vol ⟨j,mem_range.mpr (by omega),he⟩
  intro x hx
  obtain ⟨cx,good⟩ := mem_filter.mp hx
  obtain ⟨wt,card,_,ones,escape⟩ := shape.2.2 _ cx
  obtain ⟨W,sub,large,col⟩ := rule x cx Q fun h => good (.inr h)
  refine ⟨wt,le_of_not_gt (fun h => good (.inl h)),A x,W,card,large,fun i hi => ones _ (sub hi),?_,col⟩
  intro i hi j hj
  have e := escape _ (sub hi) _ (sub hj)
  exact ⟨e.1,fun ne he => e.2 ne (gc he)⟩

theorem select_original (hl : 0 < l) (shape : Shape C A V w u count b)
    (pos : 0 ≤ γ) (budget : Budget C D t γ)
    (cover : ∀ x ∈ C, ∀ F ⊆ (dirs id (V x)).erase 0, F.card ≤ (blue+1)*(blue+1) →
      F.Nonempty → F ∈ D x) :
    ∃ Q G, Table (l := l) Q G (Nat.clog 2 (2*l^2)) t w u count blue b (γ/2) ∧ C.card ≤ 2*G.card := by
  obtain ⟨R,cap,probability⟩ := budget
  apply select_table hl shape (fun x => excess (D x) γ x)
    (fun x hx => (rank_failure _ _ (cap x hx).1 pos).trans (cap x hx).2) probability
  intro x hx Q good
  refine ⟨V x,Subset.refl _,(shape.2.2 x hx).2.2.1,?_⟩
  apply original_saving _ (by simp [saving]) _ pos
  intro F sub small
  rcases F.eq_empty_or_nonempty with rfl|ne
  · rw [sum_empty]; positivity
  exact le_of_not_gt fun h => good ⟨F,cover x hx F sub small ne,h⟩

def AnchorBudget (C : Finset (Cube l)) (V : Cube l → Finset (Cube l))
    (D : Cube l → Cube l → Finset (Finset (Cube l))) (t : ℕ) (γ : ℝ) :=
  ∃ R : ℝ, (∀ x ∈ C, ∀ a ∈ V x, (∀ F ∈ D x a, F.card ≤ 2*l^2) ∧ riskSum (D x a) γ ≤ R) ∧
    flatRisk l t + (((l:ℝ)+1)/2^t + (1/2^t + 2*(1/2^t+2*R))) < 1

theorem select_retained {tests : Cube l → Cube l → Finset (Finset (Cube l))}
    (hl : 0 < l) (hc : 0 < count) (shape : Shape C A V w u (2*count) b)
    (pos : 0 < γ) (budget : AnchorBudget C V tests t γ)
    (cover : ∀ x ∈ C, ∀ T ⊆ V x, T.card ≤ blue+1 → 2 ≤ T.card → ∀ a ∈ T, dirs id T ∈ tests x a) :
    ∃ Q G, Table (l := l) Q G (Nat.clog 2 (2*l^2)) t w u count blue b (γ*(576/1000)) ∧
      C.card ≤ 2*G.card := by
  obtain ⟨R,cap,probability⟩ := budget
  let bad (x a : Cube l) := excess (tests x a) γ x
  let reject (x : Cube l) (Q : Lists l) := (V x).card < 2*((V x).filter fun a => bad x a Q).card
  have risk (x) (hx : x ∈ C) : chance (reject x) ≤ 2*R := by
    have size := (shape.2.2 x hx).2.2.1
    have h := bad_fraction (V x) (by omega) (bad x) fun a ha =>
      (rank_failure _ _ (cap x hx a ha).1 pos.le).trans (cap x hx a ha).2
    apply le_trans _ h
    apply chance_le
    intro Q hQ
    unfold reject at hQ
    convert hQ using 3
  apply select_table hl shape reject risk probability
  intro x hx Q keep
  let W := (V x).filter fun a => ¬bad x a Q
  have sub : W ⊆ V x := filter_subset ..
  have size : count ≤ W.card := by
    have h := (shape.2.2 x hx).2.2.1
    have e := card_filter_add_card_filter_not (s := V x) (fun a => bad x a Q)
    unfold reject at keep
    unfold W
    omega
  refine ⟨W,sub,size,?_⟩
  apply retained_saving _ (by simp [saving]) (by intro v; unfold saving; split <;> positivity) _ pos
  intro T st small
  by_cases h : 2 ≤ T.card
  · obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < T.card)
    have good := (mem_filter.mp (st ha)).2
    exact le_of_not_gt fun he => good ⟨_,cover x hx T (st.trans sub) small h a ha,he⟩
  rw [sum_eq_zero]
  · positivity
  intro v hv
  obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hv
  obtain ⟨hi,hj⟩ := mem_product.mp hij
  have eq := card_le_one.mp (by omega : T.card ≤ 1) i hi j hj
  simp [saving,eq]

end RhoFloor.Track93
