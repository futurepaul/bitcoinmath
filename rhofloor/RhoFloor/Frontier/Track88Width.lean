module

public import RhoFloor.Frontier.Track88Local
public import RhoFloor.Frontier.Track74Tax

@[expose] public section
noncomputable section
namespace RhoFloor.Track88
open RhoFloor.Track74 Finset

variable {n h l : ℕ}

theorem tax_trace {p : Cube n → F} (hp : Helpers h p) :
    ∃ Q : Fin (h+1) → Cube n × Cube h → F, (∀ i, Deg 2 (Q i)) ∧
    (univ.filter (fun z => ∀ i, Q i z = 0)).card = sat univ p := by
  obtain ⟨Q,w,hq,he⟩ := tseitin hp
  refine ⟨Q,hq,?_⟩
  symm
  apply card_bij (fun x _ => (x,w x))
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(he ..).mpr ⟨(mem_filter.mp hx).2,rfl⟩⟩
  · exact fun _ _ _ _ eq => congrArg Prod.fst eq
  · rintro ⟨x,y⟩ hy
    obtain ⟨ha,rfl⟩ := (he x y).mp (mem_filter.mp hy).2
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩

theorem tax_cutoffs (r : ℚ) :
    (8765/10000*(1+r) < 1 ↔ r < 247/1753) ∧
    (8040/10000*(1+r) < 1 ↔ r < 49/201) ∧
    (6943/10000*(1+r) < 1 ↔ r < 3057/6943) := by
  constructor
  · constructor <;> intro <;> linarith
  constructor <;> constructor <;> intro <;> linarith

theorem split_tax (a n h k : ℚ) (ha : 1/2 ≤ a) (hn : n ≤ h) (hk : k ≤ n) :
    k+a*(n+h-2*k) = a*(n+h)+(1-2*a)*k ∧ n ≤ k+a*(n+h-2*k) := by
  exact ⟨by ring,by nlinarith [mul_le_mul_of_nonneg_right ha (show 0 ≤ n+h-2*k by linarith)]⟩

theorem scale_error (p e : ℝ) (h : ℕ) :
    |2^h*e-p| = 2^h*|e-p/2^h| := by
  have eq : 2^h*e-p = 2^h*(e-p/2^h) := by field_simp
  rw [eq,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^h)]

theorem join_bags {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
    (w : I → ℕ) (L : I → A → ℕ) (R : I → B → ℕ) :
    ∑ i, w i * (∑ a, L i a) * (∑ b, R i b) =
      ∑ i, ∑ a, ∑ b, w i * L i a * R i b := by
  simp_rw [← mul_sum,← sum_mul,← mul_sum]

theorem aligned_size {I : Type} [DecidableEq I] (A B C : Finset I) :
    (A ∪ B ∪ C).card ≤ A.card + B.card + C.card :=
  (card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)

theorem grid_hitting (s : Finset (Fin l × Fin l))
    (hit : ∀ i j, ∃ p ∈ s, p.1 = i ∨ p.2 = j) : l ≤ s.card := by
  by_contra! h
  have miss (f : Fin l × Fin l → Fin l) : ∃ i, i ∉ s.image f := by
    by_contra! he
    have a := (card_le_card (show univ ⊆ s.image f from fun i _ => he i)).trans card_image_le
    simp at a
    omega
  obtain ⟨i,hi⟩ := miss Prod.fst
  obtain ⟨j,hj⟩ := miss Prod.snd
  obtain ⟨p,hp,e|e⟩ := hit i j
  · exact hi (mem_image.mpr ⟨p,hp,e⟩)
  · exact hj (mem_image.mpr ⟨p,hp,e⟩)

theorem path_helly {I : Type} [Fintype I] [Nonempty I] (lo hi : I → ℕ)
    (h : ∀ i j, lo i ≤ hi j) : ∃ k, ∀ i, lo i ≤ k ∧ k ≤ hi i := by
  obtain ⟨i,_,hm⟩ := exists_max_image univ lo univ_nonempty
  exact ⟨lo i,fun j => ⟨hm j (mem_univ j),h i j⟩⟩

theorem fixed_depth (d k : ℕ) (hk : 0 < k) (hn : (n:ℝ)/2^k ≤ 1) :
    ∃ X : Cube (2*k) → Cube n, Fools (copies X (2^d)) (2^d)
      (4*rootError ((n:ℝ)/2^k) (2^d-1)) := by
  obtain ⟨X,hx⟩ := small_bias n k hk
  have e := viola hx (by positivity) hn (2^d-1)
  rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))] at e
  exact ⟨X,e⟩

end RhoFloor.Track88
