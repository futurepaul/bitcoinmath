module

public import RhoFloor.Frontier.Track93Greedy
public import RhoFloor.Frontier.Track93Retained
public import RhoFloor.Frontier.Track93Projection

@[expose] public section
noncomputable section
namespace RhoFloor.Track93
open Track67 Finset Submodule

variable {I : Type} [Fintype I] {n m l k : ℕ}

theorem push_mass (p : I → ℝ) (hp : prob p) (x : I → Cube n)
    (V : Finset (Cube n)) (hx : ∀ i, x i ∈ V) :
    prob (fun y : V => mass p x y) ∧
    ∀ z : Cube n → ℝ, energy (fun a b => z (x a+x b)) p =
      energy (fun a b : V => z (a.val+b.val)) (fun y : V => mass p x y) := by
  have shift (f : Cube n → ℝ) : avg p (fun i => f (x i)) =
      avg (fun y : V => mass p x y) (fun y => f y) := by
    rw [aggregate p x f V (fun i => Or.inl (hx i)),avg]
    exact (sum_finset_coe (fun v => mass p x v * f v) V).symm
  refine ⟨⟨fun _ => sum_nonneg fun i _ => hp.1 i,?_⟩,?_⟩
  · simpa [avg,hp.2] using (shift (fun _ => 1)).symm
  intro z
  rw [energy,shift (fun v => avg p (fun j => z (v+x j)))]
  unfold energy
  congr 1
  exact funext fun i => shift (fun v => z (i.val+v))

omit [Fintype I] in
theorem uniform_avg (s : Finset I) (ne : s.Nonempty) :
    prob (fun _ : s => 1/(s.card:ℝ)) ∧
    ∀ f : I → I → ℝ,
      energy (fun i j : s => f i j) (fun _ => 1/(s.card:ℝ)) =
        (∑ i ∈ s, ∑ j ∈ s, f i j) / (s.card:ℝ)^2 := by
  have pos : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr ne
  refine ⟨⟨fun _ => by positivity,?_⟩,?_⟩
  · simp [pos.ne']
  intro f
  simp only [energy,avg,← mul_sum]
  field_simp
  rw [← sum_finset_coe (fun i => ∑ j ∈ s, f i j) s]
  exact sum_congr rfl fun i _ => sum_finset_coe (f i) s

def Collision (U : Finset (Cube l)) (z : Cube l → ℝ) (b : ℕ) (loss : ℝ) :=
  ∀ V ⊆ U, V.card ≤ b → ∀ p : V → ℝ, prob p →
    energy (fun i j : V => z (i.val+j.val)) p ≤ loss

theorem original_saving (U : Finset (Cube l)) {z : Cube l → ℝ} (hz : z 0 = 0)
    (b : ℕ) {γ : ℝ} (hg : 0 ≤ γ)
    (rank : ∀ F ⊆ (dirs id U).erase 0, F.card ≤ b*b → ∑ v ∈ F, z v ≤ γ*brank F) :
    Collision U z b (γ/2) := by
  intro V sub size p hp
  apply original_collision p hp _ z γ hg hz
  intro F hF
  apply rank
  · intro v hv
    obtain ⟨ne,h⟩ := mem_erase.mp (hF hv)
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp h
    exact mem_erase.mpr ⟨ne,dir_mem id (sub i.property) (sub j.property)⟩
  apply (card_le_card (hF.trans (erase_subset _ _))).trans
  apply card_image_le.trans
  rw [card_product,card_univ,Fintype.card_coe]
  exact Nat.mul_le_mul size size

theorem retained_saving (U : Finset (Cube l)) {z : Cube l → ℝ} (hz : z 0 = 0)
    (nonneg : ∀ v, 0 ≤ z v) (b : ℕ) {γ : ℝ} (hg : 0 < γ)
    (rank : ∀ T ⊆ U, T.card ≤ b → ∑ v ∈ dirs id T, z v ≤ γ*brank (dirs id T)) :
    Collision U z b (γ*(576/1000)) := by
  intro V sub size p hp
  let x (y : V) : Cube l := y.val
  have r : Retained x (fun v => z v / γ) := by
    intro A
    have eq : dirs id (A.image x) = dirs x A := by
      ext v
      simp only [dirs,mem_image,mem_product,Prod.exists,id_eq]
      constructor
      · rintro ⟨_,_,⟨⟨i,hi,rfl⟩,⟨j,hj,rfl⟩⟩,rfl⟩; exact ⟨i,j,⟨hi,hj⟩,rfl⟩
      rintro ⟨i,j,⟨hi,hj⟩,rfl⟩
      exact ⟨_,_,⟨⟨i,hi,rfl⟩,⟨j,hj,rfl⟩⟩,rfl⟩
    have bound := rank (A.image x) (image_subset_iff.mpr fun i _ => sub i.property)
      (card_image_le.trans ((card_le_univ _).trans (by simpa using size)))
    rw [eq,mul_comm γ] at bound
    simp_rw [div_eq_mul_inv,← sum_mul,← div_eq_mul_inv]
    rw [div_le_iff₀ hg]
    exact bound
  have h := referee_collision (x := x) Subtype.val_injective (by simp [hz])
    (fun v => div_nonneg (nonneg v) hg.le) r hp
  simp only [energy,avg,div_eq_mul_inv,← mul_assoc,← sum_mul] at h
  rw [← div_eq_mul_inv,← div_eq_mul_inv] at h
  rw [div_lt_iff₀ hg,mul_comm _ γ] at h
  exact h.le

omit [Fintype I] in
theorem local_mean (V : Finset I) (ne : V.Nonempty) (x : I → Cube l)
    (U : Finset (Cube l)) (sub : ∀ i ∈ V, x i ∈ U)
    {z : Cube l → ℝ} {loss : ℝ} (col : Collision U z V.card loss) :
    (∑ i ∈ V, ∑ j ∈ V, z (x i+x j)) ≤ loss * (V.card:ℝ)^2 := by
  let p (_ : V) := 1/(V.card:ℝ)
  obtain ⟨hp,avg_eq⟩ := uniform_avg V ne
  obtain ⟨pm,e⟩ := push_mass p hp (fun i : V => x i) (V.image x) (fun i => mem_image_of_mem x i.property)
  have le := col _ (image_subset_iff.mpr sub) card_image_le _ pm
  rw [← e z] at le
  rw [← div_le_iff₀ (by have := card_pos.mpr ne; positivity : 0 < (V.card:ℝ)^2),
    ← avg_eq (fun i j => z (x i+x j))]
  exact le

end RhoFloor.Track93
