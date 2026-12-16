module
public import RhoFloor.Frontier.Track108Base

@[expose] public section
namespace RhoFloor.Track108
open Finset Module Track105
open scoped Classical
noncomputable section

/-- History is stored with the most recent generated bit first. -/
def partitionBits (t : List Bool → Bool) (past : List Bool) (w : ℕ)
    (bs : List Bool) : List Bool × List Bool :=
  bs.foldr (fun b next h k =>
    if t h = false ∧ 0 < k then
      let z := next (b::h) (k-1)
      (b::z.1,z.2)
    else
      let z := next (b::h) k
      (z.1,b::z.2)) (fun _ _ => ([],[])) past w

theorem partition_cons (t : List Bool → Bool) (past : List Bool) (w : ℕ)
    (b : Bool) (bs : List Bool) : partitionBits t past w (b::bs) =
    if t past = false ∧ 0 < w then
      let z := partitionBits t (b::past) (w-1) bs
      (b::z.1,z.2)
    else
      let z := partitionBits t (b::past) w bs
      (z.1,b::z.2) := rfl

theorem partition_nil (t : List Bool → Bool) (past : List Bool) (w : ℕ) :
    partitionBits t past w [] = ([],[]) := rfl

def zeroStats (t : List Bool → Bool) (past bs : List Bool) : ℕ × ℕ :=
  bs.foldr (fun b next h =>
    let z := next (b::h)
    if t h then z else (z.1+1,z.2+if b then 0 else 1)) (fun _ => (0,0)) past

theorem stats_cons (t : List Bool → Bool) (past : List Bool) (b : Bool) (bs : List Bool) :
    zeroStats t past (b::bs) =
    let z := zeroStats t (b::past) bs
    if t past then z else (z.1+1,z.2+if b then 0 else 1) := rfl

theorem stream_unique (t : List Bool → Bool) (past : List Bool) (w : ℕ) :
    Function.Injective (partitionBits t past w) := by
  intro p q
  induction p generalizing past w q with
  | nil => cases q <;> simp [partition_nil,partition_cons]; split <;> simp
  | cons b p ih =>
    cases q with
    | nil => simp [partition_nil,partition_cons]; split <;> simp
    | cons c q =>
      simp only [partition_cons]
      split <;> simp only [Prod.mk.injEq,List.cons.injEq]
      · rintro ⟨⟨rfl,h⟩,k⟩
        exact ⟨rfl,ih _ _ (Prod.ext h k)⟩
      rintro ⟨h,rfl,k⟩
      exact ⟨rfl,ih _ _ (Prod.ext h k)⟩

theorem stream_size (t : List Bool → Bool) (past : List Bool) (p : List Bool) (w : ℕ) :
    let z := partitionBits t past w p
    let a := zeroStats t past p
    z.1.length = min w a.1 ∧ z.2.length + z.1.length = p.length ∧
    z.1.count false ≤ a.2 := by
  induction p generalizing past w with
  | nil => simp [partitionBits,zeroStats]
  | cons b p ih =>
    have h := ih (b::past) (w-1)
    have g := ih (b::past) w
    simp only at h g
    simp only [partition_cons,stats_cons]
    cases b <;> cases e : t past <;> by_cases hw : 0 < w <;>
      simp [hw] <;> omega

theorem mask_partition (t : List Bool → Bool) (p : List Bool) (w τ : ℕ) :
    let a := zeroStats t [] p
    let z := partitionBits t [] w p
    (a.2 < τ ↔ (a.1 < w ∧ a.2 < τ) ∨ (w ≤ a.1 ∧ a.2 < τ)) ∧
    ¬ (a.1 < w ∧ w ≤ a.1) ∧
    (w ≤ a.1 → a.2 < τ → z.1.length = w ∧ z.2.length = p.length-w ∧ z.1.count false < τ) := by
  intro a z
  have h := stream_size t [] p w
  unfold a z
  simp only at h
  omega

theorem pattern_count (d k : ℕ) :
    #{s : Finset (Fin d) | s.card < k} ≤ ∑ j ∈ range k, d.choose j := by
  cases k with
  | zero => simp
  | succ k => simpa [columns,Nat.lt_succ_iff] using column_count (n := d) k

/-- First stream. Project onto independent zeros and keep free fiber coordinates. -/
theorem sparse_stream {m r : ℕ} (S : Finset (Cube m)) (w : ℕ)
    (pattern : Cube m → Finset (Fin r)) (free : Cube m → Cube (m-r))
    (rare : ∀ p ∈ S, (pattern p).card < w)
    (coords : Function.Injective (fun p => (pattern p,free p))) :
    S.card ≤ (∑ j ∈ range w, r.choose j)*2^(m-r) := by
  let U := univ.filter (fun s : Finset (Fin r) => s.card < w)
  have h : S.image (fun p => (pattern p,free p)) ⊆ U ×ˢ univ := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    simp [U,rare p hp]
  have b := card_le_card h
  rw [card_image_of_injective _ coords,card_product,card_univ] at b
  simpa only [Cube,Bit,Fintype.card_fun,Fintype.card_fin,ZMod.card] using
    b.trans (Nat.mul_le_mul_right _ (pattern_count r w))

end
end RhoFloor.Track108
