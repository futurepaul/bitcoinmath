module

public import RhoFloor.Frontier.Track72Copies
public import RhoFloor.Frontier.Track67Degree

/-! Algebraic degree via nonzero parity on affine cubes. Over the binary
field this is the finite difference definition, with degree zero for zero. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track72
open Track67 Submodule
variable {X A I J : Type} {S P Q : Space X} {n m j k b : ℕ}

open Finset

def scalar (f : Cube n → B) (x : Cube n) : Cube 1 := fun _ => f x
def MC₁ (f : Cube n → B) := mc (scalar f)
def costAt (f : Cube n → B) (k : ℕ) := mc (copies k (scalar f))
def cleanAt (F : Equiv.Perm (Cube n)) (k : ℕ) := Tclean (permCopies k F)

def detects (f : Cube n → B) (d : ℕ) :=
  d = 0 ∨ ∃ e : Cube d → Cube n, Seen id e (inputs d) ∧ ∑ x, f (e x) ≠ 0

open scoped Classical in
def degree (f : Cube n → B) := Nat.findGreatest (detects f) n

theorem degree_spec (f : Cube n → B) : detects f (degree f) := by
  classical
  exact Nat.findGreatest_spec (Nat.zero_le _) (Or.inl rfl)

theorem product_mem (v : Fin k → Word X) (hv : ∀ i, v i ∈ S) :
    (∏ i, v i) ∈ S^k := by
  induction k with
  | zero => simp [one_le.mp]
  | succ k ih =>
    rw [Fin.prod_univ_succ, pow_succ']
    exact mul_mem_mul (hv _) (ih _ (fun i => hv _))

theorem output_seen (F : Cube n → Cube m) (i : Fin k) (a : Fin m) :
    (fun x => F (splitBlocks k n x i) a) ∈ aff (coords (copies k F)) := by
  convert aff_mem (coords (copies k F)) (finProdFinEquiv (i,a)) using 1
  funext x
  exact (congrFun (congrFun ((splitBlocks k m).apply_symm_apply
    (fun j => F (splitBlocks k n x j))) i) a).symm

theorem affine_copies {e : Cube m → Cube n} (he : Seen id e (inputs m)) (k : ℕ) :
    Seen id (copies k e) (inputs (k*m)) := by
  intro j
  obtain ⟨⟨i,a⟩,rfl⟩ := finProdFinEquiv.surjective j
  let g : Cube (k*m) → Cube m := fun x => splitBlocks k m x i
  have h : (inputs m).map (LinearMap.funLeft B B g) ≤ inputs (k*m) := by
    rw [inputs,map_aff]
    exact aff_le (aff_one _) (fun l => aff_mem (coords id) (finProdFinEquiv (i,l)))
  apply h
  refine ⟨_,he a,?_⟩
  funext x
  exact (congrFun (congrFun ((splitBlocks k n).apply_symm_apply
    (fun j => e (splitBlocks k m x j))) i) a).symm

theorem degree_lower (f : Cube n → B) (k : ℕ) :
    k * max (degree f - 1) (if 2 ≤ degree f then 1 else 0) ≤ costAt f k := by
  rw [max_eq_left (by split <;> omega)]
  rcases degree_spec f with hz|⟨e,he,hpar⟩
  · simp [hz]
  obtain ⟨P,p,hp⟩ := mc_spec (copies k (scalar f))
  let d := degree f
  let E := copies k e
  let v (i : Fin k) (x : Cube (k*d)) := f (e (splitBlocks k d x i))
  have g := precomp p E
  rw [inputs,map_aff] at g
  have l : aff (fun i => coords id i ∘ E) ≤ inputs (k*d) :=
    aff_le (aff_one _) (affine_copies he k)
  have mem (i : Fin k) : v i ∈ P.map (LinearMap.funLeft B B E) := by
    refine ⟨_,hp (output_seen (scalar f) i 0),?_⟩
    funext x
    exact congrArg f (congrFun ((splitBlocks k n).apply_symm_apply
      (fun j => e (splitBlocks k d x j))) i)
  have high := pow_mono l _ (g.power (aff_one _) k (product_mem v mem))
  have parity : ∑ x, (∏ i, v i) x ≠ 0 := by
    have eq : ∑ x, (∏ i, v i) x = ∏ _ : Fin k, ∑ y, f (e y) := by
      rw [Fintype.prod_sum (κ := fun _ : Fin k => Cube d) (fun _ y => f (e y))]
      exact Fintype.sum_equiv (splitBlocks k d) _ _ (fun x => by simp [v])
    rw [eq]
    exact prod_ne_zero_iff.mpr (fun _ _ => hpar)
  have hl : k*d ≤ costAt f k+k := by
    by_contra! h
    exact parity (low_sum high (by rw [Fintype.card_fin]; exact h))
  rw [Nat.mul_sub,Nat.mul_one]
  exact Nat.sub_le_iff_le_add.mpr hl

theorem zero_savings (f : Cube n → B) (h : MC₁ f = degree f - 1) (k : ℕ) :
    costAt f k = k * MC₁ f := by
  refine le_antisymm (copies_le k (scalar f)) ?_
  rw [h]
  exact (Nat.mul_le_mul_left _ (le_max_left _ _)).trans (degree_lower f k)

def conjunction (x : Cube n) := ∏ i, x i

theorem conjunction_degree (n : ℕ) : degree (@conjunction n) = n := by
  classical
  apply le_antisymm (Nat.findGreatest_le _)
  apply Nat.le_findGreatest le_rfl
  right
  refine ⟨id, fun i => aff_mem (coords id) i, ?_⟩
  rw [Fintype.sum_eq_single (1 : Cube n)]
  · simp [conjunction]
  intro x hx
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact prod_eq_zero (mem_univ i) ((bit _).resolve_right hi)

theorem chain (v : Fin n → Word X) (h : ∀ i, v i ∈ S) (ho : 1 ≤ S) :
    Build S (n-1) (fun T => (∏ i, v i) ∈ T) := by
  induction n with
  | zero => exact ⟨_,.start,by simpa using one_le.mp ho⟩
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    cases n with
    | zero => exact ⟨_,.start,by simpa using h 0⟩
    | succ n =>
      obtain ⟨P,p,hp⟩ := ih (fun i => v i.succ) (fun _ => h _)
      exact ⟨_,.gate p (p.le (h 0)) hp,new_mem _ _⟩

theorem conjunction_cost (n : ℕ) : MC₁ (@conjunction n) = n-1 := by
  have lower := degree_lower (@conjunction n) 1
  rw [conjunction_degree,one_mul] at lower
  refine le_antisymm ?_ (((le_max_left ..).trans lower).trans ?_)
  · obtain ⟨P,p,hp⟩ := chain (coords (id : Cube n → Cube n)) (fun i => aff_mem _ i)
      (aff_one _)
    apply mc_le
    refine ⟨_,p,aff_le ((aff_one _).trans p.le) (fun i => ?_)⟩
    convert hp using 1
    funext x
    simp [coords,scalar,conjunction]
  exact (copies_le 1 (scalar (@conjunction n))).trans (one_mul _).le

theorem and_direct_sum (n k : ℕ) : costAt (@conjunction n) k = k*(n-1) := by
  rw [zero_savings _ (by rw [conjunction_degree,conjunction_cost]),conjunction_cost]

theorem exponent_obstruction :
    (2 : ℕ)^costAt (@conjunction 2) 3 > 3 * 2^MC₁ (@conjunction 2) := by
  rw [and_direct_sum,conjunction_cost]
  decide

theorem uhlig_two (f : B → Cube n → B) (a b : B) (x y : Cube n) :
    let u := x + a • (x+y)
    let v := x+y+u
    let s := a * (f 0 u + f 1 v)
    (f 0 u + s, f 1 v + s + (1+a+b)*(f 0 y + f 1 y)) = (f a x, f b y) := by
  have cancel (w z : Cube n) : w + (w + z) = z := by rw [← add_assoc,double,zero_add]
  have flip (w z : Cube n) : w + z + w = z := by rw [add_comm, cancel]
  have rev (w z : Cube n) : w + z + z = w := by rw [add_assoc,double,add_zero]
  have t (p q r s : B) (a b : B) :
      (p + a*(p+q), q + a*(p+q) + (1+a+b)*(r+s)) =
      (if a = 0 then p else q, if b = 0 then (if a = 0 then q+r+s else p)
      else if a = 0 then q else p+r+s) := by revert p q r s a b; decide
  simp only [t]
  rcases bit a with rfl|rfl <;> rcases bit b with rfl|rfl <;>
    simp [cancel,flip,rev,add_assoc]
  grind [twice, double]

end RhoFloor.Track72
