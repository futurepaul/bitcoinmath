module

public import RhoFloor.Frontier.Track88Cuts

@[expose] public section
noncomputable section
namespace RhoFloor.Track88
open RhoFloor.Track74 Finset

variable {V : Type} [AddCommGroup V] {n k d : ℕ}

/-- Reverse elimination of one product variable pays one extra degree. -/
theorem eliminate_gate (p : V × F → F) (hp : Deg d p) {q : V → F} (hq : Deg 2 q) :
    Deg (d+1) (fun x => p (x,q x)) := by
  cases d with
  | zero =>
    have e : (fun x => p (x,q x)) = fun _ => p (0,0) := funext fun _ => hp _ _
    rw [e]; exact .const _ _
  | succ d =>
    let z := fun x : V => (x,(0:F))
    have hz : ∀ x y, z (x+y) = z x + z y := by simp [z]
    have h := ((hp.pre z hz).mono (Nat.le_succ _)).add
      (((hp (0,1)).pre z hz).mul hq)
    convert h using 1
    funext x
    rcases bit (q x) with h'|h' <;> simp [diff,z,h',add_comm,← add_assoc]

def Chain : (V : Type) → [AddCommGroup V] → ℕ → ℕ → (V → F) → Prop
  | _, _, 0, d, f => Deg d f
  | W, _, s+1, d, f => ∃ (q : W → F) (p : W × F → F),
      Deg 2 q ∧ Chain (W × F) s d p ∧ ∀ x, f x = p (x,q x)

theorem chain_degree {f : V → F} (h : Chain V k d f) : Deg (d+k) f := by
  induction k generalizing V with
  | zero => exact h
  | succ k ih =>
    obtain ⟨q,p,hq,hp,e⟩ := h
    rw [funext e]
    exact eliminate_gate p (ih hp) hq

theorem helpers_degree {f : V → F} (h : Helpers k f) : Deg (2+k) f := by
  induction h with
  | done h => exact h.degree
  | gate ha hb _ ih => exact eliminate_gate _ ih (ha.mul hb)

def Tree : ℕ → (Cube n → F) → ℕ → Prop
  | 0, f, l => Deg 2 f ∧ l = 1
  | k+1, f, l => (Deg 2 f ∧ l = 1) ∨
    ∃ (a g h : Cube n → F) (i j : ℕ), Deg 1 a ∧ Tree k g i ∧ Tree k h j ∧ l = i+j ∧
      ∀ x, f x = if a x = 0 then g x else h x

theorem tree_budget {f : Cube n → F} {l : ℕ} (h : Tree k f l) :
    l ≤ 2^k ∧ Deg (k+2) f := by
  induction k generalizing f l with
  | zero => exact ⟨h.2.le,h.1⟩
  | succ k ih =>
    rcases h with ⟨hf,rfl⟩|⟨a,g,b,i,j,ha,hg,hb,rfl,e⟩
    · exact ⟨by exact Nat.one_le_pow _ _ (by decide),hf.mono (by omega)⟩
    obtain ⟨hi,hg'⟩ := ih hg
    obtain ⟨hj,hb'⟩ := ih hb
    refine ⟨by rw [pow_succ]; omega,?_⟩
    have p := ((hg'.mono (Nat.le_succ _))).add ((hg'.add hb').mul ha)
    convert p using 1
    funext x
    rw [e]
    rcases bit (a x) with h'|h' <;> simp [h',← add_assoc]

theorem path_degree {I : Type} [Fintype I] (q : I → Cube n → F)
    (a : I → Fin k → Cube n → F) (h : ∀ i, Deg 2 (q i)) (ha : ∀ i j, Deg 1 (a i j)) :
    Deg (k+2) (fun x => ∑ i, (∏ j, a i j x)*q i x) := by
  apply Deg.sum univ (fun i x => (∏ j, a i j x)*q i x)
  intro i _
  simpa using (product_degree univ (a i) (ha i)).mul (h i)

/-- At each step the substituted equation must agree throughout the current slice. -/
theorem retain_gate {X : Type} (S : Set X) (wire L R affine : X → F)
    (h : ∀ x ∈ S, L x * R x = affine x) :
    {x ∈ S | wire x = L x * R x} = {x ∈ S | wire x = affine x} := by
  ext x
  by_cases hx : x ∈ S <;> simp [hx,h]

theorem extended_count {X Y : Type} [Fintype X] [Fintype Y] (H : X → Y)
    (query : X → Y → Cube k) (kept : Cube k → X → Y → Prop)
    [∀ a x y, Decidable (kept a x y)]
    (valid : ∀ a x y, kept a x y ↔ query x y = a ∧ y = H x) (out : X → Y → ℕ) :
    ∑ a, ∑ x, ∑ y, (if kept a x y then out x y else 0) = ∑ x, out x (H x) := by
  classical
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp [valid,ite_and]

theorem dropped_wire :
    (univ.filter fun p : F × F => p.1*p.2 = 0).card = 3 ∧
    Fintype.card (F × F) = 4 ∧
    ¬ ∀ x y z : F × F, x.1*x.2 = 0 → y.1*y.2 = 0 → z.1*z.2 = 0 →
      (x+y+z).1 * (x+y+z).2 = 0 := by decide

end RhoFloor.Track88
