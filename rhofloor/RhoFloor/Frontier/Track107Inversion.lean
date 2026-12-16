module
public import RhoFloor.Frontier.Track107Queries

@[expose] public section
noncomputable section
namespace RhoFloor.Track107
open Finset Module Track104
open scoped Classical

variable {X : Type}

def walk (G : X → Bool → X) (x : X) (path : List Bool) := path.foldl G x

theorem invert_tree (G : X → Bool → X) (d : ℕ) (leaves : List Bool → X)
    (pairs : Function.Surjective G) :
    ∃ x, ∀ p : List Bool, p.length = d → walk G x p = leaves p := by
  induction d generalizing leaves with
  | zero =>
    refine ⟨leaves [],fun p hp => ?_⟩
    rw [List.length_eq_zero_iff.mp hp]; rfl
  | succ d ih =>
    choose roots h using fun b => ih (fun p => leaves (b::p))
    obtain ⟨x,hx⟩ := pairs roots
    refine ⟨x,fun p hp => ?_⟩
    cases p with
    | nil => simp at hp
    | cons b p =>
      change walk G (G x b) p = leaves (b::p)
      rw [hx]
      exact h b p (by simpa using hp)

-- Save one output bit per iteration, in reverse chronological order.
def chainOut (F : X → X × Bool) : ℕ → X → X × List Bool :=
  Nat.rec (motive := fun _ => X → X × List Bool) (fun x => (x,[]))
    (fun _ prev x => let t := prev x
                     ((F t.1).1,(F t.1).2 :: t.2))

theorem invert_chain (F : X → X × Bool) (onto : Function.Surjective F)
    (y : X) (p : List Bool) : ∃ x, chainOut F p.length x = (y,p) := by
  induction p generalizing y with
  | nil => exact ⟨y,rfl⟩
  | cons b p ih =>
    obtain ⟨a,ha⟩ := onto (y,b)
    obtain ⟨x,hx⟩ := ih a
    refine ⟨x,?_⟩
    change ((F (chainOut F p.length x).1).1,
      (F (chainOut F p.length x).1).2 :: (chainOut F p.length x).2) = _
    rw [hx]; simp [ha]

def doubling {u : ℕ} (F : Tape u → Tape u × Bool) (x : Tape u) (b : Bool) : Tape u :=
  let t := chainOut F u x
  if b then fun i => t.2[i.val]?.getD false else t.1

theorem reverse_korten (d u g s : ℕ) (F : Tape u → Tape u × Bool)
    (leaves : List Bool → Tape u) (fit : d*u*(g+3) ≤ s)
    (hard : ∀ x, (d*(u*g+3*u) ≤ s) →
      ¬∀ p : List Bool, p.length = d → walk (doubling F) x p = leaves p) :
    (∃ z, ¬∃ x, F x = z) ∧
    (2^d-1)*(u+1)+u*(u+1) = (2^d-1+u)*(u+1) := by
  refine ⟨?_,by rw [add_mul]⟩
  by_contra! onto
  have full : Function.Surjective (doubling F) := by
    intro y
    obtain ⟨x,hx⟩ := invert_chain F onto (y false) (List.ofFn (y true))
    rw [List.length_ofFn] at hx
    refine ⟨x,funext fun b => ?_⟩
    cases b
    · simp [doubling,hx]
    funext i
    simp [doubling,hx]
  obtain ⟨x,hx⟩ := invert_tree _ d leaves full
  exact hard x (by convert fit using 1; ring) hx

theorem transcript_clock (N c t q T M : ℕ)
    (queries : q ≤ c*N) (clock : T+M+q ≤ 2^(t*N)) :
    Fintype.card (Tape q) * (T+M+q) ≤ 2^((c+t)*N) := by
  rw [tape_count,add_mul,pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) queries) clock

end RhoFloor.Track107
