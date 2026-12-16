module
public import RhoFloor.Frontier.Track116TwoSlot
public import RhoFloor.Frontier.Track112Folding

@[expose] public section
noncomputable section
namespace RhoFloor.Track118
open Finset Track112 Track116
open scoped Classical

variable {X : Type}
abbrev Bank (X : Type) := List (X → Bool)
abbrev Code := Bool → Bool → Bool
def applyCode (c : Code) (x y : X → Bool) := fun i => c (x i) (y i)

inductive Built (base : Bank X) : ℕ → Bank X → Prop
  | start : Built base 0 base
  | gate {n p x y} (prev : Built base n p) (hx : x ∈ p) (hy : y ∈ p) (c : Code) :
      Built base (n+1) (p++[applyCode c x y])

def Easy (base : Bank X) (H : ℕ) (target : X → Bool) :=
  ∃ n ≤ H, ∃ p, Built base n p ∧ target ∈ p

def varies (x : X → Bool) := ¬ ∃ b, ∀ i, x i = b

def charge (modular : Bool) (x y : X → Bool) :=
  if modular = true ∨ (varies x ∧ varies y) then 1 else 0

-- For modular support the list contains only the kept gates, with other
-- pins replaced by zero. For fallback it includes all paid and unpaid gates.
inductive History (modular : Bool) (a : ℕ) (base : Bank X) : ℕ → ℕ → Bank X → Prop
  | start : History modular a base 0 0 base
  | gate {n k p x y} (prev : History modular a base n k p)
      (hx : x ∈ p.take (2^a)) (hy : y ∈ p.take (2^a)) (c : Code) :
      History modular a base (n+1) (k+charge modular x y) (p++[applyCode c x y])

def Positive (modular : Bool) (a s H : ℕ) (base : Bank X) (target : X → Bool) :=
  ∃ n ≤ s, ∃ k ≤ H, ∃ p, History modular a base n k p ∧ target ∈ p.take (2^a)

theorem available_ID (modular : Bool) (a m v : ℕ) (pos : 0 < m) :
    (∃ i < 2^a, foldID modular m i = v) ↔ v < min (2^a) m := by
  constructor
  · rintro ⟨i,hi,rfl⟩
    cases modular
    · simp only [foldID,Bool.false_eq_true,ite_false]; split <;> omega
    simp only [foldID,ite_true]
    exact lt_min ((Nat.mod_le i m).trans_lt hi) (Nat.mod_lt i pos)
  intro h
  exact ⟨v,by omega,by simp [foldID,Nat.mod_eq_of_lt (show v < m by omega),show v < m by omega]⟩

variable {base p : Bank X} {n k a s H : ℕ} {modular : Bool}

theorem built_length (h : Built base n p) : p.length = base.length+n := by
  induction h <;> simp_all [Nat.add_assoc]

theorem unary_output (h : Built base n p) (x : X → Bool) (hx : x ∈ p)
    (u : Bool → Bool) (fit : n ≤ H) (one : 1 ≤ H) : Easy base H (u ∘ x) := by
  induction h generalizing x H with
  | start =>
    exact ⟨1,one,_,Built.gate Built.start hx hx (fun b _ => u b),List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩
  | @gate n p y z prev hy hz c ih =>
    rcases List.mem_append.mp hx with old|new
    · exact ih x old (by omega) one
    obtain rfl := List.mem_singleton.mp new
    exact ⟨_,fit,_,Built.gate prev hy hz (fun b d => u (c b d)),
      List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩

def simulated (p q : Bank X) := ∀ x ∈ p, ∃ y ∈ q, ∃ u : Bool → Bool, x = u ∘ y

theorem compress_history (h : History modular a base n k p) :
    ∃ q, Built base k q ∧ simulated p q := by
  induction h with
  | start => exact ⟨base,.start,fun x hx => ⟨x,hx,id,rfl⟩⟩
  | @gate n k p x y prev hx hy c ih =>
    obtain ⟨q,b,sim⟩ := ih
    obtain ⟨v,hv,u,ex⟩ := sim x (List.mem_of_mem_take hx)
    obtain ⟨w,hw,t,ey⟩ := sim y (List.mem_of_mem_take hy)
    unfold charge
    split
    · let d := fun i j => c (u i) (t j)
      refine ⟨_,Built.gate b hv hw d,fun z hz => ?_⟩
      rcases List.mem_append.mp hz with hp|hz
      · obtain ⟨r,hr,l,e⟩ := sim z hp
        exact ⟨_,List.mem_append_left _ hr,l,e⟩
      obtain rfl := List.mem_singleton.mp hz
      exact ⟨applyCode d v w,by simp,id,by rw [ex,ey]; rfl⟩
    rename_i free
    refine ⟨q,b,fun z hz => ?_⟩
    rcases List.mem_append.mp hz with hp|hz
    · exact sim z hp
    obtain rfl := List.mem_singleton.mp hz
    by_cases vx : varies x
    · have fixed : ¬ varies y := fun vy => free (.inr ⟨vx,vy⟩)
      obtain ⟨r,hr⟩ := not_not.mp fixed
      exact ⟨v,hv,fun i => c (u i) r,by funext j; simp [applyCode,hr,ex]⟩
    obtain ⟨r,hr⟩ := not_not.mp vx
    exact ⟨w,hw,fun i => c r (t i),by funext j; simp [applyCode,hr,ey]⟩

theorem direct_history (b : Built base n p) (fit : base.length+n ≤ 2^a) (mode : Bool) :
    ∃ k ≤ n, History mode a base n k p := by
  induction b with
  | start => exact ⟨0,le_rfl,.start⟩
  | @gate n p x y prev hx hy c ih =>
    obtain ⟨k,le,h⟩ := ih (by omega)
    have e : p.take (2^a) = p := List.take_of_length_le (by rw [built_length prev]; omega)
    exact ⟨_,by unfold charge; split <;> omega,.gate h (e.symm ▸ hx) (e.symm ▸ hy) c⟩

theorem exact_support (d : ℕ) (length : base.length = d+2)
    (names : s+d+2 ≤ 2^a) (one : 1 ≤ H) (room : H ≤ s) (t : X → Bool) :
    Positive modular a s H base t ↔ Easy base H t := by
  constructor
  · rintro ⟨_,_,_,fit,_,h,ht⟩
    obtain ⟨q,b,sim⟩ := compress_history h
    obtain ⟨x,hx,u,rfl⟩ := sim t (List.mem_of_mem_take ht)
    exact unary_output b _ hx _ fit one
  rintro ⟨j,le,p,b,hp⟩
  obtain ⟨k,kl,h⟩ := direct_history b (show base.length+j ≤ 2^a by omega) modular
  have cut : p.take (2^a) = p := List.take_of_length_le (by rw [built_length b]; omega)
  exact ⟨j,le.trans room,k,kl.trans le,p,h,by rw [cut]; exact hp⟩

theorem fallback_draw {W : Type} [DecidableEq W] (z : W) (pool : List W)
    (d : ℕ) (length : pool.length ≤ s+d+2) (names : s+d+2 ≤ 2^a) :
    let q := pool ++ List.replicate (2^a-pool.length) z
    q.length = 2^a ∧ hist q = Track112.weight z (2^a-pool.length) (hist pool) := by
  exact ⟨by simp; omega,pointer_multiplicity ..⟩

theorem visible_prefix (h : History modular a base n k p) (low : base.length ≤ 2^a) :
    ∃ j, Built base j (p.take (2^a)) ∧ base.length+j ≤ 2^a := by
  induction h with
  | start => exact ⟨0,by rw [List.take_of_length_le low]; exact .start,by omega⟩
  | @gate n k p x y prev hx hy c ih =>
    obtain ⟨j,b,fit⟩ := ih
    by_cases large : 2^a ≤ p.length
    · exact ⟨j,by rw [List.take_append_of_le_length large]; exact b,fit⟩
    have len := built_length b
    rw [List.take_of_length_le (by omega)] at b hx hy len
    rw [List.take_of_length_le (by simp; omega)]
    exact ⟨_,.gate b hx hy c,by omega⟩

end RhoFloor.Track118
