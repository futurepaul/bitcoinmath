module

public import RhoFloor.Frontier.Track86Pairs
public import RhoFloor.Frontier.Track73Peeling

@[expose] public section
namespace RhoFloor.Track86
open Matrix Finset Track73
open scoped Matrix
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

abbrev Wire (I : Type) := Option I × Bool

def literal (p : Wire I) (x : Cube I) : Bool := p.1.elim false x ^^ p.2

def Pinned (k : ℕ) (f : Cube I → Bool) :=
  ∃ (p : Wire I) (s : List (Wire I)), s.length = k ∧
    ∀ x, f x = (literal p x ^^ s.all (fun i => literal i x))

theorem spin_xor (u v : Bool) : sign (u ^^ v) = sign u * sign v := by
  cases u <;> cases v <;> norm_num [sign]

private theorem tail_sign {A : Type} (l : List A) (x : A → Bool) :
    let v := (l.length : ℚ) + (l.map fun i => sign (x i)).sum
    v ≤ 2*l.length ∧ (l.all x = true → v = 0) ∧ (l.all x = false → 2 ≤ v) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    dsimp only at ih
    cases e : x i <;> cases h : l.all x <;> simp [e,h,sign] at * <;> grind

theorem lift_norm (x : Cube I) : liftSign x ⬝ᵥ liftSign x = Fintype.card (Option I) := by
  simp only [dotProduct,← sq,lift_square,sum_const,card_univ,nsmul_eq_mul,mul_one]

def GateSignal (f : Cube I → Bool) (T : ℚ) :=
  Signal liftSign (fun x b => f x = b) T

theorem pinned_signal {k : ℕ} (hk : 1 ≤ k) {f : Cube I → Bool} (h : Pinned k f) :
    GateSignal f (2*k-1) := by
  classical
  obtain ⟨p,s,rfl,hg⟩ := h
  let u (i : Wire I) : Vec (Option I) := Pi.single i.1 (sign i.2)
  let e : Vec (Option I) := Pi.single none 1
  have he (x : Cube I) : e ⬝ᵥ liftSign x = 1 := single_one_dotProduct _ _
  have hu (x : Cube I) (i : Wire I) : u i ⬝ᵥ liftSign x = sign (literal i x) := by
    rw [single_dotProduct,literal,spin_xor,mul_comm]
    rcases i with ⟨_|i,b⟩ <;> rfl
  have hs (x : Cube I) (l : List (Wire I)) :
      (l.map u).sum ⬝ᵥ liftSign x = (l.map fun i => sign (literal i x)).sum := by
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons,List.sum_cons,add_dotProduct,hu,ih]
  refine ⟨u p, ((s.length:ℚ)-1) • e + (s.map u).sum, fun x b hb => ?_⟩
  change f x = b at hb
  rw [← hb,hg,spin_xor,add_dotProduct,smul_dotProduct,smul_eq_mul,he,hu,hs,sign_square]
  refine ⟨rfl,?_⟩
  have hz := tail_sign s (fun i => literal i x)
  have ht : (1:ℚ) ≤ s.length := by exact_mod_cast hk
  cases ep : literal p x <;> cases es : s.all (fun i => literal i x) <;>
    simp [es,sign] at hz ⊢ <;> constructor <;> linarith

theorem signal3 (G : Cube I → J → Bool) (hg : ∀ i, GateSignal (fun x => G x i) 3)
    (hn : 9*(Fintype.card I+1) ≤ 2*Fintype.card J) : Avoid G := by
  obtain ⟨y,hy⟩ := signals liftSign lift_norm (fun x i b => G x i = b) rate3
    (by norm_num [rate3]) (by norm_num [rate3]) (by rw [Fintype.card_option]; exact budget3 hn)
    (fun i => ⟨_,_,covers3,hg i⟩)
  exact ⟨y,fun x h => hy x (congrFun h)⟩

theorem pure03fc (G : Cube I → J → Bool) (hg : ∀ i, Pinned 2 (fun x => G x i))
    (hn : 9*(Fintype.card I+1) ≤ 2*Fintype.card J) : Avoid G :=
  signal3 G (fun i => by have hh := pinned_signal (by decide : 1 ≤ 2) (hg i); norm_num at hh; exact hh) hn

theorem pure01fe (G : Cube I → J → Bool)
    (hg : ∀ i, Pinned 2 (fun x => G x i) ∨ Pinned 3 (fun x => G x i))
    (hn : 8*(Fintype.card I+1) ≤ Fintype.card J) : Avoid G := by
  have ht : (8:ℚ)*(Fintype.card I+1) ≤ Fintype.card J := by exact_mod_cast hn
  have hh (i) : ∃ a T, Covers rate4 a T ∧ GateSignal (fun x => G x i) T := by
    rcases hg i with h|h
    · exact ⟨_,_,covers_mix,by have hh := pinned_signal (by decide : 1 ≤ 2) h; norm_num at hh; exact hh⟩
    exact ⟨_,_,covers4,by have hh := pinned_signal (by decide : 1 ≤ 3) h; norm_num at hh; exact hh⟩
  obtain ⟨y,hy⟩ := signals liftSign lift_norm (fun x i b => G x i = b) rate4
    (by norm_num [rate4]) (by norm_num [rate4])
    (by norm_num [rate4]; linarith only [ht,Nat.cast_nonneg (α := ℚ) (Fintype.card I)]) hh
  exact ⟨y,fun x h => hy x (congrFun h)⟩

theorem and4_pin (G : Cube I → J → Bool) (hg : ∀ i, Pinned 4 (fun x => G x i))
    (hn : 12*(Fintype.card I+1) ≤ Fintype.card J) : Avoid G := by
  have ht : (12:ℚ)*(Fintype.card I+1) ≤ Fintype.card J := by exact_mod_cast hn
  obtain ⟨y,hy⟩ := signals liftSign lift_norm (fun x i b => G x i = b) rate5
    (by norm_num [rate5]) (by norm_num [rate5])
    (by norm_num [rate5]; linarith only [ht,Nat.cast_nonneg (α := ℚ) (Fintype.card I)])
    (fun i => ⟨_,_,covers5,by have hh := pinned_signal (by decide : 1 ≤ 4) (hg i); norm_num at hh; exact hh⟩)
  exact ⟨y,fun x h => hy x (congrFun h)⟩

theorem and5_pin (G : Cube I → J → Bool) (hg : ∀ i, Pinned 5 (fun x => G x i))
    (hn : 18*(Fintype.card I+1) ≤ Fintype.card J) : Avoid G := by
  have ht : (18:ℚ)*(Fintype.card I+1) ≤ Fintype.card J := by exact_mod_cast hn
  obtain ⟨y,hy⟩ := signals liftSign lift_norm (fun x i b => G x i = b) rate6
    (by norm_num [rate6]) (by norm_num [rate6])
    (by norm_num [rate6]; linarith only [ht,Nat.cast_nonneg (α := ℚ) (Fintype.card I)])
    (fun i => ⟨_,_,covers6,by have hh := pinned_signal (by decide : 1 ≤ 5) (hg i); norm_num at hh; exact hh⟩)
  exact ⟨y,fun x h => hy x (congrFun h)⟩

theorem aik06 (G : Cube I → J → Bool)
    (hg : ∀ i, UAC (fun x => G x i) ∨ Pinned 2 (fun x => G x i) ∨ Pinned 3 (fun x => G x i))
    (hn : 9*Fintype.card I+8 ≤ Fintype.card J) : Avoid G := by
  classical
  let A := univ.filter fun i => UAC (fun x => G x i)
  by_cases ha : Fintype.card I + 1 ≤ A.card
  · apply project_avoid G (fun i : A => i.val) Subtype.val_injective
    exact uac_avoid (fun i : A => fun x => G x i.val) (fun _ => id)
      (fun i => (mem_filter.mp i.property).2) (by rwa [Fintype.card_coe])
  apply project_avoid G (fun i : ↥(Aᶜ) => i.val) Subtype.val_injective
  apply pure01fe
  · exact fun i => (hg i).resolve_left fun h => mem_compl.mp i.property
      (mem_filter.mpr ⟨mem_univ _,h⟩)
  rw [Fintype.card_coe,card_compl]; omega
