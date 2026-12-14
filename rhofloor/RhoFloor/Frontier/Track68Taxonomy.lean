module

public import RhoFloor.Frontier.Track68Wall

/-! Exact witness sizes with shared cores, and the cyclic coupling hypothesis. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track68
open Matrix

variable {n t : ℕ} (f : Input n → Bit)

/-- A family indexed by the empty coordinate type needs no matrix. -/
def DiagonalSize (s : ℕ) : Prop :=
  (n = 0 ∧ s = 0) ∨
  ∃ t, s = t+1 ∧ ∃ C : Net n t Bit, C.Legal ∧
    ∃ A B : Input n → Fin t → Bit, (fun k x y => (C.mat (A x) (B y) k).det) ∈ MKW f

def SeparatedSize (s : ℕ) : Prop :=
  ∃ t, s = t+1 ∧ ∃ (K : Input n → Input n → Matrix (Fin t) (Fin t) Bit)
    (g : Input n → Input n → Fin t → Bit) (v : Fin n → Input n → Input n → Fin t → Bit)
    (d : Kernel n),
    (∀ x y, Strict (K x y)) ∧
    let M := fun k x y => border (d k x y) (g x y) (v k x y) (1 - K x y)
    (∀ k x y, M k x y = M k x 0 + (M k 0 y - M k 0 0)) ∧
    (fun k x y => (M k x y).det) ∈ MKW f

theorem diagonal_size : DiagonalSize f (2*n) := by
  by_cases e : n = 0
  · exact Or.inl ⟨e,by omega⟩
  refine Or.inr ⟨2*n-1,by omega,chainNet n,chain_legal,fun x => scaleA f x ∘ Chain.level,
    fun y => scaleB f y ∘ Chain.level,?_⟩
  intro x y
  simp only [diagonal_det]
  exact cheat_member f x y

theorem separated_size : SeparatedSize f (n+1) := by
  refine ⟨n,rfl,fun x y => Chain.core n (eqBit x y),fun x y => Chain.top n (f x + f y),
    fun k _ _ => Chain.entry k.rev,0,fun _ _ => Chain.strict _,general_sep f,?_⟩
  intro x y
  change ∑ k, (x k + y k) * (general f k x y).det = _
  simp only [general_det]
  exact cheat_member f x y

theorem two_n_wall : sInf {s | DiagonalSize f s} ≤ 2*n ∧
    sInf {s | SeparatedSize f s} ≤ n+1 :=
  ⟨Nat.sInf_le (diagonal_size f),Nat.sInf_le (separated_size f)⟩

theorem cyclic_kw (C : Net n t Bit) (w : Input n → Fin t → Bit)
    (hw : ∀ x, C.Fixed x (w x)) (hf : ∀ x, C.out.eval x (w x) = f x)
    (A B : Input n → Fin t → Bit)
    (ha : ∀ x i, A x i = (C.a i).eval x (w x)) (hb : ∀ x i, B x i = (C.b i).eval x (w x))
    (hd : ∀ x y, (1 - C.K (A x) (B y)).det = 1) :
    (fun k x y => (C.mat (A x) (B y) k).det) ∈ MKW f := by
  intro x y
  simpa only [CharTwo.sub_eq_add, hf] using
    C.cyclic (hw x) (hw y) (A x) (B y) (ha x) (hb y) (hd x y)

end RhoFloor.Track68
