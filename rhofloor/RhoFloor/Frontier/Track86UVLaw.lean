module

public import RhoFloor.Frontier.Track86Product

@[expose] public section
namespace RhoFloor.Track86
open Matrix Finset Track73
open scoped Matrix
noncomputable section

namespace UV
open Track81

abbrev Cell (n : ℕ) := Fin n × Fin n
abbrev Leaf (n r : ℕ) := Cell n × Fin r
abbrev Atom (n r : ℕ) := (Fin n × Fin r) ⊕ (Fin r × Fin n) ⊕ (Cell n × Fin (r-3))
abbrev Index (n r : ℕ) := Option (Atom n r ⊕ Leaf n r)

variable {n r : ℕ} (y : Leaf n r → Bool)
scoped instance idxDec : DecidableEq (Index n r) := by
  letI : DecidableEq (Atom n r) := inferInstance
  letI : DecidableEq (Leaf n r) := inferInstance
  unfold Index; infer_instance

def ua (e : Leaf n r) : Atom n r := .inl (e.1.1,e.2)
def va (e : Leaf n r) : Atom n r := .inr (.inl (e.2,e.1.2))

def prob : Atom n r → ℚ
  | .inl _ => 2/3
  | .inr (.inl _) => 3/4
  | .inr (.inr _) => 1/2

theorem prob_ok (i : Atom n r) : 0 ≤ prob i ∧ prob i ≤ 1 := by
  rcases i with _|_|_ <;> norm_num [prob]

def leafBit (x : Cube (Atom n r)) (e : Leaf n r) :=
  (x (ua e) && x (va e)) ^^ y e

def sample (x : Cube (Atom n r)) : Cube (Atom n r ⊕ Leaf n r) :=
  Sum.elim x (leafBit y x)

def law : Law (Cube (Atom n r ⊕ Leaf n r)) :=
  (independent prob prob_ok).push (sample y)

theorem leaves_exact (x : Cube (Atom n r)) (e : Leaf n r) :
    ((x (ua e) && x (va e)) ^^ sample y x (.inr e)) = y e := by
  simp [sample,leafBit]

def row : Index n r → Vec (Index n r)
  | none => Pi.single none 1
  | some (.inl a) => Pi.single (some (.inl a)) 1 + Pi.single none (1-2*prob a)
  | some (.inr e) => Pi.single (some (.inr e)) 1 +
    Pi.single (some (.inl (ua e))) (3/4*sign (y e)) +
    Pi.single (some (.inl (va e))) (2/3*sign (y e))

def stage : Index n r → ℕ
  | none => 0
  | some (.inl _) => 1
  | some (.inr _) => 2

def pivot : Index n r → ℚ
  | none => 1
  | some (.inl a) => 4*prob a*(1-prob a)
  | some (.inr _) => 1/6

def support : Index n r → Finset (Atom n r)
  | none => ∅
  | some (.inl a) => {a}
  | some (.inr e) => {ua e,va e}

private theorem distinct : Function.Injective (support (n := n) (r := r)) := by
  have h (e : Leaf n r) : (support (some (.inr e))).card = 2 := by
    simp [support,ua,va]
  rintro (_|a|e) (_|b|f) he
  · rfl
  · simp [support] at he
  · have := congrArg Finset.card he; rw [h] at this; simp [support] at this
  · simp [support] at he
  · simpa [support] using he
  · have := congrArg Finset.card he; rw [h] at this; simp [support] at this
  · simp [support] at he
  · have := congrArg Finset.card he; rw [h] at this; simp [support] at this
  have u : ua e ∈ support (some (.inr f)) := he ▸ (by simp [support])
  have v : va e ∈ support (some (.inr f)) := he ▸ (by simp [support])
  simp [support,ua,va] at u v
  rw [show e = f from Prod.ext (Prod.ext u.1 v.2) u.2]

def coeff : Index n r → ℚ
  | some (.inr e) => -sign (y e)/2
  | _ => 1

def basis (x : Cube (Atom n r)) (i : Index n r) :=
  coeff y i * chaos prob (support i) x

private theorem orthogonal (i j : Index n r) :
    (independent prob prob_ok).e (fun x => basis y x i * basis y x j) =
      if i = j then pivot i else 0 := by
  have e (x) : basis y x i * basis y x j =
      (coeff y i * coeff y j) * (chaos prob (support i) x * chaos prob (support j) x) := by
    unfold basis; ring
  simp_rw [e]
  clear e
  rw [Law.mul,chaos_pair]
  simp only [distinct.eq_iff]
  by_cases hij : i = j
  · subst j
    rcases i with _|a|e
    · simp [pivot,support,coeff]
    · simp [pivot,support,coeff]
    cases h : y e <;> norm_num [pivot,support,coeff,h,sign,ua,va,prob]
  simp [hij]

private theorem expansion (x : Cube (Atom n r)) (i : Index n r) :
    liftSign (sample y x) i = row y i ⬝ᵥ basis y x := by
  rcases i with _|a|e
  · simp [liftSign,row,basis,coeff,chaos,support]
  · simp [row,add_dotProduct,liftSign,sample,basis,coeff,chaos,support,center]
  simp only [row,add_dotProduct,single_dotProduct,liftSign,Option.elim_some,sample,
    Sum.elim_inr,leafBit,basis,coeff,chaos,support]
  have hx : ua e ≠ va e := by simp [ua,va]
  simp only [prod_insert (notMem_singleton.mpr hx),prod_singleton,center,
    show prob (ua e) = 2/3 from rfl,show prob (va e) = 3/4 from rfl]
  cases x (ua e) <;> cases x (va e) <;> cases y e <;> norm_num [sign]

theorem true_gram (i j : Index n r) :
    (law y).e (fun x => liftSign x i * liftSign x j) = ldl (row y) pivot i j :=
  moment_ldl (independent prob prob_ok) _ _ (basis y) (fun x => liftSign (sample y x))
    (orthogonal y) (expansion y) i j

end UV
