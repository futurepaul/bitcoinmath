module

public import RhoFloor.Frontier.Track82Batch
public import Mathlib.FieldTheory.PrimitiveElement

@[expose] public section
noncomputable section
namespace RhoFloor.Track82
open Track67 Finset Module Submodule

open Polynomial Track72
variable {A : Type} {S : Space A} {m k n j : ℕ} {p q : A → B[X]}

def Raw (n m : ℕ) :=
  ∀ (A : Type) (S : Space A), 1 ≤ S → ∀ p q : A → B[X],
    PolyWord S p → PolyWord S q → (∀ x, (p x).natDegree < n) → (∀ x, (q x).natDegree < n) →
      Build S m (fun T => PolyWord T (fun x => p x * q x))

theorem Raw.narrow (h : Raw n m) (hle : j ≤ n) : Raw j m :=
  fun _ _ ho _ _ hp hq dp dq => h _ _ ho _ _ hp hq (fun x => (dp x).trans_le hle)
    (fun x => (dq x).trans_le hle)

theorem bit_signal {a : Word A} (h : a ∈ S) : Signal S a := by
  simpa using Signal.bitwire a (1:B) h

theorem PolyWord.get (h : PolyWord S p) (i : ℕ) : (fun x => (p x).coeff i) ∈ S :=
  (h (lcoeff B i).toAddMonoidHom).read LinearMap.id

theorem raw_one : Raw 1 1 := by
  intro A S _ p q hp hq dp dq
  let a : Word A := fun x => (p x).coeff 0
  let b : Word A := fun x => (q x).coeff 0
  refine ⟨_,.gate .start (hp.get 0) (hq.get 0),?_⟩
  have he (x) : p x * q x = C ((a*b) x) * 1 := by
    have h (r : B[X]) (hr : r.natDegree < 1) : r = C (r.coeff 0) := by
      simpa using r.as_sum_range_C_mul_X_pow' hr
    exact (congrArg₂ (· * ·) (h _ (dp x)) (h _ (dq x))).trans (by simp [a,b])
  simp_rw [he]
  exact PolyWord.term (bit_signal (new_mem S (a*b))) _

theorem PolyWord.fixed (h : PolyWord S p) (r : B[X]) : PolyWord S (fun x => r * p x) :=
  h.transform (LinearMap.mulLeft B r).toAddMonoidHom

theorem PolyWord.sub (h : PolyWord S p) (g : PolyWord S q) : PolyWord S (fun x => p x - q x) :=
  by simpa only [sub_eq_add_neg,CharTwo.neg_eq] using h.add g

theorem karatsuba (h1 : Raw n m) (h2 : Raw j k) (hn : 0 < n) (hj : 0 < j) (hle : n ≤ j) :
    Raw (n+j) (m+k+k) := by
  intro A S ho p q hp hq dp dq
  let low (p : A → B[X]) (x : A) := p x %ₘ X^n
  let high (p : A → B[X]) (x : A) := p x /ₘ X^n
  have lo {r : A → B[X]} (h : PolyWord S r) : PolyWord S (low r) :=
    h.transform (modByMonicHom _).toAddMonoidHom
  have hi {r : A → B[X]} (h : PolyWord S r) : PolyWord S (high r) :=
    h.transform (divByMonicHom _).toAddMonoidHom
  have dh {r : A → B[X]} (h : ∀ x, (r x).natDegree < n+j) (x) :
      (high r x).natDegree < j := by
    unfold high; rw [natDegree_divByMonic _ (monic_X_pow _),natDegree_X_pow]
    have := h x; omega
  have ds {r : A → B[X]} (h : ∀ x, (r x).natDegree < n+j) (x) :
      (low r x+high r x).natDegree < j :=
    (natDegree_add_le ..).trans_lt (max_lt ((cut_lt _ hn).trans_le hle) (dh h x))
  obtain ⟨T,t,ht⟩ := h1 _ S ho _ _ (lo hp) (lo hq) (fun _ => cut_lt _ hn) (fun _ => cut_lt _ hn)
  obtain ⟨U,u,hu⟩ := h2 _ T (ho.trans t.le) _ _ ((hi hp).up t.le) ((hi hq).up t.le)
    (dh dp) (dh dq)
  have l := t.le.trans u.le
  obtain ⟨V,v,hv⟩ := h2 _ U (ho.trans l) _ _ (((lo hp).add (hi hp)).up l)
    (((lo hq).add (hi hq)).up l) (ds dp) (ds dq)
  have a := ht.up (u.le.trans v.le)
  have b := hu.up v.le
  refine ⟨_,seqProg (seqProg t u) v,?_⟩
  convert (a.add (((hv.sub a).sub b).fixed (X^n))).add (b.fixed (X^(2*n))) using 1
  funext x
  conv_lhs =>
    lhs; rw [← modByMonic_add_div (p x) (X^n)]
  conv_lhs =>
    rhs; rw [← modByMonic_add_div (q x) (X^n)]
  unfold low high
  rw [mul_comm 2,pow_mul]; ring

theorem raw_two : Raw 2 3 := karatsuba raw_one raw_one (by decide) (by decide) le_rfl

theorem raw_three : Raw 3 6 := by
  intro A S ho p q hp hq dp dq
  let f (p : A → B[X]) (i : Fin 6) : Word A := fun x =>
    ![(p x).coeff 0,(p x).coeff 1,(p x).coeff 2,(p x).coeff 0+(p x).coeff 1,
      (p x).coeff 0+(p x).coeff 2,(p x).coeff 1+(p x).coeff 2] i
  have ready {p : A → B[X]} (h : PolyWord S p) (i) : f p i ∈ S := by
    fin_cases i
    · exact h.get 0
    · exact h.get 1
    · exact h.get 2
    · exact S.add_mem (h.get 0) (h.get 1)
    · exact S.add_mem (h.get 0) (h.get 2)
    · exact S.add_mem (h.get 1) (h.get 2)
  obtain ⟨T,t,ht⟩ := parallel _ _ (ready hp) (ready hq)
  rw [Fintype.card_fin] at t
  let z (i : Fin 6) := f p i * f q i
  have hz (i) (r : B[X]) : PolyWord T (fun x => C (z i x) * r) :=
    PolyWord.term (bit_signal (ht i)) _
  refine ⟨_,t,?_⟩
  convert (((((hz 0 (1-X-X^2)).add (hz 1 (X^2-X-X^3))).add
    (hz 2 (X^4-X^2-X^3))).add (hz 3 X)).add (hz 4 (X^2))).add (hz 5 (X^3)) using 1
  funext x
  conv_lhs =>
    lhs; rw [(p x).as_sum_range_C_mul_X_pow' (dp x)]
  conv_lhs =>
    rhs; rw [(q x).as_sum_range_C_mul_X_pow' (dq x)]
  simp [sum_range_succ,z,f]; ring

theorem raw_four : Raw 4 9 := karatsuba raw_two raw_two (by decide) (by decide) le_rfl

end RhoFloor.Track82
