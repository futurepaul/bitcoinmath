module

public import RhoFloor.Frontier.Track82Power

@[expose] public section
noncomputable section
namespace RhoFloor.Track82
open Track67 Finset Module Submodule

open Track72 Polynomial
variable {A K : Type} [Field K] [Algebra B K] {S : Space A}
variable {s r k n m : ℕ}

def chunk (s i : ℕ) (p : B[X]) :=
  ∑ j ∈ range s, C (p.coeff (s*i+j)) * X^j

theorem chunk_degree (hs : 0 < s) (i : ℕ) (p : B[X]) :
    (chunk s i p).natDegree < s := by
  refine lt_of_le_of_lt (b := s-1) ?_ (Nat.sub_lt hs (by decide))
  exact natDegree_sum_le_of_forall_le _ _ fun j hj =>
    (natDegree_C_mul_X_pow_le ..).trans (Nat.le_sub_one_of_lt (mem_range.mp hj))

theorem chunk_word (s i : ℕ) {p : A → B[X]} (hp : PolyWord S p) :
    PolyWord S (fun x => chunk s i (p x)) := by
  intro f
  simp only [chunk,map_sum]
  exact sigSum _ (a := fun j x => f (C ((p x).coeff (s*i+j)) * X^j))
    (fun j _ => PolyWord.term (bit_signal (hp.get _)) _ _)

theorem expand_chunks (p : B[X]) (h : p.natDegree < s*r) :
    (∑ i ∈ range r, chunk s i p * X^(s*i)) = p := by
  refine Eq.trans ?_ (p.as_sum_range_C_mul_X_pow' h).symm
  clear h
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ,ih,Nat.mul_succ,sum_range_add,chunk,sum_mul]
    congr 1
    exact sum_congr rfl fun j _ => by rw [mul_assoc,← pow_add,add_comm j]

def packPoly (b : K) (s r : ℕ) (p : B[X]) :=
  ∑ i ∈ range r, C (aeval b (chunk s i p)) * X^i

theorem pack_degree (b : K) (s : ℕ) (hr : 0 < r) (p : B[X]) :
    (packPoly b s r p).natDegree < r := by
  refine lt_of_le_of_lt (b := r-1) ?_ (Nat.sub_lt hr (by decide))
  exact natDegree_sum_le_of_forall_le _ _ fun i hi =>
    (natDegree_C_mul_X_pow_le ..).trans (Nat.le_sub_one_of_lt (mem_range.mp hi))

theorem pack_word (b : K) (hs : 0 < s) (r : ℕ) {p : A → B[X]} (hp : PolyWord S p) :
    PolyWord S (fun x => packPoly b s r (p x)) := by
  intro f
  simp only [packPoly,map_sum]
  exact sigSum _ (a := fun i x => f (C (aeval b (chunk s i (p x))) * X^i))
    (fun i _ => PolyWord.term ((chunk_word s i hp).evalAt b (fun _ => chunk_degree hs _ _)) _ _)

def expandPoly (e : PowerBasis B K) (s d : ℕ) : K[X] →+ B[X] where
  toFun p := ∑ i ∈ range d, X^(s*i) * unpack e (p.coeff i)
  map_zero' := by simp
  map_add' := by intros; simp [mul_add,sum_add_distrib]

theorem expand_one (e : PowerBasis B K) (s : ℕ) {i d : ℕ} (hi : i < d)
    (p : B[X]) (hp : p.natDegree < e.dim) :
    expandPoly e s d (C (aeval e.gen p)*X^i) = X^(s*i) * p := by
  simp only [expandPoly,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
  · simp [unpack_eval e p hp]
  · intro j _ h; simp [h]

theorem expand_product (e : PowerBasis B K) (hs : 0 < s) (hk : 2*s-1 ≤ e.dim)
    (p q : B[X]) (dp : p.natDegree < s*r) (dq : q.natDegree < s*r) :
    expandPoly e s (2*r-1) (packPoly e.gen s r p * packPoly e.gen s r q) = p*q := by
  conv_rhs =>
    lhs; rw [← expand_chunks p dp]
  conv_rhs =>
    rhs; rw [← expand_chunks q dq]
  rw [packPoly,packPoly,sum_mul,sum_mul,map_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_sum,mul_sum,map_sum]
  refine sum_congr rfl fun j hj => ?_
  have h : (chunk s i p * chunk s j q).natDegree < e.dim :=
    natDegree_mul_le.trans_lt (by have := chunk_degree hs i p; have := chunk_degree hs j q; omega)
  rw [mul_mul_mul_comm,← map_mul,← map_mul,← pow_add,
    expand_one e s (by rw [mem_range] at hi hj; omega) _ h,mul_add,pow_add]
  ring

theorem decode_word (e : PowerBasis B K) (s d : ℕ) {p : A → K[X]} (hp : PolyWord S p) :
    PolyWord S (fun x => expandPoly e s d (p x)) := by
  intro f
  change Signal S (fun x => f (∑ i ∈ range d, X^(s*i)*unpack e ((p x).coeff i)))
  simp only [map_sum]
  exact sigSum _ (a := fun i x => f (X^(s*i)*unpack e ((p x).coeff i)))
    (fun i _ => (poly_of_linear (hp (lcoeff K i).toAddMonoidHom) (unpack e)).fixed _ _)

theorem kw_raw (hs : 0 < s) (hr : 0 < r) (hk : 2*s-1 ≤ k) (hc : 2*r-1 ≤ 2^k)
    (M : Multiplier (GF k) m) : Raw (s*r) ((2*r-1)*m) := by
  intro A S ho p q hp hq dp dq
  let : Fintype (GF k) := Fintype.ofFinite _
  let e := Field.powerBasisOfFiniteOfSeparable B (GF k)
  have hd : e.dim = k := e.finrank.symm.trans (GaloisField.finrank 2 (by omega))
  have hcard : 2*r-1 ≤ Fintype.card (GF k) := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card _ _ (by omega)]; exact hc
  obtain ⟨T,t,ht⟩ := poly_product M ho (pack_word e.gen hs r hp) (pack_word e.gen hs r hq)
    hcard (fun x => natDegree_mul_le.trans_lt (by
      have := pack_degree e.gen s hr (p x); have := pack_degree e.gen s hr (q x); omega))
  refine ⟨_,t,?_⟩
  convert decode_word e s (2*r-1) ht using 1
  exact funext fun x => (expand_product e hs (by omega) _ _ (dp x) (dq x)).symm

def blocks (n s : ℕ) := (n-1)/s+1

theorem blocks_spec (hn : 0 < n) (hs : 0 < s) :
    n ≤ s*blocks n s ∧ s*blocks n s < n+s := by
  unfold blocks
  have := Nat.lt_mul_div_succ (n-1) hs
  have := Nat.mul_div_le (n-1) s
  rw [Nat.mul_succ] at *
  omega

theorem kronecker_winograd (hn : 0 < n) (hs : 0 < s) (hk : 2*s-1 ≤ k)
    (hc : 2*blocks n s-1 ≤ 2^k) :
    mu n ≤ (2*blocks n s-1)*mu k :=
  raw_bound hn ((kw_raw hs (Nat.succ_pos _) hk hc (mu_model (by omega))).narrow
    (blocks_spec hn hs).1)

end RhoFloor.Track82
