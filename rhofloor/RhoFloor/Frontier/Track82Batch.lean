module

public import RhoFloor.Frontier.Track82Tellegen
public import RhoFloor.Frontier.Track72Collapse

@[expose] public section
noncomputable section
namespace RhoFloor.Track82
open Track67 Finset Module Submodule

open Track72 Polynomial
variable {A K : Type} [Field K] [Algebra B K] {n m d : ℕ}

def count (n : ℕ) := ascent n + (4*2^n-8) + descent n

theorem count_exact (hn : 1 ≤ n) : 2*count n + 16 = (6*n+5)*2^n := by
  have e : 2^n = 2*2^(n-1) := by rw [← pow_succ',Nat.sub_add_cancel hn]
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  unfold count ascent descent
  have a : 2*(2*n-1)*2^(n-1) = (2*n-1)*2^n := by rw [e]; ring
  have b : (2*n-1)*2^n+2^n = 2*n*2^n := by rw [← Nat.succ_mul,show (2*n-1).succ = 2*n by omega]
  rw [mul_assoc] at a
  rw [add_mul,mul_assoc 6]
  rw [mul_assoc 2 n] at b
  omega

theorem count_small : count 2 = 26 ∧ count 3 = 84 ∧ count 4 = 224 ∧ count 5 = 552 := by decide

def contract (P : K[X]) (d : ℕ) : K[X] →ₗ[K] K :=
  ∑ i ∈ range d, P.coeff i • lcoeff K i

theorem multipoint [CharP K 2] [Fintype K] (M : Multiplier K m) {S : Space A}
    (ho : 1 ≤ S) (hn : 1 ≤ n) (hc : 2*2^n ≤ Fintype.card K)
    (a : ℕ → A → K) (ha : ∀ i < 2^n, Signal S (a i))
    (P : K[X]) (hP : P.natDegree < 2^n) :
    Build S (count n*m) (fun T => ∀ i < 2^n, Signal T (fun x => P.eval (a i x))) := by
  have : 0 < 2^n := by positivity
  obtain ⟨T,t,p,hp⟩ := subproduct M ho hn (by omega) a ha
  obtain ⟨U,u,b,hb,hg⟩ := reciprocal M (ho.trans t.le) hp.1 hp.2.2.1 n hn hc
  let l (x : A) := (contract P (2^n)).comp (LinearMap.mulLeft K (b x))
  have hl : Functional U (2^n) l := fun r _ =>
    hb ((contract P (2^n)).comp (LinearMap.mulRight K r)).toAddMonoidHom
  obtain ⟨V,v,hv⟩ := hp.2.2.2 U u.le l hl
  rw [count,add_mul,add_mul]
  refine ⟨_,seqProg (seqProg t u) v,fun i hi => ?_⟩
  obtain ⟨z,hz,hs⟩ := hv i hi
  convert hs using 1
  funext x
  have h : X^(2^n) ∣ (b x*z x)*factor (a i x)-1 := by
    rw [mul_assoc,hz,mul_comm]; exact (hg x).2
  rw [eval_eq_sum_range' hP]
  simp only [l,LinearMap.comp_apply,LinearMap.mulLeft_apply,contract,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul,lcoeff_apply]
  exact sum_congr rfl fun j hj => by rw [geometric_read _ _ h _ (mem_range.mp hj)]

def binaryMul (e : K ≃ₗ[B] Cube n) (x : Cube (2*n)) :=
  e (e.symm (splitBlocks 2 n x 0) * e.symm (splitBlocks 2 n x 1))

theorem binary_multiplier (e : K ≃ₗ[B] Cube n) : Multiplier K (mc (binaryMul e)) := by
  intro X S ho u v hu hv
  let x (a : X) := (splitBlocks 2 n).symm ![e (u a), e (v a)]
  have hx : Seen id x S := by
    intro i
    obtain ⟨⟨j,k⟩,rfl⟩ := finProdFinEquiv.surjective i
    change (fun a => splitBlocks 2 n (x a) j k) ∈ S
    simp only [x,Equiv.apply_symm_apply]
    fin_cases j
    · exact hu.read ((LinearMap.proj k).comp e.toLinearMap)
    · exact hv.read ((LinearMap.proj k).comp e.toLinearMap)
  obtain ⟨T,t,ht⟩ := replay (binaryMul e) _ hx ho
  have hs := sigBits e.symm.toLinearMap (u := fun a => binaryMul e (x a)) (S := T) ht
  exact ⟨_,t,by simpa [binaryMul,x] using hs⟩

abbrev GF (m : ℕ) := GaloisField 2 m
def mu (m : ℕ) := if h : 0 < m then mc (binaryMul (binaryBasis m h)) else 0

theorem mu_model (hm : 0 < m) : Multiplier (GF m) (mu m) := by
  rw [mu,dite_eq_left hm]; exact binary_multiplier _

def includeBits (n m : ℕ) (h : n ≤ m) (hm : 0 < m) : Cube n →ₗ[B] GF m :=
  (binaryBasis m hm).symm.toLinearMap.comp (padMap (Fin.castLEEmb h))

theorem batch (F : Cube n → Cube d) (hn : 1 ≤ n) (hd : d ≤ n+1) :
    Cost (inputs (2^n*n)) (aff (coords (copies (2^n) F))) (count n*mu (n+1)) := by
  classical
  let K := GF (n+1)
  let : Fintype K := Fintype.ofFinite _
  let z := includeBits n (n+1) (by omega) (by omega)
  let w := includeBits d (n+1) hd (by omega)
  have hz : Set.InjOn z ↑(univ : Finset (Cube n)) := by
    intro a _ b _ h
    have e := (binaryBasis _ _).symm.injective h
    funext i
    exact (pad_at _ a i).symm.trans ((congrFun e _).trans (pad_at _ b i))
  let P := Lagrange.interpolate univ z (w ∘ F)
  have hp : P.natDegree < 2^n := by
    by_cases h : P = 0
    · rw [h,natDegree_zero]; positivity
    rw [natDegree_lt_iff_degree_lt h,← Track67.cube_card n,← card_univ]
    exact Lagrange.degree_interpolate_lt _ hz
  have hc : 2*2^n ≤ Fintype.card K := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card 2 _ (by omega),pow_succ']
  obtain ⟨T,t,ht⟩ := multipoint (mu_model (Nat.succ_pos n)) (aff_one _) hn hc
    (fun i x => z (rows (2^n) n i x)) (fun i hi => sigBits z (inputs_ready i hi)) P hp
  apply copies_cost
  refine ⟨_,t,fun i hi j => ?_⟩
  let l := (LinearMap.proj (Fin.castLEEmb hd j)).comp (binaryBasis (n+1) (by omega)).toLinearMap
  convert (ht i hi).read l using 1
  funext x
  rw [show P.eval (z (rows (2^n) n i x)) = w (F (rows (2^n) n i x)) from
    Lagrange.eval_interpolate_at_node _ hz (mem_univ _)]
  simp [l,w,includeBits,padMap]
  exact (pad_at (Fin.castLEEmb hd) _ j).symm

end RhoFloor.Track82
