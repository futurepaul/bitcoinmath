module

public import RhoFloor.Frontier.Track82Newton
public import Mathlib.Tactic.IntervalCases

@[expose] public section
noncomputable section
namespace RhoFloor.Track82
open Track67 Finset Module Submodule

open Polynomial Track72
variable {A K : Type} [Field K] [Algebra B K] {S : Space A} {m n d : ℕ}

def factor (a : K) := 1-C a*X

def Prepared (S : Space A) (d w : ℕ) (a : ℕ → A → K) (p : A → K[X]) :=
  PolyWord S p ∧ (∀ x, (p x).natDegree ≤ d) ∧ (∀ x, (p x).eval 0 = 1) ∧
  ∀ T : Space A, S ≤ T → ∀ l : A → K[X] →ₗ[K] K, Functional T d l →
    Build T w (fun R => ∀ i < d, ∃ b : A → K[X],
      (∀ x, b x * factor (a i x) = p x) ∧ Signal R (fun x => l x (b x)))

theorem two_leaves (M : Multiplier K m) (ho : 1 ≤ S)
    (a : ℕ → A → K) (ha : ∀ i < 2, Signal S (a i)) :
    Build S m (fun T => ∃ p, Prepared T 2 (2*m) a p) := by
  obtain ⟨T,t,ht⟩ := M _ S ho _ _ (ha 0 (by decide)) (ha 1 (by decide))
  let p (x : A) := factor (a 0 x) * factor (a 1 x)
  have hp (x) : p x = 1 + C (a 0 x + a 1 x) * (-X) + C (a 0 x * a 1 x) * X^2 := by
    unfold p factor; rw [map_add,map_mul]; ring
  refine ⟨_,t,p,?_,?_,?_,?_⟩
  · rw [funext hp]
    exact .add (.add (fun _ => sigConst (ho.trans t.le) _)
      (.term (((ha 0 (by decide)).add (ha 1 (by decide))).up t.le) _)) (.term ht _)
  · have h (y : K) : (factor y).natDegree ≤ 1 := by
      refine (natDegree_sub_le _ _).trans ?_; simp; exact natDegree_mul_le.trans (by simp)
    exact fun _ => natDegree_mul_le.trans (Nat.add_le_add (h _) (h _))
  · simp [p,factor]
  intro U hu l hl
  have hL := hl X (by simp)
  obtain ⟨R,r,hr⟩ := bank M ((ho.trans t.le).trans hu) (fun i : Fin 2 => a i.val)
    (fun _ x => l x X) (fun i => (ha i i.isLt).up (t.le.trans hu)) (fun _ => hL)
  have aux (j : Fin 2) : Signal R (fun x => l x (factor (a j x))) := by
    have e (x) : l x (factor (a j x)) = l x 1 + -(a j x * l x X) := by
      rw [factor,map_sub,← Polynomial.smul_eq_C_mul,map_smul,smul_eq_mul,sub_eq_add_neg]
    simp_rw [e]
    exact .add ((hl 1 (by simp)).up r.le) ((hr j).amap (-AddMonoidHom.id K))
  refine ⟨_,r,fun i hi => ?_⟩
  interval_cases i
  · exact ⟨_,fun _ => mul_comm ..,aux 1⟩
  · exact ⟨_,fun _ => rfl,aux 0⟩

theorem join_trees [Fintype K] (M : Multiplier K m) (ho : 1 ≤ S)
    (hd : 2*d < Fintype.card K) (w : ℕ) (a : ℕ → A → K)
    {p q : A → K[X]} (U : Space A) (hu : U ≤ S)
    (hp : Prepared U d w a p)
    (hq : Prepared S d w (fun i => a (d+i)) q) :
    Build S (2*d*m) (fun T => ∃ z, Prepared T (2*d) (2*d*m+2*d*m+w+w) a z) := by
  obtain ⟨P,t,ht⟩ := unit_product M ho (hp.1.up hu) hq.1 hd
    (fun x => natDegree_mul_le.trans (by have := hp.2.1 x; have := hq.2.1 x; omega))
    (fun x => by rw [eval_mul,hp.2.2.1,hq.2.2.1,one_mul])
  refine ⟨_,t,_,ht,fun x => natDegree_mul_le.trans (by
    have := hp.2.1 x; have := hq.2.1 x; omega),
    fun x => by rw [eval_mul,hp.2.2.1,hq.2.2.1,one_mul],?_⟩
  intro T hT l hl
  have h := t.le.trans hT
  obtain ⟨V,v,hv⟩ := transpose M (ho.trans h) (hq.1.up h) hd.le hq.2.1 hl
  obtain ⟨W,r,hr⟩ := transpose M (ho.trans (h.trans v.le))
    (hp.1.up (hu.trans (h.trans v.le))) hd.le hp.2.1 (l := l) (fun _ hh => (hl _ hh).up v.le)
  obtain ⟨Y,y,hy⟩ := hp.2.2.2 W (hu.trans (h.trans (v.le.trans r.le))) _
    (show Functional W d (fun x => (l x).comp (LinearMap.mulRight K (q x))) from
      fun _ hh => (hv _ hh).up r.le)
  obtain ⟨Z,z,hz⟩ := hq.2.2.2 Y (h.trans (v.le.trans (r.le.trans y.le))) _
    (show Functional Y d (fun x => (l x).comp (LinearMap.mulRight K (p x))) from
      fun _ hh => (hr _ hh).up y.le)
  refine ⟨_,seqProg (seqProg (seqProg v r) y) z,fun i hi => ?_⟩
  by_cases h' : i < d
  · obtain ⟨b,hb,hg⟩ := hy i h'
    exact ⟨fun x => b x * q x,fun x => by rw [mul_right_comm,hb],hg.up z.le⟩
  obtain ⟨b,hb,hg⟩ := hz (i-d) (by omega)
  exact ⟨fun x => b x * p x,fun x => by
    rw [mul_right_comm,← show d+(i-d) = i by omega,hb,mul_comm],hg⟩

def ascent (n : ℕ) := (2*n-1)*2^(n-1)
def descent (n : ℕ) := (2*n-1)*2^n

theorem subproduct [Fintype K] (M : Multiplier K m) (ho : 1 ≤ S)
    (hn : 1 ≤ n) (hd : 2^n < Fintype.card K) (a : ℕ → A → K)
    (ha : ∀ i < 2^n, Signal S (a i)) :
    Build S (ascent n*m) (fun T => ∃ p, Prepared T (2^n) (descent n*m) a p) := by
  induction n,hn using Nat.le_induction generalizing S a with
  | base => simpa [ascent,descent] using two_leaves M ho a ha
  | succ n hn ih =>
    rw [pow_succ'] at ha hd ⊢
    have hh : 2^n < Fintype.card K := by omega
    obtain ⟨T,t,p,hp⟩ := ih ho hh a (fun i hi => ha i (by omega))
    obtain ⟨U,u,q,hq⟩ := ih (ho.trans t.le) hh (fun i => a (2^n+i))
      (fun i hi => (ha _ (by omega)).up t.le)
    obtain ⟨V,v,hv⟩ := join_trees M (ho.trans (t.le.trans u.le)) hd _ a T u.le hp hq
    have hu : ascent (n+1) = ascent n + ascent n + 2*2^n := by
      unfold ascent
      rw [Nat.add_sub_cancel,show 2*(n+1)-1 = (2*n-1)+2 by omega,add_mul]
      have e : 2^n = 2*2^(n-1) := by rw [← pow_succ',Nat.sub_add_cancel hn]
      rw [e]; ring
    have hd' : descent (n+1)*m = 2*2^n*m+2*2^n*m+descent n*m+descent n*m := by
      unfold descent
      rw [pow_succ',show 2*(n+1)-1 = (2*n-1)+2 by omega]; ring
    rw [hu,add_mul,add_mul,hd']
    exact ⟨_,seqProg (seqProg t u) v,hv⟩

end RhoFloor.Track82
