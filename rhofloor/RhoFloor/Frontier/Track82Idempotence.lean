module

public import RhoFloor.Frontier.Track82Moore

@[expose] public section
noncomputable section
namespace RhoFloor.Track82
open Track67 Finset Module Submodule

open Track72
variable {n : ℕ}

def maskSet (n m : ℕ) := univ.filter fun i : Fin n => m.testBit i.val
def term (n m : ℕ) := mon (coords (id : Cube n → Cube n)) (maskSet n m)
def anf (n : ℕ) (p : List ℕ) : Word (Cube n) := (p.map (term n)).sum

theorem term_mul (n a b : ℕ) : term n (a ||| b) = term n a * term n b := by
  have h : maskSet n (a ||| b) = maskSet n a ∪ maskSet n b := by
    ext i; simp [maskSet,Nat.testBit_or]
  unfold term
  rw [h]
  induction maskSet n a using Finset.induction_on with
  | empty => simp [mon]
  | insert i s _ ih => rw [insert_union,mon_insert,mon_insert,ih,mul_assoc]

theorem anf_wire (i : Fin n) : anf n [2^i.val] ∈ inputs n := by
  have h : maskSet n (2^i.val) = {i} := by
    ext j; simp [maskSet,Nat.testBit_two_pow,Fin.ext_iff,eq_comm]
  simpa [anf,term,h,mon] using aff_mem (coords (id : Cube n → Cube n)) i

def flipMask (m : ℕ) (p : List ℕ) := if m ∈ p then p.erase m else m::p

def normalize : List ℕ → List ℕ
  | [] => []
  | m::p => flipMask m (normalize p)

def times (p q : List ℕ) := normalize (p.flatMap fun i => q.map (fun j => i ||| j))

theorem anf_cons (m : ℕ) (p : List ℕ) : anf n (m::p) = term n m + anf n p := by
  simp [anf]

theorem anf_add (p q : List ℕ) : anf n (p++q) = anf n p + anf n q := by
  simp [anf]

theorem anf_normal (p : List ℕ) : anf n (normalize p) = anf n p := by
  have erase (m : ℕ) (l : List ℕ) (hm : m ∈ l) :
      anf n (l.erase m) = term n m + anf n l := by
    induction l with
    | nil => contradiction
    | cons a l ih =>
      by_cases ha : a = m
      · subst a; simp [anf_cons,← add_assoc]
      simp only [List.erase_cons_tail (by simpa using ha : ¬ (a == m) = true),anf_cons]
      rw [ih (by simpa [Ne.symm ha] using hm),add_left_comm]
  induction p with
  | nil => rfl
  | cons m p ih =>
    rw [normalize,flipMask]
    split
    · rw [erase _ _ (by assumption),ih,anf_cons]
    · rw [anf_cons,ih,anf_cons]

theorem anf_mul (p q : List ℕ) : anf n (times p q) = anf n p * anf n q := by
  rw [times,anf_normal]
  induction p with
  | nil => simp [anf]
  | cons i p ih =>
    rw [List.flatMap_cons,anf_add,ih,anf_cons,add_mul]
    congr 1
    clear ih
    induction q with
    | nil => simp [anf]
    | cons j q h => rw [List.map_cons,anf_cons,anf_cons,term_mul,h,mul_add]

def gateA := times [1] [2]
def gateB := times (gateA++[4]) (gateA++[8])
def gateC := times (gateA++[1]++[4]) (gateA++[64])
def gateD := times (gateB++gateC++[16]) (gateA++gateC++[32])
def gateE := times (gateD++[128]) (gateA++[256])

theorem leading_program (hn : 7 ≤ n) :
    Build (inputs n) 4 (fun T => anf n gateA ∈ T ∧ anf n gateD ∈ T) := by
  have w (i : ℕ) (hi : i < n) : anf n [2^i] ∈ inputs n := anf_wire ⟨i,hi⟩
  have step {S : Space (Cube n)} {j : ℕ} (p : Program (inputs n) j S) (a b : List ℕ)
      (ha : anf n a ∈ S) (hb : anf n b ∈ S) :
      ∃ T, Program (inputs n) (j+1) T ∧ S ≤ T ∧ anf n (times a b) ∈ T := by
    refine ⟨_,p.gate ha hb,le_sup_left,?_⟩
    rw [anf_mul]; exact Track67.new_mem _ _
  obtain ⟨A,a,_,ha⟩ := step .start [1] [2] (w 0 (by omega)) (w 1 (by omega))
  change anf n gateA ∈ A at ha
  obtain ⟨B,b,ab,hb⟩ := step a (gateA++[4]) (gateA++[8])
    (by rw [anf_add]; exact add_mem ha (a.le (w 2 (by omega))))
    (by rw [anf_add]; exact add_mem ha (a.le (w 3 (by omega))))
  obtain ⟨C,c,bc,hc⟩ := step b (gateA++[1]++[4]) (gateA++[64])
    (by rw [anf_add,anf_add]
        exact add_mem (add_mem (ab ha) (b.le (w 0 (by omega)))) (b.le (w 2 (by omega))))
    (by rw [anf_add]; exact add_mem (ab ha) (b.le (w 6 (by omega))))
  obtain ⟨D,d,cd,hd⟩ := step c (gateB++gateC++[16]) (gateA++gateC++[32])
    (by rw [anf_add,anf_add]; exact add_mem (add_mem (bc hb) hc) (c.le (w 4 (by omega))))
    (by rw [anf_add,anf_add]; exact add_mem (add_mem (bc (ab ha)) hc) (c.le (w 5 (by omega))))
  exact ⟨_,d,cd (bc (ab ha)),hd⟩

theorem five_program : Cheap (inputs 9) 5 (anf 9 gateE) := by
  obtain ⟨T,p,ha,hd⟩ := leading_program (n := 9) (by decide)
  refine ⟨5,le_rfl,_,p.gate (add_mem hd (p.le (anf_wire 7))) (add_mem ha (p.le (anf_wire 8))),?_⟩
  rw [gateE,anf_mul,anf_add,anf_add]
  exact Track67.new_mem _ _

end RhoFloor.Track82
