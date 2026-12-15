module

public import RhoFloor.Frontier.Track82Catalytic
public import RhoFloor.Frontier.Track74Williams

@[expose] public section
noncomputable section
namespace RhoFloor.Track82
open Track67 Finset Module Submodule

open scoped Classical
variable {K : Type} [Field K] [Fintype K] {b h q : ℕ}

inductive Tree (K : Type) [Field K] [Fintype K] (b : ℕ) : ℕ → Type
  | leaf (v : Register K b) : Tree K b 0
  | node {h : ℕ} (F : Register K b → Register K b → Register K b)
      (ok : LineDegree F) (L R : Tree K b h) : Tree K b (h+1)

def Tree.value : {h : ℕ} → Tree K b h → Register K b
  | _, .leaf v => v
  | _, .node F _ L R => F L.value R.value

def Tree.run : {h : ℕ} → Tree K b h → Registers K b → Registers K b
  | _, .leaf v => fun r => (r.1+v,r.2)
  | _, .node F _ L R => replay F L.run R.run

def Tree.calls : {h : ℕ} → Tree K b h → ℕ
  | _, .leaf _ => 1
  | _, .node _ _ L R => 1 + Fintype.card Kˣ * (L.calls+R.calls+R.calls+L.calls)

def calls (q h : ℕ) := ∑ i ∈ range (h+1), (4*(q-1))^i

theorem call_step (q h : ℕ) : calls q (h+1) = 1+4*(q-1)*calls q h := by
  unfold calls
  rw [sum_range_succ',mul_sum,add_comm]
  simp only [pow_zero,pow_succ']

theorem call_floor (hq : 2*b < q-1) (h : ℕ) : (8*b)^h ≤ calls q h :=
  (Nat.pow_le_pow_left (show 8*b ≤ 4*(q-1) by omega) h).trans
    (single_le_sum (f := fun i => (4*(q-1))^i) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (Nat.lt_succ_self _)))

theorem tree_eval [CharP K 2] (t : Tree K b h) :
    Restores t.run t.value ∧ t.calls = calls (Fintype.card K) h := by
  induction t with
  | leaf v => exact ⟨fun _ _ _ => rfl,by simp [Tree.calls,calls]⟩
  | node F ok L R hl hr =>
    refine ⟨restore_node F ok hl.1 hr.1,?_⟩
    rw [Tree.calls,hl.2,hr.2,Fintype.card_units,call_step]
    ring

theorem calls_eight : calls 8 1 = 29 ∧ calls 8 2 = 813 := by
  simp [calls,sum_range_succ]

/-- The time index counts configurations strictly before the first halt. -/
theorem disjoint_paths {D Q : Type} [Fintype D] [Fintype Q] (step : Q × D → Q × D)
    (halt : Q × D → Prop) (start : D → Q × D) (time : D → ℕ)
    (done : ∀ x, halt (step^[time x] (start x)))
    (first : ∀ x i, i < time x → ¬halt (step^[i] (start x)))
    (restored : ∀ x, (step^[time x] (start x)).2 = x) :
    ∑ x, time x ≤ Fintype.card Q * Fintype.card D := by
  let visit (p : Σ x, Fin (time x)) := step^[p.2.val] (start p.1)
  have inj : Function.Injective visit := by
    rintro ⟨x,i⟩ ⟨y,j⟩ h
    change step^[i.val] (start x) = step^[j.val] (start y) at h
    have last (z : D) (l : Fin (time z)) :
        step^[time z-l.val] (step^[l.val] (start z)) = step^[time z] (start z) := by
      rw [← Function.iterate_add_apply,Nat.sub_add_cancel l.isLt.le]
    have he : time x-i.val = time y-j.val := by
      rcases lt_trichotomy (time x-i.val) (time y-j.val) with a|a|a
      · have g := last x i
        rw [h,← Function.iterate_add_apply] at g
        exact (first y _ (by omega) (g.symm ▸ done x)).elim
      · exact a
      · have g := last y j
        rw [← h,← Function.iterate_add_apply] at g
        exact (first x _ (by omega) (g.symm ▸ done y)).elim
    have g := last x i
    rw [h,he,last y j] at g
    have e : y = x := (restored y).symm.trans ((congrArg Prod.snd g).trans (restored x))
    subst y
    rw [show i = j from Fin.ext (by omega)]
  simpa [Fintype.card_sigma,Fintype.card_prod] using Fintype.card_le_of_injective visit inj

theorem replay_tax (d b q W saving : ℕ) (h : 2*b < q-1)
    (hw : 2^saving < W*(8*b)^d) (l : ℕ) (hl : saving ≤ l) :
    2^l < 2^(l-saving)*W*calls q d := by
  rw [mul_assoc]
  calc
    _ = 2^(l-saving)*2^saving := by rw [← pow_add,Nat.sub_add_cancel hl]
    _ < _ := Nat.mul_lt_mul_of_pos_left (hw.trans_le
      (Nat.mul_le_mul_left W (call_floor h d))) (by positivity)

theorem witness_numbers :
    2^57 < 28^12 ∧ 28^12 < 2^58 ∧ 2^16 < 2^48 ∧
    4096-64+48 = 4080 ∧ 4096 < 4080+57 ∧ 2^64 < 2^48*calls 8 12 := by
  have hh := call_floor (b := 3) (q := 8) (by decide) 12
  refine ⟨by decide,by decide,by decide,rfl,by decide,?_⟩
  exact lt_of_lt_of_le (by decide) (Nat.mul_le_mul_left (2^48) hh)

theorem reverse_wall (s W a : ℕ) (hs : 1 ≤ s) (hw : 1 ≤ W) (ha : 2 ≤ a) :
    s^2 ≤ s^a * W :=
  (Nat.pow_le_pow_right hs ha).trans (Nat.le_mul_of_pos_right _ hw)

theorem space_exponents (c k : ℕ) (h : k < c) : 2*k ≤ c+k ∧ c+k < 2*c := by omega

end RhoFloor.Track82
