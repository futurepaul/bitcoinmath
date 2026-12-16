module
public import RhoFloor.Frontier.Track106Degree
public import RhoFloor.Frontier.Track107Sparse
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
namespace RhoFloor.Track112
open Finset Track105
open scoped Classical

abbrev Row (n : ℕ) := Fin n → Bool
abbrev Oracle := List Bool → Bool
abbrev Column (X : Type) := X → Bool

def mux (p : Bool × Bool) (z : Bool) := if z then p.2 else p.1

theorem four_responses :
    (univ.image fun p => (mux p false, mux p true)) = (univ : Finset (Bool × Bool)) := by
  simp [mux]

theorem two_responses (B : Bool × Bool → Bool) (H : Bool → Bool → Bool) :
    #(univ.image fun p => (H (B p) false, H (B p) true)) ≤ 2 := by
  have sub : (univ.image fun p => (H (B p) false, H (B p) true)) ⊆
      univ.image (fun b => (H b false, H b true)) := by
    intro v hv
    obtain ⟨p,_,rfl⟩ := mem_image.mp hv
    exact mem_image_of_mem _ (mem_univ (B p))
  exact (card_le_card sub).trans (card_image_le.trans (by simp))

theorem merger_impossible (B : Bool × Bool → Bool) (H : Bool → Bool → Bool) :
    ¬ ∀ p z, H (B p) z = mux p z := by
  intro eq
  have h := two_responses B H
  simp only [eq,four_responses,card_univ,Fintype.card_prod,Fintype.card_bool] at h
  omega

theorem excess_identity {I : Type} [Fintype I] (n b g arity constants : ℕ)
    (fan : I → ℕ) (pruned : ∀ i, 1 ≤ fan i)
    (vertices : Fintype.card I + 1 = n + b + g)
    (pins : (∑ i, fan i) + constants = 2*b + arity) :
    (∑ i, (fan i - 1)) + constants + g + n = (b + arity) + 1 := by
  have h : (∑ i, fan i) = (∑ i, (fan i - 1)) + Fintype.card I := by
    conv => lhs; arg 2; ext i; rw [← Nat.sub_add_cancel (pruned i)]
    rw [sum_add_distrib]; simp
  omega

theorem last_branches (n k L r R g s A : ℕ) (enough : n ≤ L+k)
    (identity : r+g+n=s+1) (price : s ≤ 2*n+A)
    (early : R+(L-k) ≤ r) : R ≤ r-(L-k) ∧ R ≤ A+2*k+1 := by omega

theorem reachable_pins {I : Type} [Fintype I] (k E R : ℕ) (l : I → ℕ)
    (reaches : ∀ i, 1 ≤ l i) (edge : (∑ i, l i)+1 = k+Fintype.card I+E)
    (tail : E ≤ R) (hk : 1 ≤ k) :
    (∑ i, (l i-1)) = k-1+E ∧ #{i | 2 ≤ l i} ≤ k-1+R ∧
      ∑ i ∈ univ.filter (fun i => 2 ≤ l i), l i ≤ 2*(k-1+R) := by
  have h : (∑ i, l i) = (∑ i, (l i-1)) + Fintype.card I := by
    conv => lhs; arg 2; ext i; rw [← Nat.sub_add_cancel (reaches i)]
    rw [sum_add_distrib]; simp
  refine ⟨by omega,?_,?_⟩
  · rw [card_filter]
    apply le_trans _ (show ∑ i, (l i-1) ≤ k-1+R by omega)
    exact sum_le_sum fun i _ => by split <;> omega
  rw [sum_filter]
  apply le_trans _ (show 2 * ∑ i, (l i-1) ≤ 2*(k-1+R) by omega)
  rw [mul_sum]
  exact sum_le_sum fun i _ => by split <;> omega

-- A firing consumes occurrences. A fork is explicit even when both copies
-- feed one gate. Code 16 denotes the unique oracle and 0..15 are binary.
def fire (A : Oracle) (code : Fin 17) (pins : List Bool) : Bool :=
  if code.val = 16 then A pins else
    code.val.testBit ((pins[0]?.getD false).toNat + 2*(pins[1]?.getD false).toNat)

def emit {X : Type} (A : Oracle) (c : Fin 17) (p : List (Column X)) : Column X :=
  fun x => fire A c (p.map (· x))

inductive Run {X : Type} (A : Oracle) (out : Column X) :
    List (Column X) → ℕ → ℕ → Prop where
  | done : Run A out [out] 0 0
  | shuffle {p q r a} : p.Perm q → Run A out q r a → Run A out p r a
  | fork {u p r a} : Run A out (u::u::p) r a → Run A out (u::p) (r+1) a
  | gate {p q r a} (c : Fin 17) (legal : c.val = 16 ∨ p.length = 2) :
      Run A out (emit A c p :: q) r a → Run A out (p ++ q) r (a+p.length)

variable {X Y : Type} {A : Oracle} {out : Column X} {p : List (Column X)} {r a : ℕ}

theorem run_congr (run : Run A out p r a) {x y : X}
    (agree : ∀ f ∈ p, f x = f y) : out x = out y := by
  induction run with
  | done => exact agree _ (by simp)
  | shuffle perm _ ih => exact ih fun f hf => agree f (perm.mem_iff.mpr hf)
  | fork _ ih => exact ih (by simpa using agree)
  | @gate pins q _ _ c _ _ ih =>
    apply ih
    simp only [List.mem_cons,forall_eq_or_imp]
    exact ⟨congrArg (fire A c) (List.map_congr_left fun f hf =>
      agree f (List.mem_append_left _ hf)), fun f hf => agree f (List.mem_append_right _ hf)⟩

theorem run_restrict (run : Run A out p r a) (g : Y → X) :
    Run A (out ∘ g) (p.map (· ∘ g)) r a := by
  induction run with
  | done => exact .done
  | shuffle perm _ ih => exact .shuffle (perm.map _) ih
  | fork _ ih => exact .fork ih
  | @gate pins q _ _ c legal _ ih =>
    have e : emit A c pins ∘ g = emit A c (pins.map (· ∘ g)) := by
      funext x
      simp [emit, Function.comp_def]
    rw [List.map_append,← List.length_map (f := fun f : Column X => f ∘ g) (as := pins)]
    apply Run.gate c (by simpa using legal)
    simpa only [List.map_cons,e] using ih

-- A chain ending at an arbitrary fan-out is contracted separately at every use.
theorem compose_wire (b : Column X) (u : Bool → Bool) (pins : List (Column X))
    (factor : ∀ f ∈ pins, ∃ v : Bool → Bool, f = v ∘ (u ∘ b))
    (A : Oracle) (c : Fin 17) : ∃ v : Bool → Bool, emit A c pins = v ∘ b := by
  choose! v hv using factor
  refine ⟨fun z => fire A c (pins.map fun f => v f (u z)), ?_⟩
  funext x
  exact congrArg (fire A c) (List.map_congr_left fun f hf => congrFun (hv f hf) x)

abbrev MergeCode (n k : ℕ) :=
  (Bool → Bool) × Fin (3*n+1) × Row (3*n) ×
    (Fin (k+1) → Option (Fin (3*n) × Fin k × (Bool → Bool)))

theorem menu_one_count (n k : ℕ) :
    Fintype.card (MergeCode n k) = 4*(3*n+1)*2^(3*n)*(1+12*n*k)^(k+1) := by
  simp only [MergeCode,Row,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,Fintype.card_option]
  rw [show 3*n*(k*2^2)+1 = 1+12*n*k by ring]
  ring

def menuBits (n k H : ℕ) :=
  30*n+8*H+(2*H+1)*(2+Nat.clog 2 (k+H+2))

-- A register file and the reversed operands of the next gate.
abbrev Ref (b : ℕ) := Fin b × (Bool → Bool)
abbrev Store (X : Type) := List (Column X) × List (Column X)
abbrev Tape (b : ℕ) := List (Fin 32) × List (Ref b)

def fetch {b : ℕ} (bank : List (Column X)) (ptr : Ref b) : Column X :=
  ptr.2 ∘ (bank[ptr.1.val]?.getD (fun _ => false))

def cycleStep {b : ℕ} (A : Oracle) (state : Store X × List (Ref b))
    (op : Fin 32) : Store X × List (Ref b) :=
  let ((bank,stack),refs) := state
  if op.val = 31 then state
  else if op.val = 0 then ((bank,(fun _ => false)::stack),refs)
  else if op.val = 1 then ((bank,(fun _ => true)::stack),refs)
  else if op.val = 2 then
    match refs with
    | [] => state
    | ptr::rest => ((bank,fetch bank ptr::stack),rest)
  else ((emit A ⟨(op.val-3)%17,by omega⟩ stack.reverse :: bank,[]),refs)

def execute {b : ℕ} (A : Oracle) (t : Tape b) (s : Store X) :=
  ((t.1.foldl (cycleStep A) (s,t.2)).1).2.head?.getD (fun _ => false)

theorem tape_count (n k H : ℕ) (large : 2 ≤ H) :
    Fintype.card ((Fin (6*n+H+1) → Fin 32) ×
        (Fin (2*H+1) → Ref (k+H+2))) ≤ 2^menuBits n k H := by
  simp only [Ref,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  have h := Nat.le_pow_clog (by decide : 1 < 2) (k+H+2)
  unfold menuBits
  calc
    _ ≤ (2^5 : ℕ)^(6*n+H+1) * (2^2 * 2^Nat.clog 2 (k+H+2))^(2*H+1) := by
      rw [mul_comm (2^2)]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h) _)
    _ ≤ _ := by
      rw [← pow_mul,← pow_add,← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by nlinarith)


def varies (f : Column X) := decide (¬ ∃ b, ∀ x, f x = b)

def held (bank : List (Column X)) (f : Column X) :=
  (∃ b, ∀ x, f x = b) ∨ ∃ g ∈ bank, ∃ u : Bool → Bool, f = u ∘ g

theorem variable_held {bank : List (Column X)} {f : Column X}
    (has : held bank f) (live : varies f) : ∃ g ∈ bank, ∃ u : Bool → Bool, f = u ∘ g :=
  has.resolve_left (of_decide_eq_true live)

theorem unary_fire {bank : List (Column X)} (A : Oracle) (code : Fin 17)
    (has : ∀ f ∈ p, held bank f) (small : p.countP varies ≤ 1) :
    held bank (emit A code p) := by
  by_cases h : ∃ f ∈ p, varies f
  · obtain ⟨f,hf,live⟩ := h
    obtain ⟨g,hg,u,hu⟩ := variable_held (has _ hf) live
    refine Or.inr ⟨g,hg,compose_wire g id p ?_ A code⟩
    intro v hv
    by_cases l : varies v
    · have xs : p.filter varies = [f] := by
        have h₁ : f ∈ p.filter varies := List.mem_filter.mpr ⟨hf,live⟩
        have h₂ : (p.filter varies).length = 1 := by
          rw [← List.countP_eq_length_filter]
          have : 0 < p.countP varies := List.countP_pos_iff.mpr ⟨f,hf,live⟩
          omega
        obtain ⟨y,hy⟩ := List.length_eq_one_iff.mp h₂
        simpa [hy,eq_comm] using h₁
      have eq : v = f := by simpa [xs] using (show v ∈ p.filter varies from List.mem_filter.mpr ⟨hv,l⟩)
      exact ⟨u,eq ▸ hu⟩
    simp only [varies,decide_eq_true_eq,not_not] at l
    obtain ⟨b,hb⟩ := l
    exact ⟨fun _ => b,funext hb⟩
  have no (f) (hf : f ∈ p) : ∃ b, ∀ x, f x = b := by
    by_contra neq
    exact h ⟨f,hf,decide_eq_true neq⟩
  choose! b hb using no
  exact Or.inl ⟨fire A code (p.map b),fun x => congrArg (fire A code)
    (List.map_congr_left fun f hf => hb f hf x)⟩

theorem load_pins {b : ℕ} (A : Oracle) (bank : List (Column X)) (fit : bank.length ≤ b)
    (has : ∀ f ∈ p, held bank f) :
    ∃ t : Tape b, t.1.length = p.length ∧ t.2.length = p.countP varies ∧
      ∀ stack rest, t.1.foldl (cycleStep A) ((bank,stack),t.2 ++ rest) =
        ((bank,p.reverse ++ stack),rest) := by
  induction p with
  | nil => exact ⟨([],[]),by simp⟩
  | cons f p ih =>
    obtain ⟨⟨ops,refs⟩,lo,lr,step⟩ := ih fun g hg => has g (by simp [hg])
    by_cases live : varies f
    · obtain ⟨g,hg,u,hu⟩ := variable_held (has f (by simp)) live
      obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hg
      let ptr : Ref b := (⟨i,by omega⟩,u)
      have read : fetch bank ptr = f := by simp [fetch,ptr,List.getElem?_eq_getElem hi,eq,hu]
      refine ⟨(2::ops,ptr::refs),by simp_all only [List.length_cons],?_,?_⟩
      · simp [live,← lr]
      intro stack rest
      change ops.foldl (cycleStep A) ((bank,fetch bank ptr::stack),refs++rest) = _
      rw [read,step]; simp
    simp only [varies,decide_eq_true_eq,not_not] at live
    obtain ⟨c,hc⟩ := live
    have nf : varies f = false := by simp [varies,show ∃ b, ∀ x, f x = b from ⟨_,hc⟩]
    refine ⟨((if c then 1 else 0)::ops,refs),by simp [lo],by simp [nf,lr],?_⟩
    intro stack rest
    cases c
    · change ops.foldl (cycleStep A) ((bank,(fun _ => false)::stack),refs++rest) = _
      rw [step,← funext hc]; simp
    change ops.foldl (cycleStep A) ((bank,(fun _ => true)::stack),refs++rest) = _
    rw [step,← funext hc]; simp

theorem compressed_run {b : ℕ} (run : Run A out p r a) (bank : List (Column X))
    (has : ∀ f ∈ p, held bank f) (h : ℕ) (fit : bank.length+h ≤ b)
    (budget : p.countP varies+r ≤ h+1) :
    ∃ t : Tape b, t.1.length ≤ a+h+1 ∧ t.2.length ≤ 2*h+1 ∧
      ∀ rest, ((t.1.foldl (cycleStep A) ((bank,[]),t.2 ++ rest)).1).2 = [out] := by
  induction run generalizing bank h with
  | done =>
    obtain ⟨t,o,l,e⟩ := load_pins A bank (by omega : bank.length ≤ b) has
    refine ⟨t,by simp [o],?_,fun rest => by rw [e]; simp⟩
    have := List.countP_le_length (l := [out]) (p := varies)
    simp only [List.length_cons,List.length_nil] at this
    omega
  | shuffle perm _ ih =>
    rw [perm.countP_eq] at budget
    exact ih bank (fun f hf => has f (perm.mem_iff.mpr hf)) h fit budget
  | fork _ ih =>
    apply ih bank (by simpa using has) h fit
    simp only [List.countP_cons] at *
    split_ifs at * <;> omega
  | @gate pins q r a c _ _ ih =>
    rw [List.countP_append] at budget
    have hp := fun f hf => has f (List.mem_append_left q hf)
    have hq := fun f hf => has f (List.mem_append_right pins hf)
    by_cases few : pins.countP varies ≤ 1
    · have ok : ∀ f ∈ emit A c pins :: q, held bank f := by
        simp only [List.mem_cons,forall_eq_or_imp]
        exact ⟨unary_fire A c hp few,hq⟩
      have le : (emit A c pins :: q).countP varies + r ≤ h+1 := by
        rw [List.countP_cons]
        split
        · rename_i live
          have pos : 0 < pins.countP varies := by
            by_contra! bad
            have none : ∀ f ∈ pins, ¬varies f := by
              intro f hf l
              exact (List.countP_pos_iff.mpr ⟨f,hf,l⟩).not_ge bad
            simp only [varies,decide_eq_true_eq,not_not] at none
            choose! u hu using none
            apply (of_decide_eq_true live : ¬ ∃ b, ∀ x, emit A c pins x = b)
            exact ⟨fire A c (pins.map u),fun x => congrArg (fire A c)
              (List.map_congr_left fun f hf => hu f hf x)⟩
          omega
        omega
      obtain ⟨t,o,l,e⟩ := ih bank ok h fit le
      exact ⟨t,by omega,l,e⟩
    let y := emit A c pins
    have ok : ∀ f ∈ y::q, held (y::bank) f := by
      rintro f hf
      rcases List.mem_cons.mp hf with rfl|hf
      · exact Or.inr ⟨_,List.mem_cons_self,id,rfl⟩
      rcases hq f hf with a|⟨g,hg,u,e⟩
      · exact Or.inl a
      exact Or.inr ⟨g,List.mem_cons_of_mem _ hg,u,e⟩
    let h' := h+1-pins.countP varies
    obtain ⟨t,o,l,e⟩ := ih (y::bank) ok h' (by simp only [List.length_cons,h']; omega)
      (by rw [List.countP_cons]; unfold h'; split <;> omega)
    obtain ⟨w,wo,wl,we⟩ := load_pins A bank (by omega : bank.length ≤ b) hp
    let op : Fin 32 := ⟨c.val+3,by omega⟩
    have step (rest : List (Ref b)) :
        cycleStep A ((bank,pins.reverse),rest) op = ((y::bank,[]),rest) := by
      simp [cycleStep,op,Nat.mod_eq_of_lt c.isLt,show c.val+3 ≠ 31 by omega,y]
    refine ⟨(w.1++op::t.1,w.2++t.2),?_,?_,?_⟩
    · simp only [List.length_append,List.length_cons,wo]; unfold h' at o; omega
    · simp only [List.length_append,wl]; unfold h' at l; omega
    intro rest
    simp only [List.foldl_append,List.append_assoc,we,List.append_nil,List.foldl_cons,step,e]

def paddedList {α : Type} (d : α) (xs : List α) (l : ℕ) : Fin l → α :=
  fun i => (xs ++ List.replicate (l-xs.length) d)[i.val]?.getD d

theorem padding_eq {α : Type} (d : α) (xs : List α) (l : ℕ) (le : xs.length ≤ l) :
    List.ofFn (paddedList d xs l) = xs ++ List.replicate (l-xs.length) d := by
  apply List.ext_getElem
  · simp; omega
  intro i h h'
  simp [paddedList,List.getElem?_eq_getElem h']

def inputs (k : ℕ) : List (Column (Row k)) := List.ofFn fun i x => x i

def second (A : Oracle) (n k H : ℕ) :=
  univ.image fun t : (Fin (6*n+H+1) → Fin 32) × (Fin (2*H+1) → Ref (k+H+2)) =>
    execute A (List.ofFn t.1,List.ofFn t.2) (inputs k,[])

theorem tape_member {n k H : ℕ} {f : Column (Row k)} {p : List (Column (Row k))}
    (run : Run A f p r a) (has : ∀ g ∈ p, held (inputs k) g)
    (active : p.countP varies+r ≤ H+1) (rate : a ≤ 6*n) :
    f ∈ second A n k H := by
  obtain ⟨t,op,ref,eq⟩ := compressed_run (b := k+H+2) run (inputs k) has H
    (by simp [inputs]) active
  let z : Ref (k+H+2) := (⟨0,by omega⟩,id)
  refine mem_image.mpr ⟨(paddedList 31 t.1 _,paddedList z t.2 _),mem_univ _,?_⟩
  have nop (s : Store (Row k) × List (Ref (k+H+2))) (l : ℕ) :
      (List.replicate l (31 : Fin 32)).foldl (cycleStep A) s = s := by
    induction l with
    | zero => rfl
    | succ l ih => rw [List.replicate_succ,List.foldl_cons]; exact ih
  simp only [execute,padding_eq _ _ _ (show t.1.length ≤ 6*n+H+1 by omega),
    padding_eq z _ _ ref,List.foldl_append,nop,eq]
  rfl

end RhoFloor.Track112
