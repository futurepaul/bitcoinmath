module

public import RhoFloor.Frontier.Track67Cleanup
public import RhoFloor.Frontier.Track72Batcher

/-! Exact AND debits in the cumulative space model. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track72
open Track67 Submodule
variable {X A I J : Type} {S P Q : Space X} {n m j k b : ℕ}

def Build (S : Space X) (k : ℕ) (H : Space X → Prop) :=
  ∃ P, Program S k P ∧ H P

theorem seqProg (p : Program S j P) (q : Program P k Q) : Program S (j+k) Q := by
  induction q with
  | start => exact p
  | gate _ ha hb ih => exact .gate ih ha hb

theorem Build.bind {H G : Space X → Prop} (h : Build S j H)
    (g : ∀ P, S ≤ P → H P → Build P k G) : Build S (j+k) G := by
  obtain ⟨P,p,hp⟩ := h
  obtain ⟨Q,q,hq⟩ := g P p.le hp
  exact ⟨_,seqProg p q,hq⟩

theorem many (S : Space X) (b k : ℕ) (H : ℕ → Space X → Prop)
    (mono : ∀ i P Q, P ≤ Q → H i P → H i Q)
    (step : ∀ i < b, ∀ P, S ≤ P → Build P k (H i)) :
    Build S (b*k) (fun T => ∀ i < b, H i T) := by
  induction b with
  | zero => rw [zero_mul]; exact ⟨_,.start,by simp⟩
  | succ b ih =>
    rw [Nat.succ_mul]
    apply (ih (fun i hi => step i (by omega))).bind
    intro P hp hh
    obtain ⟨T,p,ht⟩ := step b (by omega) P hp
    refine ⟨_, p, fun i hi => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h
    · exact ht
    exact mono _ _ _ p.le (hh i h)

def Seen (e : A → Word I) (u : X → A) (S : Space X) := ∀ i, (fun x => e (u x) i) ∈ S

theorem Seen.up {e : A → Word I} {u : X → A} (h : Seen e u S) (l : S ≤ P) :
    Seen e u P := fun i => l (h i)

theorem constant (h : 1 ≤ S) (c : B) : (fun _ => c) ∈ S :=
  h (mem_one.mpr ⟨c,rfl⟩)

theorem parallel [Fintype I] (a b : I → Word X) (ha : ∀ i, a i ∈ S) (hb : ∀ i, b i ∈ S) :
    Build S (Fintype.card I) (fun T => ∀ i, a i * b i ∈ T) := by
  classical
  suffices ∀ s : Finset I, Build S s.card (fun T => ∀ i ∈ s, a i * b i ∈ T) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨_,.start, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨P,p,hp⟩ := ih
    rw [Finset.card_insert_of_notMem hi]
    refine ⟨_, .gate p (p.le (ha i)) (p.le (hb i)), fun l hl => ?_⟩
    rcases Finset.mem_insert.mp hl with rfl|h
    · exact new_mem _ _
    exact mem_sup_left (hp _ h)

def code : {n : ℕ} → Cube n → ℕ
  | 0, _ => 0
  | n+1, v => 2 * code (n := n) (fun i => v i.succ) + (v 0).val

theorem code_lt (v : Cube n) : code v < 2^n := by
  induction n with
  | zero => simp [code]
  | succ n ih =>
    rw [code,pow_succ']
    have := ih (fun i => v i.succ)
    have := (v 0).val_lt
    omega

theorem code_inj {u v : Cube n} (h : code u = code v) : u = v := by
  induction n with
  | zero => exact Subsingleton.elim ..
  | succ n ih =>
    rw [code,code] at h
    have := (u 0).val_lt
    have := (v 0).val_lt
    have eq := ih (u := fun i => u i.succ) (v := fun i => v i.succ) (by omega)
    funext i
    refine Fin.cases ?_ (fun j => congrFun eq j) i
    exact ZMod.val_injective 2 (by omega)

def index (n : ℕ) : Cube n ≃ Fin (2^n) :=
  Equiv.ofBijective (fun v => ⟨code v, code_lt v⟩) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨fun _ _ h => code_inj (congrArg Fin.val h), ?_⟩
    simp [Cube, Word, B, ZMod.card])

def flag (p : Prop) [Decidable p] : B := if p then 1 else 0

theorem ripple (a b : B) (p : Prop) [Decidable p] :
    flag p + (a+b)*(a+flag p) = flag (b.val < a.val ∨ b.val = a.val ∧ p) := by
  rcases bit a with rfl|rfl <;> rcases bit b with rfl|rfl <;>
    by_cases h : p <;> simp [flag,h]

theorem compare_seed (u v : X → Cube n) (hu : Seen id u S) (hv : Seen id v S)
    (q : X → Prop) [DecidablePred q] (hq : (fun x => flag (q x)) ∈ S) :
    Build S n (fun T => (fun x => flag (code (v x) < code (u x) ∨
      code (v x) = code (u x) ∧ q x)) ∈ T) := by
  induction n generalizing S q with
  | zero => exact ⟨_,.start,by simpa [code]⟩
  | succ n ih =>
    let a : Word X := fun x => u x 0
    let b : Word X := fun x => v x 0
    let c : Word X := fun x => flag (q x)
    let d (x : X) := (b x).val < (a x).val ∨ (b x).val = (a x).val ∧ q x
    have ha : a ∈ S := hu 0
    have hb : b ∈ S := hv 0
    have hc : c ∈ S := hq
    let _ : DecidablePred d := fun x => inferInstanceAs (Decidable
      ((b x).val < (a x).val ∨ (b x).val = (a x).val ∧ q x))
    let T := plus S ((a+b)*(a+c))
    have p : Program S 1 T := .gate .start (add_mem ha hb) (add_mem ha hc)
    have hd : (fun x => flag (d x)) ∈ T := by
      have eq : (fun x => flag (d x)) = c + (a+b)*(a+c) := by
        funext x
        exact (ripple (a x) (b x) (q x)).symm
      rw [eq]
      exact add_mem (mem_sup_left hc) (new_mem _ _)
    obtain ⟨P,g,h⟩ := ih (fun x i => u x i.succ) (fun x i => v x i.succ)
      (fun i => p.le (hu _)) (fun i => p.le (hv _)) d hd
    have pg := seqProg p g
    rw [Nat.add_comm] at pg
    refine ⟨_,pg, ?_⟩
    convert h using 1
    funext x
    rw [code,code]
    have := (u x 0).val_lt
    have := (v x 0).val_lt
    simp only [flag, d, a, b]
    by_cases hx : q x <;> simp only [hx, and_true, and_false, or_false] <;> split_ifs <;> first | rfl | omega

theorem compare_bits (u v : X → Cube n) (hu : Seen id u S) (hv : Seen id v S) :
    Build S n (fun T => (fun x => flag (code (v x) < code (u x))) ∈ T) := by
  simpa using compare_seed u v hu hv (fun _ => False) (show (0 : Word X) ∈ S from zero_mem _)

theorem swap_bits [Fintype I] (e : A → Word I) (key : A → ℕ) (u v : X → A)
    (h : (fun x => flag (key (v x) < key (u x))) ∈ S)
    (hu : Seen e u S) (hv : Seen e v S) :
    Build S (Fintype.card I) (fun T => Seen e (low key u v) T ∧ Seen e (high key u v) T) := by
  obtain ⟨P,p,hp⟩ := parallel _ _ (fun _ : I => h) (fun i => add_mem (hu i) (hv i))
  refine ⟨_,p,fun i => ?_,fun i => ?_⟩
  · convert add_mem (p.le (hu i)) (hp i) using 1
    funext x
    simp only [low,Pi.add_apply,Pi.mul_apply,flag]
    split <;> simp [← add_assoc]
  · convert add_mem (p.le (hv i)) (hp i) using 1
    funext x
    simp only [high,Pi.add_apply,Pi.mul_apply,flag]
    split <;> simp [add_comm (e (u x) i), ← add_assoc]

end RhoFloor.Track72
