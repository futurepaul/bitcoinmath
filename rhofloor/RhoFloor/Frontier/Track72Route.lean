module

public import RhoFloor.Frontier.Track72Gates

/-! A pass saves all controls. Later, the same controls transport answers back. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track72
open Track67 Submodule
variable {X A I J : Type} {S P Q : Space X} {n m j k b : ℕ}

def Ready (e : A → Word I) (b : ℕ) (u : Rows X A) (S : Space X) :=
  ∀ i < b, Seen e (u i) S

theorem Ready.up {e : A → Word I} {u : Rows X A} (h : Ready e b u S) (l : S ≤ P) :
    Ready e b u P := fun i hi => (h i hi).up l

def Pass (S : Space X) (j k : ℕ) (H O D : Space X → Prop) :=
  Build S j (fun P => H P ∧ ∀ T, P ≤ T → O T → Build T k D)

def Pair (e : A → Word I) (u v : X → A) (S : Space X) := Seen e u S ∧ Seen e v S

variable {key : A → ℕ} {e : A → Word I} {f : A → Word J} {u v : X → A}

def Test (key : A → ℕ) (u v : X → A) (S : Space X) (j : ℕ) :=
  Build S j (fun P => (fun x => flag (key (v x) < key (u x))) ∈ P)

theorem cas [Fintype I] [Fintype J] (test : Test key u v S j)
    (hu : Seen e u S) (hv : Seen e v S) (f : A → Word J) :
    Pass S (j+Fintype.card I) (Fintype.card J)
      (Pair e (low key u v) (high key u v)) (Pair f (low key u v) (high key u v))
      (Pair f u v) := by
  apply Build.bind test
  intro P hp ctrl
  obtain ⟨Q,g,hq⟩ := swap_bits e key u v ctrl (hu.up hp) (hv.up hp)
  refine ⟨_,g,hq,fun T ht ans => ?_⟩
  obtain ⟨W,w,hw⟩ := parallel _ _ (fun _ : J => ht (g.le ctrl))
    (fun i => add_mem (ans.1 i) (ans.2 i))
  refine ⟨_,w,fun i => ?_,fun i => ?_⟩
  · convert add_mem (w.le (ans.1 i)) (hw i) using 1
    funext x
    simp only [low,high,Pi.add_apply,Pi.mul_apply,flag]
    split <;> simp [← add_assoc]
  · convert add_mem (w.le (ans.2 i)) (hw i) using 1
    funext x
    simp only [low,high,Pi.add_apply,Pi.mul_apply,flag]
    split <;> simp [add_comm (f (v x) i), ← add_assoc]

theorem layer [Fintype I] [Fintype J] (u v : Rows X A)
    (test : ∀ i < b, ∀ P, S ≤ P → Test key (u i) (v i) P j)
    (hu : Ready e b u S) (hv : Ready e b v S) (f : A → Word J) :
    Pass S (b*(j+Fintype.card I)) (b*Fintype.card J)
      (fun P => ∀ i < b, Pair e (low key (u i) (v i)) (high key (u i) (v i)) P)
      (fun P => ∀ i < b, Pair f (low key (u i) (v i)) (high key (u i) (v i)) P)
      (fun P => ∀ i < b, Pair f (u i) (v i) P) := by
  let H := fun i (P : Space X) =>
    Pair e (low key (u i) (v i)) (high key (u i) (v i)) P ∧
    ∀ T, P ≤ T → Pair f (low key (u i) (v i)) (high key (u i) (v i)) T →
      Build T (Fintype.card J) (Pair f (u i) (v i))
  have mono : ∀ i P Q, P ≤ Q → H i P → H i Q := fun _ _ _ h a =>
    ⟨⟨a.1.1.up h,a.1.2.up h⟩,fun _ ht => a.2 _ (h.trans ht)⟩
  obtain ⟨P,p,hp⟩ := many S b (j+Fintype.card I) H mono (fun i hi _ h =>
    cas (test i hi _ h) ((hu i hi).up h) ((hv i hi).up h) f)
  refine ⟨_,p,fun i hi => (hp i hi).1,fun T ht ans => ?_⟩
  apply many T b _ (fun i => Pair f (u i) (v i))
  · exact fun _ _ _ h a => ⟨a.1.up h,a.2.up h⟩
  exact fun i hi _ h => (hp i hi).2 _ (ht.trans h)
    ⟨(ans i hi).1.up h,(ans i hi).2.up h⟩

def Tester (X : Type) (key : A → ℕ) (e : A → Word I) (j : ℕ) :=
  ∀ (u v : X → A) (S : Space X), Seen e u S → Seen e v S → Test key u v S j

variable {a z : Rows X A}

theorem finish_pass [Fintype I] [Fintype J] (test : Tester X key e j) (hb : 0 < b)
    (ha : Ready e b a S) (hz : Ready e b z S) (f : A → Word J) :
    Pass S ((b-1)*(j+Fintype.card I)) ((b-1)*Fintype.card J)
      (Ready e (2*b) (finish key b a z)) (Ready f (2*b) (finish key b a z))
      (fun P => Ready f b a P ∧ Ready f b z P) := by
  have left : Ready e (b-1) z S := fun i hi => hz i (by omega)
  have right : Ready e (b-1) (fun i => a (i+1)) S := fun i hi => ha _ (by omega)
  obtain ⟨P,p,hp,back⟩ := layer _ _ (fun i hi _ h =>
    test _ _ _ ((left i hi).up h) ((right i hi).up h)) left right f
  refine ⟨_,p,?_,fun T ht ans => ?_⟩
  · intro i hi
    unfold finish
    split
    · exact (ha _ hb).up p.le
    split
    · exact (hz _ (by omega)).up p.le
    split
    · exact (hp (i/2) (by omega)).1
    · have h := (hp (i/2-1) (by omega)).2
      simpa only [show i/2-1+1 = i/2 by omega] using h
  have mid (i : ℕ) (hi : i < b-1) :
      Pair f (low key (z i) (a (i+1))) (high key (z i) (a (i+1))) T := by
    constructor
    · have h := ans (2*i+1) (by omega)
      simpa only [finish, ite_eq_right (show 2*i+1 ≠ 0 by omega),
        ite_eq_right (show 2*i+1+1 ≠ 2*b by omega), ite_eq_left (show (2*i+1)%2 = 1 by omega),
        show (2*i+1)/2 = i by omega] using h
    · have h := ans (2*i+2) (by omega)
      simpa only [finish, ite_eq_right (show 2*i+2 ≠ 0 by omega),
        ite_eq_right (show 2*i+2+1 ≠ 2*b by omega), ite_eq_right (show (2*i+2)%2 ≠ 1 by omega),
        show (2*i+2)/2 = i+1 by omega, Nat.add_sub_cancel] using h
  obtain ⟨Q,q,hq⟩ := back T ht mid
  refine ⟨_,q,fun i hi => ?_,fun i hi => ?_⟩
  · cases i with
    | zero => simpa [finish] using (ans 0 (by omega)).up q.le
    | succ i => exact (hq i (by omega)).2
  · by_cases h : i = b-1
    · subst i
      simpa only [finish, ite_eq_right (show 2*b-1 ≠ 0 by omega),
        ite_eq_left (show 2*b-1+1 = 2*b by omega)] using (ans (2*b-1) (by omega)).up q.le
    exact (hq i (by omega)).1

end RhoFloor.Track72
