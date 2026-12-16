module
public import RhoFloor.Frontier.Track107Scale
public import RhoFloor.Frontier.Track107Queries

@[expose] public section
noncomputable section
namespace RhoFloor.Track107
open Finset Module Track104
open scoped Classical

def bill (a s w P H : ℕ) :=
  (3*a+10)*s + 6*w*(P-1) + (2*a+1)*P + Nat.clog 2 H

theorem raw_capacity (a Q g r v w : ℕ) (keep : r ≤ w)
    (large : w+(Q+(3*a+10)-1)/(3*a+10) < g) :
    let c := 3*a+10
    c*(g-r)+6*r+5*v-Q ≥ c ∧ (3*a+4)*r+v+Q ≤ c*g+6*v := by
  intro c
  have pos : 0 < c := by unfold c; omega
  have e : Q+c-1 < (g-r)*c := (Nat.div_lt_iff_lt_mul pos).mp (by unfold c; omega)
  rw [mul_comm,Nat.mul_sub] at e
  have ec : (3*a+4)*r+6*r = c*r := by unfold c; ring
  rw [Nat.mul_sub]
  omega

theorem raw_field (N s g r : ℕ) (hr : r ≤ g) (hg : g ≤ s) :
    r ≤ g ∧ g ≤ s ∧ s < 2^addr N s := by
  have := Nat.le_pow_clog (by decide : 1 < 2) (s+N+2)
  unfold addr; omega

theorem payload_total (a s w P H : ℕ) (birth incoming : Fin P → ℕ)
    (fresh : ∑ i, birth i ≤ s) (live : ∑ i, incoming i ≤ w*(P-1)) :
    (∑ i, (2*a+1 + (3*a+10)*birth i + 6*incoming i)) + Nat.clog 2 H ≤ bill a s w P H := by
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
      ← mul_sum,← mul_sum]
  unfold bill
  rw [mul_comm P, mul_assoc 6 w]
  have := Nat.mul_le_mul_left (3*a+10) fresh
  omega

def override (saved : Bool) (value : Option Bool) := value.getD saved

theorem retained_gate (op : Bool → Bool → Bool) (x y sx sy : Bool) (u v : Option Bool)
    (left : match u with | some b => b = x | none => sx = x)
    (right : match v with | some b => b = y | none => sy = y) :
    op (override sx u) (override sy v) = op x y := by
  cases u <;> cases v <;> simp_all [override]

theorem raw_witness :
    bill 5 14 4 4 1 = 466 ∧ bill 7 80 1 64 1 = 3818 ∧
    bill 8 98 1 32 1 = 4062 ∧
    override true (some false) = false ∧ (3*5+4)*2+3+128 ≤ (3*5+10)*10+6*3 := by decide

variable {σ : Type}

-- The header and incoming state determine the paid width. Retention may depend
-- on the full frame. The order and number of frames are supplied separately.
def framed (h : ℕ) (widthOf : σ → List Bool → ℕ) (nextState : σ → List Bool → σ) :
    List (List Bool) → σ → Prop :=
  List.rec (motive := fun _ => σ → Prop) (fun _ => True)
    (fun x _ prev state => h ≤ x.length ∧ x.length = widthOf state (x.take h) ∧
      prev (nextState state x))

theorem parse_unique (h : ℕ) (widthOf : σ → List Bool → ℕ) (nextState : σ → List Bool → σ)
    (a b : List (List Bool)) (state : σ) (u v : List Bool)
    (ok : framed h widthOf nextState a state) (ok' : framed h widthOf nextState b state)
    (len : a.length = b.length) (eq : a.flatten ++ u = b.flatten ++ v) : a = b := by
  induction a generalizing b state with
  | nil => exact (List.length_eq_zero_iff.mp len.symm).symm
  | cons x xs ih =>
    cases b with
    | nil => simp at len
    | cons y ys =>
      obtain ⟨hx,ex,tx⟩ := ok
      obtain ⟨hy,ey,ty⟩ := ok'
      simp only [List.flatten_cons,List.append_assoc] at eq
      have head := congrArg (List.take h) eq
      rw [List.take_append_of_le_length hx,List.take_append_of_le_length hy] at head
      have size := ex.trans ((congrArg (widthOf state) head).trans ey.symm)
      have same := congrArg (List.take x.length) eq
      rw [List.take_left,size,List.take_left] at same
      subst y
      exact congrArg (List.cons x) (ih ys _ tx ty (by simpa using len) (List.append_cancel_left eq))

theorem fixed_pad (x : List Bool) (D : ℕ) (fit : x.length ≤ D) :
    ∃ t : Tape D, List.ofFn t = x ++ List.replicate (D-x.length) false := by
  generalize e : x ++ List.replicate (D-x.length) false = l
  have len : l.length = D := by rw [← e,List.length_append,List.length_replicate]; omega
  clear e fit
  subst D
  exact ⟨_,List.ofFn_get l⟩

theorem path_count {A : Type} [Fintype A] (h P H D : ℕ)
    (order : A → Fin H) (frames : A → List (List Bool))
    (unique : ∀ x y, order x = order y → frames x = frames y → x = y)
    (init : Fin H → σ) (size : σ → List Bool → ℕ) (nextState : σ → List Bool → σ)
    (valid : ∀ x, framed h size nextState (frames x) (init (order x)))
    (layers : ∀ x, (frames x).length = P) (fit : ∀ x, (frames x).flatten.length ≤ D) :
    Fintype.card A ≤ 2^(D + Nat.clog 2 H) := by
  choose code hc using fun x => fixed_pad _ D (fit x)
  have inj : Function.Injective (fun x => (code x,order x)) := by
    intro x y he
    obtain ⟨e,r⟩ := Prod.mk.inj he
    apply unique _ _ r
    apply parse_unique h size nextState _ _ (init (order x))
      (List.replicate (D-(frames x).flatten.length) false)
      (List.replicate (D-(frames y).flatten.length) false)
      (valid x) (by rw [r]; exact valid y) (by rw [layers,layers])
    rw [← hc,← hc,e]
  apply (Fintype.card_le_of_injective _ inj).trans
  rw [Fintype.card_prod,tape_count,Fintype.card_fin,pow_add]
  exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _)

-- Parallel transitions contribute separately to this backward DP.
def paths (accept : σ → ℕ) : List (σ → List σ) → σ → ℕ :=
  List.rec (motive := fun _ => σ → ℕ) accept
    (fun layer _ prev s => ((layer s).map prev).sum)

theorem dp_split (a b : σ → ℕ) (layers : List (σ → List σ)) (s : σ) :
    paths (fun x => a x+b x) layers s = paths a layers s + paths b layers s := by
  induction layers generalizing s with
  | nil => rfl
  | cons layer rest ih =>
    change ((layer s).map (paths _ rest)).sum = ((layer s).map (paths a rest)).sum +
      ((layer s).map (paths b rest)).sum
    generalize layer s = l
    induction l with
    | nil => simp
    | cons x l h => simp only [List.map_cons,List.sum_cons,h,ih]; omega

theorem smaller_child (count : List Bool → ℕ)
    (split : ∀ p, count (false::p) + count (true::p) = count p)
    (M : ℕ) (p : List Bool) (small : count p < 2^M) :
    ∃ y, y.length = M + p.length ∧ count y = 0 := by
  induction M generalizing p with
  | zero => exact ⟨p,by simp,by simpa using small⟩
  | succ M ih =>
    rw [pow_succ] at small
    have e : ∃ b, count (b::p) < 2^M := by
      by_contra! h
      have := split p
      have := h true
      have := h false
      omega
    obtain ⟨b,h⟩ := e
    obtain ⟨y,len,zero⟩ := ih _ h
    exact ⟨y,by simp only [List.length_cons] at len; omega,zero⟩

theorem limited_singleton (a s w P H M : ℕ) (count : List Bool → ℕ)
    (start : count [] ≤ 2^bill a s w P H)
    (split : ∀ p, count (false::p) + count (true::p) = count p)
    (gap : bill a s w P H < M) (qualifies : List Bool → Prop)
    (sound : ∀ y, y.length = M → qualifies y → 0 < count y) :
    ∃ y, y.length = M ∧ ¬qualifies y := by
  obtain ⟨y,len,zero⟩ := smaller_child count split M []
    (start.trans_lt (Nat.pow_lt_pow_right (by decide) gap))
  exact ⟨y,len,fun h => (sound y len h).ne zero.symm⟩

theorem dp_example :
    paths (fun b : Bool => if b then 1 else 0) [fun _ => [true,false,true]] false = 2 := by
  rfl

end RhoFloor.Track107
