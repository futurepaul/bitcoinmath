module

public import RhoFloor.Frontier.Track89Simplex

@[expose] public section
namespace RhoFloor.Track89

noncomputable section

def relabel (f : ℕ → ℕ) (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => relabel f m k ||| (if m.testBit k then 2^(f k) else 0)

theorem relabel_or (f : ℕ → ℕ) (a b k : ℕ) :
    relabel f (a ||| b) k = relabel f a k ||| relabel f b k := by
  induction k with
  | zero => simp [relabel]
  | succ k ih =>
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [relabel,ih,Nat.testBit_or]
    cases a.testBit k <;> cases b.testBit k <;> simp <;> grind

theorem relabel_pow (f : ℕ → ℕ) (i k : ℕ) :
    relabel f (2^i) k = if i < k then 2^(f i) else 0 := by
  induction k with
  | zero => simp [relabel]
  | succ k ih =>
    simp only [relabel,ih,Nat.testBit_two_pow,decide_eq_true_eq]
    split_ifs <;> simp_all <;> omega

def embedFour (n i : ℕ) := if i < 16 then i%4 + n*(i/4)
  else 4*n + n*((i-16)/4) + (i-16)%4

def moveFour (n i : ℕ) := if i = 0 then 0 else embedFour n (i-1)+1

theorem move_bound (n i : ℕ) (h : 4 ≤ n) (hi : i ≤ 32) :
    moveFour n i ≤ 4*n+n*n := by
  simp only [moveFour,embedFour]
  have hm := Nat.mul_le_mul_left n (show (i-1-16)/4 ≤ 3 by omega)
  split_ifs <;> try omega
  · have := Nat.mul_le_mul_left n (show (i-1)/4 ≤ 3 by omega)
    omega
  · nlinarith [Nat.mod_lt (i-1-16) (by decide : 0 < 4)]

theorem tag_move (n i : ℕ) (hi : i ≤ 32) :
    relabel (embedFour n) (tag i) 32 = tag (moveFour n i) := by
  cases i with
  | zero =>
    have hz (k : ℕ) : relabel (embedFour n) 0 k = 0 := by
      induction k <;> simp_all [relabel]
    simpa [tag,moveFour] using hz 32
  | succ i =>
    simp only [tag,moveFour,Nat.succ_ne_zero,↓reduceIte,Nat.succ_sub_one,pow_succ,
      Nat.mul_div_cancel _ (by decide : 0 < 2)]
    rw [relabel_pow,ite_eq_left (by omega)]


theorem restrict_four (n : ℕ) (hn : 4 ≤ n) (h : passesTwo n) : passesTwo 4 := by
  obtain ⟨E,hr,hp⟩ := h
  let F := fun m => E (relabel (embedFour n) m 32)
  refine ⟨F,⟨?_,?_⟩,?_⟩
  · have := tag_move n 0 (by decide)
    norm_num [moveFour,tag] at this
    simp [F,this,hr.1]
  · intro i j g t hi hj hg ht
    obtain rfl : t = 0 := by omega
    have hu (b a : ℕ) (hb : b < 4) (ha : a < 4) :
        relabel (embedFour n) (tag (1+b+4*a)) 32 = tag (1+b+n*a) := by
      rw [tag_move _ _ (by omega)]
      simp only [moveFour,embedFour]
      rw [ite_eq_right (by omega),ite_eq_left (by omega),
        show (1+b+4*a-1)%4=b by omega,show (1+b+4*a-1)/4=a by omega]
      congr 1
      omega
    have hm : relabel (embedFour n) (tag (1+4*4+4*i+j)) 32 = tag (1+4*n+n*i+j) := by
      rw [tag_move _ _ (by omega)]
      simp only [moveFour,embedFour]
      rw [ite_eq_right (by omega),ite_eq_right (by omega),
        show (1+4*4+4*i+j-1-16)%4=j by omega,show (1+4*4+4*i+j-1-16)/4=i by omega]
      congr 1
      omega
    have hz := tag_move n 0 (by decide)
    rw [show moveFour n 0 = 0 by simp [moveFour]] at hz
    have e := hr.2 i j g 0 (by omega) (by omega) hg (.inl rfl)
    have ha := hu i (g/3) hi (by omega)
    have hb := hu j (2+g/3) hj (by omega)
    simp only [gateRow] at e ⊢
    split_ifs at e ⊢ <;> simp only [ev,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
      F,relabel_or,ha,hb,hm,hz] <;> assumption
  · rintro ⟨c,p⟩ h
    let q := p.map fun x => (moveFour n x.1,x.2)
    have valid (x) (hx : x ∈ p) : x.1 ≤ 32 := of_decide_eq_true (List.all_eq_true.mp h x hx)
    have ok : rootOK n (c,q) := by
      apply List.all_eq_true.mpr
      intro y hy
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      exact decide_eq_true (move_bound n x.1 hn (valid x hx))
    apply le_of_le_of_eq (hp (c,q) ok)
    simp only [ev,squareTerms,q,List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def]
    congr 1
    apply List.flatMap_congr
    intro x hx
    apply List.map_congr_left
    intro y hy
    simp [F,relabel_or,tag_move n _ (valid x hx),tag_move n _ (valid y hy)]

theorem refute_larger (n : ℕ) (hn : 4 ≤ n) : ¬passesTwo n :=
  fun h => no_rank_only.2 (restrict_four n hn h)
