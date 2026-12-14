module
public import RhoFloor.Frontier.Track59SlpVsLogAreaF2xF2

@[expose] public section
namespace RhoFloor.Track65
open Track59 FreeGroup List Finset
noncomputable section
variable {n : ℕ}

private theorem occ_mono (z u v : Letters) : occ z u + occ z v ≤ occ z (u ++ v) := by
  induction u with
  | nil => simp [occ]
  | cons c u ih =>
    rw [occ, cons_append, occ]
    have h : z <+: c :: u → z <+: c :: (u ++ v) :=
      fun e => e.trans (prefix_append (c::u) v)
    split_ifs <;> first | omega | grind

private theorem occ_nn (z u : Letters) : 0 ≤ occ z u := by
  induction u with
  | nil => exact le_rfl
  | cons c u ih => rw [occ]; split <;> omega

def front (u : Letters) := (u.head?.map Prod.snd).getD false
def back (u : Letters) := (u.getLast?.map Prod.snd).getD false

private theorem sign_exclusion (u : Letters) : (back (invRev u) && front u) = false := by
  cases u with
  | nil => rfl
  | cons c u => simp [front, back, invRev_cons, show invRev [c] = [(c.1,!c.2)] by rfl]

private theorem sep_a {z u : Letters} (h : Separated (b::b::z) u) :
    Separated (b::b::z) (a::u) := by
  intro v
  simp [occ, h v, a, b]

private theorem sep_b {z u : Letters} (h : Separated (b::b::z) (a::u)) :
    Separated (b::b::z) (b::a::u) := by
  intro v
  rw [cons_append,occ, h v]
  simp [a,b]

private theorem clean_code (z : Letters) (j L : ℕ) : Separated (b::b::z) (b::Track59.code j L) := by
  induction L generalizing j with
  | zero => exact sep_b (sep_a (sep_a (sep_a (fun _ => rfl))))
  | succ L ih =>
    rw [Track59.code]
    split
    · exact sep_b (sep_a (ih _))
    · exact sep_b (sep_a (sep_a (ih _)))

private theorem code_prefix (i j L : ℕ) (hi : i < 2^L) (hj : j < 2^L) (v : Letters) :
    Track59.code i L <+: Track59.code j L ++ v ↔ i = j := by
  induction L generalizing i j with
  | zero =>
    have e : i = j := by simp at hi hj; omega
    subst i; simp
  | succ L ih =>
    rw [pow_succ] at hi hj
    have e := ih (i/2) (j/2) (by omega) (by omega)
    simp only [Track59.code]
    split_ifs <;> simp [a,b,e] <;> omega


def tag (i : Fin n) := bifixWord i.val (Nat.clog 2 n)
def gap (i : Fin n) (u v : Letters) := occ (tag i) (u++v) - occ (tag i) u - occ (tag i) v
def allow (u v : Letters) : ℤ := if back u && front v then 1 else 0

lemma gap_nn (i : Fin n) (u v : Letters) : 0 ≤ gap i u v := by
  unfold gap; have := occ_mono (tag i) u v; omega

lemma gap_sum (u v : Letters) :
    ∑ i : Fin n, gap i u v ≤ allow u v := by
  induction u with
  | nil => simp [gap,occ,allow,back]
  | cons c u ih =>
    by_cases h : ∃ i : Fin n, tag i <+: c :: (u ++ v) ∧ ¬ tag i <+: c :: u
    · obtain ⟨i,⟨⟨r,hr⟩,hne⟩⟩ := h
      obtain ⟨q,e,f⟩ := (append_eq_append_iff.mp
        (show tag i ++ r = (c::u) ++ v from hr)).resolve_left (by
          rintro ⟨s,es,_⟩; exact hne ⟨s,es.symm⟩)
      have hq : q ≠ [] := by rintro rfl; exact hne (by simp [e])
      have hp : Positive (tag i) := (bifixWord_spec _ _).1
      have hb : back (c::u) = true := by
        have hpos := hp _ (show (c::u).getLast (by simp) ∈ tag i by
          rw [e]; exact mem_append_left _ (getLast_mem _))
        simpa [back,getLast?_eq_some_getLast] using hpos
      have hf : front v = true := by
        cases q with
        | nil => contradiction
        | cons d q =>
          have hd := hp d (by simp [e])
          simp [front,f,hd]
      have hv : ∀ j : Fin n, gap j (c::u) v ≤ if j = i then 1 else 0 := by
        intro j
        have ha (p : Fin n) := p.isLt.trans_le (Nat.le_pow_clog (by decide : 1 < 2) n)
        have he : (tag j <+: c :: (u++v)) ↔ j = i := by
          rw [← hr]
          simp [tag,bifixWord,code_prefix _ _ _ (ha j) (ha i),Fin.ext_iff]
        have ht : u ++ v = (tag i).tail ++ r := by simp [e,f]
        have hs : occ (tag j) (u++v) = occ (tag j) r := by
          rw [ht]; exact clean_code _ _ _ _
        have hx : occ (tag j) r ≤ occ (tag j) v := by
          rw [f]; exact (le_add_of_nonneg_left (occ_nn _ _)).trans (occ_mono _ _ _)
        unfold gap
        rw [cons_append,occ,hs,if_congr he rfl rfl]
        have := occ_nn (tag j) (c::u)
        omega
      apply (Finset.sum_le_sum (fun j _ => hv j)).trans
      simp [allow,hb,hf]
    · have e (j : Fin n) : gap j (c::u) v = gap j u v := by
        have he : tag j <+: c :: (u++v) ↔ tag j <+: c::u :=
          ⟨fun e => by_contra fun f => h ⟨j,e,f⟩, fun e => e.trans (prefix_append (c::u) v)⟩
        unfold gap; rw [cons_append,occ,occ,if_congr he rfl rfl]; ring
      simp only [e]
      apply ih.trans
      have hb : back u = true → back (c::u) = true := by cases u <;> simp [back]
      unfold allow
      simp only [Bool.and_eq_true]; split_ifs <;> grind

lemma seam_budget (u t v : Letters) :
    allow u v + allow (invRev v) (invRev u) + allow u t +
    allow (invRev t) (invRev u) + allow (invRev t) v + allow (invRev v) t ≤ 2 := by
  have a := sign_exclusion (invRev u)
  rw [invRev_invRev] at a
  have b := sign_exclusion t
  have c := sign_exclusion v
  unfold allow
  generalize back u = x, front (invRev u) = y, back (invRev t) = z, front t = w,
    back (invRev v) = r, front v = s at *
  revert x y z w r s
  decide

def count (i : Fin n) (x : F₂) : ℤ := brooksCount (tag i) x

theorem l1_defect (x y : F₂) :
    ∑ i : Fin n, |count i (x*y) - count i x - count i y| ≤ 2 := by
  obtain ⟨u,t,v,hx,hy,h⟩ := red_split x y
  have he (i : Fin n) : |count i (x*y) - count i x - count i y| ≤
      gap i u v + gap i (invRev v) (invRev u) + gap i u t +
      gap i (invRev t) (invRev u) + gap i (invRev t) v + gap i (invRev v) t := by
    unfold count brooksCount
    rw [hx,hy,h,invRev_append,invRev_append,invRev_append,invRev_invRev,abs_le]
    have h₁ := gap_nn i u v
    have h₂ := gap_nn i (invRev v) (invRev u)
    have h₃ := gap_nn i u t
    have h₄ := gap_nn i (invRev t) (invRev u)
    have h₅ := gap_nn i (invRev t) v
    have h₆ := gap_nn i (invRev v) t
    unfold gap at *
    constructor <;> linarith
  apply (Finset.sum_le_sum (fun i _ => he i)).trans
  simp only [Finset.sum_add_distrib]
  exact le_trans (by gcongr <;> apply gap_sum) (seam_budget u t v)

lemma count_product (u : List F₂) (v : Fin u.length → Bool) :
    ∑ i : Fin n, |count i (orderedProd u v) -
      ∑ r, count i (u.get r) * (if v r then (1:ℤ) else 0)| ≤ 2*((u.length-1:ℕ):ℤ) := by
  induction u with
  | nil => simp [orderedProd,count,brooksCount,occ,invRev]
  | cons g u ih =>
    cases u with
    | nil => cases h : v 0 <;> simp [orderedProd,h,count,brooksCount,occ,invRev]
    | cons d u =>
      let a := if v 0 then g else 1
      let y := orderedProd (d::u) (Fin.tail v)
      have t := ih (Fin.tail v)
      have s := l1_defect (n := n) a y
      have h := add_le_add s t
      rw [← Finset.sum_add_distrib] at h
      apply le_trans (Finset.sum_le_sum ?_) (h.trans (by simp; omega))
      intro i _
      rw [orderedProd]
      simp only [List.length_cons] at v ⊢
      rw [Fin.sum_univ_succ]
      have e : count i a = count i g * (if v 0 then 1 else 0) := by
        unfold a; split <;> simp [count,brooksCount,occ,invRev]
      have eg (r : Fin (d::u).length) : (g::d::u).get r.succ = (d::u).get r := rfl
      simp only [List.get_cons_zero,eg,← e]
      convert abs_add_le (count i (a*y) - count i a - count i y)
        (count i y - ∑ r, count i ((d::u).get r) * (if Fin.tail v r then (1:ℤ) else 0)) using 2
      unfold a y
      simp only [Fin.tail]
      ring_nf
      rfl

lemma column_rank (A : Matrix (Fin n) (Fin n) ℚ) (M e : ℕ) (h : e < M)
    (ha : ∀ j, ∑ i, |A i j - (if i = j then (M:ℚ) else 0)| ≤ e) : A.rank = n := by
  have hi : Function.Injective A.transpose.mulVecLin := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra hne
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image univ (fun k => |x k|) ⟨j,mem_univ _⟩
    have hp : 0 < |x i| := (abs_pos.mpr hj).trans_le (hi j (mem_univ _))
    have eq : ∑ k, A k i * x k = 0 := congrFun hx i
    have he : |∑ k, (A k i - (if k = i then (M:ℚ) else 0))*x k| ≤ e*|x i| := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply le_trans _ (mul_le_mul_of_nonneg_right (ha i) (abs_nonneg _))
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro k hk
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hi k hk) (abs_nonneg _)
    simp [sub_mul,Finset.sum_sub_distrib,eq,ite_mul,abs_mul] at he
    exact (not_lt_of_ge he) (mul_lt_mul_of_pos_right (by exact_mod_cast h) hp)
  rw [← Matrix.rank_transpose, Matrix.rank, LinearMap.finrank_range_of_inj hi]
  simp

lemma count_places (i j : Fin n) (M : ℕ) : count i (places n M j) = if i = j then M else 0 := by
  have hi (k : Fin n) := k.isLt.trans_le (Nat.le_pow_clog (by decide : 1 < 2) n)
  simp [count,places,tag,brooksCount_orthogonal (hi i) (hi j),Fin.ext_iff]

theorem brooks_sharp (hn : 2 ≤ n) (u : List F₂)
    (h : ∀ j : Fin n, covered u (places n (2*n-3) j)) : n ≤ u.length := by
  choose v hv using h
  let U : Matrix (Fin n) (Fin u.length) ℚ := Matrix.of fun i r => count i (u.get r)
  let V : Matrix (Fin u.length) (Fin n) ℚ := Matrix.of fun r j => if v j r then 1 else 0
  by_contra! he
  have eq := column_rank (U*V) (2*n-3) (2*(u.length-1)) (by omega) (by
    intro j
    have hc := count_product (n := n) u (v j)
    rw [hv] at hc
    simp only [Matrix.mul_apply,U,V,Matrix.of_apply,abs_sub_comm (∑ _, _ : ℚ),count_places] at *
    exact_mod_cast hc)
  have := (Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_card_width U)
  simp [eq] at this
  omega
end
end RhoFloor.Track65
