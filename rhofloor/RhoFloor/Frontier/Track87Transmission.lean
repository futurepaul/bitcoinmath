module

public import RhoFloor.Frontier.Track87Causal

@[expose] public section
noncomputable section
namespace RhoFloor.Track87
open Finset
open scoped Classical
variable {V E I M Y J : Type} {G : Pairs V E} {D : Pairs V I} {T : ℕ}
variable [Fintype I] {P : Protocol G D M Y T} {B : ℝ} (H : Information P B)

def history (P : Protocol G D M Y T) (e : E) (t : ℕ) := {u | u < t ∧ P.wire u = e}
def view (S : Set V) (t : ℕ) := H.H {i | D.l i ∈ S} (packets P S t)
def charge (e : E) (t : ℕ) := H.H ∅ (history P e t)

private theorem receiving (S : Set V) (t : ℕ) (hd : P.dst t ∈ S) :
    view H S (t+1) - view H S t ≤ charge H (P.wire t) (t+1) - charge H (P.wire t) t := by
  have sub : history P (P.wire t) t ⊆ packets P S t := by
    rintro u ⟨hu,e⟩
    refine ⟨hu,?_⟩
    have hp := P.physical u
    rw [e] at hp
    rcases hp with ⟨a,b⟩|⟨a,b⟩ <;> rcases P.physical t with ⟨_,c⟩|⟨_,c⟩ <;>
      rw [a,b] <;> rw [c] at hd <;> tauto
  have left : packets P S (t+1) ⊆ packets P S t ∪ history P (P.wire t) (t+1) := by
    rintro u ⟨hu,h⟩
    by_cases e : u = t
    · subst u; exact .inr ⟨hu,rfl⟩
    exact .inl ⟨by omega,h⟩
  have right : history P (P.wire t) t ⊆ packets P S t ∩ history P (P.wire t) (t+1) :=
    fun u hu => ⟨sub hu,hu.1.trans (Nat.lt_succ_self _),hu.2⟩
  suffices h : view H S (t+1) + charge H (P.wire t) t ≤
      view H S t + charge H (P.wire t) (t+1) by linarith
  apply le_trans _ (H.shannon {i | D.l i ∈ S} (packets P S t) ∅ (history P (P.wire t) (t+1)))
  exact add_le_add (info_mono H Set.subset_union_left left) (info_mono H (Set.empty_subset _) right)

private theorem sending (S : Set V) (t : ℕ) (ht : t < T) (hs : P.dst t ∈ S → P.src t ∈ S) :
    view H S (t+1) ≤ view H S t := by
  apply H.dependence
  intro x y a b
  refine ⟨a,?_⟩
  rintro u ⟨hu,h⟩
  by_cases e : u = t
  · subst u
    have hv := h.elim id hs
    exact P.causal t ht x y (fun i hi => a i (show D.l i ∈ S by rwa [hi]))
      (fun j hj he => b j ⟨hj,.inr (he.symm ▸ hv)⟩)
  exact b u ⟨by omega,h⟩

variable [Fintype J] [Fintype E]

omit [Fintype E] in
private theorem packet_step (p : V → J) (t : ℕ) (ht : t < T) :
    (∑ j, view H {v | p v = j} (t+1)) - (∑ j, view H {v | p v = j} t) ≤
      if p (G.l (P.wire t)) ≠ p (G.r (P.wire t)) then
        charge H (P.wire t) (t+1) - charge H (P.wire t) t else 0 := by
  rw [← sum_sub_distrib]
  have eq : p (G.l (P.wire t)) ≠ p (G.r (P.wire t)) ↔ p (P.src t) ≠ p (P.dst t) := by
    rcases P.physical t with ⟨a,b⟩|⟨a,b⟩ <;> simp [a,b,ne_comm]
  rw [if_congr eq rfl rfl]
  by_cases e : p (P.src t) = p (P.dst t)
  · rw [ite_eq_right (not_not.mpr e)]
    exact sum_nonpos fun j _ => sub_nonpos.mpr (sending H _ t ht (fun h => e.trans h))
  rw [ite_eq_left e,← sum_erase_add _ _ (mem_univ (p (P.dst t)))]
  exact add_le_of_nonpos_of_le (sum_nonpos fun j hj => sub_nonpos.mpr
    (sending H _ t ht (fun h => ((mem_erase.mp hj).1 (Eq.symm h)).elim))) (receiving H _ t rfl)

private theorem aggregate (p : V → J) (t : ℕ) (ht : t ≤ T) :
    ∑ j, view H {v | p v = j} t ≤ Fintype.card I * B +
      ∑ e, if p (G.l e) ≠ p (G.r e) then charge H e t else 0 := by
  induction t with
  | zero =>
    have eq (S : Set V) : packets P S 0 = ∅ := by ext; simp [packets]
    have he (e : E) : history P e 0 = ∅ := by ext; simp [history]
    simp only [view,eq,charge,he,H.sources,mass,Set.mem_ofPred_eq,Set.notMem_empty,
      ite_false,sum_const_zero,zero_mul,ite_self,add_zero,← sum_mul]
    rw [sum_comm]
    simp
  | succ t ih =>
    specialize ih (by omega)
    have h := packet_step H p t ht
    have same (e : E) (hne : e ≠ P.wire t) : charge H e (t+1) = charge H e t := by
      have hh : history P e (t+1) = history P e t := by
        ext u; simp only [history,Set.mem_ofPred_eq]
        exact ⟨fun hu => ⟨by have : u ≠ t := by rintro rfl; exact hne hu.2.symm
                             omega,hu.2⟩,fun hu => ⟨by omega,hu.2⟩⟩
      rw [charge,charge,hh]
    have diff :
        (∑ e, if p (G.l e) ≠ p (G.r e) then charge H e (t+1) else 0) -
        (∑ e, if p (G.l e) ≠ p (G.r e) then charge H e t else 0) =
        if p (G.l (P.wire t)) ≠ p (G.r (P.wire t)) then
          charge H (P.wire t) (t+1) - charge H (P.wire t) t else 0 := by
      rw [← sum_sub_distrib,Fintype.sum_eq_single (P.wire t)]
      · split <;> simp
      intro e hne; rw [same e hne,sub_self]
    rw [← diff] at h
    linarith

theorem partition_capacity (p : V → J) :
    ∑ j, entropy H {v | p v = j} ≤ entropy H Set.univ + crossing G p := by
  rw [total_entropy]
  exact (sum_le_sum (fun j _ => info_mono H (Set.empty_subset _) (Set.Subset.refl _))).trans
    ((aggregate H p T le_rfl).trans (add_le_add le_rfl (sum_le_sum fun e _ => by
      split <;> first | exact H.capacity e | exact le_rfl)))


def paid (S : Set V) (t : ℕ) :=
  ∑ e, if G.l e ∈ S ∨ G.r e ∈ S then charge H e t else 0

private theorem increment (S : Set V) (t : ℕ) (ht : t < T) :
    view H S (t+1) - view H S t +
      (if P.src t ∈ S then charge H (P.wire t) (t+1) - charge H (P.wire t) t else 0) ≤
        paid H S (t+1) - paid H S t := by
  rw [paid,paid,← sum_sub_distrib,Fintype.sum_eq_single (P.wire t)]
  · have test : G.l (P.wire t) ∈ S ∨ G.r (P.wire t) ∈ S ↔ P.src t ∈ S ∨ P.dst t ∈ S := by
      rcases P.physical t with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
      exact or_comm
    simp only [test]
    by_cases h : P.src t ∈ S
    · simp only [h,true_or,ite_true,add_le_iff_nonpos_left,sub_nonpos]
      exact sending H S t ht (fun _ => h)
    by_cases d : P.dst t ∈ S
    · simpa only [h,d,false_or,ite_false,ite_true,add_zero] using receiving H S t d
    simp only [h,d,false_or,ite_false,add_zero,sub_self,sub_nonpos]
    exact sending H S t ht (fun x => (d x).elim)
  intro e he
  have eq : history P e (t+1) = history P e t := by
    ext u; simp only [history,Set.mem_ofPred_eq]
    by_cases hu : u = t
    · simp [hu,he.symm]
    rw [show u < t+1 ↔ u < t by omega]
  rw [charge,charge,eq,sub_self]

variable [Fintype V]

/-- Split the entropy deficit among vertices. At intermediate times the
weights may be signed. An outgoing packet increases only its sender's weight. -/
theorem deficit (t : ℕ) (ht : t ≤ T) :
    ∃ w : V → ℝ, (∑ v, w v) = paid H Set.univ t - Fintype.card I * B ∧
      ∀ S, view H S t + (∑ v, if v ∈ S then w v else 0) ≤ paid H S t := by
  induction t with
  | zero =>
    let w (v : V) := -(mass {i | D.l i = v} * B)
    have empty (S) : packets P S 0 = ∅ := by ext; simp [packets]
    have none (S) : paid H S 0 = 0 := by
      have he (e) : history P e 0 = ∅ := by ext; simp [history]
      simp [paid,charge,he,H.sources,mass]
    have eq (S : Set V) : (∑ v, if v ∈ S then w v else 0) = -(mass {i | D.l i ∈ S} * B) := by
      rw [← sum_filter]
      unfold w mass
      rw [sum_neg_distrib,← sum_mul,sum_comm]
      simp
    refine ⟨w,?_,fun S => ?_⟩
    · simpa [none,mass] using eq Set.univ
    rw [view,empty,H.sources,eq,none,add_neg_cancel]
  | succ t ih =>
    obtain ⟨w,hw,h⟩ := ih (by omega)
    let a := charge H (P.wire t) (t+1) - charge H (P.wire t) t
    let w' (v : V) := w v + if P.src t = v then a else 0
    have step (S : Set V) : (∑ v, if v ∈ S then w' v else 0) =
        (∑ v, if v ∈ S then w v else 0) + if P.src t ∈ S then a else 0 := by
      rw [← sum_filter,← sum_filter]
      simp [w',sum_add_distrib]
    refine ⟨w',?_,fun S => ?_⟩
    · have diff : paid H Set.univ (t+1) - paid H Set.univ t = a := by
        simp only [paid,Set.mem_univ,or_self,ite_true,← sum_sub_distrib]
        rw [Fintype.sum_eq_single (P.wire t)]
        intro e he
        have eq : history P e (t+1) = history P e t := by
          ext u; simp only [history,Set.mem_ofPred_eq]
          by_cases hu : u = t
          · simp [hu,he.symm]
          rw [show u < t+1 ↔ u < t by omega]
        rw [charge,charge,eq,sub_self]
      simp only [w',sum_add_distrib,sum_ite_eq,mem_univ,ite_true]
      linarith
    rw [step]
    unfold a
    linarith only [h S,increment H S t ht]

end RhoFloor.Track87
