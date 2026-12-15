module

public import RhoFloor.Frontier.Track74Opening

@[expose] public section

noncomputable section
namespace RhoFloor.Track74
open Finset

/-- Fixed permutation from the seed-60606 control in the probe. -/
def oracle (x : Word) : Word :=
  let p : List Word := [
    43,63,28,37,8,1,62,31,61,29,6,3,9,19,54,11,
    35,47,22,58,21,34,39,10,26,2,13,27,32,12,5,25,
    36,20,0,50,15,44,4,59,40,41,38,55,33,23,46,53,
    42,17,45,14,60,24,48,51,52,7,18,49,16,30,57,56]
  p[x.val]'(x.isLt)

theorem oracle_perm : Function.Bijective oracle := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨?_,rfl⟩
  have h : univ.image oracle = univ := by decide +kernel
  intro y
  obtain ⟨x,_,he⟩ := mem_image.mp (show y ∈ univ.image oracle by rw [h]; simp)
  exact ⟨x,he⟩

def displacement (x : Word) := shift (oracle x) x

theorem displacement_iff (x c : Word) :
    displacement x = c ↔ shift (oracle x) c = x := by
  have h (y z : Word) : shift y (shift y z) = z := by
    simp only [shift,BitVec.ofFin_toFin, ← BitVec.xor_assoc, BitVec.xor_self,BitVec.zero_xor]
  constructor
  · rintro rfl; exact h _ _
  · intro he
    unfold displacement
    exact (congrArg (shift (oracle x)) he).symm.trans (h _ _)

def frequency (c : Word) := (univ.filter fun x => displacement x = c).card

def covered (S : Finset Word) := univ.filter fun x => displacement x ∈ S

theorem oracle_coverage (S : Finset Word) (x : Word) :
    x ∈ covered S ↔ ∃ c ∈ S, shift (oracle x) c = x := by
  simp [covered, ← displacement_iff]

theorem frequency_sum (S : Finset Word) :
    (covered S).card = ∑ c ∈ S, frequency c := by
  have hm : Set.MapsTo displacement ↑(covered S) ↑S :=
    fun _ hx => (mem_filter.mp hx).2
  rw [card_eq_sum_card_fiberwise hm]
  refine sum_congr rfl fun c hc => congrArg Finset.card ?_
  ext x
  simp only [covered,mem_filter,mem_univ,true_and]
  exact and_iff_right_of_imp fun e => e.symm ▸ hc

def best : Finset Word := {4,12,0,62,43,30,56,53,8,27,17,6,34,28,26,7}

theorem oracle_optimum : best.card = 16 ∧ (covered best).card = 40 := by decide +kernel

theorem excess : ∑ c, (frequency c - 2) = 8 := by decide +kernel

/-- Every choice of at most sixteen translations misses at least 3/8.
The search domain is indexed by preimages via the proved permutation. -/
theorem opaque_resistance (S : Finset Word) (h : S.card ≤ 16) :
    (covered S).card ≤ 40 ∧ 3 * 64 ≤ 8 * (64 - (covered S).card) := by
  have he : (covered S).card ≤ 40 := by
    rw [frequency_sum]
    calc
      _ ≤ ∑ c ∈ S, (2 + (frequency c - 2)) := sum_le_sum fun _ _ => by omega
      _ = S.card * 2 + ∑ c ∈ S, (frequency c - 2) := by simp [sum_add_distrib]
      _ ≤ 16 * 2 + ∑ c, (frequency c - 2) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ h) (sum_le_sum_of_subset (subset_univ _))
      _ = 40 := by rw [excess]
  omega

end RhoFloor.Track74
