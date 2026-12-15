module

public import Mathlib.Algebra.BigOperators.Fin
public import RhoFloor.Frontier.Track87Labels

@[expose] public section
noncomputable section
namespace RhoFloor.Track87
open Finset
variable {M Y : Type} {T : ℕ} {B : ℝ}
variable {P : Protocol cage farPairs M Y T} (H : Information P B)

def separatesAt (a : ℕ) (i : Fin 28) (v : Fin 14) :=
  a.testBit (14*i.val+v.val)

private theorem full (m a : ℕ)
    (h : ∀ i, separatesAt a i (farPairs.l i) = true ∧ separatesAt a i (farPairs.r i) = false ∧
    ∀ e, m.testBit (cage.l e).val = false → m.testBit (cage.r e).val = false →
      separatesAt a i (cage.l e) = separatesAt a i (cage.r e)) :
    28*B ≤ sym H (cluster m) := by
  have eq : demands cage farPairs (cluster m) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro i
    obtain ⟨l,r,he⟩ := h i
    apply (separated_cut cage _ _ _).mpr
    refine ⟨{v | separatesAt a i v = true},l,by simp [r],fun e x y => ?_⟩
    simp only [cluster,Set.mem_ofPred_eq,Bool.not_eq_true] at x y
    simp only [Set.mem_ofPred_eq,he e x y]
  have u := sym_common H (cluster m) (cluster m)
  simp only [eq,Set.inter_self,Set.union_self] at u
  have hh : mass (Set.univ : Set (Fin 28)) = 28 := by simp [mass]
  rw [hh] at u
  linarith

theorem two_full : 28*B ≤ sym H (cluster 213) ∧ 28*B ≤ sym H (cluster 3935) := by
  exact ⟨full H 213 39404411250792215287703857730498342976571044269374035029498943953246256373191179474274373739121825008869627595341825
    (by decide +kernel),full H 3935 39404411250792216381395973791197447890074068114470320327856969514846773227135080597701728314019847228612636206710785
    (by decide +kernel)⟩

def hit (m : ℕ) (i : Fin 28) := m.testBit (farPairs.l i).val || m.testBit (farPairs.r i).val

private theorem hits (m : ℕ) (i : Fin 28) (h : hit m i = true) :
    i ∈ demands cage farPairs (cluster m) :=
  ends_forced cage _ (farPairs.ne i) (Bool.or_eq_true _ _ |>.mp h)

theorem shared (hB : 0 ≤ B) (a b c : ℕ)
    (hu : ∀ v : Fin 14, c.testBit v.val = (a.testBit v.val || b.testBit v.val))
    (h : (univ.filter (fun i => (hit a i && hit b i) = true)).card = 4) :
    4*B + sym H (cluster c) ≤ sym H (cluster a) + sym H (cluster b) := by
  let S := demands cage farPairs (cluster a) ∩ demands cage farPairs (cluster b)
  have le : (4:ℝ) ≤ mass S := by
    classical
    have hs : univ.filter (fun i => (hit a i && hit b i) = true) ⊆ univ.filter (· ∈ S) := by
      intro i hi
      obtain ⟨e,f⟩ := Bool.and_eq_true _ _ |>.mp (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_univ _,hits _ _ e,hits _ _ f⟩
    have hh := card_le_card hs
    rw [h] at hh
    have a₁ := natCast_card_filter (R := ℝ) (fun i => i ∈ S) univ
    refine le_trans (by exact_mod_cast hh) (a₁.le.trans ?_)
    exact le_of_eq (sum_congr rfl fun i _ => by split_ifs <;> rfl)
  have he : cluster c = cluster a ∪ cluster b := by ext; simp [cluster,hu]
  rw [he,add_comm]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right le hB)).trans (sym_common H _ _)

theorem diamond (a b c d : ℕ)
    (h : ∀ v : Fin 14, a.testBit v.val = (b.testBit v.val && c.testBit v.val) ∧
                         d.testBit v.val = (b.testBit v.val || c.testBit v.val)) :
    sym H (cluster a) + sym H (cluster d) ≤ sym H (cluster b) + sym H (cluster c) := by
  have hi : cluster a = cluster b ∩ cluster c := by ext v; simp [cluster,(h v).1]
  have hu : cluster d = cluster b ∪ cluster c := by ext v; simp [cluster,(h v).2]
  rw [hi,hu,add_comm]
  exact sym_sub H _ _

def groups (v : Fin 14) : Fin 5 :=
  ⟨((151106007253427163201 >>> (5*v.val))%32)%5,by omega⟩

theorem five_blocks :
    sym H (cluster 130) + 4*sym H (cluster 138) ≤ sym H Set.univ + 12 := by
  have h := sym_partition H groups
  have total : crossing cage groups = 12 := by
    have count : (univ.filter fun i => groups (cage.l i) ≠ groups (cage.r i)).card = 12 :=
      by decide +kernel
    refine Eq.trans ?_ ((sum_boole (R := ℝ) (fun i => groups (cage.l i) ≠ groups (cage.r i)) univ).trans ?_)
    · exact sum_congr rfl fun i _ => by split_ifs <;> rfl
    rw [count]
    norm_num
  have block (j : Fin 5) (a : ℕ) (h : ∀ v : Fin 14, groups v = j ↔ a.testBit v.val = true) :
      {v | groups v = j} = cluster a := Set.ext h
  have sum5 (f : Fin 5 → ℝ) : ∑ i, f i = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
    simp [Fin.sum_univ_succ]
  rw [total,sum5,block 0 136 (by decide +kernel),block 1 1281 (by decide +kernel),
    block 2 2066 (by decide +kernel),block 3 4672 (by decide +kernel),
    block 4 8228 (by decide +kernel),label136,label1281,label2066,label4672,label8228] at h
  linarith

theorem singleton_blocks :
    14*sym H (cluster 1) ≤ sym H Set.univ + 21 := by
  have h := sym_partition H id
  have total : crossing cage id = 21 := by simp [crossing,cage.ne]
  have atPoint (i : Fin 14) : sym H {v | id v = i} = sym H (cluster 1) := by
    have eq : {v | id v = i} = cluster (2^i.val) := by
      ext v
      simp [cluster,Nat.testBit_two_pow,Fin.ext_iff,eq_comm]
    rw [eq]
    fin_cases i
    · rfl
    · exact label2 H
    · exact label4 H
    · exact label8 H
    · exact label16 H
    · exact label32 H
    · exact label64 H
    · exact label128 H
    · exact label256 H
    · exact label512 H
    · exact label1024 H
    · exact label2048 H
    · exact label4096 H
    · exact label8192 H
  simp only [atPoint,total,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h
  exact h

end RhoFloor.Track87
