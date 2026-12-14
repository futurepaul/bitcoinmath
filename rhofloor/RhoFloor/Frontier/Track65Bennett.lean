module
public import RhoFloor.Frontier.Track65Dirty

@[expose] public section
namespace RhoFloor.Track65
open Track59
noncomputable section
variable {W : Type} [DecidableEq W]

lemma logic_append (a b : List (LogicGate W)) (x : W → Bit) :
    runLogic (a++b) x = runLogic b (runLogic a x) := by
  induction a generalizing x <;> simp [runLogic, *]

lemma logic_undo (a : List (LogicGate W)) (ha : ∀ g ∈ a, legal g) (x : W → Bit) :
    runLogic a.reverse (runLogic a x) = x := by
  induction a generalizing x with
  | nil => rfl
  | cons g a ih =>
    rw [List.reverse_cons,logic_append,runLogic,runLogic,runLogic,ih (fun j hj => ha j (by simp [hj]))]
    have h := ha g (by simp)
    funext i
    cases g with
    | flip t =>
      by_cases hi : i = t <;> simp [gateEval,hi,add_assoc,CharTwo.add_self_eq_zero]
    | xor t b =>
      change b ≠ t at h
      by_cases hi : i = t <;> simp [gateEval,hi,h,add_assoc,CharTwo.add_self_eq_zero]
    | toffoli t b c =>
      change b ≠ t ∧ c ≠ t at h
      by_cases hi : i = t <;> simp [gateEval,hi,h.1,h.2,add_assoc,CharTwo.add_self_eq_zero]

abbrev Bank := Fin 4 ⊕ Fin 19
def prepare := dirtyList.take 23
def copyOut : List (LogicGate Bank) :=
  [.xor (.inr 15) (.inl 2),
   .xor (.inr 15) (.inr 1),
   .xor (.inr 16) (.inl 0),
   .xor (.inr 16) (.inl 2),
   .xor (.inr 16) (.inl 3),
   .xor (.inr 16) (.inr 2),
   .xor (.inr 16) (.inr 4),
   .xor (.inr 17) (.inl 0),
   .xor (.inr 17) (.inr 1),
   .xor (.inr 17) (.inr 2),
   .xor (.inr 17) (.inr 3),
   .xor (.inr 18) (.inl 1),
   .xor (.inr 18) (.inr 3)]
def exchange : List (LogicGate Bank) :=
  [.xor (.inl 0) (.inr 15),
   .xor (.inr 15) (.inl 0),
   .xor (.inl 0) (.inr 15),
   .xor (.inl 1) (.inr 16),
   .xor (.inr 16) (.inl 1),
   .xor (.inl 1) (.inr 16),
   .xor (.inl 2) (.inr 17),
   .xor (.inr 17) (.inl 2),
   .xor (.inl 2) (.inr 17),
   .xor (.inl 3) (.inr 18),
   .xor (.inr 18) (.inl 3),
   .xor (.inl 3) (.inr 18)]

def banks (x y : Input 4) : Bank → Bit := Sum.elim x
  (fun i => if h : 15 ≤ i.val then y ⟨i.val-15,by omega⟩ else 0)

def half := prepare ++ copyOut ++ prepare.reverse

lemma prepare_valid : ∀ g ∈ prepare, legal g :=
  fun g h => dirtyFive.valid g (List.mem_of_mem_take h)

def copyAt (x y : Input 4) (i : Bank) : Prop :=
  runLogic copyOut (runLogic prepare (banks x y)) i =
  runLogic prepare (banks x (y + fiveProducts x)) i

lemma copyGroup0 (x y : Input 4) :
    copyAt x y (.inl 0) ∧ copyAt x y (.inl 1) ∧ copyAt x y (.inl 2) ∧ copyAt x y (.inl 3) := by
  exact ⟨Eq.refl (x 0 : Bit),
    Eq.refl (x 1 : Bit),
    Eq.refl (x 2 : Bit),
    Eq.refl (x 3 : Bit)⟩

lemma copyGroup1 (x y : Input 4) :
    copyAt x y (.inr 0) ∧ copyAt x y (.inr 1) ∧ copyAt x y (.inr 2) ∧ copyAt x y (.inr 3) := by
  let g0 := 0 + (0 + x 0 + x 1) * (x 2)
  let g1 := 0 + (0 + x 1 + g0) * (x 3)
  let g2 := 0 + (0 + x 0 + x 3) * (0 + x 0 + g0)
  let g3 := 0 + (x 0) * (0 + x 2 + g0 + g1 + g2)
  let g4 := 0 + (0 + x 0 + x 2) * (0 + x 0 + g0 + g1 + g3)
  exact ⟨Eq.refl (g0 : Bit),
    Eq.refl (g1 : Bit),
    Eq.refl (g2 : Bit),
    Eq.refl (g3 : Bit)⟩

lemma copyGroup2 (x y : Input 4) :
    copyAt x y (.inr 4) ∧ copyAt x y (.inr 5) ∧ copyAt x y (.inr 6) ∧ copyAt x y (.inr 7) := by
  let g0 := 0 + (0 + x 0 + x 1) * (x 2)
  let g1 := 0 + (0 + x 1 + g0) * (x 3)
  let g2 := 0 + (0 + x 0 + x 3) * (0 + x 0 + g0)
  let g3 := 0 + (x 0) * (0 + x 2 + g0 + g1 + g2)
  let g4 := 0 + (0 + x 0 + x 2) * (0 + x 0 + g0 + g1 + g3)
  exact ⟨Eq.refl (g4 : Bit),
    Eq.refl (0 + x 0 + x 1 : Bit),
    Eq.refl (0 : Bit),
    Eq.refl (0 + x 1 + g0 : Bit)⟩

lemma copyGroup3 (x y : Input 4) :
    copyAt x y (.inr 8) ∧ copyAt x y (.inr 9) ∧ copyAt x y (.inr 10) ∧ copyAt x y (.inr 11) := by
  let g0 := 0 + (0 + x 0 + x 1) * (x 2)
  let g1 := 0 + (0 + x 1 + g0) * (x 3)
  let g2 := 0 + (0 + x 0 + x 3) * (0 + x 0 + g0)
  let g3 := 0 + (x 0) * (0 + x 2 + g0 + g1 + g2)
  let g4 := 0 + (0 + x 0 + x 2) * (0 + x 0 + g0 + g1 + g3)
  exact ⟨Eq.refl (0 : Bit),
    Eq.refl (0 + x 0 + x 3 : Bit),
    Eq.refl (0 + x 0 + g0 : Bit),
    Eq.refl (0 : Bit)⟩

lemma copyGroup4 (x y : Input 4) :
    copyAt x y (.inr 12) ∧ copyAt x y (.inr 13) ∧ copyAt x y (.inr 14) := by
  let g0 := 0 + (0 + x 0 + x 1) * (x 2)
  let g1 := 0 + (0 + x 1 + g0) * (x 3)
  let g2 := 0 + (0 + x 0 + x 3) * (0 + x 0 + g0)
  let g3 := 0 + (x 0) * (0 + x 2 + g0 + g1 + g2)
  let g4 := 0 + (0 + x 0 + x 2) * (0 + x 0 + g0 + g1 + g3)
  exact ⟨Eq.refl (0 + x 2 + g0 + g1 + g2 : Bit),
    Eq.refl (0 + x 0 + x 2 : Bit),
    Eq.refl (0 + x 0 + g0 + g1 + g3 : Bit)⟩

lemma output0 (x y : Input 4) : copyAt x y (.inr 15) := by
  let g0 := 0 + (0 + x 0 + x 1) * (x 2)
  let g1 := 0 + (0 + x 1 + g0) * (x 3)
  let g2 := 0 + (0 + x 0 + x 3) * (0 + x 0 + g0)
  let g3 := 0 + (x 0) * (0 + x 2 + g0 + g1 + g2)
  let g4 := 0 + (0 + x 0 + x 2) * (0 + x 0 + g0 + g1 + g3)
  change y 0 + x 2 + g1 = y 0 + fiveProducts x 0
  simp [fiveProducts,g0,g1,add_assoc]

lemma output1 (x y : Input 4) : copyAt x y (.inr 16) := by
  let g0 := 0 + (0 + x 0 + x 1) * (x 2)
  let g1 := 0 + (0 + x 1 + g0) * (x 3)
  let g2 := 0 + (0 + x 0 + x 3) * (0 + x 0 + g0)
  let g3 := 0 + (x 0) * (0 + x 2 + g0 + g1 + g2)
  let g4 := 0 + (0 + x 0 + x 2) * (0 + x 0 + g0 + g1 + g3)
  change y 1 + x 0 + x 2 + x 3 + g2 + g4 = y 1 + fiveProducts x 1
  simp [fiveProducts,g0,g1,g2,g3,g4,add_assoc]

lemma output2 (x y : Input 4) : copyAt x y (.inr 17) := by
  let g0 := 0 + (0 + x 0 + x 1) * (x 2)
  let g1 := 0 + (0 + x 1 + g0) * (x 3)
  let g2 := 0 + (0 + x 0 + x 3) * (0 + x 0 + g0)
  let g3 := 0 + (x 0) * (0 + x 2 + g0 + g1 + g2)
  let g4 := 0 + (0 + x 0 + x 2) * (0 + x 0 + g0 + g1 + g3)
  change y 2 + x 0 + g1 + g2 + g3 = y 2 + fiveProducts x 2
  simp [fiveProducts,g0,g1,g2,g3,add_assoc]

lemma output3 (x y : Input 4) : copyAt x y (.inr 18) := by
  let g0 := 0 + (0 + x 0 + x 1) * (x 2)
  let g1 := 0 + (0 + x 1 + g0) * (x 3)
  let g2 := 0 + (0 + x 0 + x 3) * (0 + x 0 + g0)
  let g3 := 0 + (x 0) * (0 + x 2 + g0 + g1 + g2)
  let g4 := 0 + (0 + x 0 + x 2) * (0 + x 0 + g0 + g1 + g3)
  change y 3 + x 1 + g3 = y 3 + fiveProducts x 3
  simp [fiveProducts,g0,g1,g2,g3,add_assoc]

lemma copy_eval (x y : Input 4) :
    runLogic copyOut (runLogic prepare (banks x y)) =
    runLogic prepare (banks x (y + fiveProducts x)) := by
  funext i
  rcases i with i|i
  · fin_cases i
    · exact (copyGroup0 x y).1
    · exact (copyGroup0 x y).2.1
    · exact (copyGroup0 x y).2.2.1
    · exact (copyGroup0 x y).2.2.2
  fin_cases i
  · exact (copyGroup1 x y).1
  · exact (copyGroup1 x y).2.1
  · exact (copyGroup1 x y).2.2.1
  · exact (copyGroup1 x y).2.2.2
  · exact (copyGroup2 x y).1
  · exact (copyGroup2 x y).2.1
  · exact (copyGroup2 x y).2.2.1
  · exact (copyGroup2 x y).2.2.2
  · exact (copyGroup3 x y).1
  · exact (copyGroup3 x y).2.1
  · exact (copyGroup3 x y).2.2.1
  · exact (copyGroup3 x y).2.2.2
  · exact (copyGroup4 x y).1
  · exact (copyGroup4 x y).2.1
  · exact (copyGroup4 x y).2.2
  · exact output0 x y
  · exact output1 x y
  · exact output2 x y
  · exact output3 x y

lemma half_eval (x y : Input 4) :
    runLogic half (banks x y) = banks x (y + fiveProducts x) := by
  rw [half,logic_append,logic_append,copy_eval,logic_undo _ prepare_valid]

lemma exchange_eval (x y : Input 4) : runLogic exchange (banks x y) = banks y x := by
  have left (a b : Bit) : a + b + (b + (a + b)) = b := by grind
  have right (a b : Bit) : b + (a + b) = a := by grind
  funext i
  rcases i with i|i
  · fin_cases i
    · exact left (x 0) (y 0)
    · exact left (x 1) (y 1)
    · exact left (x 2) (y 2)
    · exact left (x 3) (y 3)
  fin_cases i <;> try rfl
  · exact right (x 0) (y 0)
  · exact right (x 1) (y 1)
  · exact right (x 2) (y 2)
  · exact right (x 3) (y 3)

def bennett : CleanToffoliCircuit 4 19 := ⟨half ++ exchange ++ half,by
  have h : ∀ g ∈ half, legal g := by
    have hc : ∀ g ∈ copyOut, legal g := by simp [copyOut,legal]
    simp only [half,List.mem_append,List.mem_reverse]
    exact fun g hg => hg.elim (fun e => e.elim (prepare_valid g) (hc g)) (prepare_valid g)
  have he : ∀ g ∈ exchange, legal g := by simp [exchange,legal]
  simp only [List.mem_append]
  exact fun g hg => hg.elim (fun e => e.elim (h g) (he g)) (h g)⟩

theorem gf16_clean_upper : bennett.computesClean fiveProducts ∧ bennett.toffoliCount = 20 := by
  have hz (x : Input 4) : pad 19 x = banks x 0 := by
    funext i; rcases i with i|i
    · rfl
    · simp [pad,banks]
  have hi (x : Input 4) : fiveProducts (fiveProducts x) = x := by
    obtain ⟨b,hb⟩ := gf16_dirty_clean.1
    rw [← hb]; simp only [fieldFunc,LinearEquiv.symm_apply_apply,inv_inv,LinearEquiv.apply_symm_apply]
  refine ⟨fun x => ?_,rfl⟩
  rw [hz,hz,bennett]
  simp only [logic_append,half_eval,zero_add,exchange_eval,hi,double]

end
end RhoFloor.Track65
