module

public import RhoFloor.Frontier.Track85Product

@[expose] public section
noncomputable section
namespace RhoFloor.Track85.Bottleneck
open Track71 Track77 Finset

variable {n : ℕ}
abbrev Label (n : ℕ) := Option (Fin n)
abbrev Node (n : ℕ) := Label n ⊕ Label n

def joinable (a b : Label n) := ∀ i, a = some i → b ≠ some i

def adjacent : Node n → Node n → Prop
  | .inl a, .inr b | .inr b, .inl a => joinable a b
  | _,_ => False

def network (n : ℕ) : UGraph (Node n) where
  adj := adjacent
  symm := by rintro (_|_) (_|_) h <;> exact h
  loopless := by rintro (_|_) <;> exact id
  dec := Classical.decRel _

def input (i : Fin n) : Node n := .inl (some i)
def output (i : Fin n) : Node n := .inr (some i)
def edge (a b : Label n) : Sym2 (Node n) := s(Sum.inl a,Sum.inr b)

private theorem edge_eq (a b c d : Label n) :
    edge a b = edge c d ↔ a = c ∧ b = d := by simp [edge]

def tri (i j k : Fin n) := i ≠ j ∧ k ≠ j ∧ k ≠ i

instance (i j k : Fin n) : Decidable (tri i j k) := by unfold tri; infer_instance

def viaNeck (i : Fin n) : UWalk (network n) (input i) (output i) :=
  .cons (v := Sum.inr none) (by simp [network,input,adjacent,joinable])
   (.cons (v := Sum.inl none) (by simp [network,adjacent,joinable])
    (.cons (by simp [network,output,adjacent,joinable]) .nil))

def walk (i j k : Fin n) (h : tri i j k) : UWalk (network n) (input i) (output i) :=
  .cons (v := output j) (by simpa [network,input,output,adjacent,joinable] using h.1.symm)
   (.cons (v := input k) (by simpa [network,input,output,adjacent,joinable] using h.2.1.symm)
    (.cons (by simpa [network,input,output,adjacent,joinable] using h.2.2.symm) .nil))

def paths (i j : Fin n) : Routes (network n) (input i) (output j) :=
  if h : i = j then h ▸ ((1/(n:ℚ),viaNeck i) ::
    (univ : Finset (Fin n × Fin n)).toList.map (fun x =>
      if t : tri i x.1 x.2 then (detour n,walk _ _ _ t) else (0,viaNeck i)))
  else [(sideRate n,.cons (by simpa [network,input,output,adjacent,joinable] using (Ne.symm h)) .nil)]

private theorem list_sum {α V : Type} {G : UGraph V} {u v : V} [DecidableEq V]
    (xs : List α) (p : α → ℚ × UWalk G u v) (e : Sym2 V) :
    mass (xs.map p) = (xs.map fun x => (p x).1).sum ∧
    load e (xs.map p) = (xs.map fun x => (p x).1 * (p x).2.edges.count e).sum := by
  induction xs with
  | nil => simp [mass,load]
  | cons a xs ih => simp [mass,load,ih]

private theorem triangular (i : Fin n) :
    (∑ j, ∑ k, if tri i j k then detour n else 0) =
      ∑ j ∈ univ.erase i, ∑ _k ∈ choices i j, detour n := by
  simp only [choices,← filter_ne',sum_filter]
  apply sum_congr rfl
  intro j _
  by_cases h : j = i
  · simp [h,tri]
  rw [ite_eq_left h]
  exact sum_congr rfl fun k _ => by simp [tri,Ne.symm h,and_comm,ite_and]

theorem amounts (hn : 3 ≤ n) (i j : Fin n) :
    (∀ p ∈ paths i j, 0 ≤ p.1) ∧ mass (paths i j) = sideRate n := by
  obtain ⟨hd,he,_,_,hgt⟩ := undirected hn
  have hs : 0 < sideRate n := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℚ) n) h,
      show (3:ℚ) ≤ n by exact_mod_cast hn]
  by_cases h : i = j
  · subst j
    simp only [paths,↓reduceDIte,mass]
    constructor
    · intro p hp
      rcases List.mem_cons.mp hp with rfl|hp
      · exact by dsimp; positivity
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp
      split <;> simp [hd.le]
    rw [(list_sum _ _ (edge (n := n) none none)).1, Finset.sum_map_toList,
      Fintype.sum_prod_type, ← he i,diagonal,← triangular]
    congr 1
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by split <;> simp_all only
  simp [paths,h,mass,hs.le]

def hit (a b c d : Label n) : ℚ := if c = a ∧ d = b then 1 else 0

def useSide (a b : Label n) (i j : Fin n) : ℚ :=
  if i = j then 0 else sideRate n * hit a b i j

def useNeck (a b : Label n) (i : Fin n) : ℚ :=
  (1/(n:ℚ)) * (hit a b i none + hit a b none none + hit a b none i)

def turn (a b : Label n) (i j k : Fin n) : ℚ :=
  if tri i j k then detour n * hit a b i j else 0

private theorem load_formula (a b : Label n) (i j : Fin n) :
    load (edge a b) (paths i j) = useSide a b i j +
      if j = i then useNeck a b i +
        ∑ x, ∑ y, (turn a b i x y + turn a b y x i + turn a b y i x) else 0 := by
  by_cases h : i = j
  · subst j
    simp only [paths,↓reduceDIte,↓reduceIte,load,useSide,zero_add]
    rw [(list_sum _ _ _).2,Finset.sum_map_toList,Fintype.sum_prod_type]
    congr 1
    · change (1/(n:ℚ)) * (([edge i none,s(Sum.inr none,Sum.inl none),edge none i] :
          List (Sym2 (Node n))).count (edge a b)) = _
      rw [Sym2.eq_swap (a := Sum.inr (none : Label n)) (b := Sum.inl (none : Label n))]
      simp [List.count_cons,edge,useNeck,hit,add_comm,add_left_comm]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    have e : tri y x i ↔ tri i x y := by unfold tri; grind
    have f : tri y i x ↔ tri i x y := by unfold tri; grind
    by_cases t : tri i x y
    · simp only [t,turn,e,f,↓reduceDIte,↓reduceIte]
      change detour n * (([edge i x,s(output x,input y),edge y i] :
        List (Sym2 (Node n))).count (edge a b)) = _
      rw [Sym2.eq_swap (a := output x) (b := input y)]
      simp [List.count_cons,edge,input,output,hit,add_comm,add_left_comm,mul_add]
    simp [turn,e,f,t]
  simp only [paths,h,Ne.symm h,load,useSide,↓reduceDIte,↓reduceIte,add_zero]
  change sideRate n * (([edge i j] : List (Sym2 (Node n))).count (edge a b)) = _
  simp [List.count_cons,edge_eq,hit]

private theorem rotate (f : Fin n → Fin n → Fin n → ℚ) :
    (∑ i, ∑ j, ∑ k, f k j i) = (∑ i, ∑ j, ∑ k, f i j k) ∧
    (∑ i, ∑ j, ∑ k, f k i j) = (∑ i, ∑ j, ∑ k, f i j k) := by
  constructor
  · rw [sum_comm]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  simp_rw [sum_comm (f := fun j k => f k _ j)]
  rw [sum_comm]

private theorem total (a b : Label n) :
    (∑ ij : Fin n × Fin n, load (edge a b) (paths ij.1 ij.2)) =
    (∑ i, ∑ j, useSide a b i j) + ((∑ i, useNeck a b i) +
      3 * (∑ i, ∑ j, ∑ k, turn a b i j k)) := by
  rw [Fintype.sum_prod_type]
  simp only [load_formula,sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte,
    (rotate (turn a b)).1,(rotate (turn a b)).2]
  ring

private theorem side_mass (i j : Fin n) (ne : i ≠ j) :
    (∑ ij : Fin n × Fin n, load (edge (some i) (some j)) (paths ij.1 ij.2)) =
      sideLoad i j := by
  rw [total]
  have a : (∑ u, ∑ v, useSide (some i) (some j) u v) = sideRate n := by
    rw [sum_eq_single_of_mem i (mem_univ _), sum_eq_single_of_mem j (mem_univ _)]
    · simp [useSide,hit,ne]
    · intro v _ h; simp [useSide,hit,h]
    intro u _ h; simp [useSide,hit,h]
  have b : (∑ u, ∑ v, ∑ k, turn (some i) (some j) u v k) = ∑ _k ∈ choices i j, detour n := by
    rw [sum_eq_single_of_mem i (mem_univ _), sum_eq_single_of_mem j (mem_univ _)]
    · simp only [choices,← filter_ne',sum_filter]
      exact sum_congr rfl fun k _ => by simp [turn,tri,ne,hit,and_comm,ite_and]
    · intro v _ h; simp [turn,hit,h]
    intro u _ h; simp [turn,hit,h]
  rw [a,b]
  simp [useNeck,hit,sideLoad]
  ring

private theorem capacity (hn : 3 ≤ n) (a b : Label n) (h : joinable a b) :
    (∑ ij : Fin n × Fin n, load (edge a b) (paths ij.1 ij.2)) ≤ 1 := by
  have he : (1:ℚ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hp : (n:ℚ) ≠ 0 := by linarith
  cases a <;> cases b
  · rw [total]
    simp [useSide,useNeck,hit,turn,hp]
  · rw [total]
    simpa [useSide,useNeck,hit,turn] using (one_div_le_one_div_of_le one_pos he)
  · rw [total]
    simpa [useSide,useNeck,hit,turn] using (one_div_le_one_div_of_le one_pos he)
  rename_i i j
  have ne : i ≠ j := fun e => h i rfl (congrArg some e.symm)
  rw [side_mass i j ne,(undirected hn).2.2.1 i j ne]

theorem flow (hn : 3 ≤ n) :
    Nonempty (MCFlow (network n) (productPairs input output) (sideRate n)) := by
  refine ⟨⟨fun ij => paths ij.1 ij.2,fun ij => (amounts hn _ _).1,
    fun ij => (amounts hn _ _).2,?_⟩⟩
  intro e he
  induction e using Sym2.inductionOn with
  | _ a b =>
    have h := SimpleGraph.mem_edgeFinset.mp he
    cases a <;> cases b
    · exact False.elim h
    · exact capacity hn _ _ h
    · rw [Sym2.eq_swap]; exact capacity hn _ _ h
    exact False.elim h

theorem separation (hn : 3 ≤ n) :
    (∀ x : MatrixBits n, ∀ i j, decode j (encode x (.fan j)) (received x j) i = x i j) ∧
    (∀ r : ℚ, Directed n r → n*r ≤ 1) ∧ Nonempty (Directed n (1/n)) ∧
    Nonempty (MCFlow (network n) (productPairs input output) (sideRate n)) ∧
    (n:ℚ)/2 < n * sideRate n :=
  ⟨recover,fun _ => directed_upper,(directed_exact hn).1,flow hn,(undirected hn).2.2.2.2⟩

theorem column_only {V : Type} [DecidableEq V] {G : UGraph V} {X Y : Fin n → V}
    (P : ProductProtocol G X Y) (j : Fin n) :
    Function.Bijective (fun w i => P.decode i j w) ∧
    ∀ x y : Messages n, (∀ i, x i j = y i j) → P.word x (Y j) = P.word y (Y j) := by
  have h : Function.Surjective (fun w i => P.decode i j w) :=
    fun z => ⟨P.word (fun i _ => z i) (Y j),funext fun i => P.recover _ i j⟩
  have hb := Finite.surjective_iff_bijective.mp h
  refine ⟨hb,fun x y e => hb.1 (funext fun i => ?_)⟩
  exact (P.recover x i j).trans ((e i).trans (P.recover y i j).symm)

end RhoFloor.Track85.Bottleneck
