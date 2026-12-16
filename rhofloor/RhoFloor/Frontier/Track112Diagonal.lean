module
public import RhoFloor.Frontier.Track112Marks

@[expose] public section
noncomputable section
namespace RhoFloor.Track112
open Finset Track105
open scoped Classical

variable {n k H : ℕ}

def fill (e : Fin k → Fin n) (b : Row n) (x : Row k) : Row n := fun i =>
  if h : ∃ j, e j = i then x h.choose else b i

theorem restore (e : Fin k → Fin n) (b : Row n) (x : Row k) :
    fill e (fill e b x) (b ∘ e) = b := by
  funext i
  unfold fill
  split
  · rename_i h; exact congrArg b h.choose_spec
  rfl

theorem place_tests (T : Finset (Bool × (Fin k → Fin n)))
    (goal : Bool × (Fin k → Fin n) → Signal n) (space : #T*2^k*2^k < 2^n) :
    ∃ (F : Signal n) (used : Finset (Row n)), #used ≤ #T*2^k ∧
      ∀ i ∈ T, ∃ b, ∀ x, fill i.2 b x ∈ used ∧ F (fill i.2 b x) = goal i (fill i.2 b x) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => false,∅,by simp⟩
  | @insert i T hi ih =>
    rw [card_insert_of_notMem hi] at space
    have le : #T*2^k*2^k ≤ (#T+1)*2^k*2^k := by gcongr; omega
    obtain ⟨F,U,size,h⟩ := ih (le.trans_lt space)
    let bad := (U ×ˢ (univ : Finset (Row k))).image (fun p => fill i.2 p.1 p.2)
    have few : #bad < #(univ : Finset (Row n)) := by
      apply lt_of_le_of_lt card_image_le
      simp only [card_product,card_univ,Row,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
      exact (Nat.mul_le_mul_right _ size).trans_lt (le.trans_lt space)
    obtain ⟨b,_,free⟩ := exists_mem_notMem_of_card_lt_card few
    let C := univ.image (fill i.2 b)
    have fresh (z) (hz : z ∈ C) : z ∉ U := by
      obtain ⟨x,_,rfl⟩ := mem_image.mp hz
      intro old
      exact free (mem_image.mpr ⟨(_,b ∘ i.2),mem_product.mpr ⟨old,mem_univ _⟩,restore ..⟩)
    refine ⟨fun z => if z ∈ C then goal i z else F z,U ∪ C,?_,?_⟩
    · rw [card_insert_of_notMem hi,add_mul,one_mul]
      exact (card_union_le ..).trans (Nat.add_le_add size (card_image_le.trans (by simp [Row])))
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact ⟨b,fun x => ⟨mem_union_right _ (mem_image_of_mem _ (mem_univ x)),
        ite_eq_left (mem_image_of_mem _ (mem_univ x))⟩⟩
    obtain ⟨a,ha⟩ := h j hj
    exact ⟨a,fun x => ⟨mem_union_left _ (ha x).1,(ite_eq_right
      (fun xh => fresh _ xh (ha x).1)).trans (ha x).2⟩⟩

theorem missing_test (A : Oracle) (n k H : ℕ) (big : 2 ≤ H)
    (budget : menuBits n k H + 2 < 2^k) :
    ∃ f : Signal k, ∀ g ∈ second A n k H, ∀ u : Bool → Bool, f ≠ u ∘ g := by
  let bad := (second A n k H ×ˢ (univ : Finset (Bool → Bool))).image (fun p => p.2 ∘ p.1)
  have h : #bad < #(univ : Finset (Signal k)) := by
    have le : #(second A n k H) ≤ 2^menuBits n k H :=
      card_image_le.trans (by rw [card_univ]; exact tape_count _ _ _ big)
    apply lt_of_le_of_lt card_image_le
    simp only [card_product,card_univ,Signal,Column,Row,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_bool]
    exact (Nat.mul_le_mul_right _ le).trans_lt (by
      rw [← pow_add]; exact Nat.pow_lt_pow_right (by decide) budget)
  obtain ⟨f,_,ok⟩ := exists_mem_notMem_of_card_lt_card h
  exact ⟨f,fun g hg u e => ok (mem_image.mpr ⟨(g,u),mem_product.mpr ⟨hg,mem_univ _⟩,e.symm⟩)⟩

theorem diagonal_table (A : Oracle) (n k H : ℕ) (hk : 3 ≤ k) (large : 2 ≤ H)
    (space : 2*n^k*2^k*2^k < 2^n) (budget : menuBits n k H+2 < 2^k) :
    ∃ F : Signal n, MuxTests F ∧ HardTests A k H F := by
  obtain ⟨f,hf⟩ := missing_test A n k H large budget
  let a : Fin k := ⟨0,by omega⟩
  let b : Fin k := ⟨1,by omega⟩
  let c : Fin k := ⟨2,by omega⟩
  let goal := fun (i : Bool × (Fin k → Fin n)) (x : Row n) =>
    if i.1 then mux (x (i.2 a),x (i.2 b)) (x (i.2 c)) else f (x ∘ i.2)
  obtain ⟨F,_,_,all⟩ := place_tests univ goal (by simpa using space)
  refine ⟨F,?_,?_⟩
  · intro i j l ij il jl
    let e := fun t : Fin k => if t.val = 0 then i else if t.val = 1 then j else l
    have ea : e a = i := rfl
    have eb : e b = j := rfl
    have ec : e c = l := rfl
    obtain ⟨z,hz⟩ := all (true,e) (mem_univ _)
    let g := fun (p : Bool × Bool) (w : Bool) (t : Fin n) =>
      if t = i then p.1 else if t = j then p.2 else if t = l then w else z t
    have place (p w) : fill e z (g p w ∘ e) = g p w := by
      funext t
      unfold fill
      split
      · rename_i h; exact congrArg (g p w) h.choose_spec
      rename_i h
      exact (by simp [g,show t ≠ i from fun h' => h ⟨a,ea.trans h'.symm⟩,
        show t ≠ j from fun h' => h ⟨b,eb.trans h'.symm⟩,
        show t ≠ l from fun h' => h ⟨c,ec.trans h'.symm⟩])
    refine ⟨g,fun p w => ?_,fun p p' w t ti tj => by simp [g,ti,tj],fun p t tl => by simp [g,tl]⟩
    have h : F (fill e z (g p w ∘ e)) = goal (true,e) (fill e z (g p w ∘ e)) := (hz _).2
    rw [place] at h
    simpa [goal,g,ea,eb,ec,ij.symm,il.symm,jl.symm] using h
  intro S many
  obtain ⟨T,sub,e⟩ := exists_subset_card_eq many
  let iso : Fin k ≃ T := Fintype.equivOfCardEq (by simp [e])
  let j := fun t => (iso t).val
  have inj : Function.Injective j := Subtype.val_injective.comp iso.injective
  obtain ⟨z,hz⟩ := all (false,j) (mem_univ _)
  refine ⟨fill j z,?_,fun y hy u hu => hf y hy u ?_⟩
  · intro i
    by_cases hit : ∃ l, j l = i
    · exact Or.inr ⟨hit.choose_spec ▸ sub (iso hit.choose).property,
        hit.choose,fun x => by simp only [fill,dite_eq_left hit]⟩
    exact Or.inl ⟨z i,fun x => by simp [fill,hit]⟩
  have get (x : Row k) : fill j z x ∘ j = x := by
    funext i
    have h : ∃ l, j l = j i := ⟨i,rfl⟩
    simp only [Function.comp_apply,fill,dite_eq_left h,inj h.choose_spec]
  funext x
  have h : F (fill j z x) = f (fill j z x ∘ j) := (hz x).2
  rw [get] at h
  exact h.symm.trans (congrFun hu x)

def capH (D n k : ℕ) := (D*n + Nat.log 2 n - 1) / Nat.log 2 n + 3*k+2

theorem menu_estimate (D n k H m : ℕ) (hm : m = Nat.log 2 n)
    (large : 40 ≤ m) (d : D ≤ m) (kn : k ≤ 3*m) (gap : 1024*m^2 ≤ n)
    (cap : H = capH D n k) :
    menuBits n k H ≤ (40+4*D)*n := by
  have charge : H*m ≤ D*n+12*m^2 := by
    unfold capH at cap
    rw [← hm] at cap
    have := Nat.div_mul_le_self (D*n+m-1) m
    rw [cap]; nlinarith [Nat.sub_le (D*n+m) 1]
  have fit : k+H+2 ≤ 4*n := by
    have h : H ≤ 2*n := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < m by omega)
      nlinarith
    nlinarith
  have clog : Nat.clog 2 (k+H+2) ≤ m+3 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add,hm]
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    rw [pow_succ] at h
    omega
  unfold menuBits
  apply le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left clog 2)) _)
  nlinarith

theorem log_slack (m : ℕ) (large : 40 ≤ m) : 1024*m^2 ≤ 2^m := by
  induction m,large using Nat.le_induction with
  | base => decide
  | succ m h ih => rw [pow_succ 2]; nlinarith

theorem mixed_diagonal (D n : ℕ) (A : Oracle) (large : 50+5*D ≤ Nat.log 2 n) :
    ∃ F : Signal n, ∀ s, Mixed A F s → 2*n+(D*n)/Nat.log 2 n < s := by
  let m := Nat.log 2 n
  let K := 50+5*D
  let k := Nat.clog 2 (K*n)
  let H := capH D n k
  have pos : n ≠ 0 := by intro h; simp [h] at large
  have big : 40 ≤ m := by unfold m; omega
  have exp : 2^m ≤ n := Nat.pow_log_le_self 2 pos
  have gap := (log_slack m big).trans exp
  have floor : m ≤ n := by nlinarith
  have kl : K*n ≤ 2^k := Nat.le_pow_clog (by decide) _
  have km : k ≤ 3*m := by
    apply Nat.clog_le_of_le_pow
    have h : n ≤ 2^(m+1) := (Nat.lt_pow_succ_log_self (by decide) n).le
    exact (Nat.mul_le_mul ((show K ≤ m from large).trans ((show m ≤ 1024*m^2 by nlinarith).trans (log_slack _ big))) h).trans
      (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
  have kn : k ≤ n := by nlinarith
  have hk : 3 ≤ k := by
    by_contra! h
    have hv : 2^k ≤ 2^2 := Nat.pow_le_pow_right (by decide) (by omega)
    unfold K at kl; nlinarith
  have space : 2*n^k*2^k*2^k < 2^n := by
    have h : n ≤ 2^(m+1) := (Nat.lt_pow_succ_log_self (by decide) n).le
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h k))))
    rw [← pow_mul,← pow_succ',← pow_add,← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by nlinarith)
  have menus := menu_estimate D n k H m rfl big (by unfold m; omega) km gap rfl
  have price : menuBits n k H+2 < 2^k := by unfold K at kl; nlinarith
  obtain ⟨F,muxes,hard⟩ := diagonal_table A n k H hk (Nat.le_add_left 2 _) space price
  refine ⟨F,fun s circuit => mixed_lower muxes hard ?_ kn ?_ circuit⟩
  · exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (by omega))
  unfold H capH
  have e : D*n / m ≤ (D*n + m - 1) / m := Nat.div_le_div_right (by omega)
  change D*n / m + 2*k ≤ (D*n + m - 1) / m + 3*k+2
  omega

theorem eventual_mixed (D : ℕ) (A : Oracle) :
    ∀ᶠ n in Filter.atTop, ∃ F : Signal n, ∀ s, Mixed A F s → 2*n+(D*n)/Nat.log 2 n < s := by
  filter_upwards [Filter.eventually_ge_atTop (2^(50+5*D))] with n hn
  exact mixed_diagonal D n A (Nat.le_log_of_pow_le (by decide) hn)


-- The outside selector and one further outside bit are separate coordinates.
def oneTest {t : ℕ} (f : Cube t → Bit) (z w : Bit) (x : Cube t) :=
  if z = 0 then f x else z + w + ∑ i, x i

theorem parity_mux {t : ℕ} (f : Cube t → Bit) :
    (∀ x w, oneTest f 0 w x = f x) ∧
    (∀ x, ∃ w, oneTest f 0 w x ≠ oneTest f 1 w x) ∧
    (∀ x, oneTest f 1 0 x ≠ oneTest f 1 1 x) ∧
    (∀ i : Fin t, oneTest f 1 0 0 ≠ oneTest f 1 0 (Pi.single i 1)) := by
  have flip (x : Cube t) : oneTest f 1 0 x ≠ oneTest f 1 1 x := by
    simp [oneTest]
  refine ⟨by simp [oneTest],?_,flip,?_⟩
  · intro x
    by_contra! h
    exact flip x (by rw [← h,← h]; simp [oneTest])
  intro i
  simp [oneTest,Pi.single_apply]

theorem parity_charge (n price : ℕ) (pos : 0 < n) :
    n+(n-1) = 2*n-1 ∧ n+(n-1)+3+price = 2*n+price+2 := by omega

end RhoFloor.Track112
