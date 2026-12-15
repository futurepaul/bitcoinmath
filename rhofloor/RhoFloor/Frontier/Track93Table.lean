module

public import RhoFloor.Frontier.Track93Tiles

@[expose] public section
noncomputable section
namespace RhoFloor.Track93
open Track67 Finset Submodule

variable {n l m d t k r a τ w u count red blue tail : ℕ} {loss b : ℝ}
  {Q : Fin l → Word (Cube l)} {G : Finset (Cube l)}

def Samples (G : Finset (Cube l)) (c : Cube l → ℕ) (u count blue : ℕ)
    (b loss : ℝ) (x : Cube l) :=
  ∃ A : Finset (Fin l), ∃ V : Finset (Cube l), A.card = u ∧ count ≤ V.card ∧
    (∀ i ∈ V, (∑ j ∈ A, if i j = 1 then (1:ℝ) else 0) = (u:ℝ)*b) ∧
    (∀ i ∈ V, ∀ j ∈ V,
      (support (x+i+j)).card = (support x).card + (A.filter (fun h => i h ≠ j h)).card ∧
      (i ≠ j → x+i+j ∉ G)) ∧
    Collision V (saving c x) (blue+1) loss

def Table (Q : Fin l → Word (Cube l)) (G : Finset (Cube l)) (d t w u count blue : ℕ)
    (b loss : ℝ) :=
  (∀ j, Q j ∈ Poly l d) ∧ LocalHit (score Q) t ∧
  (∀ j ≤ l, (univ.filter fun x => score Q x ≤ j).card ≤ 2^(j+t)) ∧
  0 ∉ G ∧ l-score Q 0 ≤ t ∧
  ∀ x ∈ G, (support x).card = w ∧ l-score Q x ≤ t ∧
    Samples G (score Q) u count blue b loss x

def many (e : Order m l tail n) (Q : Fin l → Word (Cube l)) (i : Fin m) (j : Fin l) :=
  Q j ∘ readBlock e i

theorem score_many (e : Order m l tail n) (Q : Fin l → Word (Cube l)) (x : Cube n) :
    cost (many e Q) x = ∑ i, score Q (readBlock e i x) := rfl

theorem score_cap (Q : Fin l → Word (Cube l)) (x : Cube l) : score Q x ≤ l := by
  apply Finset.sup_le
  intro i _
  split
  · exact i.isLt
  exact Nat.zero_le _

theorem tiled_exclusion (cert : Table Q G d t w u count blue b loss)
    (e : Order m l tail n) (length : m*l+tail = n)
    (bsize : (red+blue).choose red * 2^(k+1) < count^m)
    (weight : ((m*w:ℕ) + ((m*u:ℕ):ℝ)*(2*b*(1-b))) * ((red:ℝ)+1) < (red:ℝ)*(a+1:ℕ))
    (budget : ((tail:ℝ)+m*((t:ℝ)+loss))*((blue:ℝ)+1) < (blue:ℝ)*(n-τ:ℕ))
    (x : Cube n) (hx : x ∈ tiles e (fun _ => G)) :
    ∃ V : Finset (Cube n),
      (red+blue).choose red * 2^(k+1) < V.card ∧
      (∀ i ∈ V, ∀ j ∈ V, i ≠ j → x+i+j ∉ tiles e (fun _ => G)) ∧
      SmallAverage V red (a+1) (fun i j => (support (x+i+j)).card) ∧
      SmallAverage V blue (n-τ) (fun i j => n-cost (many e Q) (x+i+j)) := by
  obtain ⟨_,_,_,_,_,good⟩ := cert
  obtain ⟨loc,xt⟩ := tile_mem hx
  have per (i) := good _ (loc i)
  choose A V card large mass pair col using fun i => (per i).2.2
  let W := tiles e V
  have hit (v) (hv : v ∈ W) := (tile_mem hv).1
  refine ⟨W,bsize.trans_le ?_,?_,?_,cost_mean W x (readBlock e) (score Q) tail length V hit
    loss (fun i => (per i).2.1) col budget⟩
  · rw [show W = tiles e V from rfl,tile_size]
    simpa using prod_le_prod (s := univ) (fun i _ => large i)
  · intro i hi j hj ne hm
    apply ne
    apply pieces e
    · intro z
      by_contra h
      have gg := (tile_mem hm).1 z
      rw [map_add,map_add] at gg
      exact (pair z _ (hit i hi z) _ (hit j hj z)).2 h gg
    exact (tile_mem hi).2.trans (tile_mem hj).2.symm
  have pc : (positions e A).card = m*u := by
    simpa [card] using position_sum e A (fun _ => (1:ℕ))
  have xc : (support x).card = m*w := by
    rw [tile_weight e x,xt]
    simp [fun i => (per i).1,show support (0:Cube tail) = ∅ by simp [support]]
  apply weight_mean W x (positions e A) b _ _ (by rwa [pc,xc])
  · intro i hi
    rw [position_sum,pc]
    have eq (z) : (∑ j ∈ A z, if i (e (.inl (z,j))) = 1 then (1:ℝ) else 0) = u*b :=
      mass z _ (hit _ hi z)
    simp_rw [eq]
    simp [mul_assoc]
  intro i hi j hj
  exact positions_weight e A x i j xt (tile_mem hi).2 (tile_mem hj).2
    (fun z => (pair z _ (hit _ hi z) _ (hit _ hj z)).1)

theorem two_words {H : Finset (Cube n)} (hn : 0 < n)
    (hit : ∀ w U, Flat n (k+1) w U → ∃ x ∈ U, x ∈ H) : 2 ≤ H.card := by
  let i : Fin n := ⟨0,hn⟩
  have fix (w : Cube n) : ∃ y, y i = w i ∧ y ∈ H := by
    apply hit w {y | y i = w i}
    exact ⟨[coords id i],by simp,by simpa using aff_mem (coords (id : Cube n → Cube n)) i,
      by simp [coords]⟩
  obtain ⟨x,hx,mx⟩ := fix 0
  obtain ⟨y,hy,my⟩ := fix 1
  have ne : x ≠ y := by rintro rfl; simp [hx] at hy
  exact (show 2 = #{x,y} by simp [ne]).le.trans
    (card_le_card (insert_subset mx (singleton_subset_iff.mpr my)))

theorem tile_data (cert : Table Q G d t w u count blue b loss)
    (length : m*l+tail = n) (hm : 0 < m) (hn : 0 < n)
    (volume : 2^(τ+m*t+tail)*(l+1)^m ≤ G.card^m)
    (bsize : (red+blue).choose red * 2^(k+1) < count^m)
    (cover : k+1+m*t ≤ τ) (far : τ < m*(l-t)) (deg : d*m+a ≤ r) (light : m*w ≤ a)
    (weight : ((m*w:ℕ) + ((m*u:ℕ):ℝ)*(2*b*(1-b))) * ((red:ℝ)+1) < (red:ℝ)*(a+1:ℕ))
    (budget : ((tail:ℝ)+m*((t:ℝ)+loss))*((blue:ℝ)+1) < (blue:ℝ)*(n-τ:ℕ)) :
    BlockData n k r a τ red blue := by
  let e : Order m l tail n := Fintype.equivOfCardEq (by simp [length])
  have hit (w) (U) (flat : Flat n (k+1) w U) : ∃ x ∈ U, cost (many e Q) x ≤ τ := by
    obtain ⟨x,hx,hc⟩ := projection_hit (pieces e) length cert.2.1 flat
    exact ⟨x,hx,hc.trans cover⟩
  have high (x) (small : ∀ i, l-score Q (readBlock e i x) ≤ t) : τ < cost (many e Q) x := by
    apply far.trans_le
    simpa [score_many] using sum_le_sum (s := univ) (fun i _ =>
      show l-t ≤ score Q (readBlock e i x) by have := small i; omega)
  refine ⟨l,m,d,many e Q,tiles e (fun _ => G),
    fun i j => lift_degree e i (cert.1 j),deg,two_words hn (k := k) ?_,?_,hit,?_,?_⟩
  · intro w F h
    obtain ⟨x,hx,le⟩ := hit _ _ h
    exact ⟨x,hx,mem_filter.mpr ⟨mem_univ _,le⟩⟩
  · rw [tile_size,prod_const,card_univ,Fintype.card_fin]
    exact ((block_volume (pieces e) (score_cap Q) cert.2.2.1 τ).trans volume).trans (Nat.le_succ _)
  · refine ⟨0,?_,by simp [support],high _ ?_⟩
    · intro h
      have g := (tile_mem h).1 ⟨0,hm⟩
      rw [map_zero] at g
      exact cert.2.2.2.1 g
    intro i; rw [map_zero]; exact cert.2.2.2.2.1
  intro x hx
  have per (i) := cert.2.2.2.2.2 _ ((tile_mem hx).1 i)
  refine ⟨?_,high x (fun i => (per i).2.1),
    tiled_exclusion cert e length bsize weight budget x hx⟩
  rw [tile_weight e x,(tile_mem hx).2]
  simpa [fun i => (per i).1,show support (0:Cube tail) = ∅ by simp [support]] using light

end RhoFloor.Track93
