module

public import RhoFloor.Frontier.Track51.AllSExterior
public import RhoFloor.Frontier.Track51.CubicPowerAndMoore5
public import RhoFloor.Frontier.Track51.RimWalls
public import RhoFloor.Frontier.Track51.HyperbolicDim2kSub1
public import RhoFloor.Frontier.Track51.Q5Window6To9
public import RhoFloor.Frontier.Track51.RectBlockInverseCore

/-! # Track 51. Exterior obstructions, hyperbolic covers and matrix sheets -/

@[expose] public section

namespace RhoFloor.Frontier.Track51

open Module Submodule Classical Matrix
open RhoFloor.Frontier.Track20 RhoFloor.Frontier.Track31 RhoFloor.Frontier.Track37
open RhoFloor.Frontier.Track38 RhoFloor.Frontier.Track41 RhoFloor.Frontier.Track43
open RhoFloor.Frontier.Track46

local notation "𝔽" => ZMod 2
local notation "Vec" n:max => (Fin n → 𝔽)
local notation "Xb" n:max => (Fin n → Bool)

theorem track51_master_capstone :
    (∀ {N D s : ℕ}
      (_hs : 1 ≤ s) (_hN : s ≤ N) (_hD : 2 ≤ D)
      (C : MCCircuit N 1) (_hsz : C.mcSize ≤ D + s - 1)
      (_hdeg : (fun x => boolToZ2 (C.eval x 0)) ∈ PolyLe N D),
      ∃ ℓ : Fin (s - 1) → Fin N → ZMod 2,
        LinearIndependent (ZMod 2) ℓ ∧
        let B : F2Fun N := fun x => ∏ i : Fin (s - 1), evalLin (ℓ i) x
        let H : F2Fun N := fun x => boolToZ2 (C.eval x 0)
        (∃ ℓs : Fin N → ZMod 2, ℓs ∉ Submodule.span (ZMod 2) (Set.range ℓ) ∧
          evalLin ℓs * (B * H) ∈ PolyLe N (D + s - 1)) ∨
        (∃ W : Submodule (ZMod 2) (Fin N → ZMod 2),
          (∀ i : Fin (s - 1), ∀ u ∈ W, dotProduct (ℓ i) u = 0) ∧
          N ≤ Module.finrank (ZMod 2) W + (D + s + 1) ∧
          ∀ u : Fin N → Bool, (fun i => boolToZ2 (u i)) ∈ W →
            boolDiff u (B * H) ∈ PolyLe N (D + s - 3))) ∧
    (∀ {N m D s : ℕ}
      (_hs : 1 ≤ s) (_hN : s ≤ N) (_hD : 2 ≤ D) (_hm : 1 ≤ m)
      (func : (Fin N → Bool) → Fin m → Bool)
      (_hdeg : ∀ j : Fin m, (fun x => boolToZ2 (func x j)) ∈ PolyLe N D)
      (_hObstruct : ∀ c : Fin m → ZMod 2, c ≠ 0 →
        ∀ ℓ : Fin (s - 1) → Fin N → ZMod 2, LinearIndependent (ZMod 2) ℓ →
          let B : F2Fun N := fun x => ∏ i : Fin (s - 1), evalLin (ℓ i) x
          let Hc : F2Fun N := fun x => ∑ j : Fin m, c j * boolToZ2 (func x j)
          (∀ ℓs : Fin N → ZMod 2, ℓs ∉ Submodule.span (ZMod 2) (Set.range ℓ) →
            evalLin ℓs * (B * Hc) ∉ PolyLe N (D + s - 1)) ∧
          (∀ W : Submodule (ZMod 2) (Fin N → ZMod 2),
            (∀ i : Fin (s - 1), ∀ u ∈ W, dotProduct (ℓ i) u = 0) →
            N ≤ Module.finrank (ZMod 2) W + (D + s + 1) →
            ∃ u : Fin N → Bool, (fun i => boolToZ2 (u i)) ∈ W ∧
              boolDiff u (B * Hc) ∉ PolyLe N (D + s - 3))),
      (∀ C : MCCircuit N m, C.computes func → D + m + s - 1 ≤ C.mcSize) ∧
      (∀ B : B2Circuit N m, B.computes func → D + m + s - 1 ≤ B.nonlinearGateCount)) ∧
    (∀ {N D : ℕ} {s : ℕ} (_hs : 1 ≤ s) (a : Fin (s-1) → Vec N) (H : F2Fun N)
      (_h : ∀ W : Submodule 𝔽 (Vec N), (∀ i, ∀ u ∈ W, dotProduct (a i) u = 0) →
        N ≤ finrank 𝔽 W + (D+s+1) →
        ∃ u : Xb N, bits u ∈ W ∧ boolDiff u (linProd a * H) ∉ PolyLe N (D+s-3)),
      D+s ≤ N-2 ∧ 2 ≤ N-(D+s) ∧ N-1-(D+(s-1)) = N-(D+s)) ∧
    (∀ {N D : ℕ} (hN : 2 ≤ N) (hD : 2 ≤ D)
      (C : MCCircuit N 1) (hsz : C.mcSize ≤ D + 1)
      (hdeg : (fun x => boolToZ2 (C.eval x 0)) ∈ PolyLe N D),
      let H : F2Fun N := fun x => boolToZ2 (C.eval x 0)
      (∃ ℓ₁ ℓ₂ : Fin N → ZMod 2, LinearIndependent (ZMod 2) ![ℓ₁, ℓ₂] ∧
        evalLin ℓ₁ * evalLin ℓ₂ * H ∈ PolyLe N (D + 1)) ∨
      (∃ W : Submodule (ZMod 2) (Fin N → ZMod 2),
        N ≤ Module.finrank (ZMod 2) W + (D + 4) ∧
        ∀ u : Fin N → Bool, (fun i => boolToZ2 (u i)) ∈ W →
          boolDiff u H ∈ PolyLe N (D - 2))) ∧
    (∀ {N m D : ℕ} (_hN : 2 ≤ N) (_hD : 2 ≤ D) (_hm : 1 ≤ m)
      (f : Xb N → Xb m) (_hd : ∀ j, (fun x => boolToZ2 (f x j)) ∈ PolyLe N D)
      (_ho : ∀ c : Vec m, c ≠ 0 →
        let H : F2Fun N := fun x => ∑ j, c j * boolToZ2 (f x j)
        ¬ blade2 H D ∧ ¬ smallEss H D),
      (∀ C : MCCircuit N m, C.computes f → D+m+1 ≤ C.mcSize) ∧
      (∀ B : B2Circuit N m, B.computes f → D+m+1 ≤ B.nonlinearGateCount)) ∧
    (∀ {n : ℕ} (hn : 7 ≤ n)
      (K : Type*) [Field K] [Fintype K] [Algebra (ZMod 2) K]
      (_hcard : Fintype.card K = 2 ^ n) (b : Basis (Fin n) 𝔽 K),
      let func : Xb n → Xb n := fun x j => z2ToBool (b.repr ((∑ i, boolToZ2 (x i) • b i) ^ 7) j)
      (∀ C : MCCircuit n n, C.computes func → (3 * n - 1) / 2 ≤ C.mcSize) ∧
      (∀ B : B2Circuit n n, B.computes func → (3 * n - 1) / 2 ≤ B.nonlinearGateCount)) ∧
    (∀ {n : ℕ} {K : Type*} [Field K] [Fintype K] [Algebra 𝔽 K] (_hn : 7 ≤ n) (b : Basis (Fin n) 𝔽 K),
      (∀ C : MCCircuit n 1, C.computes (tracePower b) → (n+1)/2 ≤ C.mcSize) ∧
      (∀ B : B2Circuit n 1, B.computes (tracePower b) → (n+1)/2 ≤ B.nonlinearGateCount)) ∧
    (∀ {d : ℕ} {K : Type*} [Field K] [Fintype K] [Algebra 𝔽 K] (hd : 3 ≤ d) (hK : finrank 𝔽 K = 2*d),
      ∃ (e : GaloisField 2 d →ₐ[𝔽] K) (γ : K), γ ≠ 0 ∧
        finrank 𝔽 (LinearMap.range e.toLinearMap) = d ∧
        ∀ x, Algebra.trace 𝔽 K (γ * (e x)^7) = 0) ∧
    (∀ {n : ℕ} (_hn : 11 ≤ n)
      (K : Type*) [Field K] [Fintype K] [Algebra 𝔽 K]
      (_hcard : Fintype.card K = 2 ^ n) (b : Basis (Fin n) 𝔽 K),
      (∀ C : MCCircuit n n, C.computes (moore5HodgeFunc b) → 2 * n - 4 ≤ C.mcSize) ∧
      (∀ B : B2Circuit n n, B.computes (moore5HodgeFunc b) → 2 * n - 4 ≤ B.nonlinearGateCount)) ∧
    (∀ {n : ℕ} {K : Type*} [Field K] [Fintype K] [Algebra 𝔽 K] (_hn : 11 ≤ n) (b : Basis (Fin n) 𝔽 K)
      (L : Dual 𝔽 K) (_hl : L ≠ 0),
      (∀ C : MCCircuit n 1, C.computes (single (mooreANF b L 5)) → n-3 ≤ C.mcSize) ∧
      (∀ B : B2Circuit n 1, B.computes (single (mooreANF b L 5)) → n-3 ≤ B.nonlinearGateCount)) ∧
    (∀ {m : ℕ} (hm : 2 ≤ m) (a : Finset (Fin (5*m)) → 𝔽)
      (hs : ∀ s, a s ≠ 0 → ∀ i ∈ s, ∀ j ∈ s, i.val < m → j.val < m → i = j),
      blade2 (dualANF 5 a) (5*m-5)) ∧
    (∀ {n : ℕ} (hn : 8 ≤ n),
      ¬ blade2 (sparseFive n hn).poly (n-5) ∧ ¬ smallEss (sparseFive n hn).poly (n-5)) ∧
    (∀ (D : ℕ) (_hd : 3 ≤ D),
      (∀ C : MCCircuit (D+5) 1, C.computes (single (s2SingleTarget D)) → D+2 ≤ C.mcSize) ∧
      (∀ B : B2Circuit (D+5) 1, B.computes (single (s2SingleTarget D)) →
        D+2 ≤ B.nonlinearGateCount)) ∧
    (∀ (D r : ℕ) (_hd : 3 ≤ D) (_hr : 1 ≤ r),
      (∀ C : MCCircuit (r*(D+5)) r, C.computes (s2MultiDisjointTarget D r) → D+r+1 ≤ C.mcSize) ∧
      (∀ B : B2Circuit (r*(D+5)) r, B.computes (s2MultiDisjointTarget D r) →
        D+r+1 ≤ B.nonlinearGateCount)) ∧
    (∀ (s : ℕ) (_hs : 1 ≤ s),
      (∃ C : MCCircuit (2*(s+1)) 1, C.mcSize = s+1 ∧
        (fun x => boolToZ2 (C.eval x 0)) = pairSum (s+1)) ∧
      pairSum (s+1) ∈ PolyLe (2*(s+1)) 2 ∧
      (∀ u : Vec (2*(s+1)), boolDiff (asBool u) (pairSum (s+1)) ∈ PolyLe (2*(s+1)) 0 → u = 0) ∧
      ∀ L : Fin s → Vec (2*(s+1)), LinearIndependent 𝔽 L →
        linProd L * pairSum (s+1) ∉ PolyLe (2*(s+1)) (s+1)) ∧
    (hEightCircuit.mcSize = 9 ∧ (fun x => boolToZ2 (hEightCircuit.eval x 0)) = hEight ∧
      hEight ∈ PolyLe 14 8 ∧ hEight ∉ PolyLe 14 7 ∧
      (∀ x : Vec 14, evalLin x * hEight ∈ PolyLe 14 8 → x = 0) ∧
      (∃ W : Submodule 𝔽 (Vec 14), finrank 𝔽 W = 1 ∧
        ∀ x, x ∈ W ↔ boolDiff (asBool x) hEight ∈ PolyLe 14 6) ∧
      LinearIndependent 𝔽 ![hEightLeft,hEightRight] ∧
      evalLin hEightLeft * evalLin hEightRight * hEight ∈ PolyLe 14 9) ∧
    (∀ {b s : ℕ} {ι : Type*}
      (_hb : 2 ≤ b) (_hs2 : 2 ≤ s) (S : Sheets b ι) (_hc : S.covers)
      (_hs : S.I.card = 2 ^ (b - 1) + s),
      (∀ v : HV b, v ∉ hypPerp (S.satSpace s) → S.freq v ≤ 1) ∧
      (∀ v ∈ hypPerp (S.satSpace s), v ∉ S.satSpace s →
        ∀ u ∈ S.satSpace s, S.freq (v + u) = S.freq v)) ∧
    (∀ {s k : ℕ} {ι : Type*} (hk : 2 ≤ k) (hs2 : 2 ≤ s)
      (S : Sheets (2*k+1) ι) (hc : S.covers) (hs : S.I.card = 2^(2*k)+s)
      (hd : finrank 𝔽 (S.satSpace s) = 2*k),
      let r := fun i => finrank 𝔽 ↥(S.W i ⊓ S.satSpace s)
      ∃ (a : Fin 3 → HV (2*k+1)) (f : ι → Fin 3),
        a 2 = a 0 + a 1 ∧ (∀ j, a j ∈ hypPerp (S.satSpace s) ∧ a j ∉ S.satSpace s) ∧
        (∀ j l, j ≠ l → hyperbolicPolar 𝔽 _ (a j) (a l) = 1) ∧
        (∑ j, S.freq (a j)) = s+1 ∧
        ∀ j, S.freq (a j) < s ∧
          (∀ i ∈ S.I, finrank 𝔽 ↥(S.W i ⊓ hypPerp (S.satSpace s)) = r i + 1 ∧
            (f i = j ↔ ∃ v ∈ S.W i, ∃ u ∈ S.satSpace s, v = a j + u)) ∧
          (∑ i ∈ fiberGroup S.I f j, 2^r i) = S.freq (a j) * 2^(2*k) ∧
          ∀ e e' : ℕ, e % 2 ≠ e' % 2 →
            let P := parityGroup S.I r e
            let T := parityGroup S.I r e'
            ∀ i ∈ fiberGroup P f j, (fiberGroup P f j).card + (T.card - (fiberGroup T f j).card) + s ≤
              2^r i * (s + S.freq (a j) - 2) + 2) ∧
    (∀ {k s : ℕ} {ι : Type*}
      (hk : 2 ≤ k) (hs2 : 2 ≤ s) (hs_ub : s ≤ 2 ^ (k - 1) + 1)
      (S : Sheets (2 * k + 1) ι) (_hc : S.covers)
      (_hs : S.I.card = 2 ^ (2 * k) + s),
      Module.finrank (ZMod 2) (S.satSpace s) ≤ 2 * k - 1) ∧
    (∀ {ι : Type*}
      (S : Sheets 5 ι) (_hc : S.covers) (_hM : S.I.card = 19),
      finrank 𝔽 (S.satSpace 3) ≤ 3) ∧
    (∀ {b : ℕ} {ι : Type*} (A : Sheets b ι) (_ho : b % 2 = 1)
      {i j : ι} (_hi : i ∈ A.I) (_hj : j ∈ originSheets A)
      {p : HV b} (_hp : p ∈ affineSheetSet (A.z i) (A.W i)) (_hpj : p ∈ A.W j)
      (_he : side (A.W j) = side (shifted (A.W i) p)),
      2 ≤ ((Finset.univ.filter fun p => p ∈ affineSheetSet (A.z i) (A.W i)).filter fun v => v ∈ A.W j).card) ∧
    (∀ {b s : ℕ} {ι : Type*} (_hb : 2 ≤ b) (_hs2 : 2 ≤ s) (S : Sheets b ι)
      (_hc : S.covers) (_hs : S.I.card = 2^(b-1)+s)
      {i : ι} (_hi : i ∈ S.I) (_hnl : (0 : HV b) ∉ affineSheetSet (S.z i) (S.W i)),
      let A := half (S.z i) (S.W i)
      let H := equator (S.z i) (S.W i)
      A 0 ∪ A 1 = affineSheetSet (S.z i) (S.W i) ∧ Disjoint (A 0) (A 1) ∧
      finrank 𝔽 H = b-1 ∧
      (∀ c, ∃ p ∈ A c, A c = affineSheetSet p H ∧
        (Finset.univ.filter fun v => v ∈ A c).card = 2^(b-1)) ∧
      (∀ c, ∀ p ∈ A c, ∀ q ∈ A c, shifted (S.W i) p = shifted (S.W i) q) ∧
      (∀ p ∈ A 0, ∀ q ∈ A 1, shifted (S.W i) p ⊓ shifted (S.W i) q = H ∧
        hyperbolicPolar 𝔽 _ p q = 1 ∧ hyperbolicQ 𝔽 _ (p+q) = 1 ∧ ell S p + ell S q ≤ s) ∧
      (∀ c, ∀ p ∈ A c, finrank 𝔽 (shifted (S.W i) p) = b ∧
          ∀ v ∈ shifted (S.W i) p, hyperbolicQ 𝔽 _ v = 0) ∧
      (∀ p ∈ A 0, ∀ q ∈ A 1, side (shifted (S.W i) p) ≠ side (shifted (S.W i) q)) ∧
      ∀ α ∈ originSheets S, ¬ ((∃ p ∈ A 0, p ∈ S.W α) ∧ (∃ q ∈ A 1, q ∈ S.W α))) ∧
    (∀ {ι : Type*} (I : Finset ι)
      (z : ι → (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))
      (W : ι → Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)))
      (_hcard : I.card = 19)
      (_hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ (ZMod 2) 5 (z α + w) = 0)
      (_hcov : ∀ p : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2),
        hyperbolicQ (ZMod 2) 5 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)),
      ∀ p : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2), hyperbolicQ (ZMod 2) 5 p = 0 →
        (I.filter fun α => p ∈ affineSheetSet (z α) (W α)).card ≤ 9) ∧
    (∀ {ι : Type*} (A : Sheets 5 ι) (_hc : A.covers) (_hm : A.I.card = 19),
      (∃ p, hyperbolicQ 𝔽 _ p = 0 ∧ 6 ≤ A.count p) ∧ ∀ p, A.count p ≤ 9) ∧
    (∀ {R : Type*} [CommRing R] {r m : ℕ} (h : 2 * r ≤ m) (U V : Sq R r),
      blockInverseUnit h U V * blockInverseUnit h V U = 1) ∧
    (∀ {R : Type*} [CommRing R] {r m : ℕ} (h : 2 * r ≤ m) (U V : Sq R r) (i j : Fin r),
      blockInverseUnit h U V (i.castLE (by omega)) (j.castLE (by omega)) = U i j) ∧
    (∀ {R : Type*} [CommRing R] {r m : ℕ} (h : 2 * r ≤ m) (U V : Sq R r),
      ∃ P : (Sq R m)ˣ, ∀ i j : Fin r,
        P.val (i.castLE (by omega)) (j.castLE (by omega)) = U i j ∧
        P.inv (i.castLE (by omega)) (j.castLE (by omega)) = V i j) ∧
    (∀ {m : ℕ} {K : Type*} [Field K] (hm : 4 ≤ m) (P : (Sq K m)ˣ) (u : Fin m → K),
      let e := Fin.castLE (by omega : 2 ≤ m)
      let A := fun i j : Fin 2 => Matrix.single (e i) (e j) (1 : K)
      let B := fun i j : Fin 2 => if i = 0 ∧ j = 0 then A 0 0 else 0
      ∃ W : Submodule K (Fin m → K), finrank K W ≤ 3 ∧ ∀ i j : Fin 2,
        (B i j * P.val - P.inv * A i j) *ᵥ u ∈ W ∧
        ((B i j)ᵀ * P.val - P.inv * (A i j)ᵀ) *ᵥ u ∈ W) ∧
    (∀ {m : ℕ} {K : Type*} [Field K] (hm : 4 ≤ m) (c : Sq K 2),
      let e := Fin.castLE (by omega : 2 ≤ m)
      let A := fun i j : Fin 2 => Matrix.single (e i) (e j) (1 : K)
      let B := fun i j : Fin 2 => if i = 0 ∧ j = 0 then A 0 0 else 0
      ∃ P : (Sq K m)ˣ, ∀ i j, (A i j * P.inv + B i j * P.val).trace = c i j) ∧
    (∀ {K : Type*} [Field K] (Y : Sq K 4),
      ∃ Q : Sq K 4, IsUnit Q ∧ IsUnit (Y - Q)) ∧
    (∀ {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (_hd : 4 ≤ finrank K V) (y : Fin 4 → V),
      ∃ q : Fin 4 → V, LinearIndependent K q ∧ LinearIndependent K (fun i => y i - q i)) ∧
    (∀ {m : ℕ} (K : Type*) [Field K] (hm : 3 ≤ m),
      let a : Fin m := ⟨m-2, by omega⟩
      let b : Fin m := ⟨m-1, by omega⟩
      let x : Fin m := ⟨0, by omega⟩
      let y : Fin m := ⟨1, by omega⟩
      let z : Fin m := ⟨2, by omega⟩
      let T : Sq K m := diagonal fun i => if i.val < m-2 then 1 else 0
      T.rank = m-2 ∧
      ∃ f : (Sq K m × Sq K m) →ₗ[K] (Fin 4 → K),
        (∀ X Y, f (X,Y) = ![X a x, X a y, X b y, Y a z]) ∧
        Function.Surjective f ∧
        ∀ X Y, f (X,Y) = ![1,0,1,1] → X * Yᵀ ≠ T) :=
  ⟨@mcCircuit_all_s_exterior_dichotomy,
   @mc_and_b2_nl_ge_add_s_of_exterior_obstruction,
   @rimWall51C,
   @mcCircuit_s2_exterior_dichotomy,
   @mc_and_b2_nl_ge_add_one_of_s2_obstruction,
   @gf2_x7_mc_and_b2_nl_ge,
   @gf2_tr_x7_mc_and_b2_nl_ge,
   @gf2_x7_subfield_wall,
   @gf2_moore5_hodge_mc_and_b2_nl_ge,
   @gf2_moore5_single_mc_and_b2_nl_ge,
   @five_partite_blade,
   @sparse_exterior,
   @s2SingleTarget_mc_and_b2_nl_ge,
   @s2MultiDisjointTarget_mc_and_b2_nl_ge,
   @rimWall51A,
   @rimWall51B,
   @f2_odd_cover_vs_coset_rigidity,
   @f2_odd_cover_dim_2k_zero_slack_and_caps,
   @f2_odd_cover_satSpace_finrank_le_2k_sub_1,
   @q5_19_satSpace_finrank_le_3,
   @f2_odd_cover_same_ruling_hits,
   @f2_odd_cover_half_split_bomb,
   @ip_f2_b5_affine19_mult_le_9,
   @ip_f2_b5_affine19_window_6_9,
   @blockInverseUnit_mul_inv,
   @blockInverseUnit_corner,
   @blockInverseUnit_surjective,
   @ab_3plus1_transvection_wall,
   @ab_3plus1_solved,
   @exists_quad_matrix_shift,
   @exists_li_quad_shift_li,
   @matmul_mm_codim4_avoids_rank_m_sub_2⟩

end RhoFloor.Frontier.Track51
