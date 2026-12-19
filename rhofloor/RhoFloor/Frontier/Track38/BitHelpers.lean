module

/-!
# Track 38 — Shared Pure-Kernel Bit/Strip Helper Engine (`BitHelpers`)

100% pure Core Lean 4 (`0` imports). Holds every executable `Nat`-level helper of the
Track 38 `secp256k1` / `P-521` strip machinery — binary `BinTree` certificate scaffolding
(`BinTree.build`, `BinTree.get`, `submaskXorTree`, `combineMaskTree`), the rotation and
prefix/suffix XOR primitives (`rotMod`, `buildA`, `prefXorLoop`, `prefXor12`, `suffXorLoop`,
`suffXor12No0`, `oddMaskRev`, `extractRevTree`), the `ctz`/parity/odd-block utilities
(`ctzLoop`, `par12`, `oddBlockMaskLoop`, `oddBlockMask12`), the forced 2-level zero-parity
`D`-vector recurrence (`evalOddD1`, `evalOddDChunk`, `evalOddDOuter`, `evalOddD12`), the
Euclidean `floorSum` kernel (`fsRaw`), the full strip evaluator (`secpStripFast12`), and the
`BinTree.build` combination lemmas (`build_step`, `build_comb2`, `build_comb4`).

Split out of `SecpCert12A.lean` so that downstream consumers (`StripEngine` and, transitively,
`P521Record1053` / `SecpRecord518`) depend only on these cheap definitions instead of forcing
elaboration of the `4,096` giant `secp256k1` `BinTree` kernel certificates (≈ 20 CPU-minutes).
Every public declaration depends strictly on `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.Frontier.Track38.SecpCert12

def secpP : Nat := Nat.sub (Nat.sub (Nat.shiftLeft 1 256) (Nat.shiftLeft 1 32)) 977

inductive BinTree where
  | leaf (v : Nat) : BinTree
  | node (l r : BinTree) : BinTree
  deriving BEq, DecidableEq

def BinTree.build (f : Nat → Nat) : Nat → Nat → BinTree
  | 0, lo => .leaf (f lo)
  | d + 1, lo => .node (BinTree.build f d lo) (BinTree.build f d (Nat.add lo (Nat.shiftLeft 1 d)))

def BinTree.get : BinTree → Nat → Nat → Nat
  | .leaf v, _, _ => v
  | .node l r, d + 1, idx =>
      cond (Nat.beq (Nat.land (Nat.shiftRight idx d) 1) 1) (BinTree.get r d idx) (BinTree.get l d idx)
  | .node l _, 0, _ => BinTree.get l 0 0

def submaskXorTree : BinTree → Nat → Nat → Nat
  | .leaf v, _, _ => v
  | .node l r, d + 1, m =>
      cond (Nat.beq (Nat.land (Nat.shiftRight m d) 1) 1)
        (Nat.xor (submaskXorTree l d m) (submaskXorTree r d m))
        (submaskXorTree l d m)
  | .node l _, 0, _ => submaskXorTree l 0 0

def combineMaskTree : BinTree → Nat → Nat → Nat
  | .leaf v, _, mask => cond (Nat.beq (Nat.land mask 1) 1) v 0
  | .node l r, d + 1, mask =>
      Nat.xor (combineMaskTree l d mask) (combineMaskTree r d (Nat.shiftRight mask (Nat.shiftLeft 1 d)))
  | .node l _, 0, mask => combineMaskTree l 0 mask

def rotMod (y mask X s : Nat) : Nat :=
  let S := Nat.shiftLeft X s
  Nat.xor (Nat.land S mask) (Nat.shiftRight S y)

def buildA : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _ => 0
  | fuel + 1, y, mask, c, k =>
      cond (Nat.beq k 0) 0 (
        let half := Nat.shiftRight k 1
        let A0 := buildA fuel y mask c half
        let A1 := Nat.xor A0 (rotMod y mask A0 (Nat.mod (Nat.mul half c) y))
        cond (Nat.beq (Nat.land k 1) 1)
          (Nat.xor A1 (Nat.shiftLeft 1 (Nat.mod (Nat.mul (Nat.sub k 1) c) y)))
          A1)

def prefXorLoop (mask : Nat) : Nat → Nat → Nat → Nat
  | 0, _, p => p
  | k + 1, sh, p =>
      prefXorLoop mask k (Nat.shiftLeft sh 1) (Nat.land (Nat.xor p (Nat.shiftLeft p sh)) mask)

def prefXor12 (mask A : Nat) : Nat :=
  prefXorLoop mask 12 1 (Nat.land (Nat.shiftLeft A 1) mask)

def suffXorLoop : Nat → Nat → Nat → Nat
  | 0, _, p => p
  | k + 1, sh, p =>
      suffXorLoop k (Nat.shiftLeft sh 1) (Nat.xor p (Nat.shiftRight p sh))

def suffXor12No0 (mask Arev : Nat) : Nat :=
  let p := suffXorLoop 12 1 (Nat.shiftRight Arev 1)
  let p := cond (Nat.beq (Nat.land Arev 1) 1) (Nat.xor p mask) p
  Nat.land p (Nat.xor mask 1)

def oddMaskRev (u : Nat) : Nat :=
  Nat.shiftLeft (Nat.div (Nat.sub (Nat.shiftLeft 1 u) 2) 3) 1

def extractRevTree (Py e u : Nat) : Nat → Nat → Nat
  | 0, m =>
      let idx := Nat.add m 1
      cond (Nat.blt idx u)
        (let b := Nat.land (Nat.shiftRight Py (Nat.shiftLeft idx e)) 1
         Nat.shiftLeft b (Nat.sub u idx))
        0
  | d + 1, lo =>
      cond (Nat.ble u (Nat.add lo 1)) 0
        (Nat.lor (extractRevTree Py e u d lo) (extractRevTree Py e u d (Nat.add lo (Nat.shiftLeft 1 d))))

def ctzLoop : Nat → Nat → Nat → Nat
  | 0, _, e => e
  | fuel + 1, y, e =>
      cond (Nat.beq (Nat.land y 1) 1) e (ctzLoop fuel (Nat.shiftRight y 1) (Nat.add e 1))

def par12 (x : Nat) : Nat :=
  let x := Nat.xor x (Nat.shiftRight x 2048)
  let x := Nat.xor x (Nat.shiftRight x 1024)
  let x := Nat.xor x (Nat.shiftRight x 512)
  let x := Nat.xor x (Nat.shiftRight x 256)
  let x := Nat.xor x (Nat.shiftRight x 128)
  let x := Nat.xor x (Nat.shiftRight x 64)
  let x := Nat.xor x (Nat.shiftRight x 32)
  let x := Nat.xor x (Nat.shiftRight x 16)
  let x := Nat.xor x (Nat.shiftRight x 8)
  let x := Nat.xor x (Nat.shiftRight x 4)
  Nat.land (Nat.shiftRight 0x6996 (Nat.land x 15)) 1

def oddBlockMaskLoop (mask : Nat) : Nat → Nat → Nat → Nat
  | 0, _, m => m
  | k + 1, sh, m =>
      oddBlockMaskLoop mask k (Nat.shiftLeft sh 1) (Nat.land (Nat.lor m (Nat.shiftLeft m sh)) mask)

def oddBlockMask12 (mask b : Nat) : Nat :=
  let step := Nat.shiftLeft 1 b
  let m0 := Nat.land (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 step) 1) step) mask
  oddBlockMaskLoop mask 11 (Nat.shiftLeft step 1) m0

def lowBitFromA12 (maskY Zb Avec mb b nStr lenOdd : Nat) : Nat :=
  let q := Nat.div Zb mb
  let r := Nat.mod Zb mb
  let constP := Nat.land (Nat.mul (Nat.land nStr 1)
    (Nat.xor (Nat.xor (Nat.mul mb (Nat.shiftRight (Nat.mul q (Nat.sub q 1)) 1)) (Nat.mul q mb)) (Nat.mul q r))) 1
  let obm := oddBlockMask12 maskY b
  let t1 := cond (Nat.beq (Nat.land q 1) 1) obm 0
  let ltM := Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft r b)) 1
  let t2 := Nat.land ltM (cond (Nat.beq (Nat.land r 1) 1) (Nat.xor maskY obm) obm)
  let acc := par12 (Nat.land Avec (Nat.xor t1 t2))
  Nat.xor (Nat.xor (Nat.land (Nat.mul lenOdd (Nat.land Zb 1)) 1) constP) acc

def lowBitsLoop12 (p y maskY Ay k loLast vLast lastVal L : Nat) : Nat → Nat → Nat
  | 0, ans => ans
  | b + 1, ans =>
      let bIdx := Nat.add b 1
      let mb := Nat.shiftRight y bIdx
      let bc := lowBitFromA12 maskY (Nat.shiftRight (Nat.sub p 1) bIdx) Ay mb bIdx k (Nat.land loLast 1)
      let bl := lowBitFromA12 maskY (Nat.shiftRight lastVal bIdx) (Nat.shiftLeft 1 vLast) mb bIdx 1 (Nat.land (Nat.sub L loLast) 1)
      lowBitsLoop12 p y maskY Ay k loLast vLast lastVal L b (Nat.lor ans (Nat.shiftLeft (Nat.xor bc bl) bIdx))

def evalOddD1 (u mask inv2 Z Dinit lenOdd iPos hm D zPrev ans : Nat) : Nat × Nat × Nat × Nat :=
  let d := Nat.land (Nat.shiftRight Z iPos) 1
  let hmNext := Nat.mod (Nat.mul hm inv2) u
  cond (Nat.beq d 1)
    (let Dnew := Nat.xor D (rotMod u mask D hm)
     let zNew := Nat.lor (Nat.shiftLeft zPrev 1) 1
     let bitI := Nat.xor (Nat.land Dnew 1) lenOdd
     let ans' := Nat.lor ans (Nat.shiftLeft bitI iPos)
     (hmNext, Dnew, zNew, ans'))
    (cond (Nat.beq zPrev 0)
      (let bitI := Nat.land Dinit 1
       let ans' := Nat.lor ans (Nat.shiftLeft bitI iPos)
       (hmNext, Dinit, 0, ans'))
      (let ex := Nat.mod (Nat.mul (Nat.add (Nat.shiftLeft zPrev 1) 1) hm) u
       let Dnew := Nat.xor (Nat.xor D (rotMod u mask D hm)) (rotMod u mask Dinit ex)
       let zNew := Nat.shiftLeft zPrev 1
       let bitI := Nat.land Dnew 1
       let ans' := Nat.lor ans (Nat.shiftLeft bitI iPos)
       (hmNext, Dnew, zNew, ans')))

def seqNat {α : Type} (x : Nat) (k : Nat → α) : α :=
  cond (Nat.beq x 0) (k 0) (k x)

theorem seqNat_eq {α : Type} (x : Nat) (k : Nat → α) : seqNat x k = k x := by
  unfold seqNat
  cases hx : Nat.beq x 0
  · rfl
  · have h := Nat.eq_of_beq_eq_true hx; subst h; rfl

def evalOddDChunk (u mask inv2 Z Dinit lenOdd : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat
  | 0, _, hm, D, zPrev, ans => (hm, D, zPrev, ans)
  | cnt + 1, iPos, hm, D, zPrev, ans =>
      let r := evalOddD1 u mask inv2 Z Dinit lenOdd iPos hm D zPrev ans
      seqNat r.1 fun hm' => seqNat r.2.1 fun D' => seqNat r.2.2.1 fun z' => seqNat r.2.2.2 fun a' =>
        evalOddDChunk u mask inv2 Z Dinit lenOdd cnt (Nat.sub iPos 1) hm' D' z' a'

def evalOddDOuter (u mask inv2 Z Dinit lenOdd : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _, ans => ans
  | blocks + 1, iPos, hm, D, zPrev, ans =>
      let r := evalOddDChunk u mask inv2 Z Dinit lenOdd 16 iPos hm D zPrev ans
      let iNext := Nat.sub iPos 16
      seqNat r.1 fun hm' => seqNat r.2.1 fun D' => seqNat r.2.2.1 fun z' => seqNat r.2.2.2 fun a' =>
        evalOddDOuter u mask inv2 Z Dinit lenOdd blocks iNext hm' D' z' a'

def evalOddD12 (u Z Dinit nBits lenOdd : Nat) : Nat :=
  cond (Nat.beq u 1)
    (cond (Nat.beq lenOdd 1) (Nat.land Z (Nat.xor (Nat.sub (Nat.shiftLeft 1 nBits) 1) 1)) 0)
    (let mask := Nat.sub (Nat.shiftLeft 1 u) 1
     let inv2 := Nat.shiftRight (Nat.add u 1) 1
     let steps := Nat.sub nBits 1
     let hm := Nat.mod (Nat.shiftLeft 1 steps) u
     let rem := Nat.mod steps 16
     let blocks := Nat.div steps 16
     let r := evalOddDChunk u mask inv2 Z Dinit lenOdd rem steps hm Dinit 0 0
     evalOddDOuter u mask inv2 Z Dinit lenOdd blocks (Nat.sub steps rem) r.1 r.2.1 r.2.2.1 r.2.2.2)

def fsRaw : Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _, s => s
  | fuel + 1, n, m, a, b, s =>
      cond (Nat.beq n 0) s (
        let q := Nat.div a m
        let a' := Nat.mod a m
        let r := Nat.div b m
        let b' := Nat.mod b m
        let s' := Nat.xor s (Nat.xor (Nat.land (Nat.mul q (Nat.shiftRight (Nat.mul n (Nat.sub n 1)) 1)) 1)
                                     (Nat.land (Nat.mul r n) 1))
        let t := Nat.add (Nat.mul n a') b'
        fsRaw fuel (Nat.div t m) a' m (Nat.mod t m) s')

def secpStripFast12 (y w : Nat) : Nat :=
  cond (Nat.beq y 0) 0 (
    let p := secpP
    let L := Nat.shiftLeft 1 w
    let e := ctzLoop 14 y 0
    let u := Nat.shiftRight y e
    let J := Nat.add (Nat.div (Nat.mul y (Nat.sub L 1)) p) 1
    let k := Nat.sub J 1
    let loLast := Nat.div (Nat.sub (Nat.add (Nat.mul k p) y) 1) y
    let vLast := Nat.sub (Nat.mul y loLast) (Nat.mul k p)
    let lastVal := Nat.sub (Nat.mul y (Nat.sub L 1)) (Nat.mul k p)
    let maskY := Nat.sub (Nat.shiftLeft 1 y) 1
    let cY := Nat.mod (Nat.sub y (Nat.mod p y)) y
    let Ay := buildA 13 y maskY cY k
    let maskU := Nat.sub (Nat.shiftLeft 1 u) 1
    let Pc0 := cond (Nat.beq e 0)
      (suffXor12No0 maskU (buildA 13 u maskU (Nat.mod p u) k))
      (extractRevTree (prefXor12 maskY Ay) e u 11 0)
    let omRev := cond (Nat.beq u 1) 0 (oddMaskRev u)
    let Pc := cond (Nat.beq (Nat.land k 1) 1) (Nat.xor Pc0 omRev) Pc0
    let vLastHi := Nat.shiftRight vLast e
    let Pl0 := cond (Nat.ble u (Nat.add vLastHi 1)) 0
      (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (Nat.sub (Nat.sub u 1) vLastHi)) 1) 1)
    let Pl := Nat.xor Pl0 omRev
    let nHi := Nat.sub 256 e
    let zComp := Nat.shiftRight (Nat.sub p 1) e
    let zLast := Nat.shiftRight lastVal e
    let lo1 := Nat.land loLast 1
    let hi1 := Nat.land (Nat.sub L loLast) 1
    let wCompHi := cond (Nat.beq Pc 0) (evalOddD12 u zComp 0 nHi lo1) (evalOddD12 u zComp Pc nHi lo1)
    let wLastHi := cond (Nat.beq Pl 0) (evalOddD12 u zLast 0 nHi hi1) (evalOddD12 u zLast Pl nHi hi1)
    let ansHi := Nat.shiftLeft (Nat.xor wCompHi wLastHi) e
    let bit0 := fsRaw 64 L p y 0 0
    let ansLo := cond (Nat.beq Ay 0) (lowBitsLoop12 p y maskY 0 k loLast vLast lastVal L e bit0)
      (lowBitsLoop12 p y maskY Ay k loLast vLast lastVal L e bit0)
    Nat.lor ansHi ansLo)

theorem build_step (f : Nat → Nat) (d lo : Nat) :
    BinTree.build f (d + 1) lo = .node (BinTree.build f d lo) (BinTree.build f d (Nat.add lo (Nat.shiftLeft 1 d))) := rfl

theorem build_comb2 (f : Nat → Nat) (d i0 i1 : Nat) (t0 t1 : BinTree)
    (h1 : Nat.add i0 (Nat.shiftLeft 1 d) = i1)
    (ht0 : BinTree.build f d i0 = t0) (ht1 : BinTree.build f d i1 = t1) :
    BinTree.build f (d + 1) i0 = .node t0 t1 := by
  rw [build_step, h1, ht0, ht1]

theorem build_comb4 (f : Nat → Nat) (d i0 i1 i2 i3 : Nat) (t0 t1 t2 t3 : BinTree)
    (h1 : Nat.add i0 (Nat.shiftLeft 1 d) = i1)
    (h2 : Nat.add i0 (Nat.shiftLeft 1 (d + 1)) = i2)
    (h3 : Nat.add i2 (Nat.shiftLeft 1 d) = i3)
    (ht0 : BinTree.build f d i0 = t0) (ht1 : BinTree.build f d i1 = t1)
    (ht2 : BinTree.build f d i2 = t2) (ht3 : BinTree.build f d i3 = t3) :
    BinTree.build f (d + 2) i0 = .node (.node t0 t1) (.node t2 t3) := by
  rw [build_step, h2, build_step, h1, build_step, h3, ht0, ht1, ht2, ht3]

end RhoFloor.Frontier.Track38.SecpCert12
