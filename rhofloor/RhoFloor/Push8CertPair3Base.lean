module

public import RhoFloor.Push8CertCore

/-!
# Push #8 Pair-Output Triple-Coord Shared Definitions (`Push8CertPair3Base`)

Lightweight pure-`ℕ` definitions shared by the 4 parallel `sat3` workers
(`Push8CertPair3W0..W3`) and `Push8CertPair3`:
12 covering-array bases `CA(12; 2, 256, 2)`, on-the-fly `xorBatchP8`, and the
262,656-bit Kronecker 3-bit saturating counter `checkBaseSat3P8`.
-/

@[expose] public section

set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

namespace RhoFloor.Push8CertPair3Base

open RhoFloor.Secp256k1
open RhoFloor.Push8CertCore

def bases12P8 : List ℕ := [
  0x75648176dd1aa844a2e2f6ae18269d7a721bf33454ef095a59394ad83811560d,
  0x9b6e7ea193c3529ae379d015cde672d2c79fe85b9e29c23c7a75561096b4c1af,
  0xcb2392c2b0883daecd0223bb1cb1b56661f066c865ed94c52786dc15ef99f065,
  0xb29b8f2b43954c9b8c9dacf02335ee855f839df30f77ae7053a87d0b497a6e82,
  0xae196bde54fd695c11be795ca1878324b26ab5df5412732543c4026610ad6c9b,
  0x5577419f6a1e53c0566b846dd78180414d36d6239b8052b29c5adee7516fb970,
  0x4af06ac10437de659a77d963ce589eeae9487791f81ae5c9b08bac01a3025ef8,
  0xcb6ff28ece2d2a46694573e783a2ab596f13e86ffdc2feea77c27aea7472d76,
  0xf508f40cb76124236b15ca8cb35945df236d082f49e5784ee856a1ffd84e11c2,
  0x24823cb30938bb537c4c2fc364eb419a9c8541e821b6cc053ec331f95fe29b19,
  0x49cd945cef4ca7f9b58b2e52b7de782918be0864a21bb793cc27b9682c94a7df,
  0xb2dd01753ae7853f19e011814a4c7f1dac448b1ca24019bb85b9c396e6f98224
]

def signedPowP8 (B t : ℕ) (Q : ℕ × ℕ) : ℕ × ℕ :=
  if B.testBit t then (Q.1, Secp256k1.p - Q.2) else Q

def buildSignedPowsP8 (B : ℕ) : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | _, [] => []
  | t, Q :: Qs => signedPowP8 B t Q :: buildSignedPowsP8 B (t + 1) Qs

def xorBatchP8 (pows : List (ℕ × ℕ)) (B : ℕ) : (ℕ × ℕ) × List (ℕ × ℕ) :=
  let J := jacSMul 256 B (Secp256k1.Gx, Secp256k1.Gy, 1)
  let invZ := invModP8 J.2.2
  let z2 := (invZ * invZ) % Secp256k1.p
  let z3 := (z2 * invZ) % Secp256k1.p
  let Bpt : ℕ × ℕ := ((J.1 * z2) % Secp256k1.p, (J.2.1 * z3) % Secp256k1.p)
  let Qs := buildSignedPowsP8 B 0 pows
  let invDx := batchInvP8 (Qs.map fun Q => msub Q.1 Bpt.1)
  let pts := Qs.zipWith (fun Q inv =>
    let lam := (msub Q.2 Bpt.2 * inv) % Secp256k1.p
    let x3 := msub (msub ((lam * lam) % Secp256k1.p) Bpt.1) Q.1
    let y3 := msub ((lam * msub Bpt.1 x3) % Secp256k1.p) Bpt.2
    (x3, y3)) invDx
  (Bpt, pts)

def checkBaseJacP8 (B : ℕ) (Bpt : ℕ × ℕ) : Bool :=
  let J := jacSMul 256 B (Secp256k1.Gx, Secp256k1.Gy, 1)
  decide (Bpt.1 < Secp256k1.p) && decide (Bpt.2 < Secp256k1.p) &&
  decide (J.2.2 % Secp256k1.p ≠ 0) &&
  decide (J.1 % Secp256k1.p = (Bpt.1 * J.2.2 ^ 2) % Secp256k1.p) &&
  decide (J.2.1 % Secp256k1.p = (Bpt.2 * J.2.2 ^ 3) % Secp256k1.p)

def checkAddListP8 (P0 : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | [], [] => true
  | q :: qs, r :: rs => checkAffAddP8 P0 q r && checkAddListP8 P0 qs rs
  | _, _ => false

def checkXorBatchP8 (pows : List (ℕ × ℕ)) (B : ℕ) (res : (ℕ × ℕ) × List (ℕ × ℕ)) : Bool :=
  checkBaseJacP8 B res.1 && checkAddListP8 res.1 (buildSignedPowsP8 B 0 pows) res.2

def splitSat3P8 (x0 : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | [], _, _, s3, _, _, t3 => (s3, t3)
  | (v, row) :: rest, s1, s2, s3, t1, t2, t3 =>
      if v.testBit x0 then
        splitSat3P8 x0 rest s1 s2 s3 (Nat.lor t1 row) (Nat.lor t2 (Nat.land t1 row)) (Nat.lor t3 (Nat.land t2 row))
      else
        splitSat3P8 x0 rest (Nat.lor s1 row) (Nat.lor s2 (Nat.land s1 row)) (Nat.lor s3 (Nat.land s2 row)) t1 t2 t3

def checkSat3LoopP8 (rows : List (ℕ × ℕ)) (diag allOff : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | x0, cnt + 1 =>
      let (s3, t3) := splitSat3P8 x0 rows 0 0 0 0 0 0
      let excl := bRowColExclP8 512 x0 diag
      let req := Nat.xor allOff (Nat.land allOff excl)
      (Nat.land (Nat.land s3 t3) req == req) && checkSat3LoopP8 rows diag allOff (x0 + 1) cnt

def checkBaseSat3P8 (B : ℕ) : Bool :=
  let pows := secpPows256P8.take 230
  let res := xorBatchP8 pows B
  if !checkXorBatchP8 pows B res then false
  else
    let r1 := repPowFuelP8 512 10 512
    let diag := repPowFuelP8 513 10 512
    let up := mkUpperTriP8 512
    let lo := mkLowerTriP8 512
    let allOff := Nat.lor up lo
    let rows := res.2.map fun pt =>
      let v := ptBits512P8 pt
      (v, mkRowSubP8 v 512 r1 diag up lo)
    checkSat3LoopP8 rows diag allOff 0 512

end RhoFloor.Push8CertPair3Base
