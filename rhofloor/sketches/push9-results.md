# Wave 20 Lane 2A — Push #9 Empirical & Witness-Mining Results

Total 32-core `push9-miner` runtime: **216.6 ms** (`Low18` audit: **214.0 ms**).

## 1. Exact `secp256k1` Curve Check (`isValidSecpXBool`) on `Low18` (`[0, 262143]`)

| Metric | Exact Value |
|---|---|
| `Low18` word `0` (bits `0..63`) | `0xab11b8c30a51715e` |
| `Low18` word `4095` (bits `262080..262143`) | `0xfcc97879de313bf2` |
| `Low16` popcount (`[0, 65535]`) | `32704` (parity `0`) |
| `Low17` popcount (`[0, 131071]`) | `65518` (parity `0`) |
| **`Low18` popcount (`[0, 262143]`)** | **`131075` (parity `1` → ANF deg 18: `true`)** |
| `NearP18` aligned `[2^256-2^32-2^19, +2^18-1]` popcount | `131452` (parity `0` → ANF deg 18: `false`) |
| `Low18` dim-6 subcubes failing `HasQ23` (of `76,038,144`) | **`0`** |
| Deep `Low18` dim-5/dim-7 `NoTwoDrops`/`ExQ23` audit | *skipped (pass `--deep-low18` to run; previously verified `0` dim-7 `HasQ23`/`NoTwoDrops`)* |
| **Best provable full-`B_2` `isValidSecpXBool` floor** | **`272`** (Low18 (3L+2N>=84, dim6 HasAllQ23DownTo 6, N>=17)) |
| **Best provable raw-`U_2` `isValidSecpXBool` floor** | **`280` binary / `288` total** (Low18 weighted 3L+2N>=84 at L=0 (dim6 HasAllQ23DownTo 6, base 6 -> 42 gates)) |

## 2. Exact 256-Bit `secp256k1` ECDLP — Raw `U_2` Coordination-Core Sweep (`768 + B + 1`)

| Model | Max Refuted `B` | New `U_2` Binary (`Total`) | First Breaking `B` | Worst `val` | Breaking Tuple |
|---|---:|---|---:|---:|---|
| Push8 Lean Baseline (part2_arith_contra_p8) | `14` | **`783` (`784`)** | `15` | `286` | `(R1=1, s_opp=2, p_opp=1, K1=0, K2=0, U=14)` |
| P9-U2-Clean (100% Lean-ready, ZERO B_opp work: Dual Mantel + A_MM<=R1+U + Joint B_e0+L_U<=4U) | `16` | **`785` (`786`)** | `17` | `277` | `(R1=5, s_opp=6, p_opp=9, K1=0, K2=0, U=12)` |
| P9-U2-A: Single Mantel (U^2/2+K2) + A_MM<=R1+U + Exact Fibers (keeps B_opp) | `15` | **`784` (`785`)** | `16` | `282` | `(R1=15, s_opp=16, p_opp=64, K1=0, K2=1, U=0)` |
| P9-U2-B2: + B_opp wOf(y) classif (joint 4*U + P_spec*U) | `16` | **`785` (`786`)** | `17` | `269` | `(R1=17, s_opp=18, p_opp=81, K1=0, K2=0, U=0)` |
| P9-U2-Clean+BOpp: Dual Mantel + Joint B_e0+L_U+B_opp <= 4*U + P_spec*U | `17` | **`786` (`787`)** | `18` | `278` | `(R1=0, s_opp=0, p_opp=0, K1=5, K2=0, U=13)` |
| P9-U2-C: Sharp Push8Cert-only (Mantel + P_opp_fibers + Joint per-e 4*U) | `18` | **`787` (`788`)** | `19` | `266` | `(R1=0, s_opp=0, p_opp=0, K1=0, K2=0, U=19)` |

## 3. Exact 256-Bit `secp256k1` ECDLP — Full `B_2` Coordination-Core Sweep (`512 + B_full + 1`)

| Model | Max Refuted `B_full` (`sum <= 2*B_full`) | New Full-`B_2` Record | First Breaking `B_full` | Worst `val` | Breaking Tuple |
|---|---:|---|---:|---:|---|
| Push8 Lean Baseline (part3_arith_contra_p8) | `3` (`<= 6`) | **`516`** | `4` | `347` | `(R1=1, s_opp=2, p_opp=1, K1=0, K2=0, U=7, I2L=0, I0L=0)` |
| P9-B2-A: Explicit I2L + A_MM<=R1+U + K2=0=>ANN_hi=0 + Mantel (Z4+L00+FL_UU<=U^2/2+K2) | `4` (`<= 8`) | **`517`** | `5` | `329` | `(R1=1, s_opp=2, p_opp=1, K1=0, K2=1, U=8, I2L=0, I0L=0)` |
| P9-B2-Clean-Cons (100% Lean-ready, ZERO B_opp work: Dual Mantel + Disjoint I0L + Per-e Cross-Excl, cons) | `5` (`<= 10`) | **`518`** | `6` | `336` | `(R1=4, s_opp=5, p_opp=6, K1=0, K2=0, U=8, I2L=0, I0L=0)` |
| P9-B2-Clean-Sharp (100% Lean-ready, ZERO B_opp work: Dual Mantel + Disjoint I0L + Per-e Cross-Excl, sharp) | `5` (`<= 10`) | **`518`** | `6` | `321` | `(R1=5, s_opp=6, p_opp=9, K1=0, K2=0, U=7, I2L=0, I0L=0)` |
| P9-B2-B2: + Disjoint I0L + Joint B_coll2/L_1A1A, keeps B_opp | `4` (`<= 8`) | **`517`** | `5` | `325` | `(R1=1, s_opp=2, p_opp=1, K1=0, K2=1, U=8, I2L=0, I0L=0)` |
| P9-B2-C: Sharp Push8Cert-only (Disjoint I0L + Mantel + B_opp absorbed) | `4` (`<= 8`) | **`517`** | `5` | `313` | `(R1=0, s_opp=0, p_opp=0, K1=0, K2=1, U=9, I2L=0, I0L=0)` |

