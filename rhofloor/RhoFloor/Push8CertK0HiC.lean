module

public import RhoFloor.Push8CertCore

/-!
# Push #8 Parallel 4-Coord Worker `Push8CertK0HiC` (`K0Hi`, `a ∈ [128, 509)`)
-/

@[expose] public section

set_option maxRecDepth 65536

namespace RhoFloor.Push8CertK0HiC

open RhoFloor.Push8CertCore

private theorem chk_128_f_0 : checkChunkSliceP8 vsK0HiP8 240 128 16 false 129 64 = true := by decide +kernel
private theorem chk_128_f_1 : checkChunkSliceP8 vsK0HiP8 240 128 16 false 193 64 = true := by decide +kernel
private theorem chk_128_f_2 : checkChunkSliceP8 vsK0HiP8 240 128 16 false 257 64 = true := by decide +kernel
private theorem chk_128_f_3 : checkChunkSliceP8 vsK0HiP8 240 128 16 false 321 64 = true := by decide +kernel
private theorem chk_128_f_4 : checkChunkSliceP8 vsK0HiP8 240 128 16 false 385 64 = true := by decide +kernel
private theorem chk_128_f_5 : checkChunkSliceP8 vsK0HiP8 240 128 16 false 449 63 = true := by decide +kernel
private theorem chk_128_t_0 : checkChunkSliceP8 vsK0HiP8 240 128 16 true 129 64 = true := by decide +kernel
private theorem chk_128_t_1 : checkChunkSliceP8 vsK0HiP8 240 128 16 true 193 64 = true := by decide +kernel
private theorem chk_128_t_2 : checkChunkSliceP8 vsK0HiP8 240 128 16 true 257 64 = true := by decide +kernel
private theorem chk_128_t_3 : checkChunkSliceP8 vsK0HiP8 240 128 16 true 321 64 = true := by decide +kernel
private theorem chk_128_t_4 : checkChunkSliceP8 vsK0HiP8 240 128 16 true 385 64 = true := by decide +kernel
private theorem chk_128_t_5 : checkChunkSliceP8 vsK0HiP8 240 128 16 true 449 63 = true := by decide +kernel
private theorem chk_144_f_0 : checkChunkSliceP8 vsK0HiP8 240 144 16 false 145 64 = true := by decide +kernel
private theorem chk_144_f_1 : checkChunkSliceP8 vsK0HiP8 240 144 16 false 209 64 = true := by decide +kernel
private theorem chk_144_f_2 : checkChunkSliceP8 vsK0HiP8 240 144 16 false 273 64 = true := by decide +kernel
private theorem chk_144_f_3 : checkChunkSliceP8 vsK0HiP8 240 144 16 false 337 64 = true := by decide +kernel
private theorem chk_144_f_4 : checkChunkSliceP8 vsK0HiP8 240 144 16 false 401 64 = true := by decide +kernel
private theorem chk_144_f_5 : checkChunkSliceP8 vsK0HiP8 240 144 16 false 465 47 = true := by decide +kernel
private theorem chk_144_t_0 : checkChunkSliceP8 vsK0HiP8 240 144 16 true 145 64 = true := by decide +kernel
private theorem chk_144_t_1 : checkChunkSliceP8 vsK0HiP8 240 144 16 true 209 64 = true := by decide +kernel
private theorem chk_144_t_2 : checkChunkSliceP8 vsK0HiP8 240 144 16 true 273 64 = true := by decide +kernel
private theorem chk_144_t_3 : checkChunkSliceP8 vsK0HiP8 240 144 16 true 337 64 = true := by decide +kernel
private theorem chk_144_t_4 : checkChunkSliceP8 vsK0HiP8 240 144 16 true 401 64 = true := by decide +kernel
private theorem chk_144_t_5 : checkChunkSliceP8 vsK0HiP8 240 144 16 true 465 47 = true := by decide +kernel
private theorem chk_160_f_0 : checkChunkSliceP8 vsK0HiP8 240 160 16 false 161 80 = true := by decide +kernel
private theorem chk_160_f_1 : checkChunkSliceP8 vsK0HiP8 240 160 16 false 241 80 = true := by decide +kernel
private theorem chk_160_f_2 : checkChunkSliceP8 vsK0HiP8 240 160 16 false 321 80 = true := by decide +kernel
private theorem chk_160_f_3 : checkChunkSliceP8 vsK0HiP8 240 160 16 false 401 80 = true := by decide +kernel
private theorem chk_160_f_4 : checkChunkSliceP8 vsK0HiP8 240 160 16 false 481 31 = true := by decide +kernel
private theorem chk_160_t_0 : checkChunkSliceP8 vsK0HiP8 240 160 16 true 161 80 = true := by decide +kernel
private theorem chk_160_t_1 : checkChunkSliceP8 vsK0HiP8 240 160 16 true 241 80 = true := by decide +kernel
private theorem chk_160_t_2 : checkChunkSliceP8 vsK0HiP8 240 160 16 true 321 80 = true := by decide +kernel
private theorem chk_160_t_3 : checkChunkSliceP8 vsK0HiP8 240 160 16 true 401 80 = true := by decide +kernel
private theorem chk_160_t_4 : checkChunkSliceP8 vsK0HiP8 240 160 16 true 481 31 = true := by decide +kernel
private theorem chk_176_f_0 : checkChunkSliceP8 vsK0HiP8 240 176 16 false 177 80 = true := by decide +kernel
private theorem chk_176_f_1 : checkChunkSliceP8 vsK0HiP8 240 176 16 false 257 80 = true := by decide +kernel
private theorem chk_176_f_2 : checkChunkSliceP8 vsK0HiP8 240 176 16 false 337 80 = true := by decide +kernel
private theorem chk_176_f_3 : checkChunkSliceP8 vsK0HiP8 240 176 16 false 417 80 = true := by decide +kernel
private theorem chk_176_f_4 : checkChunkSliceP8 vsK0HiP8 240 176 16 false 497 15 = true := by decide +kernel
private theorem chk_176_t_0 : checkChunkSliceP8 vsK0HiP8 240 176 16 true 177 80 = true := by decide +kernel
private theorem chk_176_t_1 : checkChunkSliceP8 vsK0HiP8 240 176 16 true 257 80 = true := by decide +kernel
private theorem chk_176_t_2 : checkChunkSliceP8 vsK0HiP8 240 176 16 true 337 80 = true := by decide +kernel
private theorem chk_176_t_3 : checkChunkSliceP8 vsK0HiP8 240 176 16 true 417 80 = true := by decide +kernel
private theorem chk_176_t_4 : checkChunkSliceP8 vsK0HiP8 240 176 16 true 497 15 = true := by decide +kernel
private theorem chk_192_f_0 : checkChunkSliceP8 vsK0HiP8 240 192 16 false 193 96 = true := by decide +kernel
private theorem chk_192_f_1 : checkChunkSliceP8 vsK0HiP8 240 192 16 false 289 96 = true := by decide +kernel
private theorem chk_192_f_2 : checkChunkSliceP8 vsK0HiP8 240 192 16 false 385 96 = true := by decide +kernel
private theorem chk_192_f_3 : checkChunkSliceP8 vsK0HiP8 240 192 16 false 481 31 = true := by decide +kernel
private theorem chk_192_t_0 : checkChunkSliceP8 vsK0HiP8 240 192 16 true 193 96 = true := by decide +kernel
private theorem chk_192_t_1 : checkChunkSliceP8 vsK0HiP8 240 192 16 true 289 96 = true := by decide +kernel
private theorem chk_192_t_2 : checkChunkSliceP8 vsK0HiP8 240 192 16 true 385 96 = true := by decide +kernel
private theorem chk_192_t_3 : checkChunkSliceP8 vsK0HiP8 240 192 16 true 481 31 = true := by decide +kernel
private theorem chk_208_f_0 : checkChunkSliceP8 vsK0HiP8 240 208 16 false 209 112 = true := by decide +kernel
private theorem chk_208_f_1 : checkChunkSliceP8 vsK0HiP8 240 208 16 false 321 112 = true := by decide +kernel
private theorem chk_208_f_2 : checkChunkSliceP8 vsK0HiP8 240 208 16 false 433 79 = true := by decide +kernel
private theorem chk_208_t_0 : checkChunkSliceP8 vsK0HiP8 240 208 16 true 209 112 = true := by decide +kernel
private theorem chk_208_t_1 : checkChunkSliceP8 vsK0HiP8 240 208 16 true 321 112 = true := by decide +kernel
private theorem chk_208_t_2 : checkChunkSliceP8 vsK0HiP8 240 208 16 true 433 79 = true := by decide +kernel
private theorem chk_224_f_0 : checkChunkSliceP8 vsK0HiP8 240 224 16 false 225 128 = true := by decide +kernel
private theorem chk_224_f_1 : checkChunkSliceP8 vsK0HiP8 240 224 16 false 353 128 = true := by decide +kernel
private theorem chk_224_f_2 : checkChunkSliceP8 vsK0HiP8 240 224 16 false 481 31 = true := by decide +kernel
private theorem chk_224_t_0 : checkChunkSliceP8 vsK0HiP8 240 224 16 true 225 128 = true := by decide +kernel
private theorem chk_224_t_1 : checkChunkSliceP8 vsK0HiP8 240 224 16 true 353 128 = true := by decide +kernel
private theorem chk_224_t_2 : checkChunkSliceP8 vsK0HiP8 240 224 16 true 481 31 = true := by decide +kernel
private theorem chk_240_f_0 : checkChunkSliceP8 vsK0HiP8 240 240 16 false 241 144 = true := by decide +kernel
private theorem chk_240_f_1 : checkChunkSliceP8 vsK0HiP8 240 240 16 false 385 127 = true := by decide +kernel
private theorem chk_240_t_0 : checkChunkSliceP8 vsK0HiP8 240 240 16 true 241 144 = true := by decide +kernel
private theorem chk_240_t_1 : checkChunkSliceP8 vsK0HiP8 240 240 16 true 385 127 = true := by decide +kernel
private theorem chk_256_f_0 : checkChunkSliceP8 vsK0HiP8 240 256 32 false 257 64 = true := by decide +kernel
private theorem chk_256_f_1 : checkChunkSliceP8 vsK0HiP8 240 256 32 false 321 64 = true := by decide +kernel
private theorem chk_256_f_2 : checkChunkSliceP8 vsK0HiP8 240 256 32 false 385 64 = true := by decide +kernel
private theorem chk_256_f_3 : checkChunkSliceP8 vsK0HiP8 240 256 32 false 449 63 = true := by decide +kernel
private theorem chk_256_t_0 : checkChunkSliceP8 vsK0HiP8 240 256 32 true 257 64 = true := by decide +kernel
private theorem chk_256_t_1 : checkChunkSliceP8 vsK0HiP8 240 256 32 true 321 64 = true := by decide +kernel
private theorem chk_256_t_2 : checkChunkSliceP8 vsK0HiP8 240 256 32 true 385 64 = true := by decide +kernel
private theorem chk_256_t_3 : checkChunkSliceP8 vsK0HiP8 240 256 32 true 449 63 = true := by decide +kernel
private theorem chk_288_f_0 : checkChunkSliceP8 vsK0HiP8 240 288 32 false 289 80 = true := by decide +kernel
private theorem chk_288_f_1 : checkChunkSliceP8 vsK0HiP8 240 288 32 false 369 80 = true := by decide +kernel
private theorem chk_288_f_2 : checkChunkSliceP8 vsK0HiP8 240 288 32 false 449 63 = true := by decide +kernel
private theorem chk_288_t_0 : checkChunkSliceP8 vsK0HiP8 240 288 32 true 289 80 = true := by decide +kernel
private theorem chk_288_t_1 : checkChunkSliceP8 vsK0HiP8 240 288 32 true 369 80 = true := by decide +kernel
private theorem chk_288_t_2 : checkChunkSliceP8 vsK0HiP8 240 288 32 true 449 63 = true := by decide +kernel
private theorem chk_320_f_0 : checkChunkSliceP8 vsK0HiP8 240 320 32 false 321 96 = true := by decide +kernel
private theorem chk_320_f_1 : checkChunkSliceP8 vsK0HiP8 240 320 32 false 417 95 = true := by decide +kernel
private theorem chk_320_t_0 : checkChunkSliceP8 vsK0HiP8 240 320 32 true 321 96 = true := by decide +kernel
private theorem chk_320_t_1 : checkChunkSliceP8 vsK0HiP8 240 320 32 true 417 95 = true := by decide +kernel
private theorem chk_352_f_0 : checkChunkSliceP8 vsK0HiP8 240 352 32 false 353 159 = true := by decide +kernel
private theorem chk_352_t_0 : checkChunkSliceP8 vsK0HiP8 240 352 32 true 353 159 = true := by decide +kernel
private theorem chk_384_f_0 : checkChunkSliceP8 vsK0HiP8 240 384 32 false 385 127 = true := by decide +kernel
private theorem chk_384_t_0 : checkChunkSliceP8 vsK0HiP8 240 384 32 true 385 127 = true := by decide +kernel
private theorem chk_416_f_0 : checkChunkSliceP8 vsK0HiP8 240 416 32 false 417 95 = true := by decide +kernel
private theorem chk_416_t_0 : checkChunkSliceP8 vsK0HiP8 240 416 32 true 417 95 = true := by decide +kernel
private theorem chk_448_f_0 : checkChunkSliceP8 vsK0HiP8 240 448 32 false 449 63 = true := by decide +kernel
private theorem chk_448_t_0 : checkChunkSliceP8 vsK0HiP8 240 448 32 true 449 63 = true := by decide +kernel
private theorem chk_480_f_0 : checkChunkSliceP8 vsK0HiP8 240 480 29 false 481 31 = true := by decide +kernel
private theorem chk_480_t_0 : checkChunkSliceP8 vsK0HiP8 240 480 29 true 481 31 = true := by decide +kernel

theorem cert_K0Hi_C_ordered
    (a b c d : ℕ) (sa sb qpair : Bool)
    (ha_lo : 128 ≤ a) (ha_hi : a < 509)
    (hab : a < b) (hb : b < 512) (hac : a < c) (hcd : c < d) (hd : d < 512)
    (hcb : c ≠ b) (hdb : d ≠ b) :
    ∃ v ∈ vsK0HiP8, v.testBit a = sa ∧ v.testBit b = sb ∧ v.testBit c = qpair ∧ v.testBit d = qpair := by
  if ha_0 : a < 144 then
    cases sa with
    | false =>
        if hb_0 : b < 193 then
          exact checkChunkSliceP8_sound (by omega) (by decide) chk_128_f_0 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
        else
          if hb_1 : b < 257 then
            exact checkChunkSliceP8_sound (by omega) (by decide) chk_128_f_1 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
          else
            if hb_2 : b < 321 then
              exact checkChunkSliceP8_sound (by omega) (by decide) chk_128_f_2 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
            else
              if hb_3 : b < 385 then
                exact checkChunkSliceP8_sound (by omega) (by decide) chk_128_f_3 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
              else
                if hb_4 : b < 449 then
                  exact checkChunkSliceP8_sound (by omega) (by decide) chk_128_f_4 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                else
                  exact checkChunkSliceP8_sound (by omega) (by decide) chk_128_f_5 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
    | true =>
        if hb_0 : b < 193 then
          exact checkChunkSliceP8_sound (by omega) (by decide) chk_128_t_0 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
        else
          if hb_1 : b < 257 then
            exact checkChunkSliceP8_sound (by omega) (by decide) chk_128_t_1 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
          else
            if hb_2 : b < 321 then
              exact checkChunkSliceP8_sound (by omega) (by decide) chk_128_t_2 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
            else
              if hb_3 : b < 385 then
                exact checkChunkSliceP8_sound (by omega) (by decide) chk_128_t_3 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
              else
                if hb_4 : b < 449 then
                  exact checkChunkSliceP8_sound (by omega) (by decide) chk_128_t_4 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                else
                  exact checkChunkSliceP8_sound (by omega) (by decide) chk_128_t_5 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
  else
    if ha_1 : a < 160 then
      cases sa with
      | false =>
          if hb_0 : b < 209 then
            exact checkChunkSliceP8_sound (by omega) (by decide) chk_144_f_0 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
          else
            if hb_1 : b < 273 then
              exact checkChunkSliceP8_sound (by omega) (by decide) chk_144_f_1 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
            else
              if hb_2 : b < 337 then
                exact checkChunkSliceP8_sound (by omega) (by decide) chk_144_f_2 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
              else
                if hb_3 : b < 401 then
                  exact checkChunkSliceP8_sound (by omega) (by decide) chk_144_f_3 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                else
                  if hb_4 : b < 465 then
                    exact checkChunkSliceP8_sound (by omega) (by decide) chk_144_f_4 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                  else
                    exact checkChunkSliceP8_sound (by omega) (by decide) chk_144_f_5 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
      | true =>
          if hb_0 : b < 209 then
            exact checkChunkSliceP8_sound (by omega) (by decide) chk_144_t_0 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
          else
            if hb_1 : b < 273 then
              exact checkChunkSliceP8_sound (by omega) (by decide) chk_144_t_1 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
            else
              if hb_2 : b < 337 then
                exact checkChunkSliceP8_sound (by omega) (by decide) chk_144_t_2 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
              else
                if hb_3 : b < 401 then
                  exact checkChunkSliceP8_sound (by omega) (by decide) chk_144_t_3 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                else
                  if hb_4 : b < 465 then
                    exact checkChunkSliceP8_sound (by omega) (by decide) chk_144_t_4 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                  else
                    exact checkChunkSliceP8_sound (by omega) (by decide) chk_144_t_5 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
    else
      if ha_2 : a < 176 then
        cases sa with
        | false =>
            if hb_0 : b < 241 then
              exact checkChunkSliceP8_sound (by omega) (by decide) chk_160_f_0 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
            else
              if hb_1 : b < 321 then
                exact checkChunkSliceP8_sound (by omega) (by decide) chk_160_f_1 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
              else
                if hb_2 : b < 401 then
                  exact checkChunkSliceP8_sound (by omega) (by decide) chk_160_f_2 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                else
                  if hb_3 : b < 481 then
                    exact checkChunkSliceP8_sound (by omega) (by decide) chk_160_f_3 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                  else
                    exact checkChunkSliceP8_sound (by omega) (by decide) chk_160_f_4 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
        | true =>
            if hb_0 : b < 241 then
              exact checkChunkSliceP8_sound (by omega) (by decide) chk_160_t_0 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
            else
              if hb_1 : b < 321 then
                exact checkChunkSliceP8_sound (by omega) (by decide) chk_160_t_1 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
              else
                if hb_2 : b < 401 then
                  exact checkChunkSliceP8_sound (by omega) (by decide) chk_160_t_2 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                else
                  if hb_3 : b < 481 then
                    exact checkChunkSliceP8_sound (by omega) (by decide) chk_160_t_3 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                  else
                    exact checkChunkSliceP8_sound (by omega) (by decide) chk_160_t_4 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
      else
        if ha_3 : a < 192 then
          cases sa with
          | false =>
              if hb_0 : b < 257 then
                exact checkChunkSliceP8_sound (by omega) (by decide) chk_176_f_0 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
              else
                if hb_1 : b < 337 then
                  exact checkChunkSliceP8_sound (by omega) (by decide) chk_176_f_1 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                else
                  if hb_2 : b < 417 then
                    exact checkChunkSliceP8_sound (by omega) (by decide) chk_176_f_2 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                  else
                    if hb_3 : b < 497 then
                      exact checkChunkSliceP8_sound (by omega) (by decide) chk_176_f_3 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                    else
                      exact checkChunkSliceP8_sound (by omega) (by decide) chk_176_f_4 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
          | true =>
              if hb_0 : b < 257 then
                exact checkChunkSliceP8_sound (by omega) (by decide) chk_176_t_0 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
              else
                if hb_1 : b < 337 then
                  exact checkChunkSliceP8_sound (by omega) (by decide) chk_176_t_1 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                else
                  if hb_2 : b < 417 then
                    exact checkChunkSliceP8_sound (by omega) (by decide) chk_176_t_2 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                  else
                    if hb_3 : b < 497 then
                      exact checkChunkSliceP8_sound (by omega) (by decide) chk_176_t_3 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                    else
                      exact checkChunkSliceP8_sound (by omega) (by decide) chk_176_t_4 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
        else
          if ha_4 : a < 208 then
            cases sa with
            | false =>
                if hb_0 : b < 289 then
                  exact checkChunkSliceP8_sound (by omega) (by decide) chk_192_f_0 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                else
                  if hb_1 : b < 385 then
                    exact checkChunkSliceP8_sound (by omega) (by decide) chk_192_f_1 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                  else
                    if hb_2 : b < 481 then
                      exact checkChunkSliceP8_sound (by omega) (by decide) chk_192_f_2 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                    else
                      exact checkChunkSliceP8_sound (by omega) (by decide) chk_192_f_3 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
            | true =>
                if hb_0 : b < 289 then
                  exact checkChunkSliceP8_sound (by omega) (by decide) chk_192_t_0 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                else
                  if hb_1 : b < 385 then
                    exact checkChunkSliceP8_sound (by omega) (by decide) chk_192_t_1 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                  else
                    if hb_2 : b < 481 then
                      exact checkChunkSliceP8_sound (by omega) (by decide) chk_192_t_2 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                    else
                      exact checkChunkSliceP8_sound (by omega) (by decide) chk_192_t_3 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
          else
            if ha_5 : a < 224 then
              cases sa with
              | false =>
                  if hb_0 : b < 321 then
                    exact checkChunkSliceP8_sound (by omega) (by decide) chk_208_f_0 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                  else
                    if hb_1 : b < 433 then
                      exact checkChunkSliceP8_sound (by omega) (by decide) chk_208_f_1 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                    else
                      exact checkChunkSliceP8_sound (by omega) (by decide) chk_208_f_2 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
              | true =>
                  if hb_0 : b < 321 then
                    exact checkChunkSliceP8_sound (by omega) (by decide) chk_208_t_0 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                  else
                    if hb_1 : b < 433 then
                      exact checkChunkSliceP8_sound (by omega) (by decide) chk_208_t_1 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                    else
                      exact checkChunkSliceP8_sound (by omega) (by decide) chk_208_t_2 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
            else
              if ha_6 : a < 240 then
                cases sa with
                | false =>
                    if hb_0 : b < 353 then
                      exact checkChunkSliceP8_sound (by omega) (by decide) chk_224_f_0 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                    else
                      if hb_1 : b < 481 then
                        exact checkChunkSliceP8_sound (by omega) (by decide) chk_224_f_1 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                      else
                        exact checkChunkSliceP8_sound (by omega) (by decide) chk_224_f_2 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                | true =>
                    if hb_0 : b < 353 then
                      exact checkChunkSliceP8_sound (by omega) (by decide) chk_224_t_0 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                    else
                      if hb_1 : b < 481 then
                        exact checkChunkSliceP8_sound (by omega) (by decide) chk_224_t_1 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                      else
                        exact checkChunkSliceP8_sound (by omega) (by decide) chk_224_t_2 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
              else
                if ha_7 : a < 256 then
                  cases sa with
                  | false =>
                      if hb_0 : b < 385 then
                        exact checkChunkSliceP8_sound (by omega) (by decide) chk_240_f_0 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                      else
                        exact checkChunkSliceP8_sound (by omega) (by decide) chk_240_f_1 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                  | true =>
                      if hb_0 : b < 385 then
                        exact checkChunkSliceP8_sound (by omega) (by decide) chk_240_t_0 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                      else
                        exact checkChunkSliceP8_sound (by omega) (by decide) chk_240_t_1 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                else
                  if ha_8 : a < 288 then
                    cases sa with
                    | false =>
                        if hb_0 : b < 321 then
                          exact checkChunkSliceP8_sound (by omega) (by decide) chk_256_f_0 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                        else
                          if hb_1 : b < 385 then
                            exact checkChunkSliceP8_sound (by omega) (by decide) chk_256_f_1 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                          else
                            if hb_2 : b < 449 then
                              exact checkChunkSliceP8_sound (by omega) (by decide) chk_256_f_2 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                            else
                              exact checkChunkSliceP8_sound (by omega) (by decide) chk_256_f_3 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                    | true =>
                        if hb_0 : b < 321 then
                          exact checkChunkSliceP8_sound (by omega) (by decide) chk_256_t_0 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                        else
                          if hb_1 : b < 385 then
                            exact checkChunkSliceP8_sound (by omega) (by decide) chk_256_t_1 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                          else
                            if hb_2 : b < 449 then
                              exact checkChunkSliceP8_sound (by omega) (by decide) chk_256_t_2 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                            else
                              exact checkChunkSliceP8_sound (by omega) (by decide) chk_256_t_3 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                  else
                    if ha_9 : a < 320 then
                      cases sa with
                      | false =>
                          if hb_0 : b < 369 then
                            exact checkChunkSliceP8_sound (by omega) (by decide) chk_288_f_0 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                          else
                            if hb_1 : b < 449 then
                              exact checkChunkSliceP8_sound (by omega) (by decide) chk_288_f_1 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                            else
                              exact checkChunkSliceP8_sound (by omega) (by decide) chk_288_f_2 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                      | true =>
                          if hb_0 : b < 369 then
                            exact checkChunkSliceP8_sound (by omega) (by decide) chk_288_t_0 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                          else
                            if hb_1 : b < 449 then
                              exact checkChunkSliceP8_sound (by omega) (by decide) chk_288_t_1 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                            else
                              exact checkChunkSliceP8_sound (by omega) (by decide) chk_288_t_2 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                    else
                      if ha_10 : a < 352 then
                        cases sa with
                        | false =>
                            if hb_0 : b < 417 then
                              exact checkChunkSliceP8_sound (by omega) (by decide) chk_320_f_0 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                            else
                              exact checkChunkSliceP8_sound (by omega) (by decide) chk_320_f_1 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                        | true =>
                            if hb_0 : b < 417 then
                              exact checkChunkSliceP8_sound (by omega) (by decide) chk_320_t_0 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                            else
                              exact checkChunkSliceP8_sound (by omega) (by decide) chk_320_t_1 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                      else
                        if ha_11 : a < 384 then
                          cases sa with
                          | false =>
                              exact checkChunkSliceP8_sound (by omega) (by decide) chk_352_f_0 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                          | true =>
                              exact checkChunkSliceP8_sound (by omega) (by decide) chk_352_t_0 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                        else
                          if ha_12 : a < 416 then
                            cases sa with
                            | false =>
                                exact checkChunkSliceP8_sound (by omega) (by decide) chk_384_f_0 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                            | true =>
                                exact checkChunkSliceP8_sound (by omega) (by decide) chk_384_t_0 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                          else
                            if ha_13 : a < 448 then
                              cases sa with
                              | false =>
                                  exact checkChunkSliceP8_sound (by omega) (by decide) chk_416_f_0 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                              | true =>
                                  exact checkChunkSliceP8_sound (by omega) (by decide) chk_416_t_0 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                            else
                              if ha_14 : a < 480 then
                                cases sa with
                                | false =>
                                    exact checkChunkSliceP8_sound (by omega) (by decide) chk_448_f_0 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                                | true =>
                                    exact checkChunkSliceP8_sound (by omega) (by decide) chk_448_t_0 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                              else
                                cases sa with
                                | false =>
                                  exact checkChunkSliceP8_sound (by omega) (by decide) chk_480_f_0 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                                | true =>
                                  exact checkChunkSliceP8_sound (by omega) (by decide) chk_480_t_0 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb

end RhoFloor.Push8CertK0HiC
