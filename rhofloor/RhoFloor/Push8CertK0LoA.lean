module

public import RhoFloor.Push8CertCore

/-!
# Push #8 Parallel 4-Coord Worker `Push8CertK0LoA` (`K0Lo`, `a ∈ [0, 48)`)
-/

@[expose] public section

set_option maxRecDepth 65536

namespace RhoFloor.Push8CertK0LoA

open RhoFloor.Push8CertCore

private theorem chk_0_f_0 : checkChunkSliceP8 vsK0LoP8 240 0 16 false 1 32 = true := by decide +kernel
private theorem chk_0_f_1 : checkChunkSliceP8 vsK0LoP8 240 0 16 false 33 32 = true := by decide +kernel
private theorem chk_0_f_2 : checkChunkSliceP8 vsK0LoP8 240 0 16 false 65 32 = true := by decide +kernel
private theorem chk_0_f_3 : checkChunkSliceP8 vsK0LoP8 240 0 16 false 97 32 = true := by decide +kernel
private theorem chk_0_f_4 : checkChunkSliceP8 vsK0LoP8 240 0 16 false 129 32 = true := by decide +kernel
private theorem chk_0_f_5 : checkChunkSliceP8 vsK0LoP8 240 0 16 false 161 32 = true := by decide +kernel
private theorem chk_0_f_6 : checkChunkSliceP8 vsK0LoP8 240 0 16 false 193 32 = true := by decide +kernel
private theorem chk_0_f_7 : checkChunkSliceP8 vsK0LoP8 240 0 16 false 225 32 = true := by decide +kernel
private theorem chk_0_f_8 : checkChunkSliceP8 vsK0LoP8 240 0 16 false 257 32 = true := by decide +kernel
private theorem chk_0_f_9 : checkChunkSliceP8 vsK0LoP8 240 0 16 false 289 32 = true := by decide +kernel
private theorem chk_0_f_10 : checkChunkSliceP8 vsK0LoP8 240 0 16 false 321 32 = true := by decide +kernel
private theorem chk_0_f_11 : checkChunkSliceP8 vsK0LoP8 240 0 16 false 353 32 = true := by decide +kernel
private theorem chk_0_f_12 : checkChunkSliceP8 vsK0LoP8 240 0 16 false 385 32 = true := by decide +kernel
private theorem chk_0_f_13 : checkChunkSliceP8 vsK0LoP8 240 0 16 false 417 32 = true := by decide +kernel
private theorem chk_0_f_14 : checkChunkSliceP8 vsK0LoP8 240 0 16 false 449 32 = true := by decide +kernel
private theorem chk_0_f_15 : checkChunkSliceP8 vsK0LoP8 240 0 16 false 481 31 = true := by decide +kernel
private theorem chk_0_t_0 : checkChunkSliceP8 vsK0LoP8 240 0 16 true 1 32 = true := by decide +kernel
private theorem chk_0_t_1 : checkChunkSliceP8 vsK0LoP8 240 0 16 true 33 32 = true := by decide +kernel
private theorem chk_0_t_2 : checkChunkSliceP8 vsK0LoP8 240 0 16 true 65 32 = true := by decide +kernel
private theorem chk_0_t_3 : checkChunkSliceP8 vsK0LoP8 240 0 16 true 97 32 = true := by decide +kernel
private theorem chk_0_t_4 : checkChunkSliceP8 vsK0LoP8 240 0 16 true 129 32 = true := by decide +kernel
private theorem chk_0_t_5 : checkChunkSliceP8 vsK0LoP8 240 0 16 true 161 32 = true := by decide +kernel
private theorem chk_0_t_6 : checkChunkSliceP8 vsK0LoP8 240 0 16 true 193 32 = true := by decide +kernel
private theorem chk_0_t_7 : checkChunkSliceP8 vsK0LoP8 240 0 16 true 225 32 = true := by decide +kernel
private theorem chk_0_t_8 : checkChunkSliceP8 vsK0LoP8 240 0 16 true 257 32 = true := by decide +kernel
private theorem chk_0_t_9 : checkChunkSliceP8 vsK0LoP8 240 0 16 true 289 32 = true := by decide +kernel
private theorem chk_0_t_10 : checkChunkSliceP8 vsK0LoP8 240 0 16 true 321 32 = true := by decide +kernel
private theorem chk_0_t_11 : checkChunkSliceP8 vsK0LoP8 240 0 16 true 353 32 = true := by decide +kernel
private theorem chk_0_t_12 : checkChunkSliceP8 vsK0LoP8 240 0 16 true 385 32 = true := by decide +kernel
private theorem chk_0_t_13 : checkChunkSliceP8 vsK0LoP8 240 0 16 true 417 32 = true := by decide +kernel
private theorem chk_0_t_14 : checkChunkSliceP8 vsK0LoP8 240 0 16 true 449 32 = true := by decide +kernel
private theorem chk_0_t_15 : checkChunkSliceP8 vsK0LoP8 240 0 16 true 481 31 = true := by decide +kernel
private theorem chk_16_f_0 : checkChunkSliceP8 vsK0LoP8 240 16 16 false 17 32 = true := by decide +kernel
private theorem chk_16_f_1 : checkChunkSliceP8 vsK0LoP8 240 16 16 false 49 32 = true := by decide +kernel
private theorem chk_16_f_2 : checkChunkSliceP8 vsK0LoP8 240 16 16 false 81 32 = true := by decide +kernel
private theorem chk_16_f_3 : checkChunkSliceP8 vsK0LoP8 240 16 16 false 113 32 = true := by decide +kernel
private theorem chk_16_f_4 : checkChunkSliceP8 vsK0LoP8 240 16 16 false 145 32 = true := by decide +kernel
private theorem chk_16_f_5 : checkChunkSliceP8 vsK0LoP8 240 16 16 false 177 32 = true := by decide +kernel
private theorem chk_16_f_6 : checkChunkSliceP8 vsK0LoP8 240 16 16 false 209 32 = true := by decide +kernel
private theorem chk_16_f_7 : checkChunkSliceP8 vsK0LoP8 240 16 16 false 241 32 = true := by decide +kernel
private theorem chk_16_f_8 : checkChunkSliceP8 vsK0LoP8 240 16 16 false 273 32 = true := by decide +kernel
private theorem chk_16_f_9 : checkChunkSliceP8 vsK0LoP8 240 16 16 false 305 32 = true := by decide +kernel
private theorem chk_16_f_10 : checkChunkSliceP8 vsK0LoP8 240 16 16 false 337 32 = true := by decide +kernel
private theorem chk_16_f_11 : checkChunkSliceP8 vsK0LoP8 240 16 16 false 369 32 = true := by decide +kernel
private theorem chk_16_f_12 : checkChunkSliceP8 vsK0LoP8 240 16 16 false 401 32 = true := by decide +kernel
private theorem chk_16_f_13 : checkChunkSliceP8 vsK0LoP8 240 16 16 false 433 32 = true := by decide +kernel
private theorem chk_16_f_14 : checkChunkSliceP8 vsK0LoP8 240 16 16 false 465 32 = true := by decide +kernel
private theorem chk_16_f_15 : checkChunkSliceP8 vsK0LoP8 240 16 16 false 497 15 = true := by decide +kernel
private theorem chk_16_t_0 : checkChunkSliceP8 vsK0LoP8 240 16 16 true 17 32 = true := by decide +kernel
private theorem chk_16_t_1 : checkChunkSliceP8 vsK0LoP8 240 16 16 true 49 32 = true := by decide +kernel
private theorem chk_16_t_2 : checkChunkSliceP8 vsK0LoP8 240 16 16 true 81 32 = true := by decide +kernel
private theorem chk_16_t_3 : checkChunkSliceP8 vsK0LoP8 240 16 16 true 113 32 = true := by decide +kernel
private theorem chk_16_t_4 : checkChunkSliceP8 vsK0LoP8 240 16 16 true 145 32 = true := by decide +kernel
private theorem chk_16_t_5 : checkChunkSliceP8 vsK0LoP8 240 16 16 true 177 32 = true := by decide +kernel
private theorem chk_16_t_6 : checkChunkSliceP8 vsK0LoP8 240 16 16 true 209 32 = true := by decide +kernel
private theorem chk_16_t_7 : checkChunkSliceP8 vsK0LoP8 240 16 16 true 241 32 = true := by decide +kernel
private theorem chk_16_t_8 : checkChunkSliceP8 vsK0LoP8 240 16 16 true 273 32 = true := by decide +kernel
private theorem chk_16_t_9 : checkChunkSliceP8 vsK0LoP8 240 16 16 true 305 32 = true := by decide +kernel
private theorem chk_16_t_10 : checkChunkSliceP8 vsK0LoP8 240 16 16 true 337 32 = true := by decide +kernel
private theorem chk_16_t_11 : checkChunkSliceP8 vsK0LoP8 240 16 16 true 369 32 = true := by decide +kernel
private theorem chk_16_t_12 : checkChunkSliceP8 vsK0LoP8 240 16 16 true 401 32 = true := by decide +kernel
private theorem chk_16_t_13 : checkChunkSliceP8 vsK0LoP8 240 16 16 true 433 32 = true := by decide +kernel
private theorem chk_16_t_14 : checkChunkSliceP8 vsK0LoP8 240 16 16 true 465 32 = true := by decide +kernel
private theorem chk_16_t_15 : checkChunkSliceP8 vsK0LoP8 240 16 16 true 497 15 = true := by decide +kernel
private theorem chk_32_f_0 : checkChunkSliceP8 vsK0LoP8 240 32 16 false 33 36 = true := by decide +kernel
private theorem chk_32_f_1 : checkChunkSliceP8 vsK0LoP8 240 32 16 false 69 36 = true := by decide +kernel
private theorem chk_32_f_2 : checkChunkSliceP8 vsK0LoP8 240 32 16 false 105 36 = true := by decide +kernel
private theorem chk_32_f_3 : checkChunkSliceP8 vsK0LoP8 240 32 16 false 141 36 = true := by decide +kernel
private theorem chk_32_f_4 : checkChunkSliceP8 vsK0LoP8 240 32 16 false 177 36 = true := by decide +kernel
private theorem chk_32_f_5 : checkChunkSliceP8 vsK0LoP8 240 32 16 false 213 36 = true := by decide +kernel
private theorem chk_32_f_6 : checkChunkSliceP8 vsK0LoP8 240 32 16 false 249 36 = true := by decide +kernel
private theorem chk_32_f_7 : checkChunkSliceP8 vsK0LoP8 240 32 16 false 285 36 = true := by decide +kernel
private theorem chk_32_f_8 : checkChunkSliceP8 vsK0LoP8 240 32 16 false 321 36 = true := by decide +kernel
private theorem chk_32_f_9 : checkChunkSliceP8 vsK0LoP8 240 32 16 false 357 36 = true := by decide +kernel
private theorem chk_32_f_10 : checkChunkSliceP8 vsK0LoP8 240 32 16 false 393 36 = true := by decide +kernel
private theorem chk_32_f_11 : checkChunkSliceP8 vsK0LoP8 240 32 16 false 429 36 = true := by decide +kernel
private theorem chk_32_f_12 : checkChunkSliceP8 vsK0LoP8 240 32 16 false 465 36 = true := by decide +kernel
private theorem chk_32_f_13 : checkChunkSliceP8 vsK0LoP8 240 32 16 false 501 11 = true := by decide +kernel
private theorem chk_32_t_0 : checkChunkSliceP8 vsK0LoP8 240 32 16 true 33 36 = true := by decide +kernel
private theorem chk_32_t_1 : checkChunkSliceP8 vsK0LoP8 240 32 16 true 69 36 = true := by decide +kernel
private theorem chk_32_t_2 : checkChunkSliceP8 vsK0LoP8 240 32 16 true 105 36 = true := by decide +kernel
private theorem chk_32_t_3 : checkChunkSliceP8 vsK0LoP8 240 32 16 true 141 36 = true := by decide +kernel
private theorem chk_32_t_4 : checkChunkSliceP8 vsK0LoP8 240 32 16 true 177 36 = true := by decide +kernel
private theorem chk_32_t_5 : checkChunkSliceP8 vsK0LoP8 240 32 16 true 213 36 = true := by decide +kernel
private theorem chk_32_t_6 : checkChunkSliceP8 vsK0LoP8 240 32 16 true 249 36 = true := by decide +kernel
private theorem chk_32_t_7 : checkChunkSliceP8 vsK0LoP8 240 32 16 true 285 36 = true := by decide +kernel
private theorem chk_32_t_8 : checkChunkSliceP8 vsK0LoP8 240 32 16 true 321 36 = true := by decide +kernel
private theorem chk_32_t_9 : checkChunkSliceP8 vsK0LoP8 240 32 16 true 357 36 = true := by decide +kernel
private theorem chk_32_t_10 : checkChunkSliceP8 vsK0LoP8 240 32 16 true 393 36 = true := by decide +kernel
private theorem chk_32_t_11 : checkChunkSliceP8 vsK0LoP8 240 32 16 true 429 36 = true := by decide +kernel
private theorem chk_32_t_12 : checkChunkSliceP8 vsK0LoP8 240 32 16 true 465 36 = true := by decide +kernel
private theorem chk_32_t_13 : checkChunkSliceP8 vsK0LoP8 240 32 16 true 501 11 = true := by decide +kernel

theorem cert_K0Lo_A_ordered
    (a b c d : ℕ) (sa sb qpair : Bool)
    (ha_lo : 0 ≤ a) (ha_hi : a < 48)
    (hab : a < b) (hb : b < 512) (hac : a < c) (hcd : c < d) (hd : d < 512)
    (hcb : c ≠ b) (hdb : d ≠ b) :
    ∃ v ∈ vsK0LoP8, v.testBit a = sa ∧ v.testBit b = sb ∧ v.testBit c = qpair ∧ v.testBit d = qpair := by
  if ha_0 : a < 16 then
    cases sa with
    | false =>
        if hb_0 : b < 33 then
          exact checkChunkSliceP8_sound (by omega) (by decide) chk_0_f_0 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
        else
          if hb_1 : b < 65 then
            exact checkChunkSliceP8_sound (by omega) (by decide) chk_0_f_1 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
          else
            if hb_2 : b < 97 then
              exact checkChunkSliceP8_sound (by omega) (by decide) chk_0_f_2 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
            else
              if hb_3 : b < 129 then
                exact checkChunkSliceP8_sound (by omega) (by decide) chk_0_f_3 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
              else
                if hb_4 : b < 161 then
                  exact checkChunkSliceP8_sound (by omega) (by decide) chk_0_f_4 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                else
                  if hb_5 : b < 193 then
                    exact checkChunkSliceP8_sound (by omega) (by decide) chk_0_f_5 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                  else
                    if hb_6 : b < 225 then
                      exact checkChunkSliceP8_sound (by omega) (by decide) chk_0_f_6 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                    else
                      if hb_7 : b < 257 then
                        exact checkChunkSliceP8_sound (by omega) (by decide) chk_0_f_7 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                      else
                        if hb_8 : b < 289 then
                          exact checkChunkSliceP8_sound (by omega) (by decide) chk_0_f_8 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                        else
                          if hb_9 : b < 321 then
                            exact checkChunkSliceP8_sound (by omega) (by decide) chk_0_f_9 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                          else
                            if hb_10 : b < 353 then
                              exact checkChunkSliceP8_sound (by omega) (by decide) chk_0_f_10 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                            else
                              if hb_11 : b < 385 then
                                exact checkChunkSliceP8_sound (by omega) (by decide) chk_0_f_11 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                              else
                                if hb_12 : b < 417 then
                                  exact checkChunkSliceP8_sound (by omega) (by decide) chk_0_f_12 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                                else
                                  if hb_13 : b < 449 then
                                    exact checkChunkSliceP8_sound (by omega) (by decide) chk_0_f_13 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                                  else
                                    if hb_14 : b < 481 then
                                      exact checkChunkSliceP8_sound (by omega) (by decide) chk_0_f_14 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                                    else
                                      exact checkChunkSliceP8_sound (by omega) (by decide) chk_0_f_15 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
    | true =>
        if hb_0 : b < 33 then
          exact checkChunkSliceP8_sound (by omega) (by decide) chk_0_t_0 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
        else
          if hb_1 : b < 65 then
            exact checkChunkSliceP8_sound (by omega) (by decide) chk_0_t_1 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
          else
            if hb_2 : b < 97 then
              exact checkChunkSliceP8_sound (by omega) (by decide) chk_0_t_2 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
            else
              if hb_3 : b < 129 then
                exact checkChunkSliceP8_sound (by omega) (by decide) chk_0_t_3 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
              else
                if hb_4 : b < 161 then
                  exact checkChunkSliceP8_sound (by omega) (by decide) chk_0_t_4 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                else
                  if hb_5 : b < 193 then
                    exact checkChunkSliceP8_sound (by omega) (by decide) chk_0_t_5 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                  else
                    if hb_6 : b < 225 then
                      exact checkChunkSliceP8_sound (by omega) (by decide) chk_0_t_6 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                    else
                      if hb_7 : b < 257 then
                        exact checkChunkSliceP8_sound (by omega) (by decide) chk_0_t_7 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                      else
                        if hb_8 : b < 289 then
                          exact checkChunkSliceP8_sound (by omega) (by decide) chk_0_t_8 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                        else
                          if hb_9 : b < 321 then
                            exact checkChunkSliceP8_sound (by omega) (by decide) chk_0_t_9 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                          else
                            if hb_10 : b < 353 then
                              exact checkChunkSliceP8_sound (by omega) (by decide) chk_0_t_10 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                            else
                              if hb_11 : b < 385 then
                                exact checkChunkSliceP8_sound (by omega) (by decide) chk_0_t_11 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                              else
                                if hb_12 : b < 417 then
                                  exact checkChunkSliceP8_sound (by omega) (by decide) chk_0_t_12 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                                else
                                  if hb_13 : b < 449 then
                                    exact checkChunkSliceP8_sound (by omega) (by decide) chk_0_t_13 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                                  else
                                    if hb_14 : b < 481 then
                                      exact checkChunkSliceP8_sound (by omega) (by decide) chk_0_t_14 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                                    else
                                      exact checkChunkSliceP8_sound (by omega) (by decide) chk_0_t_15 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
  else
    if ha_1 : a < 32 then
      cases sa with
      | false =>
          if hb_0 : b < 49 then
            exact checkChunkSliceP8_sound (by omega) (by decide) chk_16_f_0 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
          else
            if hb_1 : b < 81 then
              exact checkChunkSliceP8_sound (by omega) (by decide) chk_16_f_1 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
            else
              if hb_2 : b < 113 then
                exact checkChunkSliceP8_sound (by omega) (by decide) chk_16_f_2 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
              else
                if hb_3 : b < 145 then
                  exact checkChunkSliceP8_sound (by omega) (by decide) chk_16_f_3 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                else
                  if hb_4 : b < 177 then
                    exact checkChunkSliceP8_sound (by omega) (by decide) chk_16_f_4 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                  else
                    if hb_5 : b < 209 then
                      exact checkChunkSliceP8_sound (by omega) (by decide) chk_16_f_5 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                    else
                      if hb_6 : b < 241 then
                        exact checkChunkSliceP8_sound (by omega) (by decide) chk_16_f_6 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                      else
                        if hb_7 : b < 273 then
                          exact checkChunkSliceP8_sound (by omega) (by decide) chk_16_f_7 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                        else
                          if hb_8 : b < 305 then
                            exact checkChunkSliceP8_sound (by omega) (by decide) chk_16_f_8 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                          else
                            if hb_9 : b < 337 then
                              exact checkChunkSliceP8_sound (by omega) (by decide) chk_16_f_9 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                            else
                              if hb_10 : b < 369 then
                                exact checkChunkSliceP8_sound (by omega) (by decide) chk_16_f_10 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                              else
                                if hb_11 : b < 401 then
                                  exact checkChunkSliceP8_sound (by omega) (by decide) chk_16_f_11 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                                else
                                  if hb_12 : b < 433 then
                                    exact checkChunkSliceP8_sound (by omega) (by decide) chk_16_f_12 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                                  else
                                    if hb_13 : b < 465 then
                                      exact checkChunkSliceP8_sound (by omega) (by decide) chk_16_f_13 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                                    else
                                      if hb_14 : b < 497 then
                                        exact checkChunkSliceP8_sound (by omega) (by decide) chk_16_f_14 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                                      else
                                        exact checkChunkSliceP8_sound (by omega) (by decide) chk_16_f_15 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
      | true =>
          if hb_0 : b < 49 then
            exact checkChunkSliceP8_sound (by omega) (by decide) chk_16_t_0 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
          else
            if hb_1 : b < 81 then
              exact checkChunkSliceP8_sound (by omega) (by decide) chk_16_t_1 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
            else
              if hb_2 : b < 113 then
                exact checkChunkSliceP8_sound (by omega) (by decide) chk_16_t_2 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
              else
                if hb_3 : b < 145 then
                  exact checkChunkSliceP8_sound (by omega) (by decide) chk_16_t_3 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                else
                  if hb_4 : b < 177 then
                    exact checkChunkSliceP8_sound (by omega) (by decide) chk_16_t_4 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                  else
                    if hb_5 : b < 209 then
                      exact checkChunkSliceP8_sound (by omega) (by decide) chk_16_t_5 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                    else
                      if hb_6 : b < 241 then
                        exact checkChunkSliceP8_sound (by omega) (by decide) chk_16_t_6 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                      else
                        if hb_7 : b < 273 then
                          exact checkChunkSliceP8_sound (by omega) (by decide) chk_16_t_7 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                        else
                          if hb_8 : b < 305 then
                            exact checkChunkSliceP8_sound (by omega) (by decide) chk_16_t_8 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                          else
                            if hb_9 : b < 337 then
                              exact checkChunkSliceP8_sound (by omega) (by decide) chk_16_t_9 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                            else
                              if hb_10 : b < 369 then
                                exact checkChunkSliceP8_sound (by omega) (by decide) chk_16_t_10 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                              else
                                if hb_11 : b < 401 then
                                  exact checkChunkSliceP8_sound (by omega) (by decide) chk_16_t_11 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                                else
                                  if hb_12 : b < 433 then
                                    exact checkChunkSliceP8_sound (by omega) (by decide) chk_16_t_12 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                                  else
                                    if hb_13 : b < 465 then
                                      exact checkChunkSliceP8_sound (by omega) (by decide) chk_16_t_13 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                                    else
                                      if hb_14 : b < 497 then
                                        exact checkChunkSliceP8_sound (by omega) (by decide) chk_16_t_14 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                                      else
                                        exact checkChunkSliceP8_sound (by omega) (by decide) chk_16_t_15 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
    else
      cases sa with
      | false =>
        if hb_0 : b < 69 then
          exact checkChunkSliceP8_sound (by omega) (by decide) chk_32_f_0 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
        else
          if hb_1 : b < 105 then
            exact checkChunkSliceP8_sound (by omega) (by decide) chk_32_f_1 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
          else
            if hb_2 : b < 141 then
              exact checkChunkSliceP8_sound (by omega) (by decide) chk_32_f_2 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
            else
              if hb_3 : b < 177 then
                exact checkChunkSliceP8_sound (by omega) (by decide) chk_32_f_3 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
              else
                if hb_4 : b < 213 then
                  exact checkChunkSliceP8_sound (by omega) (by decide) chk_32_f_4 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                else
                  if hb_5 : b < 249 then
                    exact checkChunkSliceP8_sound (by omega) (by decide) chk_32_f_5 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                  else
                    if hb_6 : b < 285 then
                      exact checkChunkSliceP8_sound (by omega) (by decide) chk_32_f_6 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                    else
                      if hb_7 : b < 321 then
                        exact checkChunkSliceP8_sound (by omega) (by decide) chk_32_f_7 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                      else
                        if hb_8 : b < 357 then
                          exact checkChunkSliceP8_sound (by omega) (by decide) chk_32_f_8 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                        else
                          if hb_9 : b < 393 then
                            exact checkChunkSliceP8_sound (by omega) (by decide) chk_32_f_9 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                          else
                            if hb_10 : b < 429 then
                              exact checkChunkSliceP8_sound (by omega) (by decide) chk_32_f_10 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                            else
                              if hb_11 : b < 465 then
                                exact checkChunkSliceP8_sound (by omega) (by decide) chk_32_f_11 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                              else
                                if hb_12 : b < 501 then
                                  exact checkChunkSliceP8_sound (by omega) (by decide) chk_32_f_12 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                                else
                                  exact checkChunkSliceP8_sound (by omega) (by decide) chk_32_f_13 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
      | true =>
        if hb_0 : b < 69 then
          exact checkChunkSliceP8_sound (by omega) (by decide) chk_32_t_0 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
        else
          if hb_1 : b < 105 then
            exact checkChunkSliceP8_sound (by omega) (by decide) chk_32_t_1 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
          else
            if hb_2 : b < 141 then
              exact checkChunkSliceP8_sound (by omega) (by decide) chk_32_t_2 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
            else
              if hb_3 : b < 177 then
                exact checkChunkSliceP8_sound (by omega) (by decide) chk_32_t_3 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
              else
                if hb_4 : b < 213 then
                  exact checkChunkSliceP8_sound (by omega) (by decide) chk_32_t_4 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                else
                  if hb_5 : b < 249 then
                    exact checkChunkSliceP8_sound (by omega) (by decide) chk_32_t_5 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                  else
                    if hb_6 : b < 285 then
                      exact checkChunkSliceP8_sound (by omega) (by decide) chk_32_t_6 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                    else
                      if hb_7 : b < 321 then
                        exact checkChunkSliceP8_sound (by omega) (by decide) chk_32_t_7 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                      else
                        if hb_8 : b < 357 then
                          exact checkChunkSliceP8_sound (by omega) (by decide) chk_32_t_8 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                        else
                          if hb_9 : b < 393 then
                            exact checkChunkSliceP8_sound (by omega) (by decide) chk_32_t_9 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                          else
                            if hb_10 : b < 429 then
                              exact checkChunkSliceP8_sound (by omega) (by decide) chk_32_t_10 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                            else
                              if hb_11 : b < 465 then
                                exact checkChunkSliceP8_sound (by omega) (by decide) chk_32_t_11 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                              else
                                if hb_12 : b < 501 then
                                  exact checkChunkSliceP8_sound (by omega) (by decide) chk_32_t_12 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                                else
                                  exact checkChunkSliceP8_sound (by omega) (by decide) chk_32_t_13 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb

end RhoFloor.Push8CertK0LoA
