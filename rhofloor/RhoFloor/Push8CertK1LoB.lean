module

public import RhoFloor.Push8CertCore

/-!
# Push #8 Parallel 4-Coord Worker `Push8CertK1LoB` (`K1Lo`, `a ∈ [48, 128)`)
-/

@[expose] public section

set_option maxRecDepth 65536

namespace RhoFloor.Push8CertK1LoB

open RhoFloor.Push8CertCore

private theorem chk_48_f_0 : checkChunkSliceP8 vsK1LoP8 240 48 16 false 49 36 = true := by decide +kernel
private theorem chk_48_f_1 : checkChunkSliceP8 vsK1LoP8 240 48 16 false 85 36 = true := by decide +kernel
private theorem chk_48_f_2 : checkChunkSliceP8 vsK1LoP8 240 48 16 false 121 36 = true := by decide +kernel
private theorem chk_48_f_3 : checkChunkSliceP8 vsK1LoP8 240 48 16 false 157 36 = true := by decide +kernel
private theorem chk_48_f_4 : checkChunkSliceP8 vsK1LoP8 240 48 16 false 193 36 = true := by decide +kernel
private theorem chk_48_f_5 : checkChunkSliceP8 vsK1LoP8 240 48 16 false 229 36 = true := by decide +kernel
private theorem chk_48_f_6 : checkChunkSliceP8 vsK1LoP8 240 48 16 false 265 36 = true := by decide +kernel
private theorem chk_48_f_7 : checkChunkSliceP8 vsK1LoP8 240 48 16 false 301 36 = true := by decide +kernel
private theorem chk_48_f_8 : checkChunkSliceP8 vsK1LoP8 240 48 16 false 337 36 = true := by decide +kernel
private theorem chk_48_f_9 : checkChunkSliceP8 vsK1LoP8 240 48 16 false 373 36 = true := by decide +kernel
private theorem chk_48_f_10 : checkChunkSliceP8 vsK1LoP8 240 48 16 false 409 36 = true := by decide +kernel
private theorem chk_48_f_11 : checkChunkSliceP8 vsK1LoP8 240 48 16 false 445 36 = true := by decide +kernel
private theorem chk_48_f_12 : checkChunkSliceP8 vsK1LoP8 240 48 16 false 481 31 = true := by decide +kernel
private theorem chk_48_t_0 : checkChunkSliceP8 vsK1LoP8 240 48 16 true 49 36 = true := by decide +kernel
private theorem chk_48_t_1 : checkChunkSliceP8 vsK1LoP8 240 48 16 true 85 36 = true := by decide +kernel
private theorem chk_48_t_2 : checkChunkSliceP8 vsK1LoP8 240 48 16 true 121 36 = true := by decide +kernel
private theorem chk_48_t_3 : checkChunkSliceP8 vsK1LoP8 240 48 16 true 157 36 = true := by decide +kernel
private theorem chk_48_t_4 : checkChunkSliceP8 vsK1LoP8 240 48 16 true 193 36 = true := by decide +kernel
private theorem chk_48_t_5 : checkChunkSliceP8 vsK1LoP8 240 48 16 true 229 36 = true := by decide +kernel
private theorem chk_48_t_6 : checkChunkSliceP8 vsK1LoP8 240 48 16 true 265 36 = true := by decide +kernel
private theorem chk_48_t_7 : checkChunkSliceP8 vsK1LoP8 240 48 16 true 301 36 = true := by decide +kernel
private theorem chk_48_t_8 : checkChunkSliceP8 vsK1LoP8 240 48 16 true 337 36 = true := by decide +kernel
private theorem chk_48_t_9 : checkChunkSliceP8 vsK1LoP8 240 48 16 true 373 36 = true := by decide +kernel
private theorem chk_48_t_10 : checkChunkSliceP8 vsK1LoP8 240 48 16 true 409 36 = true := by decide +kernel
private theorem chk_48_t_11 : checkChunkSliceP8 vsK1LoP8 240 48 16 true 445 36 = true := by decide +kernel
private theorem chk_48_t_12 : checkChunkSliceP8 vsK1LoP8 240 48 16 true 481 31 = true := by decide +kernel
private theorem chk_64_f_0 : checkChunkSliceP8 vsK1LoP8 240 64 16 false 65 40 = true := by decide +kernel
private theorem chk_64_f_1 : checkChunkSliceP8 vsK1LoP8 240 64 16 false 105 40 = true := by decide +kernel
private theorem chk_64_f_2 : checkChunkSliceP8 vsK1LoP8 240 64 16 false 145 40 = true := by decide +kernel
private theorem chk_64_f_3 : checkChunkSliceP8 vsK1LoP8 240 64 16 false 185 40 = true := by decide +kernel
private theorem chk_64_f_4 : checkChunkSliceP8 vsK1LoP8 240 64 16 false 225 40 = true := by decide +kernel
private theorem chk_64_f_5 : checkChunkSliceP8 vsK1LoP8 240 64 16 false 265 40 = true := by decide +kernel
private theorem chk_64_f_6 : checkChunkSliceP8 vsK1LoP8 240 64 16 false 305 40 = true := by decide +kernel
private theorem chk_64_f_7 : checkChunkSliceP8 vsK1LoP8 240 64 16 false 345 40 = true := by decide +kernel
private theorem chk_64_f_8 : checkChunkSliceP8 vsK1LoP8 240 64 16 false 385 40 = true := by decide +kernel
private theorem chk_64_f_9 : checkChunkSliceP8 vsK1LoP8 240 64 16 false 425 40 = true := by decide +kernel
private theorem chk_64_f_10 : checkChunkSliceP8 vsK1LoP8 240 64 16 false 465 40 = true := by decide +kernel
private theorem chk_64_f_11 : checkChunkSliceP8 vsK1LoP8 240 64 16 false 505 7 = true := by decide +kernel
private theorem chk_64_t_0 : checkChunkSliceP8 vsK1LoP8 240 64 16 true 65 40 = true := by decide +kernel
private theorem chk_64_t_1 : checkChunkSliceP8 vsK1LoP8 240 64 16 true 105 40 = true := by decide +kernel
private theorem chk_64_t_2 : checkChunkSliceP8 vsK1LoP8 240 64 16 true 145 40 = true := by decide +kernel
private theorem chk_64_t_3 : checkChunkSliceP8 vsK1LoP8 240 64 16 true 185 40 = true := by decide +kernel
private theorem chk_64_t_4 : checkChunkSliceP8 vsK1LoP8 240 64 16 true 225 40 = true := by decide +kernel
private theorem chk_64_t_5 : checkChunkSliceP8 vsK1LoP8 240 64 16 true 265 40 = true := by decide +kernel
private theorem chk_64_t_6 : checkChunkSliceP8 vsK1LoP8 240 64 16 true 305 40 = true := by decide +kernel
private theorem chk_64_t_7 : checkChunkSliceP8 vsK1LoP8 240 64 16 true 345 40 = true := by decide +kernel
private theorem chk_64_t_8 : checkChunkSliceP8 vsK1LoP8 240 64 16 true 385 40 = true := by decide +kernel
private theorem chk_64_t_9 : checkChunkSliceP8 vsK1LoP8 240 64 16 true 425 40 = true := by decide +kernel
private theorem chk_64_t_10 : checkChunkSliceP8 vsK1LoP8 240 64 16 true 465 40 = true := by decide +kernel
private theorem chk_64_t_11 : checkChunkSliceP8 vsK1LoP8 240 64 16 true 505 7 = true := by decide +kernel
private theorem chk_80_f_0 : checkChunkSliceP8 vsK1LoP8 240 80 16 false 81 44 = true := by decide +kernel
private theorem chk_80_f_1 : checkChunkSliceP8 vsK1LoP8 240 80 16 false 125 44 = true := by decide +kernel
private theorem chk_80_f_2 : checkChunkSliceP8 vsK1LoP8 240 80 16 false 169 44 = true := by decide +kernel
private theorem chk_80_f_3 : checkChunkSliceP8 vsK1LoP8 240 80 16 false 213 44 = true := by decide +kernel
private theorem chk_80_f_4 : checkChunkSliceP8 vsK1LoP8 240 80 16 false 257 44 = true := by decide +kernel
private theorem chk_80_f_5 : checkChunkSliceP8 vsK1LoP8 240 80 16 false 301 44 = true := by decide +kernel
private theorem chk_80_f_6 : checkChunkSliceP8 vsK1LoP8 240 80 16 false 345 44 = true := by decide +kernel
private theorem chk_80_f_7 : checkChunkSliceP8 vsK1LoP8 240 80 16 false 389 44 = true := by decide +kernel
private theorem chk_80_f_8 : checkChunkSliceP8 vsK1LoP8 240 80 16 false 433 44 = true := by decide +kernel
private theorem chk_80_f_9 : checkChunkSliceP8 vsK1LoP8 240 80 16 false 477 35 = true := by decide +kernel
private theorem chk_80_t_0 : checkChunkSliceP8 vsK1LoP8 240 80 16 true 81 44 = true := by decide +kernel
private theorem chk_80_t_1 : checkChunkSliceP8 vsK1LoP8 240 80 16 true 125 44 = true := by decide +kernel
private theorem chk_80_t_2 : checkChunkSliceP8 vsK1LoP8 240 80 16 true 169 44 = true := by decide +kernel
private theorem chk_80_t_3 : checkChunkSliceP8 vsK1LoP8 240 80 16 true 213 44 = true := by decide +kernel
private theorem chk_80_t_4 : checkChunkSliceP8 vsK1LoP8 240 80 16 true 257 44 = true := by decide +kernel
private theorem chk_80_t_5 : checkChunkSliceP8 vsK1LoP8 240 80 16 true 301 44 = true := by decide +kernel
private theorem chk_80_t_6 : checkChunkSliceP8 vsK1LoP8 240 80 16 true 345 44 = true := by decide +kernel
private theorem chk_80_t_7 : checkChunkSliceP8 vsK1LoP8 240 80 16 true 389 44 = true := by decide +kernel
private theorem chk_80_t_8 : checkChunkSliceP8 vsK1LoP8 240 80 16 true 433 44 = true := by decide +kernel
private theorem chk_80_t_9 : checkChunkSliceP8 vsK1LoP8 240 80 16 true 477 35 = true := by decide +kernel
private theorem chk_96_f_0 : checkChunkSliceP8 vsK1LoP8 240 96 16 false 97 48 = true := by decide +kernel
private theorem chk_96_f_1 : checkChunkSliceP8 vsK1LoP8 240 96 16 false 145 48 = true := by decide +kernel
private theorem chk_96_f_2 : checkChunkSliceP8 vsK1LoP8 240 96 16 false 193 48 = true := by decide +kernel
private theorem chk_96_f_3 : checkChunkSliceP8 vsK1LoP8 240 96 16 false 241 48 = true := by decide +kernel
private theorem chk_96_f_4 : checkChunkSliceP8 vsK1LoP8 240 96 16 false 289 48 = true := by decide +kernel
private theorem chk_96_f_5 : checkChunkSliceP8 vsK1LoP8 240 96 16 false 337 48 = true := by decide +kernel
private theorem chk_96_f_6 : checkChunkSliceP8 vsK1LoP8 240 96 16 false 385 48 = true := by decide +kernel
private theorem chk_96_f_7 : checkChunkSliceP8 vsK1LoP8 240 96 16 false 433 48 = true := by decide +kernel
private theorem chk_96_f_8 : checkChunkSliceP8 vsK1LoP8 240 96 16 false 481 31 = true := by decide +kernel
private theorem chk_96_t_0 : checkChunkSliceP8 vsK1LoP8 240 96 16 true 97 48 = true := by decide +kernel
private theorem chk_96_t_1 : checkChunkSliceP8 vsK1LoP8 240 96 16 true 145 48 = true := by decide +kernel
private theorem chk_96_t_2 : checkChunkSliceP8 vsK1LoP8 240 96 16 true 193 48 = true := by decide +kernel
private theorem chk_96_t_3 : checkChunkSliceP8 vsK1LoP8 240 96 16 true 241 48 = true := by decide +kernel
private theorem chk_96_t_4 : checkChunkSliceP8 vsK1LoP8 240 96 16 true 289 48 = true := by decide +kernel
private theorem chk_96_t_5 : checkChunkSliceP8 vsK1LoP8 240 96 16 true 337 48 = true := by decide +kernel
private theorem chk_96_t_6 : checkChunkSliceP8 vsK1LoP8 240 96 16 true 385 48 = true := by decide +kernel
private theorem chk_96_t_7 : checkChunkSliceP8 vsK1LoP8 240 96 16 true 433 48 = true := by decide +kernel
private theorem chk_96_t_8 : checkChunkSliceP8 vsK1LoP8 240 96 16 true 481 31 = true := by decide +kernel
private theorem chk_112_f_0 : checkChunkSliceP8 vsK1LoP8 240 112 16 false 113 56 = true := by decide +kernel
private theorem chk_112_f_1 : checkChunkSliceP8 vsK1LoP8 240 112 16 false 169 56 = true := by decide +kernel
private theorem chk_112_f_2 : checkChunkSliceP8 vsK1LoP8 240 112 16 false 225 56 = true := by decide +kernel
private theorem chk_112_f_3 : checkChunkSliceP8 vsK1LoP8 240 112 16 false 281 56 = true := by decide +kernel
private theorem chk_112_f_4 : checkChunkSliceP8 vsK1LoP8 240 112 16 false 337 56 = true := by decide +kernel
private theorem chk_112_f_5 : checkChunkSliceP8 vsK1LoP8 240 112 16 false 393 56 = true := by decide +kernel
private theorem chk_112_f_6 : checkChunkSliceP8 vsK1LoP8 240 112 16 false 449 56 = true := by decide +kernel
private theorem chk_112_f_7 : checkChunkSliceP8 vsK1LoP8 240 112 16 false 505 7 = true := by decide +kernel
private theorem chk_112_t_0 : checkChunkSliceP8 vsK1LoP8 240 112 16 true 113 56 = true := by decide +kernel
private theorem chk_112_t_1 : checkChunkSliceP8 vsK1LoP8 240 112 16 true 169 56 = true := by decide +kernel
private theorem chk_112_t_2 : checkChunkSliceP8 vsK1LoP8 240 112 16 true 225 56 = true := by decide +kernel
private theorem chk_112_t_3 : checkChunkSliceP8 vsK1LoP8 240 112 16 true 281 56 = true := by decide +kernel
private theorem chk_112_t_4 : checkChunkSliceP8 vsK1LoP8 240 112 16 true 337 56 = true := by decide +kernel
private theorem chk_112_t_5 : checkChunkSliceP8 vsK1LoP8 240 112 16 true 393 56 = true := by decide +kernel
private theorem chk_112_t_6 : checkChunkSliceP8 vsK1LoP8 240 112 16 true 449 56 = true := by decide +kernel
private theorem chk_112_t_7 : checkChunkSliceP8 vsK1LoP8 240 112 16 true 505 7 = true := by decide +kernel

theorem cert_K1Lo_B_ordered
    (a b c d : ℕ) (sa sb qpair : Bool)
    (ha_lo : 48 ≤ a) (ha_hi : a < 128)
    (hab : a < b) (hb : b < 512) (hac : a < c) (hcd : c < d) (hd : d < 512)
    (hcb : c ≠ b) (hdb : d ≠ b) :
    ∃ v ∈ vsK1LoP8, v.testBit a = sa ∧ v.testBit b = sb ∧ v.testBit c = qpair ∧ v.testBit d = qpair := by
  if ha_0 : a < 64 then
    cases sa with
    | false =>
        if hb_0 : b < 85 then
          exact checkChunkSliceP8_sound (by omega) (by decide) chk_48_f_0 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
        else
          if hb_1 : b < 121 then
            exact checkChunkSliceP8_sound (by omega) (by decide) chk_48_f_1 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
          else
            if hb_2 : b < 157 then
              exact checkChunkSliceP8_sound (by omega) (by decide) chk_48_f_2 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
            else
              if hb_3 : b < 193 then
                exact checkChunkSliceP8_sound (by omega) (by decide) chk_48_f_3 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
              else
                if hb_4 : b < 229 then
                  exact checkChunkSliceP8_sound (by omega) (by decide) chk_48_f_4 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                else
                  if hb_5 : b < 265 then
                    exact checkChunkSliceP8_sound (by omega) (by decide) chk_48_f_5 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                  else
                    if hb_6 : b < 301 then
                      exact checkChunkSliceP8_sound (by omega) (by decide) chk_48_f_6 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                    else
                      if hb_7 : b < 337 then
                        exact checkChunkSliceP8_sound (by omega) (by decide) chk_48_f_7 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                      else
                        if hb_8 : b < 373 then
                          exact checkChunkSliceP8_sound (by omega) (by decide) chk_48_f_8 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                        else
                          if hb_9 : b < 409 then
                            exact checkChunkSliceP8_sound (by omega) (by decide) chk_48_f_9 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                          else
                            if hb_10 : b < 445 then
                              exact checkChunkSliceP8_sound (by omega) (by decide) chk_48_f_10 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                            else
                              if hb_11 : b < 481 then
                                exact checkChunkSliceP8_sound (by omega) (by decide) chk_48_f_11 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                              else
                                exact checkChunkSliceP8_sound (by omega) (by decide) chk_48_f_12 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
    | true =>
        if hb_0 : b < 85 then
          exact checkChunkSliceP8_sound (by omega) (by decide) chk_48_t_0 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
        else
          if hb_1 : b < 121 then
            exact checkChunkSliceP8_sound (by omega) (by decide) chk_48_t_1 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
          else
            if hb_2 : b < 157 then
              exact checkChunkSliceP8_sound (by omega) (by decide) chk_48_t_2 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
            else
              if hb_3 : b < 193 then
                exact checkChunkSliceP8_sound (by omega) (by decide) chk_48_t_3 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
              else
                if hb_4 : b < 229 then
                  exact checkChunkSliceP8_sound (by omega) (by decide) chk_48_t_4 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                else
                  if hb_5 : b < 265 then
                    exact checkChunkSliceP8_sound (by omega) (by decide) chk_48_t_5 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                  else
                    if hb_6 : b < 301 then
                      exact checkChunkSliceP8_sound (by omega) (by decide) chk_48_t_6 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                    else
                      if hb_7 : b < 337 then
                        exact checkChunkSliceP8_sound (by omega) (by decide) chk_48_t_7 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                      else
                        if hb_8 : b < 373 then
                          exact checkChunkSliceP8_sound (by omega) (by decide) chk_48_t_8 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                        else
                          if hb_9 : b < 409 then
                            exact checkChunkSliceP8_sound (by omega) (by decide) chk_48_t_9 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                          else
                            if hb_10 : b < 445 then
                              exact checkChunkSliceP8_sound (by omega) (by decide) chk_48_t_10 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                            else
                              if hb_11 : b < 481 then
                                exact checkChunkSliceP8_sound (by omega) (by decide) chk_48_t_11 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                              else
                                exact checkChunkSliceP8_sound (by omega) (by decide) chk_48_t_12 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
  else
    if ha_1 : a < 80 then
      cases sa with
      | false =>
          if hb_0 : b < 105 then
            exact checkChunkSliceP8_sound (by omega) (by decide) chk_64_f_0 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
          else
            if hb_1 : b < 145 then
              exact checkChunkSliceP8_sound (by omega) (by decide) chk_64_f_1 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
            else
              if hb_2 : b < 185 then
                exact checkChunkSliceP8_sound (by omega) (by decide) chk_64_f_2 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
              else
                if hb_3 : b < 225 then
                  exact checkChunkSliceP8_sound (by omega) (by decide) chk_64_f_3 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                else
                  if hb_4 : b < 265 then
                    exact checkChunkSliceP8_sound (by omega) (by decide) chk_64_f_4 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                  else
                    if hb_5 : b < 305 then
                      exact checkChunkSliceP8_sound (by omega) (by decide) chk_64_f_5 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                    else
                      if hb_6 : b < 345 then
                        exact checkChunkSliceP8_sound (by omega) (by decide) chk_64_f_6 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                      else
                        if hb_7 : b < 385 then
                          exact checkChunkSliceP8_sound (by omega) (by decide) chk_64_f_7 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                        else
                          if hb_8 : b < 425 then
                            exact checkChunkSliceP8_sound (by omega) (by decide) chk_64_f_8 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                          else
                            if hb_9 : b < 465 then
                              exact checkChunkSliceP8_sound (by omega) (by decide) chk_64_f_9 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                            else
                              if hb_10 : b < 505 then
                                exact checkChunkSliceP8_sound (by omega) (by decide) chk_64_f_10 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                              else
                                exact checkChunkSliceP8_sound (by omega) (by decide) chk_64_f_11 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
      | true =>
          if hb_0 : b < 105 then
            exact checkChunkSliceP8_sound (by omega) (by decide) chk_64_t_0 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
          else
            if hb_1 : b < 145 then
              exact checkChunkSliceP8_sound (by omega) (by decide) chk_64_t_1 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
            else
              if hb_2 : b < 185 then
                exact checkChunkSliceP8_sound (by omega) (by decide) chk_64_t_2 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
              else
                if hb_3 : b < 225 then
                  exact checkChunkSliceP8_sound (by omega) (by decide) chk_64_t_3 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                else
                  if hb_4 : b < 265 then
                    exact checkChunkSliceP8_sound (by omega) (by decide) chk_64_t_4 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                  else
                    if hb_5 : b < 305 then
                      exact checkChunkSliceP8_sound (by omega) (by decide) chk_64_t_5 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                    else
                      if hb_6 : b < 345 then
                        exact checkChunkSliceP8_sound (by omega) (by decide) chk_64_t_6 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                      else
                        if hb_7 : b < 385 then
                          exact checkChunkSliceP8_sound (by omega) (by decide) chk_64_t_7 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                        else
                          if hb_8 : b < 425 then
                            exact checkChunkSliceP8_sound (by omega) (by decide) chk_64_t_8 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                          else
                            if hb_9 : b < 465 then
                              exact checkChunkSliceP8_sound (by omega) (by decide) chk_64_t_9 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                            else
                              if hb_10 : b < 505 then
                                exact checkChunkSliceP8_sound (by omega) (by decide) chk_64_t_10 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                              else
                                exact checkChunkSliceP8_sound (by omega) (by decide) chk_64_t_11 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
    else
      if ha_2 : a < 96 then
        cases sa with
        | false =>
            if hb_0 : b < 125 then
              exact checkChunkSliceP8_sound (by omega) (by decide) chk_80_f_0 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
            else
              if hb_1 : b < 169 then
                exact checkChunkSliceP8_sound (by omega) (by decide) chk_80_f_1 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
              else
                if hb_2 : b < 213 then
                  exact checkChunkSliceP8_sound (by omega) (by decide) chk_80_f_2 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                else
                  if hb_3 : b < 257 then
                    exact checkChunkSliceP8_sound (by omega) (by decide) chk_80_f_3 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                  else
                    if hb_4 : b < 301 then
                      exact checkChunkSliceP8_sound (by omega) (by decide) chk_80_f_4 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                    else
                      if hb_5 : b < 345 then
                        exact checkChunkSliceP8_sound (by omega) (by decide) chk_80_f_5 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                      else
                        if hb_6 : b < 389 then
                          exact checkChunkSliceP8_sound (by omega) (by decide) chk_80_f_6 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                        else
                          if hb_7 : b < 433 then
                            exact checkChunkSliceP8_sound (by omega) (by decide) chk_80_f_7 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                          else
                            if hb_8 : b < 477 then
                              exact checkChunkSliceP8_sound (by omega) (by decide) chk_80_f_8 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                            else
                              exact checkChunkSliceP8_sound (by omega) (by decide) chk_80_f_9 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
        | true =>
            if hb_0 : b < 125 then
              exact checkChunkSliceP8_sound (by omega) (by decide) chk_80_t_0 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
            else
              if hb_1 : b < 169 then
                exact checkChunkSliceP8_sound (by omega) (by decide) chk_80_t_1 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
              else
                if hb_2 : b < 213 then
                  exact checkChunkSliceP8_sound (by omega) (by decide) chk_80_t_2 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                else
                  if hb_3 : b < 257 then
                    exact checkChunkSliceP8_sound (by omega) (by decide) chk_80_t_3 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                  else
                    if hb_4 : b < 301 then
                      exact checkChunkSliceP8_sound (by omega) (by decide) chk_80_t_4 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                    else
                      if hb_5 : b < 345 then
                        exact checkChunkSliceP8_sound (by omega) (by decide) chk_80_t_5 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                      else
                        if hb_6 : b < 389 then
                          exact checkChunkSliceP8_sound (by omega) (by decide) chk_80_t_6 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                        else
                          if hb_7 : b < 433 then
                            exact checkChunkSliceP8_sound (by omega) (by decide) chk_80_t_7 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                          else
                            if hb_8 : b < 477 then
                              exact checkChunkSliceP8_sound (by omega) (by decide) chk_80_t_8 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                            else
                              exact checkChunkSliceP8_sound (by omega) (by decide) chk_80_t_9 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
      else
        if ha_3 : a < 112 then
          cases sa with
          | false =>
              if hb_0 : b < 145 then
                exact checkChunkSliceP8_sound (by omega) (by decide) chk_96_f_0 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
              else
                if hb_1 : b < 193 then
                  exact checkChunkSliceP8_sound (by omega) (by decide) chk_96_f_1 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                else
                  if hb_2 : b < 241 then
                    exact checkChunkSliceP8_sound (by omega) (by decide) chk_96_f_2 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                  else
                    if hb_3 : b < 289 then
                      exact checkChunkSliceP8_sound (by omega) (by decide) chk_96_f_3 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                    else
                      if hb_4 : b < 337 then
                        exact checkChunkSliceP8_sound (by omega) (by decide) chk_96_f_4 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                      else
                        if hb_5 : b < 385 then
                          exact checkChunkSliceP8_sound (by omega) (by decide) chk_96_f_5 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                        else
                          if hb_6 : b < 433 then
                            exact checkChunkSliceP8_sound (by omega) (by decide) chk_96_f_6 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                          else
                            if hb_7 : b < 481 then
                              exact checkChunkSliceP8_sound (by omega) (by decide) chk_96_f_7 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                            else
                              exact checkChunkSliceP8_sound (by omega) (by decide) chk_96_f_8 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
          | true =>
              if hb_0 : b < 145 then
                exact checkChunkSliceP8_sound (by omega) (by decide) chk_96_t_0 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
              else
                if hb_1 : b < 193 then
                  exact checkChunkSliceP8_sound (by omega) (by decide) chk_96_t_1 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                else
                  if hb_2 : b < 241 then
                    exact checkChunkSliceP8_sound (by omega) (by decide) chk_96_t_2 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                  else
                    if hb_3 : b < 289 then
                      exact checkChunkSliceP8_sound (by omega) (by decide) chk_96_t_3 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                    else
                      if hb_4 : b < 337 then
                        exact checkChunkSliceP8_sound (by omega) (by decide) chk_96_t_4 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                      else
                        if hb_5 : b < 385 then
                          exact checkChunkSliceP8_sound (by omega) (by decide) chk_96_t_5 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                        else
                          if hb_6 : b < 433 then
                            exact checkChunkSliceP8_sound (by omega) (by decide) chk_96_t_6 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                          else
                            if hb_7 : b < 481 then
                              exact checkChunkSliceP8_sound (by omega) (by decide) chk_96_t_7 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                            else
                              exact checkChunkSliceP8_sound (by omega) (by decide) chk_96_t_8 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
        else
          cases sa with
          | false =>
            if hb_0 : b < 169 then
              exact checkChunkSliceP8_sound (by omega) (by decide) chk_112_f_0 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
            else
              if hb_1 : b < 225 then
                exact checkChunkSliceP8_sound (by omega) (by decide) chk_112_f_1 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
              else
                if hb_2 : b < 281 then
                  exact checkChunkSliceP8_sound (by omega) (by decide) chk_112_f_2 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                else
                  if hb_3 : b < 337 then
                    exact checkChunkSliceP8_sound (by omega) (by decide) chk_112_f_3 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                  else
                    if hb_4 : b < 393 then
                      exact checkChunkSliceP8_sound (by omega) (by decide) chk_112_f_4 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                    else
                      if hb_5 : b < 449 then
                        exact checkChunkSliceP8_sound (by omega) (by decide) chk_112_f_5 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                      else
                        if hb_6 : b < 505 then
                          exact checkChunkSliceP8_sound (by omega) (by decide) chk_112_f_6 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                        else
                          exact checkChunkSliceP8_sound (by omega) (by decide) chk_112_f_7 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
          | true =>
            if hb_0 : b < 169 then
              exact checkChunkSliceP8_sound (by omega) (by decide) chk_112_t_0 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
            else
              if hb_1 : b < 225 then
                exact checkChunkSliceP8_sound (by omega) (by decide) chk_112_t_1 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
              else
                if hb_2 : b < 281 then
                  exact checkChunkSliceP8_sound (by omega) (by decide) chk_112_t_2 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                else
                  if hb_3 : b < 337 then
                    exact checkChunkSliceP8_sound (by omega) (by decide) chk_112_t_3 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                  else
                    if hb_4 : b < 393 then
                      exact checkChunkSliceP8_sound (by omega) (by decide) chk_112_t_4 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                    else
                      if hb_5 : b < 449 then
                        exact checkChunkSliceP8_sound (by omega) (by decide) chk_112_t_5 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                      else
                        if hb_6 : b < 505 then
                          exact checkChunkSliceP8_sound (by omega) (by decide) chk_112_t_6 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb
                        else
                          exact checkChunkSliceP8_sound (by omega) (by decide) chk_112_t_7 a b c d sb qpair (by omega) (by omega) (by omega) (by omega) hb hab hac hcd hd hcb hdb

end RhoFloor.Push8CertK1LoB
