module
import all RhoFloor.Frontier.Track92Reduce
public import RhoFloor.Frontier.Track92Views

@[expose] public section
noncomputable section
namespace RhoFloor.Track92
open Track85 Fintype

variable {B M : ℝ} {h : Table heawood} (H : History heawood B M h) (inv : Invariant heawood h)

include H inv in
private theorem row0 : residual h 1935 - 3 * residual h 409 + 3 * residual h 411 + 3 * residual h 921 - 3 * residual h 923 ≤ 0 := by
  have z : residual h 1935 ≤ (residual h 1287 - residual h 1303 - residual h 5383 + residual h 5399) + ((residual h 1159 - residual h 1191 - residual h 3207 + residual h 3239) + ((residual h 1543 - residual h 1607 - residual h 9735 + residual h 9799) + 0)) :=
    adaptive_decoder H 1935 ([(19,1287),(23,1159),(27,1543)] : List (Fin 28 × ℕ)) (by unfold Adaptive; decide +kernel)
  rw [v1287 inv, v1303 inv, v5383 inv, v5399 inv, v1159 inv, v1191 inv, v3207 inv, v3239 inv, v1543 inv, v1607 inv, v9735 inv, v9799 inv] at z
  linarith only [z]

include H inv in
private theorem row1 : - residual h 131 + residual h 393 + residual h 396 - residual h 409 ≤ 0 := by
  have z : 0 ≤ residual h 131 - residual h 1155 - residual h 2179 + residual h 3203 := cmi_nonneg H 131 10 11
  rw [v1155 inv, v2179 inv, v3203 inv] at z
  linarith only [z]

include H inv in
private theorem row2 : residual h 1419 - residual h 1423 - residual h 395 + residual h 907 ≤ 0 := by
  have z : 0 ≤ residual h 395 - residual h 907 - residual h 1419 + residual h 1931 := cmi_nonneg H 395 9 10
  rw [v1931 inv] at z
  linarith only [z]

include H inv in
private theorem row3 : 2 * residual h 11 - 4 * residual h 130 - 2 * residual h 131 + 11 * residual h 138 - 3 * residual h 139 + residual h 149 - 3 * residual h 3 + residual h 30 + 2 * residual h 387 - 4 * residual h 393 + residual h 395 + 2 * residual h 409 - 2 * residual h 907 ≤ 0 := by
  have z : residual h 395 ≤ (residual h 259 - residual h 263 - residual h 2307 + residual h 2311) + ((residual h 131 - residual h 135 - residual h 4227 + residual h 4231) + ((residual h 264 - residual h 280 - residual h 776 + residual h 792) + ((residual h 3 - residual h 19 - residual h 1027 + residual h 1043) + ((residual h 257 - residual h 273 - residual h 4353 + residual h 4369) + ((residual h 136 - residual h 168 - residual h 648 + residual h 680) + ((residual h 3 - residual h 35 - residual h 1027 + residual h 1059) + ((residual h 130 - residual h 162 - residual h 2178 + residual h 2210) + ((residual h 3 - residual h 67 - residual h 1027 + residual h 1091) + ((residual h 11 - residual h 75 - residual h 8203 + residual h 8267) + 0))))))))) :=
    adaptive_decoder H 395 ([(10,259),(11,131),(17,264),(18,3),(19,257),(21,136),(22,3),(23,130),(26,3),(27,11)] : List (Fin 28 × ℕ)) (by unfold Adaptive; decide +kernel)
  rw [v259 inv, v263 H inv, v2307 inv, v2311 H inv, v135 H inv, v4227 inv, v4231 H inv, v264 inv, v280 inv, v776 inv, v792 inv, v19 inv, v1027 inv, v1043 inv, v257 inv, v273 inv, v4353 inv, v4369 inv, v136 inv, v168 inv, v648 inv, v680 inv, v35 inv, v1059 inv, v162 inv, v2178 inv, v2210 inv, v67 inv, v1091 inv, v75 inv, v8203 inv, v8267 H] at z
  linarith only [z]

include H inv in
private theorem row4 : residual h 133 + residual h 138 - residual h 3 - residual h 396 ≤ 0 := by
  have z : 0 ≤ residual h 3 - residual h 515 - residual h 1027 + residual h 1539 := cmi_nonneg H 3 9 10
  rw [v515 inv, v1027 inv, v1539 inv] at z
  linarith only [z]

include H inv in
private theorem row5 : - residual h 130 - 4 * residual h 138 + 112 * B - 12 * M ≤ 0 := by
  have part := partition_price H 4 [1,0,2,0,1,4,3,0,1,2,2,3,3,4] [138,273,1540,6208,8224] 12 (by decide +kernel)
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one] at part
  have z : 112 * B - residual h 138 - residual h 273 - residual h 1540 - residual h 6208 - residual h 8224 - 12 * M ≤ 0 := by
    unfold residual
    change h (seen heawood 138) + (h (seen heawood 273) + (h (seen heawood 1540) + (h (seen heawood 6208) + (h (seen heawood 8224))))) ≤ h Set.univ + (12 : ℕ) * (M : ℝ) at part
    have t : h Set.univ = (28 : ℕ) * B := H.total
    norm_num at part t
    linarith
  rw [v273 inv, v1540 inv, v6208 inv, v8224 inv] at z
  linarith only [z]

include H inv in
private theorem row6 : residual h 1935 - 3 * residual h 1947 - 3 * residual h 389 + 6 * residual h 405 ≤ 0 := by
  have z : residual h 1935 ≤ (residual h 771 - residual h 787 - residual h 4867 + residual h 4883) + ((residual h 643 - residual h 675 - residual h 2691 + residual h 2723) + ((residual h 774 - residual h 838 - residual h 8966 + residual h 9030) + 0)) :=
    adaptive_decoder H 1935 ([(19,771),(23,643),(27,774)] : List (Fin 28 × ℕ)) (by unfold Adaptive; decide +kernel)
  rw [v771 inv, v787 inv, v4867 inv, v4883 H inv, v643 inv, v675 inv, v2691 inv, v2723 H inv, v774 inv, v838 inv, v8966 inv, v9030 H inv] at z
  linarith only [z]

include H inv in
private theorem row7 : 2 * residual h 158 - residual h 30 - residual h 414 ≤ 0 := by
  have z : 0 ≤ residual h 30 - residual h 158 - residual h 286 + residual h 414 := cmi_nonneg H 30 7 8
  rw [v286 inv] at z
  linarith only [z]

include H inv in
private theorem row8 : - residual h 1 + 6 * residual h 11 + residual h 129 - 2 * residual h 130 + 4 * residual h 131 - residual h 133 + 10 * residual h 138 - 5 * residual h 139 + 4 * residual h 170 - 9 * residual h 3 - 2 * residual h 393 - 4 * residual h 409 ≤ 0 := by
  have z : residual h 139 ≤ (residual h 9 - residual h 13 - residual h 265 + residual h 269) + ((residual h 3 - residual h 7 - residual h 2051 + residual h 2055) + ((residual h 3 - residual h 7 - residual h 4099 + residual h 4103) + ((residual h 9 - residual h 25 - residual h 521 + residual h 537) + ((residual h 3 - residual h 19 - residual h 1027 + residual h 1043) + ((residual h 9 - residual h 25 - residual h 4105 + residual h 4121) + ((residual h 9 - residual h 41 - residual h 265 + residual h 297) + ((residual h 136 - residual h 168 - residual h 648 + residual h 680) + ((residual h 3 - residual h 35 - residual h 1027 + residual h 1059) + ((residual h 130 - residual h 162 - residual h 2178 + residual h 2210) + ((residual h 9 - residual h 73 - residual h 265 + residual h 329) + ((residual h 3 - residual h 67 - residual h 1027 + residual h 1091) + ((residual h 128 - residual h 192 - residual h 8320 + residual h 8384) + 0)))))))))))) :=
    adaptive_decoder H 139 ([(9,9),(10,3),(11,3),(17,9),(18,3),(19,9),(20,9),(21,136),(22,3),(23,130),(25,9),(26,3),(27,128)] : List (Fin 28 × ℕ)) (by unfold Adaptive; decide +kernel)
  rw [v9 inv, v13 inv, v265 inv, v269 inv, v7 H inv, v2051 inv, v2055 H inv, v4099 inv, v4103 H inv, v25 H inv, v521 inv, v537 H inv, v19 inv, v1027 inv, v1043 inv, v4105 inv, v4121 H inv, v41 inv, v297 inv, v136 inv, v168 inv, v648 inv, v680 inv, v35 inv, v1059 inv, v162 inv, v2178 inv, v2210 inv, v73 inv, v329 inv, v67 inv, v1091 inv, v128 inv, v192 inv, v8320 inv, v8384 inv] at z
  linarith only [z]

include H inv in
private theorem row9 : 2 * residual h 1421 - residual h 1423 - residual h 403 ≤ 0 := by
  have z : 0 ≤ residual h 403 - residual h 1427 - residual h 2451 + residual h 3475 := cmi_nonneg H 403 10 11
  rw [v1427 inv, v2451 inv, v3475 inv] at z
  linarith only [z]

include H inv in
private theorem row10 : - residual h 131 + residual h 387 + residual h 393 - residual h 395 ≤ 0 := by
  have z : 0 ≤ residual h 131 - residual h 387 - residual h 1155 + residual h 1411 := cmi_nonneg H 131 8 10
  rw [v1155 inv, v1411 inv] at z
  linarith only [z]

include H inv in
private theorem row11 : 2 * residual h 1429 - residual h 1483 - residual h 405 ≤ 0 := by
  have z : 0 ≤ residual h 405 - residual h 1429 - residual h 8597 + residual h 9621 := cmi_nonneg H 405 10 13
  rw [v8597 inv, v9621 inv] at z
  linarith only [z]

include H inv in
private theorem row12 : - 2 * residual h 1431 + 2 * residual h 1439 + 2 * residual h 1947 - 2 * residual h 1951 + residual h 3871 ≤ 0 := by
  have z : residual h 3871 ≤ (residual h 3599 - residual h 3663 - residual h 3727 + residual h 3791) + ((residual h 3607 - residual h 3671 - residual h 11799 + residual h 11863) + 0) :=
    adaptive_decoder H 3871 ([(24,3599),(27,3607)] : List (Fin 28 × ℕ)) (by unfold Adaptive; decide +kernel)
  rw [v3599 inv, v3663 inv, v3727 inv, v3791 inv, v3607 inv, v3671 inv, v11799 inv, v11863 inv] at z
  linarith only [z]

include H inv in
private theorem row13 : - residual h 158 + 2 * residual h 414 - residual h 926 ≤ 0 := by
  have z : 0 ≤ residual h 158 - residual h 414 - residual h 670 + residual h 926 := cmi_nonneg H 158 8 9
  rw [v670 inv] at z
  linarith only [z]

include H inv in
private theorem row14 : 2 * residual h 1 - residual h 129 - 6 * residual h 131 + residual h 1419 + 6 * residual h 387 + 6 * residual h 409 - 6 * residual h 907 - 28 * B ≤ 0 := by
  have z : residual h 1419 ≤ (residual h 1160 - residual h 1164 - residual h 3208 + residual h 3212) + ((residual h 1288 - residual h 1292 - residual h 5384 + residual h 5388) + ((residual h 1033 - residual h 1049 - residual h 1545 + residual h 1561) + ((residual h 1282 - residual h 1298 - residual h 5378 + residual h 5394) + ((residual h 1034 - residual h 1066 - residual h 1546 + residual h 1578) + ((residual h 1153 - residual h 1185 - residual h 3201 + residual h 3233) + ((residual h 0 - residual h 64 - residual h 8192 + residual h 8256) + 0)))))) :=
    adaptive_decoder H 1419 ([(10,1160),(11,1288),(17,1033),(19,1282),(21,1034),(23,1153),(27,0)] : List (Fin 28 × ℕ)) (by unfold Adaptive; decide +kernel)
  rw [v1160 inv, v1164 inv, v3208 H inv, v3212 H inv, v1288 inv, v1292 inv, v5384 H inv, v5388 H inv, v1033 inv, v1049 H inv, v1545 inv, v1561 H inv, v1282 inv, v1298 inv, v5378 H inv, v5394 H inv, v1034 inv, v1066 H inv, v1546 inv, v1578 H inv, v1153 inv, v1185 inv, v3201 H inv, v3233 H inv, emptyX H, v64 inv, v8192 inv, v8256 inv] at z
  linarith only [z]

include H inv in
private theorem row15 : - residual h 389 + residual h 397 + residual h 406 - residual h 414 ≤ 0 := by
  have z : 0 ≤ residual h 389 - residual h 397 - residual h 421 + residual h 429 := cmi_nonneg H 389 3 5
  rw [v421 inv, v429 inv] at z
  linarith only [z]

include H inv in
private theorem row16 : - residual h 907 + 2 * residual h 923 ≤ 0 := by
  have z : 0 ≤ residual h 907 - residual h 923 - residual h 939 + residual h 955 := cmi_nonneg H 907 4 5
  rw [v939 inv, v955 H] at z
  linarith only [z]

include H inv in
private theorem row17 : - 8 * residual h 129 + 16 * residual h 131 - 8 * residual h 387 + residual h 921 ≤ 0 := by
  have z : residual h 921 ≤ (residual h 129 - residual h 131 - residual h 4225 + residual h 4227) + ((residual h 144 - residual h 146 - residual h 8336 + residual h 8338) + ((residual h 528 - residual h 532 - residual h 2576 + residual h 2580) + ((residual h 513 - residual h 517 - residual h 4609 + residual h 4613) + ((residual h 129 - residual h 161 - residual h 1153 + residual h 1185) + ((residual h 144 - residual h 176 - residual h 2192 + residual h 2224) + ((residual h 513 - residual h 577 - residual h 1537 + residual h 1601) + ((residual h 528 - residual h 592 - residual h 8720 + residual h 8784) + 0))))))) :=
    adaptive_decoder H 921 ([(6,129),(7,144),(10,528),(11,513),(22,129),(23,144),(26,513),(27,528)] : List (Fin 28 × ℕ)) (by unfold Adaptive; decide +kernel)
  rw [v4225 inv, v4227 inv, v144 inv, v146 inv, v8336 inv, v8338 inv, v528 inv, v532 inv, v2576 inv, v2580 inv, v513 inv, v517 inv, v4609 inv, v4613 inv, v161 inv, v1153 inv, v1185 inv, v176 inv, v2192 inv, v2224 inv, v577 inv, v1537 inv, v1601 inv, v592 inv, v8720 inv, v8784 inv] at z
  linarith only [z]

include H inv in
private theorem row18 : 2 * residual h 1 + 2 * residual h 11 - residual h 129 - 2 * residual h 130 - 9 * residual h 131 + 6 * residual h 138 + 3 * residual h 139 - 2 * residual h 3 + 5 * residual h 387 + 3 * residual h 393 - 5 * residual h 395 + 4 * residual h 409 - 4 * residual h 907 - 28 * B ≤ 0 := by
  have z : residual h 387 ≤ (residual h 259 - residual h 263 - residual h 2307 + residual h 2311) + ((residual h 131 - residual h 135 - residual h 4227 + residual h 4231) + ((residual h 386 - residual h 394 - residual h 1410 + residual h 1418) + ((residual h 386 - residual h 394 - residual h 2434 + residual h 2442) + ((residual h 385 - residual h 393 - residual h 4481 + residual h 4489) + ((residual h 384 - residual h 392 - residual h 8576 + residual h 8584) + ((residual h 386 - residual h 402 - residual h 898 + residual h 914) + ((residual h 259 - residual h 275 - residual h 1283 + residual h 1299) + ((residual h 257 - residual h 273 - residual h 4353 + residual h 4369) + ((residual h 385 - residual h 417 - residual h 897 + residual h 929) + ((residual h 131 - residual h 163 - residual h 1155 + residual h 1187) + ((residual h 130 - residual h 162 - residual h 2178 + residual h 2210) + ((residual h 3 - residual h 67 - residual h 1027 + residual h 1091) + ((residual h 0 - residual h 64 - residual h 8192 + residual h 8256) + 0))))))))))))) :=
    adaptive_decoder H 387 ([(10,259),(11,131),(12,386),(13,386),(14,385),(15,384),(17,386),(18,259),(19,257),(21,385),(22,131),(23,130),(26,3),(27,0)] : List (Fin 28 × ℕ)) (by unfold Adaptive; decide +kernel)
  rw [v259 inv, v263 H inv, v2307 inv, v2311 H inv, v135 H inv, v4227 inv, v4231 H inv, v386 inv, v394 inv, v1410 inv, v1418 inv, v2434 inv, v2442 inv, v385 inv, v4481 inv, v4489 inv, v384 inv, v392 inv, v8576 inv, v8584 inv, v402 inv, v898 H inv, v914 H inv, v275 inv, v1283 inv, v1299 inv, v257 inv, v273 inv, v4353 inv, v4369 inv, v417 inv, v897 H inv, v929 H inv, v163 inv, v1155 inv, v1187 inv, v162 inv, v2178 inv, v2210 inv, v67 inv, v1027 inv, v1091 inv, emptyX H, v64 inv, v8192 inv, v8256 inv] at z
  linarith only [z]

include H inv in
private theorem row19 : - residual h 1429 - residual h 149 + 2 * residual h 405 ≤ 0 := by
  have z : 0 ≤ residual h 149 - residual h 405 - residual h 1173 + residual h 1429 := cmi_nonneg H 149 8 10
  rw [v1173 inv] at z
  linarith only [z]

include H inv in
private theorem row20 : - residual h 141 - residual h 1421 + residual h 397 + residual h 403 ≤ 0 := by
  have z : 0 ≤ residual h 141 - residual h 397 - residual h 1165 + residual h 1421 := cmi_nonneg H 141 8 10
  rw [v1165 inv] at z
  linarith only [z]

include H inv in
private theorem row21 : 2 * residual h 1423 - residual h 1935 - residual h 411 ≤ 0 := by
  have z : 0 ≤ residual h 411 - residual h 1435 - residual h 2459 + residual h 3483 := cmi_nonneg H 411 10 11
  rw [v1435 inv, v2459 inv, v3483 inv] at z
  linarith only [z]

include H inv in
private theorem row22 : - residual h 11 + residual h 139 + residual h 141 - residual h 403 ≤ 0 := by
  have z : 0 ≤ residual h 11 - residual h 139 - residual h 4107 + residual h 4235 := cmi_nonneg H 11 7 12
  rw [v4107 inv, v4235 inv] at z
  linarith only [z]

include H inv in
private theorem row23 : - residual h 139 - residual h 1419 + 2 * residual h 395 ≤ 0 := by
  have z : 0 ≤ residual h 139 - residual h 395 - residual h 1163 + residual h 1419 := cmi_nonneg H 139 8 10
  rw [v1163 inv] at z
  linarith only [z]

include H inv in
private theorem row24 : - residual h 1 + 7 * residual h 11 + residual h 129 + 4 * residual h 131 - residual h 133 + 7 * residual h 138 - 7 * residual h 139 - 2 * residual h 1430 + 4 * residual h 170 - 10 * residual h 3 - residual h 387 + 4 * residual h 403 - 4 * residual h 409 ≤ 0 := by
  have z : residual h 387 ≤ (residual h 3 - residual h 7 - residual h 2051 + residual h 2055) + ((residual h 3 - residual h 7 - residual h 4099 + residual h 4103) + ((residual h 384 - residual h 392 - residual h 1408 + residual h 1416) + ((residual h 384 - residual h 392 - residual h 2432 + residual h 2440) + ((residual h 384 - residual h 392 - residual h 4480 + residual h 4488) + ((residual h 384 - residual h 392 - residual h 8576 + residual h 8584) + ((residual h 384 - residual h 400 - residual h 896 + residual h 912) + ((residual h 3 - residual h 19 - residual h 1027 + residual h 1043) + ((residual h 387 - residual h 403 - residual h 4483 + residual h 4499) + ((residual h 384 - residual h 416 - residual h 896 + residual h 928) + ((residual h 3 - residual h 35 - residual h 1027 + residual h 1059) + ((residual h 387 - residual h 419 - residual h 2435 + residual h 2467) + ((residual h 3 - residual h 67 - residual h 1027 + residual h 1091) + ((residual h 256 - residual h 320 - residual h 8448 + residual h 8512) + 0))))))))))))) :=
    adaptive_decoder H 387 ([(10,3),(11,3),(12,384),(13,384),(14,384),(15,384),(17,384),(18,3),(19,387),(21,384),(22,3),(23,387),(26,3),(27,256)] : List (Fin 28 × ℕ)) (by unfold Adaptive; decide +kernel)
  rw [v7 H inv, v2051 inv, v2055 H inv, v4099 inv, v4103 H inv, v384 inv, v392 inv, v1408 inv, v1416 inv, v2432 inv, v2440 inv, v4480 inv, v4488 inv, v8576 inv, v8584 inv, v400 inv, v896 H inv, v912 H inv, v19 inv, v1027 inv, v1043 inv, v4483 inv, v4499 inv, v416 inv, v928 H inv, v35 inv, v1059 inv, v419 inv, v2435 inv, v2467 inv, v67 inv, v1091 inv, v256 inv, v320 inv, v8448 inv, v8512 inv] at z
  linarith only [z]

include H inv in
private theorem row25 : - residual h 1431 + residual h 1947 + residual h 1950 - residual h 1951 ≤ 0 := by
  have z : 0 ≤ residual h 1431 - residual h 3479 - residual h 9623 + residual h 11671 := cmi_nonneg H 1431 11 13
  rw [v3479 inv, v9623 inv, v11671 inv] at z
  linarith only [z]

include H inv in
private theorem row26 : - residual h 3871 + 2 * residual h 3999 ≤ 0 := by
  have z : 0 ≤ residual h 3871 - residual h 3999 - residual h 12063 + residual h 12191 := cmi_nonneg H 3871 7 13
  rw [v12063 inv, v12191 H] at z
  linarith only [z]

include H inv in
private theorem row27 : 3 * residual h 1431 + residual h 1935 - 3 * residual h 3999 - 3 * residual h 907 + 3 * residual h 923 ≤ 0 := by
  have z : residual h 1935 ≤ (residual h 1799 - residual h 1815 - residual h 5895 + residual h 5911) + ((residual h 1671 - residual h 1703 - residual h 3719 + residual h 3751) + ((residual h 1799 - residual h 1863 - residual h 9991 + residual h 10055) + 0)) :=
    adaptive_decoder H 1935 ([(19,1799),(23,1671),(27,1799)] : List (Fin 28 × ℕ)) (by unfold Adaptive; decide +kernel)
  rw [v1799 inv, v1815 inv, v5895 inv, v5911 H inv, v1671 inv, v1703 inv, v3719 inv, v3751 H inv, v1863 inv, v9991 inv, v10055 H inv] at z
  linarith only [z]

include H inv in
private theorem row28 : residual h 1483 - residual h 1950 - residual h 414 + residual h 926 ≤ 0 := by
  have z : 0 ≤ residual h 414 - residual h 926 - residual h 2462 + residual h 2974 := cmi_nonneg H 414 9 11
  rw [v2462 inv, v2974 inv] at z
  linarith only [z]

include H inv in
private theorem row29 : - residual h 1423 - residual h 171 + 2 * residual h 411 ≤ 0 := by
  have z : 0 ≤ residual h 171 - residual h 427 - residual h 1195 + residual h 1451 := cmi_nonneg H 171 8 10
  rw [v427 inv, v1195 inv, v1451 inv] at z
  linarith only [z]

include H inv in
private theorem row30 : 2 * residual h 130 - residual h 387 - 26 * B ≤ 0 := by
  have z : residual h 130 + residual h 8208 - residual h 8338 + ((2 : ℕ) - (28 : ℝ)) * B ≤ 0 :=
    common_named H 130 8208 (fun j => (65664 : ℕ).testBit j.val) (by decide +kernel)
  rw [v8208 inv, v8338 inv] at z
  norm_num at z
  linarith only [z]

include H inv in
private theorem row31 : residual h 1421 - residual h 1423 - residual h 397 + residual h 907 ≤ 0 := by
  have z : 0 ≤ residual h 397 - residual h 909 - residual h 1421 + residual h 1933 := cmi_nonneg H 397 9 10
  rw [v909 inv, v1933 inv] at z
  linarith only [z]

include H inv in
private theorem row32 : - 2 * residual h 1431 + 2 * residual h 1947 + residual h 1951 + 2 * residual h 3871 - 2 * residual h 3999 ≤ 0 := by
  have z : residual h 1951 ≤ (residual h 1431 - residual h 1463 - residual h 3479 + residual h 3511) + ((residual h 1815 - residual h 1879 - residual h 10007 + residual h 10071) + 0) :=
    adaptive_decoder H 1951 ([(23,1431),(27,1815)] : List (Fin 28 × ℕ)) (by unfold Adaptive; decide +kernel)
  rw [v1463 H inv, v3479 inv, v3511 H inv, v1815 inv, v1879 H inv, v10007 inv, v10071 H inv] at z
  linarith only [z]

include H inv in
private theorem row33 : 2 * residual h 1 - 2 * residual h 11 - residual h 129 + 6 * residual h 131 + 3 * residual h 138 + 3 * residual h 139 + 6 * residual h 170 + 6 * residual h 171 - 9 * residual h 3 - 6 * residual h 409 - 6 * residual h 411 - 28 * B ≤ 0 := by
  have z : residual h 11 ≤ (residual h 11 - residual h 15 - residual h 139 + residual h 143) + ((residual h 11 - residual h 15 - residual h 267 + residual h 271) + ((residual h 3 - residual h 7 - residual h 2051 + residual h 2055) + ((residual h 3 - residual h 7 - residual h 4099 + residual h 4103) + ((residual h 11 - residual h 27 - residual h 139 + residual h 155) + ((residual h 9 - residual h 25 - residual h 521 + residual h 537) + ((residual h 11 - residual h 27 - residual h 1035 + residual h 1051) + ((residual h 9 - residual h 25 - residual h 4105 + residual h 4121) + ((residual h 11 - residual h 43 - residual h 267 + residual h 299) + ((residual h 10 - residual h 42 - residual h 522 + residual h 554) + ((residual h 11 - residual h 43 - residual h 1035 + residual h 1067) + ((residual h 10 - residual h 42 - residual h 2058 + residual h 2090) + ((residual h 10 - residual h 74 - residual h 138 + residual h 202) + ((residual h 9 - residual h 73 - residual h 265 + residual h 329) + ((residual h 3 - residual h 67 - residual h 1027 + residual h 1091) + ((residual h 0 - residual h 64 - residual h 8192 + residual h 8256) + 0))))))))))))))) :=
    adaptive_decoder H 11 ([(8,11),(9,11),(10,3),(11,3),(16,11),(17,9),(18,11),(19,9),(20,11),(21,10),(22,11),(23,10),(24,10),(25,9),(26,3),(27,0)] : List (Fin 28 × ℕ)) (by unfold Adaptive; decide +kernel)
  rw [v15 H inv, v143 H inv, v267 inv, v271 H inv, v7 H inv, v2051 inv, v2055 H inv, v4099 inv, v4103 H inv, v27 H inv, v155 H, v9 inv, v25 H inv, v521 inv, v537 H inv, v1035 inv, v1051 H inv, v4105 inv, v4121 H inv, v43 H, v299 H inv, v10 inv, v42 H, v522 inv, v554 H inv, v1067 H inv, v2058 inv, v2090 H inv, v74 inv, v202 inv, v73 inv, v265 inv, v329 inv, v67 inv, v1027 inv, v1091 inv, emptyX H, v64 inv, v8192 inv, v8256 inv] at z
  linarith only [z]

include H inv in
private theorem row34 : residual h 1 + residual h 138 - residual h 396 - 26 * B ≤ 0 := by
  have z : residual h 1 + residual h 10256 - residual h 10257 + ((2 : ℕ) - (28 : ℝ)) * B ≤ 0 :=
    common_named H 1 10256 (fun j => (12 : ℕ).testBit j.val) (by decide +kernel)
  rw [v10256 inv, v10257 inv] at z
  norm_num at z
  linarith only [z]

include H inv in
private theorem row35 : 56 * residual h 1 - 28 * residual h 129 - 756 * B ≤ 0 := by
  have z : residual h 0 ≤ (residual h 0 - residual h 1 - residual h 128 + residual h 129) + ((residual h 0 - residual h 1 - residual h 512 + residual h 513) + ((residual h 0 - residual h 1 - residual h 2048 + residual h 2049) + ((residual h 0 - residual h 1 - residual h 8192 + residual h 8193) + ((residual h 0 - residual h 2 - residual h 256 + residual h 258) + ((residual h 0 - residual h 2 - residual h 512 + residual h 514) + ((residual h 0 - residual h 2 - residual h 4096 + residual h 4098) + ((residual h 0 - residual h 2 - residual h 8192 + residual h 8194) + ((residual h 0 - residual h 4 - residual h 128 + residual h 132) + ((residual h 0 - residual h 4 - residual h 256 + residual h 260) + ((residual h 0 - residual h 4 - residual h 2048 + residual h 2052) + ((residual h 0 - residual h 4 - residual h 4096 + residual h 4100) + ((residual h 0 - residual h 8 - residual h 1024 + residual h 1032) + ((residual h 0 - residual h 8 - residual h 2048 + residual h 2056) + ((residual h 0 - residual h 8 - residual h 4096 + residual h 4104) + ((residual h 0 - residual h 8 - residual h 8192 + residual h 8200) + ((residual h 0 - residual h 16 - residual h 128 + residual h 144) + ((residual h 0 - residual h 16 - residual h 512 + residual h 528) + ((residual h 0 - residual h 16 - residual h 1024 + residual h 1040) + ((residual h 0 - residual h 16 - residual h 4096 + residual h 4112) + ((residual h 0 - residual h 32 - residual h 256 + residual h 288) + ((residual h 0 - residual h 32 - residual h 512 + residual h 544) + ((residual h 0 - residual h 32 - residual h 1024 + residual h 1056) + ((residual h 0 - residual h 32 - residual h 2048 + residual h 2080) + ((residual h 0 - residual h 64 - residual h 128 + residual h 192) + ((residual h 0 - residual h 64 - residual h 256 + residual h 320) + ((residual h 0 - residual h 64 - residual h 1024 + residual h 1088) + ((residual h 0 - residual h 64 - residual h 8192 + residual h 8256) + 0))))))))))))))))))))))))))) :=
    adaptive_decoder H 0 ([(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(13,0),(14,0),(15,0),(16,0),(17,0),(18,0),(19,0),(20,0),(21,0),(22,0),(23,0),(24,0),(25,0),(26,0),(27,0)] : List (Fin 28 × ℕ)) (by unfold Adaptive; decide +kernel)
  rw [emptyX H, v128 inv, v512 inv, v513 inv, v2048 inv, v2049 inv, v8192 inv, v8193 inv, v2 inv, v256 inv, v258 inv, v514 inv, v4096 inv, v4098 inv, v8194 inv, v4 inv, v132 inv, v260 inv, v2052 inv, v4100 inv, v8 inv, v1024 inv, v1032 inv, v2056 inv, v4104 inv, v8200 inv, v16 inv, v144 inv, v528 inv, v1040 inv, v4112 inv, v32 inv, v288 inv, v544 inv, v1056 inv, v2080 inv, v64 inv, v192 inv, v320 inv, v1088 inv, v8256 inv] at z
  linarith only [z]

include H inv in
private theorem row36 : 2 * residual h 1 - 2 * residual h 11 - residual h 129 - 2 * residual h 130 + 6 * residual h 138 + 3 * residual h 139 + 2 * residual h 170 + 4 * residual h 171 - 4 * residual h 3 + 2 * residual h 387 - 2 * residual h 393 - 4 * residual h 411 - 2 * residual h 907 - 28 * B ≤ 0 := by
  have z : residual h 139 ≤ (residual h 11 - residual h 15 - residual h 267 + residual h 271) + ((residual h 3 - residual h 7 - residual h 2051 + residual h 2055) + ((residual h 131 - residual h 135 - residual h 4227 + residual h 4231) + ((residual h 9 - residual h 25 - residual h 521 + residual h 537) + ((residual h 11 - residual h 27 - residual h 1035 + residual h 1051) + ((residual h 137 - residual h 153 - residual h 4233 + residual h 4249) + ((residual h 11 - residual h 43 - residual h 267 + residual h 299) + ((residual h 136 - residual h 168 - residual h 648 + residual h 680) + ((residual h 11 - residual h 43 - residual h 1035 + residual h 1067) + ((residual h 130 - residual h 162 - residual h 2178 + residual h 2210) + ((residual h 9 - residual h 73 - residual h 265 + residual h 329) + ((residual h 3 - residual h 67 - residual h 1027 + residual h 1091) + ((residual h 0 - residual h 64 - residual h 8192 + residual h 8256) + 0)))))))))))) :=
    adaptive_decoder H 139 ([(9,11),(10,3),(11,131),(17,9),(18,11),(19,137),(20,11),(21,136),(22,11),(23,130),(25,9),(26,3),(27,0)] : List (Fin 28 × ℕ)) (by unfold Adaptive; decide +kernel)
  rw [v15 H inv, v267 inv, v271 H inv, v7 H inv, v2051 inv, v2055 H inv, v135 H inv, v4227 inv, v4231 H inv, v9 inv, v25 H inv, v521 inv, v537 H inv, v27 H inv, v1035 inv, v1051 H inv, v137 inv, v153 H, v4233 inv, v4249 H inv, v43 H, v299 H inv, v136 inv, v168 inv, v648 inv, v680 inv, v1067 H inv, v162 inv, v2178 inv, v2210 inv, v73 inv, v265 inv, v329 inv, v67 inv, v1027 inv, v1091 inv, emptyX H, v64 inv, v8192 inv, v8256 inv] at z
  linarith only [z]

include H inv in
private theorem row37 : - 4 * residual h 129 + 8 * residual h 131 - 4 * residual h 133 + 4 * residual h 149 - 4 * residual h 387 + 4 * residual h 389 - residual h 409 + 2 * residual h 411 + 2 * residual h 921 - 6 * residual h 923 ≤ 0 := by
  have z : residual h 409 ≤ (residual h 409 - residual h 411 - residual h 921 + residual h 923) + ((residual h 129 - residual h 131 - residual h 4225 + residual h 4227) + ((residual h 144 - residual h 146 - residual h 8336 + residual h 8338) + ((residual h 145 - residual h 149 - residual h 2193 + residual h 2197) + ((residual h 145 - residual h 149 - residual h 4241 + residual h 4245) + ((residual h 409 - residual h 441 - residual h 921 + residual h 953) + ((residual h 129 - residual h 161 - residual h 1153 + residual h 1185) + ((residual h 144 - residual h 176 - residual h 2192 + residual h 2224) + ((residual h 145 - residual h 209 - residual h 1169 + residual h 1233) + ((residual h 145 - residual h 209 - residual h 8337 + residual h 8401) + 0))))))))) :=
    adaptive_decoder H 409 ([(5,409),(6,129),(7,144),(10,145),(11,145),(21,409),(22,129),(23,144),(26,145),(27,145)] : List (Fin 28 × ℕ)) (by unfold Adaptive; decide +kernel)
  rw [v4225 inv, v4227 inv, v144 inv, v146 inv, v8336 inv, v8338 inv, v145 inv, v2193 inv, v2197 H inv, v4241 inv, v4245 H inv, v441 inv, v953 inv, v161 inv, v1153 inv, v1185 inv, v176 inv, v2192 inv, v2224 inv, v209 inv, v1169 inv, v1233 H inv, v8337 inv, v8401 H inv] at z
  linarith only [z]

include H inv in
private theorem row38 : - 6 * residual h 1429 + 6 * residual h 1431 + residual h 1483 + 6 * residual h 1947 - 6 * residual h 1951 ≤ 0 := by
  have z : residual h 1483 ≤ (residual h 1482 - residual h 1486 - residual h 3530 + residual h 3534) + ((residual h 1481 - residual h 1485 - residual h 5577 + residual h 5581) + ((residual h 1482 - residual h 1498 - residual h 1994 + residual h 2010) + ((residual h 1475 - residual h 1491 - residual h 5571 + residual h 5587) + ((residual h 1481 - residual h 1513 - residual h 1993 + residual h 2025) + ((residual h 1475 - residual h 1507 - residual h 3523 + residual h 3555) + 0))))) :=
    adaptive_decoder H 1483 ([(10,1482),(11,1481),(17,1482),(19,1475),(21,1481),(23,1475)] : List (Fin 28 × ℕ)) (by unfold Adaptive; decide +kernel)
  rw [v1482 inv, v1486 H inv, v3530 inv, v3534 H inv, v1481 inv, v1485 H inv, v5577 inv, v5581 H inv, v1498 H inv, v1994 inv, v2010 H inv, v1475 inv, v1491 H inv, v5571 inv, v5587 H inv, v1513 H inv, v1993 inv, v2025 H inv, v1507 H inv, v3523 inv, v3555 H inv] at z
  linarith only [z]

include H inv in
private theorem row39 : - residual h 170 + 2 * residual h 409 - residual h 907 ≤ 0 := by
  have z : 0 ≤ residual h 170 - residual h 426 - residual h 1194 + residual h 1450 := cmi_nonneg H 170 8 10
  rw [v426 inv, v1194 inv, v1450 inv] at z
  linarith only [z]

include H inv in
private theorem row40 : 2 * residual h 3 - residual h 921 - 24 * B ≤ 0 := by
  have z : residual h 3 + residual h 8704 - residual h 8707 + ((4 : ℕ) - (28 : ℝ)) * B ≤ 0 :=
    common_named H 3 8704 (fun j => (170 : ℕ).testBit j.val) (by decide +kernel)
  rw [v8704 inv, v8707 H inv] at z
  norm_num at z
  linarith only [z]

include H inv in
private theorem row41 : - residual h 1439 + 2 * residual h 1951 - residual h 3999 ≤ 0 := by
  have z : 0 ≤ residual h 1439 - residual h 1951 - residual h 3487 + residual h 3999 := cmi_nonneg H 1439 9 11
  rw [v3487 inv] at z
  linarith only [z]

include H inv in
private theorem row42 : - residual h 129 - 6 * residual h 131 + 2 * residual h 133 + 6 * residual h 139 + residual h 1419 + 6 * residual h 396 - 6 * residual h 397 - residual h 921 ≤ 0 := by
  have z : residual h 1419 ≤ (residual h 1282 - residual h 1286 - residual h 3330 + residual h 3334) + ((residual h 1153 - residual h 1157 - residual h 5249 + residual h 5253) + ((residual h 1288 - residual h 1304 - residual h 1800 + residual h 1816) + ((residual h 385 - residual h 401 - residual h 4481 + residual h 4497) + ((residual h 1160 - residual h 1192 - residual h 1672 + residual h 1704) + ((residual h 386 - residual h 418 - residual h 2434 + residual h 2466) + ((residual h 1032 - residual h 1096 - residual h 9224 + residual h 9288) + 0)))))) :=
    adaptive_decoder H 1419 ([(10,1282),(11,1153),(17,1288),(19,385),(21,1160),(23,386),(27,1032)] : List (Fin 28 × ℕ)) (by unfold Adaptive; decide +kernel)
  rw [v1282 inv, v1286 inv, v3330 inv, v3334 inv, v1153 inv, v1157 inv, v5249 inv, v5253 inv, v1288 inv, v1304 inv, v1800 inv, v1816 inv, v385 inv, v401 inv, v4481 inv, v4497 inv, v1160 inv, v1192 inv, v1672 inv, v1704 inv, v386 inv, v418 inv, v2434 inv, v2466 inv, v1032 inv, v1096 inv, v9224 inv, v9288 H inv] at z
  linarith only [z]

include H inv in
private theorem row43 : residual h 1438 + residual h 1483 - residual h 1950 - residual h 414 ≤ 0 := by
  have z : 0 ≤ residual h 414 - residual h 1438 - residual h 2462 + residual h 3486 := cmi_nonneg H 414 10 11
  rw [v2462 inv, v3486 inv] at z
  linarith only [z]

include H inv in
private theorem row44 : - residual h 1 + residual h 129 - residual h 133 + residual h 1419 - 6 * residual h 1430 + residual h 3 - 6 * residual h 387 + 12 * residual h 403 ≤ 0 := by
  have z : residual h 1419 ≤ (residual h 1290 - residual h 1294 - residual h 3338 + residual h 3342) + ((residual h 1161 - residual h 1165 - residual h 5257 + residual h 5261) + ((residual h 1290 - residual h 1306 - residual h 1802 + residual h 1818) + ((residual h 387 - residual h 403 - residual h 4483 + residual h 4499) + ((residual h 1161 - residual h 1193 - residual h 1673 + residual h 1705) + ((residual h 387 - residual h 419 - residual h 2435 + residual h 2467) + ((residual h 1024 - residual h 1088 - residual h 9216 + residual h 9280) + 0)))))) :=
    adaptive_decoder H 1419 ([(10,1290),(11,1161),(17,1290),(19,387),(21,1161),(23,387),(27,1024)] : List (Fin 28 × ℕ)) (by unfold Adaptive; decide +kernel)
  rw [v1290 inv, v1294 inv, v3338 inv, v3342 inv, v1161 inv, v1165 inv, v5257 inv, v5261 inv, v1306 inv, v1802 inv, v1818 inv, v4483 inv, v4499 inv, v1193 inv, v1673 inv, v1705 inv, v419 inv, v2435 inv, v2467 inv, v1024 inv, v1088 inv, v9216 inv, v9280 inv] at z
  linarith only [z]

include H inv in
private theorem row45 : 2 * residual h 1430 - residual h 1438 - residual h 406 ≤ 0 := by
  have z : 0 ≤ residual h 406 - residual h 1430 - residual h 8598 + residual h 9622 := cmi_nonneg H 406 10 13
  rw [v8598 inv, v9622 inv] at z
  linarith only [z]

include H inv in
private theorem row46 : residual h 1423 - residual h 1947 - residual h 411 + residual h 923 ≤ 0 := by
  have z : 0 ≤ residual h 411 - residual h 923 - residual h 1435 + residual h 1947 := cmi_nonneg H 411 9 10
  rw [v1435 inv] at z
  linarith only [z]

include H inv in
private theorem chunk0 : 14617008 * residual h 11 - 168433776 * residual h 130 - 21426132 * residual h 131 + 33428038 * residual h 133 - 442977458 * residual h 138 - 21925512 * residual h 139 + 83209476 * residual h 1419 - 83209476 * residual h 1423 + 7308504 * residual h 149 + 76161708 * residual h 1935 - 55353550 * residual h 3 + 7308504 * residual h 30 + 14617008 * residual h 387 - 22424892 * residual h 393 - 75900972 * residual h 395 - 26618914 * residual h 396 - 220677240 * residual h 409 + 228485124 * residual h 411 + 68592468 * residual h 907 + 228485124 * residual h 921 - 228485124 * residual h 923 + 15590373120 * B - 1670397120 * M ≤ 0 := by
  linear_combination 76161708 * row0 H inv + 6809124 * row1 H inv + 83209476 * row2 H inv + 7308504 * row3 H inv + 33428038 * row4 H inv + 139199760 * row5 H inv

include H inv in
private theorem chunk1 : - 36467046 * residual h 1 + 218802276 * residual h 11 + 36467046 * residual h 129 - 72934092 * residual h 130 + 63910896 * residual h 131 - 36467046 * residual h 133 + 364670460 * residual h 138 - 182335230 * residual h 139 + 29234016 * residual h 1421 - 14617008 * residual h 1423 + 49009968 * residual h 1429 - 24504984 * residual h 1483 + 14617008 * residual h 158 + 145868184 * residual h 170 + 214956 * residual h 1935 - 644868 * residual h 1947 - 328203414 * residual h 3 - 7308504 * residual h 30 + 81957288 * residual h 387 - 644868 * residual h 389 + 9023196 * residual h 393 - 81957288 * residual h 395 - 14617008 * residual h 403 - 23215248 * residual h 405 - 145868184 * residual h 409 - 7308504 * residual h 414 ≤ 0 := by
  linear_combination 214956 * row6 H inv + 7308504 * row7 H inv + 36467046 * row8 H inv + 14617008 * row9 H inv + 81957288 * row10 H inv + 24504984 * row11 H inv

include H inv in
private theorem chunk2 : 7487788 * residual h 1 - 17143910 * residual h 129 + 4336668 * residual h 131 + 3743894 * residual h 1419 - 19131084 * residual h 1431 + 19131084 * residual h 1439 - 14617008 * residual h 158 + 19131084 * residual h 1947 - 19131084 * residual h 1951 + 9063348 * residual h 387 + 9565542 * residual h 3871 - 3654252 * residual h 389 + 3654252 * residual h 397 + 3654252 * residual h 406 + 22463364 * residual h 409 + 25579764 * residual h 414 - 29765316 * residual h 907 + 1675002 * residual h 921 + 14603904 * residual h 923 - 14617008 * residual h 926 - 104829032 * B ≤ 0 := by
  linear_combination 9565542 * row12 H inv + 14617008 * row13 H inv + 3743894 * row14 H inv + 3654252 * row15 H inv + 7301952 * row16 H inv + 1675002 * row17 H inv

include H inv in
private theorem chunk3 : 10816344 * residual h 1 - 251964216 * residual h 11 - 5408172 * residual h 129 - 10816344 * residual h 130 - 48673548 * residual h 131 + 32449032 * residual h 138 + 186555516 * residual h 139 - 92449560 * residual h 1419 - 262780560 * residual h 1421 + 201476688 * residual h 1423 - 11607624 * residual h 1429 - 11607624 * residual h 149 - 100738344 * residual h 1935 - 10816344 * residual h 3 + 27040860 * residual h 387 + 16224516 * residual h 393 + 157858260 * residual h 395 + 262780560 * residual h 397 + 23215248 * residual h 405 + 21632688 * residual h 409 - 100738344 * residual h 411 - 21632688 * residual h 907 - 151428816 * B ≤ 0 := by
  linear_combination 5408172 * row18 H inv + 11607624 * row19 H inv + 262780560 * row20 H inv + 100738344 * row21 H inv + 262780560 * row22 H inv + 92449560 * row23 H inv

include H inv in
private theorem chunk4 : - 3609816 * residual h 1 + 25268712 * residual h 11 + 3609816 * residual h 129 + 14439264 * residual h 131 - 3609816 * residual h 133 + 25268712 * residual h 138 - 25268712 * residual h 139 - 17348520 * residual h 1423 - 7219632 * residual h 1430 + 54813780 * residual h 1431 + 14617008 * residual h 1483 + 14439264 * residual h 170 - 17348520 * residual h 171 + 24361680 * residual h 1935 + 18271260 * residual h 1947 + 3654252 * residual h 1950 - 18271260 * residual h 1951 - 36098160 * residual h 3 - 3609816 * residual h 387 - 82650582 * residual h 3871 + 92216124 * residual h 3999 + 14439264 * residual h 403 - 14439264 * residual h 409 + 34697040 * residual h 411 - 14617008 * residual h 414 - 73085040 * residual h 907 + 73085040 * residual h 923 + 14617008 * residual h 926 ≤ 0 := by
  linear_combination 3609816 * row24 H inv + 18271260 * row25 H inv + 82650582 * row26 H inv + 24361680 * row27 H inv + 14617008 * row28 H inv + 17348520 * row29 H inv

include H inv in
private theorem chunk5 : 18964722 * residual h 1 - 3900960 * residual h 11 - 6347684 * residual h 129 + 255007032 * residual h 130 + 11702880 * residual h 131 + 12120794 * residual h 138 + 5851440 * residual h 139 + 233546544 * residual h 1421 - 233546544 * residual h 1423 - 73085040 * residual h 1431 + 11702880 * residual h 170 + 11702880 * residual h 171 + 73085040 * residual h 1947 + 36542520 * residual h 1951 - 17554320 * residual h 3 - 127503516 * residual h 387 + 73085040 * residual h 3871 - 6269354 * residual h 396 - 233546544 * residual h 397 - 73085040 * residual h 3999 - 11702880 * residual h 409 - 11702880 * residual h 411 + 233546544 * residual h 907 - 3651432568 * B ≤ 0 := by
  linear_combination 127503516 * row30 H inv + 233546544 * row31 H inv + 36542520 * row32 H inv + 1950480 * row33 H inv + 6269354 * row34 H inv + 157043 * row35 H inv

include H inv in
private theorem chunk6 : 2822820 * residual h 1 - 2822820 * residual h 11 - 5710530 * residual h 129 - 2822820 * residual h 130 + 8598240 * residual h 131 - 4299120 * residual h 133 + 8468460 * residual h 138 + 4234230 * residual h 139 - 37402344 * residual h 1429 + 37402344 * residual h 1431 - 19131084 * residual h 1439 + 6233724 * residual h 1483 + 4299120 * residual h 149 - 172010328 * residual h 170 + 5645640 * residual h 171 + 37402344 * residual h 1947 + 859824 * residual h 1951 + 448010976 * residual h 3 - 1476300 * residual h 387 + 4299120 * residual h 389 - 2822820 * residual h 393 - 19131084 * residual h 3999 + 348591516 * residual h 409 - 3496080 * residual h 411 - 177655968 * residual h 907 - 224678748 * residual h 921 - 6448680 * residual h 923 - 5483398872 * B ≤ 0 := by
  linear_combination 1411410 * row36 H inv + 1074780 * row37 H inv + 6233724 * row38 H inv + 174833148 * row39 H inv + 226828308 * row40 H inv + 19131084 * row41 H inv

include H inv in
private theorem chunk7 : - 14812 * residual h 1 - 5466566 * residual h 129 - 32888268 * residual h 131 + 10947944 * residual h 133 + 32888268 * residual h 139 + 5496190 * residual h 1419 + 147244860 * residual h 1423 + 7219632 * residual h 1430 + 3654252 * residual h 1483 - 147244860 * residual h 1947 - 3654252 * residual h 1950 + 14812 * residual h 3 - 88872 * residual h 387 + 32888268 * residual h 396 - 32888268 * residual h 397 + 177744 * residual h 403 - 3654252 * residual h 406 - 147244860 * residual h 411 - 3654252 * residual h 414 - 5481378 * residual h 921 + 147244860 * residual h 923 ≤ 0 := by
  linear_combination 5481378 * row42 H inv + 3654252 * row43 H inv + 14812 * row44 H inv + 3654252 * row45 H inv + 147244860 * row46 H inv

include H inv in
private theorem finalRow : 6199283832 * B - 1670397120 * M ≤ 0 := by
  linear_combination 1 * chunk0 H inv + 1 * chunk1 H inv + 1 * chunk2 H inv + 1 * chunk3 H inv + 1 * chunk4 H inv + 1 * chunk5 H inv + 1 * chunk6 H inv + 1 * chunk7 H inv

include H inv in
theorem heawood_integer : 168 * (36900499 * B - 9942840 * M) ≤ 0 := by
  linarith [finalRow H inv]

include H in
theorem heawood_ceiling : 36900499 * B ≤ 9942840 * M := by
  obtain ⟨c,q,pos,law,fixed⟩ := symmetrize H
  apply le_of_mul_le_mul_left _ pos
  linarith [heawood_integer law fixed]

theorem heawood_rate {B M : ℝ} (pos : 0 < M) (law : History heawood B M h) :
    B/M ≤ 9942840/36900499 ∧ (9942840/36900499 : ℝ) < 9/32 := by
  exact ⟨(div_le_div_iff₀ pos (by norm_num)).mpr (by linarith [heawood_ceiling law]),by norm_num⟩

end RhoFloor.Track92
