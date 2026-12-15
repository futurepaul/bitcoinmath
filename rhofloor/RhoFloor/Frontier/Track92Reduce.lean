module
public import RhoFloor.Frontier.Track92Views

@[expose] public section
noncomputable section
namespace RhoFloor.Track92
open Track85 Fintype

variable {B M : ℝ} {h : Table heawood}

theorem emptyX (H : History heawood B M h) : residual h 0 = 28 * B := by
  have z : seen heawood 0 = ∅ := by ext; simp [seen, zone, near]
  unfold residual
  rw [z,H.zero,H.total]
  norm_num [heawood]

private theorem v2 (inv : Invariant heawood h) : residual h 2 = residual h 1 :=
  orbit_step inv 1 2 172 (by decide +kernel)
private theorem v4 (inv : Invariant heawood h) : residual h 4 = residual h 1 :=
  orbit_step inv 1 4 193 (by decide +kernel)
private theorem v7 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 7 = residual h 170 :=
  Eq.trans (drop_island H 7 1024 1031 (by decide +kernel)) (orbit_step inv 170 1031 203 (by decide +kernel))
private theorem v8 (inv : Invariant heawood h) : residual h 8 = residual h 1 :=
  orbit_step inv 1 8 173 (by decide +kernel)
private theorem v9 (inv : Invariant heawood h) : residual h 9 = residual h 3 :=
  orbit_step inv 3 9 219 (by decide +kernel)
private theorem v10 (inv : Invariant heawood h) : residual h 10 = residual h 3 :=
  orbit_step inv 3 10 236 (by decide +kernel)
private theorem v13 (inv : Invariant heawood h) : residual h 13 = residual h 11 :=
  orbit_step inv 11 13 231 (by decide +kernel)
private theorem v15 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 15 = residual h 171 :=
  Eq.trans (drop_island H 15 1024 1039 (by decide +kernel)) (orbit_step inv 171 1039 231 (by decide +kernel))
private theorem v16 (inv : Invariant heawood h) : residual h 16 = residual h 1 :=
  orbit_step inv 1 16 192 (by decide +kernel)
private theorem v19 (inv : Invariant heawood h) : residual h 19 = residual h 11 :=
  orbit_step inv 11 19 229 (by decide +kernel)
private theorem v25 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 25 = residual h 170 :=
  Eq.trans (drop_island H 25 256 281 (by decide +kernel)) (orbit_step inv 170 281 201 (by decide +kernel))
private theorem v27 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 27 = residual h 171 :=
  Eq.trans (drop_island H 27 256 283 (by decide +kernel)) (orbit_step inv 171 283 229 (by decide +kernel))
private theorem v32 (inv : Invariant heawood h) : residual h 32 = residual h 1 :=
  orbit_step inv 1 32 200 (by decide +kernel)
private theorem v35 (inv : Invariant heawood h) : residual h 35 = residual h 11 :=
  orbit_step inv 11 35 218 (by decide +kernel)
private theorem v41 (inv : Invariant heawood h) : residual h 41 = residual h 11 :=
  orbit_step inv 11 41 219 (by decide +kernel)
private theorem v42 (H : History heawood B M h) : residual h 42 = residual h 170 :=
  drop_island H 42 128 170 (by decide +kernel)
private theorem v43 (H : History heawood B M h) : residual h 43 = residual h 171 :=
  drop_island H 43 128 171 (by decide +kernel)
private theorem v64 (inv : Invariant heawood h) : residual h 64 = residual h 1 :=
  orbit_step inv 1 64 168 (by decide +kernel)
private theorem v67 (inv : Invariant heawood h) : residual h 67 = residual h 11 :=
  orbit_step inv 11 67 312 (by decide +kernel)
private theorem v73 (inv : Invariant heawood h) : residual h 73 = residual h 11 :=
  orbit_step inv 11 73 313 (by decide +kernel)
private theorem v74 (inv : Invariant heawood h) : residual h 74 = residual h 11 :=
  orbit_step inv 11 74 320 (by decide +kernel)
private theorem v75 (inv : Invariant heawood h) : residual h 75 = residual h 30 :=
  orbit_step inv 30 75 288 (by decide +kernel)
private theorem v128 (inv : Invariant heawood h) : residual h 128 = residual h 1 :=
  orbit_step inv 1 128 28 (by decide +kernel)
private theorem v132 (inv : Invariant heawood h) : residual h 132 = residual h 129 :=
  orbit_step inv 129 132 29 (by decide +kernel)
private theorem v135 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 135 = residual h 409 :=
  Eq.trans (drop_island H 135 1024 1159 (by decide +kernel)) (orbit_step inv 409 1159 253 (by decide +kernel))
private theorem v136 (inv : Invariant heawood h) : residual h 136 = residual h 130 :=
  orbit_step inv 130 136 5 (by decide +kernel)
private theorem v137 (inv : Invariant heawood h) : residual h 137 = residual h 131 :=
  orbit_step inv 131 137 223 (by decide +kernel)
private theorem v143 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 143 = residual h 411 :=
  Eq.trans (drop_island H 143 1024 1167 (by decide +kernel)) (orbit_step inv 411 1167 309 (by decide +kernel))
private theorem v144 (inv : Invariant heawood h) : residual h 144 = residual h 129 :=
  orbit_step inv 129 144 28 (by decide +kernel)
private theorem v145 (inv : Invariant heawood h) : residual h 145 = residual h 133 :=
  orbit_step inv 133 145 198 (by decide +kernel)
private theorem v146 (inv : Invariant heawood h) : residual h 146 = residual h 131 :=
  orbit_step inv 131 146 196 (by decide +kernel)
private theorem v153 (H : History heawood B M h) : residual h 153 = residual h 409 :=
  drop_island H 153 256 409 (by decide +kernel)
private theorem v155 (H : History heawood B M h) : residual h 155 = residual h 411 :=
  drop_island H 155 256 411 (by decide +kernel)
private theorem v161 (inv : Invariant heawood h) : residual h 161 = residual h 131 :=
  orbit_step inv 131 161 277 (by decide +kernel)
private theorem v162 (inv : Invariant heawood h) : residual h 162 = residual h 138 :=
  orbit_step inv 138 162 196 (by decide +kernel)
private theorem v163 (inv : Invariant heawood h) : residual h 163 = residual h 139 :=
  orbit_step inv 139 163 221 (by decide +kernel)
private theorem v168 (inv : Invariant heawood h) : residual h 168 = residual h 138 :=
  orbit_step inv 138 168 198 (by decide +kernel)
private theorem v176 (inv : Invariant heawood h) : residual h 176 = residual h 131 :=
  orbit_step inv 131 176 252 (by decide +kernel)
private theorem v192 (inv : Invariant heawood h) : residual h 192 = residual h 129 :=
  orbit_step inv 129 192 52 (by decide +kernel)
private theorem v202 (inv : Invariant heawood h) : residual h 202 = residual h 139 :=
  orbit_step inv 139 202 332 (by decide +kernel)
private theorem v209 (inv : Invariant heawood h) : residual h 209 = residual h 149 :=
  orbit_step inv 149 209 220 (by decide +kernel)
private theorem v256 (inv : Invariant heawood h) : residual h 256 = residual h 1 :=
  orbit_step inv 1 256 33 (by decide +kernel)
private theorem v257 (inv : Invariant heawood h) : residual h 257 = residual h 130 :=
  orbit_step inv 130 257 9 (by decide +kernel)
private theorem v258 (inv : Invariant heawood h) : residual h 258 = residual h 129 :=
  orbit_step inv 129 258 61 (by decide +kernel)
private theorem v259 (inv : Invariant heawood h) : residual h 259 = residual h 131 :=
  orbit_step inv 131 259 229 (by decide +kernel)
private theorem v260 (inv : Invariant heawood h) : residual h 260 = residual h 129 :=
  orbit_step inv 129 260 37 (by decide +kernel)
private theorem v263 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 263 = residual h 409 :=
  Eq.trans (drop_island H 263 1024 1287 (by decide +kernel)) (orbit_step inv 409 1287 250 (by decide +kernel))
private theorem v264 (inv : Invariant heawood h) : residual h 264 = residual h 130 :=
  orbit_step inv 130 264 13 (by decide +kernel)
private theorem v265 (inv : Invariant heawood h) : residual h 265 = residual h 138 :=
  orbit_step inv 138 265 295 (by decide +kernel)
private theorem v267 (inv : Invariant heawood h) : residual h 267 = residual h 139 :=
  orbit_step inv 139 267 323 (by decide +kernel)
private theorem v269 (inv : Invariant heawood h) : residual h 269 = residual h 139 :=
  orbit_step inv 139 269 299 (by decide +kernel)
private theorem v271 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 271 = residual h 411 :=
  Eq.trans (drop_island H 271 1024 1295 (by decide +kernel)) (orbit_step inv 411 1295 299 (by decide +kernel))
private theorem v273 (inv : Invariant heawood h) : residual h 273 = residual h 138 :=
  orbit_step inv 138 273 201 (by decide +kernel)
private theorem v275 (inv : Invariant heawood h) : residual h 275 = residual h 139 :=
  orbit_step inv 139 275 229 (by decide +kernel)
private theorem v280 (inv : Invariant heawood h) : residual h 280 = residual h 138 :=
  orbit_step inv 138 280 209 (by decide +kernel)
private theorem v286 (inv : Invariant heawood h) : residual h 286 = residual h 158 :=
  orbit_step inv 158 286 209 (by decide +kernel)
private theorem v288 (inv : Invariant heawood h) : residual h 288 = residual h 129 :=
  orbit_step inv 129 288 33 (by decide +kernel)
private theorem v297 (inv : Invariant heawood h) : residual h 297 = residual h 139 :=
  orbit_step inv 139 297 295 (by decide +kernel)
private theorem v299 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 299 = residual h 411 :=
  Eq.trans (drop_island H 299 128 427 (by decide +kernel)) (orbit_step inv 411 427 303 (by decide +kernel))
private theorem v320 (inv : Invariant heawood h) : residual h 320 = residual h 129 :=
  orbit_step inv 129 320 57 (by decide +kernel)
private theorem v329 (inv : Invariant heawood h) : residual h 329 = residual h 139 :=
  orbit_step inv 139 329 319 (by decide +kernel)
private theorem v384 (inv : Invariant heawood h) : residual h 384 = residual h 3 :=
  orbit_step inv 3 384 86 (by decide +kernel)
private theorem v385 (inv : Invariant heawood h) : residual h 385 = residual h 131 :=
  orbit_step inv 131 385 111 (by decide +kernel)
private theorem v386 (inv : Invariant heawood h) : residual h 386 = residual h 131 :=
  orbit_step inv 131 386 118 (by decide +kernel)
private theorem v392 (inv : Invariant heawood h) : residual h 392 = residual h 138 :=
  orbit_step inv 138 392 5 (by decide +kernel)
private theorem v394 (inv : Invariant heawood h) : residual h 394 = residual h 393 :=
  orbit_step inv 393 394 69 (by decide +kernel)
private theorem v400 (inv : Invariant heawood h) : residual h 400 = residual h 131 :=
  orbit_step inv 131 400 86 (by decide +kernel)
private theorem v401 (inv : Invariant heawood h) : residual h 401 = residual h 396 :=
  orbit_step inv 396 401 1 (by decide +kernel)
private theorem v402 (inv : Invariant heawood h) : residual h 402 = residual h 387 :=
  orbit_step inv 387 402 118 (by decide +kernel)
private theorem v416 (inv : Invariant heawood h) : residual h 416 = residual h 131 :=
  orbit_step inv 131 416 90 (by decide +kernel)
private theorem v417 (inv : Invariant heawood h) : residual h 417 = residual h 387 :=
  orbit_step inv 387 417 111 (by decide +kernel)
private theorem v418 (inv : Invariant heawood h) : residual h 418 = residual h 396 :=
  orbit_step inv 396 418 12 (by decide +kernel)
private theorem v419 (inv : Invariant heawood h) : residual h 419 = residual h 403 :=
  orbit_step inv 403 419 303 (by decide +kernel)
private theorem v421 (inv : Invariant heawood h) : residual h 421 = residual h 406 :=
  orbit_step inv 406 421 254 (by decide +kernel)
private theorem v426 (inv : Invariant heawood h) : residual h 426 = residual h 409 :=
  orbit_step inv 409 426 258 (by decide +kernel)
private theorem v427 (inv : Invariant heawood h) : residual h 427 = residual h 411 :=
  orbit_step inv 411 427 303 (by decide +kernel)
private theorem v429 (inv : Invariant heawood h) : residual h 429 = residual h 414 :=
  orbit_step inv 414 429 254 (by decide +kernel)
private theorem v441 (inv : Invariant heawood h) : residual h 441 = residual h 411 :=
  orbit_step inv 411 441 254 (by decide +kernel)
private theorem v512 (inv : Invariant heawood h) : residual h 512 = residual h 1 :=
  orbit_step inv 1 512 34 (by decide +kernel)
private theorem v513 (inv : Invariant heawood h) : residual h 513 = residual h 129 :=
  orbit_step inv 129 513 58 (by decide +kernel)
private theorem v514 (inv : Invariant heawood h) : residual h 514 = residual h 129 :=
  orbit_step inv 129 514 62 (by decide +kernel)
private theorem v515 (inv : Invariant heawood h) : residual h 515 = residual h 133 :=
  orbit_step inv 133 515 269 (by decide +kernel)
private theorem v517 (inv : Invariant heawood h) : residual h 517 = residual h 131 :=
  orbit_step inv 131 517 269 (by decide +kernel)
private theorem v521 (inv : Invariant heawood h) : residual h 521 = residual h 131 :=
  orbit_step inv 131 521 235 (by decide +kernel)
private theorem v522 (inv : Invariant heawood h) : residual h 522 = residual h 131 :=
  orbit_step inv 131 522 239 (by decide +kernel)
private theorem v528 (inv : Invariant heawood h) : residual h 528 = residual h 129 :=
  orbit_step inv 129 528 38 (by decide +kernel)
private theorem v532 (inv : Invariant heawood h) : residual h 532 = residual h 131 :=
  orbit_step inv 131 532 249 (by decide +kernel)
private theorem v537 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 537 = residual h 409 :=
  Eq.trans (drop_island H 537 256 793 (by decide +kernel)) (orbit_step inv 409 793 263 (by decide +kernel))
private theorem v544 (inv : Invariant heawood h) : residual h 544 = residual h 129 :=
  orbit_step inv 129 544 34 (by decide +kernel)
private theorem v554 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 554 = residual h 409 :=
  Eq.trans (drop_island H 554 128 682 (by decide +kernel)) (orbit_step inv 409 682 259 (by decide +kernel))
private theorem v577 (inv : Invariant heawood h) : residual h 577 = residual h 131 :=
  orbit_step inv 131 577 226 (by decide +kernel)
private theorem v592 (inv : Invariant heawood h) : residual h 592 = residual h 131 :=
  orbit_step inv 131 592 206 (by decide +kernel)
private theorem v643 (inv : Invariant heawood h) : residual h 643 = residual h 389 :=
  orbit_step inv 389 643 167 (by decide +kernel)
private theorem v648 (inv : Invariant heawood h) : residual h 648 = residual h 138 :=
  orbit_step inv 138 648 7 (by decide +kernel)
private theorem v670 (inv : Invariant heawood h) : residual h 670 = residual h 414 :=
  orbit_step inv 414 670 259 (by decide +kernel)
private theorem v675 (inv : Invariant heawood h) : residual h 675 = residual h 405 :=
  orbit_step inv 405 675 287 (by decide +kernel)
private theorem v680 (inv : Invariant heawood h) : residual h 680 = residual h 393 :=
  orbit_step inv 393 680 43 (by decide +kernel)
private theorem v771 (inv : Invariant heawood h) : residual h 771 = residual h 389 :=
  orbit_step inv 389 771 163 (by decide +kernel)
private theorem v774 (inv : Invariant heawood h) : residual h 774 = residual h 389 :=
  orbit_step inv 389 774 119 (by decide +kernel)
private theorem v776 (inv : Invariant heawood h) : residual h 776 = residual h 138 :=
  orbit_step inv 138 776 21 (by decide +kernel)
private theorem v787 (inv : Invariant heawood h) : residual h 787 = residual h 405 :=
  orbit_step inv 405 787 283 (by decide +kernel)
private theorem v792 (inv : Invariant heawood h) : residual h 792 = residual h 393 :=
  orbit_step inv 393 792 47 (by decide +kernel)
private theorem v838 (inv : Invariant heawood h) : residual h 838 = residual h 405 :=
  orbit_step inv 405 838 282 (by decide +kernel)
private theorem v896 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 896 = residual h 170 :=
  Eq.trans (drop_island H 896 8 904 (by decide +kernel)) (orbit_step inv 170 904 5 (by decide +kernel))
private theorem v897 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 897 = residual h 409 :=
  Eq.trans (drop_island H 897 8 905 (by decide +kernel)) (orbit_step inv 409 905 55 (by decide +kernel))
private theorem v898 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 898 = residual h 409 :=
  Eq.trans (drop_island H 898 8 906 (by decide +kernel)) (orbit_step inv 409 906 69 (by decide +kernel))
private theorem v909 (inv : Invariant heawood h) : residual h 909 = residual h 907 :=
  orbit_step inv 907 909 283 (by decide +kernel)
private theorem v912 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 912 = residual h 409 :=
  Eq.trans (drop_island H 912 8 920 (by decide +kernel)) (orbit_step inv 409 920 30 (by decide +kernel))
private theorem v914 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 914 = residual h 907 :=
  Eq.trans (drop_island H 914 8 922 (by decide +kernel)) (orbit_step inv 907 922 286 (by decide +kernel))
private theorem v928 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 928 = residual h 409 :=
  Eq.trans (drop_island H 928 8 936 (by decide +kernel)) (orbit_step inv 409 936 41 (by decide +kernel))
private theorem v929 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 929 = residual h 907 :=
  Eq.trans (drop_island H 929 8 937 (by decide +kernel)) (orbit_step inv 907 937 279 (by decide +kernel))
private theorem v939 (inv : Invariant heawood h) : residual h 939 = residual h 923 :=
  orbit_step inv 923 939 303 (by decide +kernel)
private theorem v953 (inv : Invariant heawood h) : residual h 953 = residual h 923 :=
  orbit_step inv 923 953 254 (by decide +kernel)
private theorem v955 (H : History heawood B M h) : residual h 955 = 0 :=
  Eq.trans (drop_island H 955 6208 7163 (by decide +kernel)) (no_inside H 7163 (by decide +kernel))
private theorem v1024 (inv : Invariant heawood h) : residual h 1024 = residual h 1 :=
  orbit_step inv 1 1024 35 (by decide +kernel)
private theorem v1027 (inv : Invariant heawood h) : residual h 1027 = residual h 138 :=
  orbit_step inv 138 1027 294 (by decide +kernel)
private theorem v1032 (inv : Invariant heawood h) : residual h 1032 = residual h 129 :=
  orbit_step inv 129 1032 63 (by decide +kernel)
private theorem v1033 (inv : Invariant heawood h) : residual h 1033 = residual h 131 :=
  orbit_step inv 131 1033 231 (by decide +kernel)
private theorem v1034 (inv : Invariant heawood h) : residual h 1034 = residual h 131 :=
  orbit_step inv 131 1034 238 (by decide +kernel)
private theorem v1035 (inv : Invariant heawood h) : residual h 1035 = residual h 139 :=
  orbit_step inv 139 1035 322 (by decide +kernel)
private theorem v1040 (inv : Invariant heawood h) : residual h 1040 = residual h 129 :=
  orbit_step inv 129 1040 39 (by decide +kernel)
private theorem v1043 (inv : Invariant heawood h) : residual h 1043 = residual h 139 :=
  orbit_step inv 139 1043 298 (by decide +kernel)
private theorem v1049 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 1049 = residual h 409 :=
  Eq.trans (drop_island H 1049 256 1305 (by decide +kernel)) (orbit_step inv 409 1305 251 (by decide +kernel))
private theorem v1051 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 1051 = residual h 411 :=
  Eq.trans (drop_island H 1051 256 1307 (by decide +kernel)) (orbit_step inv 411 1307 298 (by decide +kernel))
private theorem v1056 (inv : Invariant heawood h) : residual h 1056 = residual h 129 :=
  orbit_step inv 129 1056 35 (by decide +kernel)
private theorem v1059 (inv : Invariant heawood h) : residual h 1059 = residual h 139 :=
  orbit_step inv 139 1059 294 (by decide +kernel)
private theorem v1066 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 1066 = residual h 409 :=
  Eq.trans (drop_island H 1066 128 1194 (by decide +kernel)) (orbit_step inv 409 1194 257 (by decide +kernel))
private theorem v1067 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 1067 = residual h 411 :=
  Eq.trans (drop_island H 1067 128 1195 (by decide +kernel)) (orbit_step inv 411 1195 301 (by decide +kernel))
private theorem v1088 (inv : Invariant heawood h) : residual h 1088 = residual h 129 :=
  orbit_step inv 129 1088 59 (by decide +kernel)
private theorem v1091 (inv : Invariant heawood h) : residual h 1091 = residual h 139 :=
  orbit_step inv 139 1091 318 (by decide +kernel)
private theorem v1096 (inv : Invariant heawood h) : residual h 1096 = residual h 133 :=
  orbit_step inv 133 1096 271 (by decide +kernel)
private theorem v1153 (inv : Invariant heawood h) : residual h 1153 = residual h 131 :=
  orbit_step inv 131 1153 109 (by decide +kernel)
private theorem v1155 (inv : Invariant heawood h) : residual h 1155 = residual h 393 :=
  orbit_step inv 393 1155 53 (by decide +kernel)
private theorem v1157 (inv : Invariant heawood h) : residual h 1157 = residual h 396 :=
  orbit_step inv 396 1157 3 (by decide +kernel)
private theorem v1159 (inv : Invariant heawood h) : residual h 1159 = residual h 409 :=
  orbit_step inv 409 1159 253 (by decide +kernel)
private theorem v1160 (inv : Invariant heawood h) : residual h 1160 = residual h 131 :=
  orbit_step inv 131 1160 117 (by decide +kernel)
private theorem v1161 (inv : Invariant heawood h) : residual h 1161 = residual h 387 :=
  orbit_step inv 387 1161 161 (by decide +kernel)
private theorem v1163 (inv : Invariant heawood h) : residual h 1163 = residual h 395 :=
  orbit_step inv 395 1163 329 (by decide +kernel)
private theorem v1164 (inv : Invariant heawood h) : residual h 1164 = residual h 387 :=
  orbit_step inv 387 1164 117 (by decide +kernel)
private theorem v1165 (inv : Invariant heawood h) : residual h 1165 = residual h 403 :=
  orbit_step inv 403 1165 309 (by decide +kernel)
private theorem v1169 (inv : Invariant heawood h) : residual h 1169 = residual h 389 :=
  orbit_step inv 389 1169 137 (by decide +kernel)
private theorem v1173 (inv : Invariant heawood h) : residual h 1173 = residual h 405 :=
  orbit_step inv 405 1173 253 (by decide +kernel)
private theorem v1185 (inv : Invariant heawood h) : residual h 1185 = residual h 387 :=
  orbit_step inv 387 1185 109 (by decide +kernel)
private theorem v1187 (inv : Invariant heawood h) : residual h 1187 = residual h 395 :=
  orbit_step inv 395 1187 277 (by decide +kernel)
private theorem v1191 (inv : Invariant heawood h) : residual h 1191 = residual h 411 :=
  orbit_step inv 411 1191 253 (by decide +kernel)
private theorem v1192 (inv : Invariant heawood h) : residual h 1192 = residual h 396 :=
  orbit_step inv 396 1192 15 (by decide +kernel)
private theorem v1193 (inv : Invariant heawood h) : residual h 1193 = residual h 403 :=
  orbit_step inv 403 1193 301 (by decide +kernel)
private theorem v1194 (inv : Invariant heawood h) : residual h 1194 = residual h 409 :=
  orbit_step inv 409 1194 257 (by decide +kernel)
private theorem v1195 (inv : Invariant heawood h) : residual h 1195 = residual h 411 :=
  orbit_step inv 411 1195 301 (by decide +kernel)
private theorem v1233 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 1233 = residual h 923 :=
  Eq.trans (drop_island H 1233 2050 3283 (by decide +kernel)) (orbit_step inv 923 3283 305 (by decide +kernel))
private theorem v1282 (inv : Invariant heawood h) : residual h 1282 = residual h 131 :=
  orbit_step inv 131 1282 106 (by decide +kernel)
private theorem v1283 (inv : Invariant heawood h) : residual h 1283 = residual h 393 :=
  orbit_step inv 393 1283 61 (by decide +kernel)
private theorem v1286 (inv : Invariant heawood h) : residual h 1286 = residual h 396 :=
  orbit_step inv 396 1286 20 (by decide +kernel)
private theorem v1287 (inv : Invariant heawood h) : residual h 1287 = residual h 409 :=
  orbit_step inv 409 1287 250 (by decide +kernel)
private theorem v1288 (inv : Invariant heawood h) : residual h 1288 = residual h 131 :=
  orbit_step inv 131 1288 107 (by decide +kernel)
private theorem v1290 (inv : Invariant heawood h) : residual h 1290 = residual h 387 :=
  orbit_step inv 387 1290 154 (by decide +kernel)
private theorem v1292 (inv : Invariant heawood h) : residual h 1292 = residual h 387 :=
  orbit_step inv 387 1292 107 (by decide +kernel)
private theorem v1294 (inv : Invariant heawood h) : residual h 1294 = residual h 403 :=
  orbit_step inv 403 1294 299 (by decide +kernel)
private theorem v1298 (inv : Invariant heawood h) : residual h 1298 = residual h 387 :=
  orbit_step inv 387 1298 106 (by decide +kernel)
private theorem v1299 (inv : Invariant heawood h) : residual h 1299 = residual h 395 :=
  orbit_step inv 395 1299 274 (by decide +kernel)
private theorem v1303 (inv : Invariant heawood h) : residual h 1303 = residual h 411 :=
  orbit_step inv 411 1303 250 (by decide +kernel)
private theorem v1304 (inv : Invariant heawood h) : residual h 1304 = residual h 396 :=
  orbit_step inv 396 1304 23 (by decide +kernel)
private theorem v1306 (inv : Invariant heawood h) : residual h 1306 = residual h 403 :=
  orbit_step inv 403 1306 298 (by decide +kernel)
private theorem v1408 (inv : Invariant heawood h) : residual h 1408 = residual h 11 :=
  orbit_step inv 11 1408 154 (by decide +kernel)
private theorem v1410 (inv : Invariant heawood h) : residual h 1410 = residual h 139 :=
  orbit_step inv 139 1410 155 (by decide +kernel)
private theorem v1411 (inv : Invariant heawood h) : residual h 1411 = residual h 395 :=
  orbit_step inv 395 1411 163 (by decide +kernel)
private theorem v1416 (inv : Invariant heawood h) : residual h 1416 = residual h 139 :=
  orbit_step inv 139 1416 154 (by decide +kernel)
private theorem v1418 (inv : Invariant heawood h) : residual h 1418 = residual h 395 :=
  orbit_step inv 395 1418 154 (by decide +kernel)
private theorem v1427 (inv : Invariant heawood h) : residual h 1427 = residual h 1421 :=
  orbit_step inv 1421 1427 137 (by decide +kernel)
private theorem v1435 (inv : Invariant heawood h) : residual h 1435 = residual h 1423 :=
  orbit_step inv 1423 1435 329 (by decide +kernel)
private theorem v1450 (inv : Invariant heawood h) : residual h 1450 = residual h 907 :=
  orbit_step inv 907 1450 154 (by decide +kernel)
private theorem v1451 (inv : Invariant heawood h) : residual h 1451 = residual h 1423 :=
  orbit_step inv 1423 1451 322 (by decide +kernel)
private theorem v1463 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 1463 = residual h 3871 :=
  Eq.trans (drop_island H 1463 8192 9655 (by decide +kernel)) (orbit_step inv 3871 9655 195 (by decide +kernel))
private theorem v1475 (inv : Invariant heawood h) : residual h 1475 = residual h 1429 :=
  orbit_step inv 1429 1475 150 (by decide +kernel)
private theorem v1481 (inv : Invariant heawood h) : residual h 1481 = residual h 1429 :=
  orbit_step inv 1429 1481 151 (by decide +kernel)
private theorem v1482 (inv : Invariant heawood h) : residual h 1482 = residual h 1429 :=
  orbit_step inv 1429 1482 164 (by decide +kernel)
private theorem v1485 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 1485 = residual h 1947 :=
  Eq.trans (drop_island H 1485 512 1997 (by decide +kernel)) (orbit_step inv 1947 1997 131 (by decide +kernel))
private theorem v1486 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 1486 = residual h 1947 :=
  Eq.trans (drop_island H 1486 512 1998 (by decide +kernel)) (orbit_step inv 1947 1998 141 (by decide +kernel))
private theorem v1491 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 1491 = residual h 1947 :=
  Eq.trans (drop_island H 1491 2048 3539 (by decide +kernel)) (orbit_step inv 1947 3539 130 (by decide +kernel))
private theorem v1498 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 1498 = residual h 1947 :=
  Eq.trans (drop_island H 1498 2048 3546 (by decide +kernel)) (orbit_step inv 1947 3546 142 (by decide +kernel))
private theorem v1507 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 1507 = residual h 1947 :=
  Eq.trans (drop_island H 1507 4096 5603 (by decide +kernel)) (orbit_step inv 1947 5603 133 (by decide +kernel))
private theorem v1513 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 1513 = residual h 1947 :=
  Eq.trans (drop_island H 1513 4096 5609 (by decide +kernel)) (orbit_step inv 1947 5609 135 (by decide +kernel))
private theorem v1537 (inv : Invariant heawood h) : residual h 1537 = residual h 131 :=
  orbit_step inv 131 1537 58 (by decide +kernel)
private theorem v1539 (inv : Invariant heawood h) : residual h 1539 = residual h 396 :=
  orbit_step inv 396 1539 144 (by decide +kernel)
private theorem v1540 (inv : Invariant heawood h) : residual h 1540 = residual h 138 :=
  orbit_step inv 138 1540 121 (by decide +kernel)
private theorem v1543 (inv : Invariant heawood h) : residual h 1543 = residual h 409 :=
  orbit_step inv 409 1543 226 (by decide +kernel)
private theorem v1545 (inv : Invariant heawood h) : residual h 1545 = residual h 387 :=
  orbit_step inv 387 1545 63 (by decide +kernel)
private theorem v1546 (inv : Invariant heawood h) : residual h 1546 = residual h 387 :=
  orbit_step inv 387 1546 70 (by decide +kernel)
private theorem v1561 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 1561 = residual h 907 :=
  Eq.trans (drop_island H 1561 256 1817 (by decide +kernel)) (orbit_step inv 907 1817 63 (by decide +kernel))
private theorem v1578 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 1578 = residual h 907 :=
  Eq.trans (drop_island H 1578 128 1706 (by decide +kernel)) (orbit_step inv 907 1706 70 (by decide +kernel))
private theorem v1601 (inv : Invariant heawood h) : residual h 1601 = residual h 387 :=
  orbit_step inv 387 1601 58 (by decide +kernel)
private theorem v1607 (inv : Invariant heawood h) : residual h 1607 = residual h 411 :=
  orbit_step inv 411 1607 226 (by decide +kernel)
private theorem v1671 (inv : Invariant heawood h) : residual h 1671 = residual h 907 :=
  orbit_step inv 907 1671 119 (by decide +kernel)
private theorem v1672 (inv : Invariant heawood h) : residual h 1672 = residual h 139 :=
  orbit_step inv 139 1672 70 (by decide +kernel)
private theorem v1673 (inv : Invariant heawood h) : residual h 1673 = residual h 403 :=
  orbit_step inv 403 1673 67 (by decide +kernel)
private theorem v1703 (inv : Invariant heawood h) : residual h 1703 = residual h 1431 :=
  orbit_step inv 1431 1703 287 (by decide +kernel)
private theorem v1704 (inv : Invariant heawood h) : residual h 1704 = residual h 397 :=
  orbit_step inv 397 1704 43 (by decide +kernel)
private theorem v1705 (inv : Invariant heawood h) : residual h 1705 = residual h 1430 :=
  orbit_step inv 1430 1705 135 (by decide +kernel)
private theorem v1799 (inv : Invariant heawood h) : residual h 1799 = residual h 907 :=
  orbit_step inv 907 1799 115 (by decide +kernel)
private theorem v1800 (inv : Invariant heawood h) : residual h 1800 = residual h 139 :=
  orbit_step inv 139 1800 63 (by decide +kernel)
private theorem v1802 (inv : Invariant heawood h) : residual h 1802 = residual h 403 :=
  orbit_step inv 403 1802 71 (by decide +kernel)
private theorem v1815 (inv : Invariant heawood h) : residual h 1815 = residual h 1431 :=
  orbit_step inv 1431 1815 283 (by decide +kernel)
private theorem v1816 (inv : Invariant heawood h) : residual h 1816 = residual h 397 :=
  orbit_step inv 397 1816 47 (by decide +kernel)
private theorem v1818 (inv : Invariant heawood h) : residual h 1818 = residual h 1430 :=
  orbit_step inv 1430 1818 142 (by decide +kernel)
private theorem v1863 (inv : Invariant heawood h) : residual h 1863 = residual h 1431 :=
  orbit_step inv 1431 1863 307 (by decide +kernel)
private theorem v1879 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 1879 = residual h 3871 :=
  Eq.trans (drop_island H 1879 2048 3927 (by decide +kernel)) (orbit_step inv 3871 3927 188 (by decide +kernel))
private theorem v1931 (inv : Invariant heawood h) : residual h 1931 = residual h 1423 :=
  orbit_step inv 1423 1931 163 (by decide +kernel)
private theorem v1933 (inv : Invariant heawood h) : residual h 1933 = residual h 1423 :=
  orbit_step inv 1423 1933 115 (by decide +kernel)
private theorem v1993 (inv : Invariant heawood h) : residual h 1993 = residual h 1431 :=
  orbit_step inv 1431 1993 159 (by decide +kernel)
private theorem v1994 (inv : Invariant heawood h) : residual h 1994 = residual h 1431 :=
  orbit_step inv 1431 1994 166 (by decide +kernel)
private theorem v2010 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 2010 = residual h 1951 :=
  Eq.trans (drop_island H 2010 2048 4058 (by decide +kernel)) (orbit_step inv 1951 4058 142 (by decide +kernel))
private theorem v2025 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 2025 = residual h 1951 :=
  Eq.trans (drop_island H 2025 4096 6121 (by decide +kernel)) (orbit_step inv 1951 6121 135 (by decide +kernel))
private theorem v2048 (inv : Invariant heawood h) : residual h 2048 = residual h 1 :=
  orbit_step inv 1 2048 32 (by decide +kernel)
private theorem v2049 (inv : Invariant heawood h) : residual h 2049 = residual h 129 :=
  orbit_step inv 129 2049 56 (by decide +kernel)
private theorem v2051 (inv : Invariant heawood h) : residual h 2051 = residual h 131 :=
  orbit_step inv 131 2051 232 (by decide +kernel)
private theorem v2052 (inv : Invariant heawood h) : residual h 2052 = residual h 129 :=
  orbit_step inv 129 2052 36 (by decide +kernel)
private theorem v2055 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 2055 = residual h 409 :=
  Eq.trans (drop_island H 2055 1024 3079 (by decide +kernel)) (orbit_step inv 409 3079 260 (by decide +kernel))
private theorem v2056 (inv : Invariant heawood h) : residual h 2056 = residual h 129 :=
  orbit_step inv 129 2056 60 (by decide +kernel)
private theorem v2058 (inv : Invariant heawood h) : residual h 2058 = residual h 131 :=
  orbit_step inv 131 2058 236 (by decide +kernel)
private theorem v2080 (inv : Invariant heawood h) : residual h 2080 = residual h 129 :=
  orbit_step inv 129 2080 32 (by decide +kernel)
private theorem v2090 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 2090 = residual h 409 :=
  Eq.trans (drop_island H 2090 128 2218 (by decide +kernel)) (orbit_step inv 409 2218 256 (by decide +kernel))
private theorem v2178 (inv : Invariant heawood h) : residual h 2178 = residual h 138 :=
  orbit_step inv 138 2178 4 (by decide +kernel)
private theorem v2179 (inv : Invariant heawood h) : residual h 2179 = residual h 396 :=
  orbit_step inv 396 2179 276 (by decide +kernel)
private theorem v2192 (inv : Invariant heawood h) : residual h 2192 = residual h 131 :=
  orbit_step inv 131 2192 84 (by decide +kernel)
private theorem v2193 (inv : Invariant heawood h) : residual h 2193 = residual h 389 :=
  orbit_step inv 389 2193 112 (by decide +kernel)
private theorem v2197 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 2197 = residual h 923 :=
  Eq.trans (drop_island H 2197 1026 3223 (by decide +kernel)) (orbit_step inv 923 3223 260 (by decide +kernel))
private theorem v2210 (inv : Invariant heawood h) : residual h 2210 = residual h 393 :=
  orbit_step inv 393 2210 40 (by decide +kernel)
private theorem v2224 (inv : Invariant heawood h) : residual h 2224 = residual h 387 :=
  orbit_step inv 387 2224 84 (by decide +kernel)
private theorem v2307 (inv : Invariant heawood h) : residual h 2307 = residual h 387 :=
  orbit_step inv 387 2307 61 (by decide +kernel)
private theorem v2311 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 2311 = residual h 907 :=
  Eq.trans (drop_island H 2311 1024 3335 (by decide +kernel)) (orbit_step inv 907 3335 61 (by decide +kernel))
private theorem v2432 (inv : Invariant heawood h) : residual h 2432 = residual h 11 :=
  orbit_step inv 11 2432 68 (by decide +kernel)
private theorem v2434 (inv : Invariant heawood h) : residual h 2434 = residual h 139 :=
  orbit_step inv 139 2434 69 (by decide +kernel)
private theorem v2435 (inv : Invariant heawood h) : residual h 2435 = residual h 403 :=
  orbit_step inv 403 2435 64 (by decide +kernel)
private theorem v2440 (inv : Invariant heawood h) : residual h 2440 = residual h 139 :=
  orbit_step inv 139 2440 68 (by decide +kernel)
private theorem v2442 (inv : Invariant heawood h) : residual h 2442 = residual h 395 :=
  orbit_step inv 395 2442 68 (by decide +kernel)
private theorem v2451 (inv : Invariant heawood h) : residual h 2451 = residual h 1421 :=
  orbit_step inv 1421 2451 112 (by decide +kernel)
private theorem v2459 (inv : Invariant heawood h) : residual h 2459 = residual h 1423 :=
  orbit_step inv 1423 2459 284 (by decide +kernel)
private theorem v2462 (inv : Invariant heawood h) : residual h 2462 = residual h 1483 :=
  orbit_step inv 1483 2462 236 (by decide +kernel)
private theorem v2466 (inv : Invariant heawood h) : residual h 2466 = residual h 397 :=
  orbit_step inv 397 2466 40 (by decide +kernel)
private theorem v2467 (inv : Invariant heawood h) : residual h 2467 = residual h 1430 :=
  orbit_step inv 1430 2467 133 (by decide +kernel)
private theorem v2576 (inv : Invariant heawood h) : residual h 2576 = residual h 131 :=
  orbit_step inv 131 2576 81 (by decide +kernel)
private theorem v2580 (inv : Invariant heawood h) : residual h 2580 = residual h 387 :=
  orbit_step inv 387 2580 80 (by decide +kernel)
private theorem v2691 (inv : Invariant heawood h) : residual h 2691 = residual h 405 :=
  orbit_step inv 405 2691 148 (by decide +kernel)
private theorem v2723 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 2723 = residual h 1947 :=
  Eq.trans (drop_island H 2723 4160 6883 (by decide +kernel)) (orbit_step inv 1947 6883 132 (by decide +kernel))
private theorem v2974 (inv : Invariant heawood h) : residual h 2974 = residual h 1950 :=
  orbit_step inv 1950 2974 282 (by decide +kernel)
private theorem v3201 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 3201 = residual h 409 :=
  Eq.trans (drop_island H 3201 2 3203 (by decide +kernel)) (orbit_step inv 409 3203 53 (by decide +kernel))
private theorem v3203 (inv : Invariant heawood h) : residual h 3203 = residual h 409 :=
  orbit_step inv 409 3203 53 (by decide +kernel)
private theorem v3207 (inv : Invariant heawood h) : residual h 3207 = residual h 921 :=
  orbit_step inv 921 3207 29 (by decide +kernel)
private theorem v3208 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 3208 = residual h 409 :=
  Eq.trans (drop_island H 3208 2 3210 (by decide +kernel)) (orbit_step inv 409 3210 68 (by decide +kernel))
private theorem v3212 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 3212 = residual h 907 :=
  Eq.trans (drop_island H 3212 2 3214 (by decide +kernel)) (orbit_step inv 907 3214 285 (by decide +kernel))
private theorem v3233 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 3233 = residual h 907 :=
  Eq.trans (drop_island H 3233 2 3235 (by decide +kernel)) (orbit_step inv 907 3235 277 (by decide +kernel))
private theorem v3239 (inv : Invariant heawood h) : residual h 3239 = residual h 923 :=
  orbit_step inv 923 3239 253 (by decide +kernel)
private theorem v3330 (inv : Invariant heawood h) : residual h 3330 = residual h 139 :=
  orbit_step inv 139 3330 61 (by decide +kernel)
private theorem v3334 (inv : Invariant heawood h) : residual h 3334 = residual h 397 :=
  orbit_step inv 397 3334 44 (by decide +kernel)
private theorem v3338 (inv : Invariant heawood h) : residual h 3338 = residual h 403 :=
  orbit_step inv 403 3338 68 (by decide +kernel)
private theorem v3342 (inv : Invariant heawood h) : residual h 3342 = residual h 1430 :=
  orbit_step inv 1430 3342 141 (by decide +kernel)
private theorem v3475 (inv : Invariant heawood h) : residual h 3475 = residual h 1423 :=
  orbit_step inv 1423 3475 112 (by decide +kernel)
private theorem v3479 (inv : Invariant heawood h) : residual h 3479 = residual h 1947 :=
  orbit_step inv 1947 3479 64 (by decide +kernel)
private theorem v3483 (inv : Invariant heawood h) : residual h 3483 = residual h 1935 :=
  orbit_step inv 1935 3483 112 (by decide +kernel)
private theorem v3486 (inv : Invariant heawood h) : residual h 3486 = residual h 1950 :=
  orbit_step inv 1950 3486 280 (by decide +kernel)
private theorem v3487 (inv : Invariant heawood h) : residual h 3487 = residual h 1951 :=
  orbit_step inv 1951 3487 280 (by decide +kernel)
private theorem v3511 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 3511 = residual h 3999 :=
  Eq.trans (drop_island H 3511 8192 11703 (by decide +kernel)) (orbit_step inv 3999 11703 44 (by decide +kernel))
private theorem v3523 (inv : Invariant heawood h) : residual h 3523 = residual h 1431 :=
  orbit_step inv 1431 3523 157 (by decide +kernel)
private theorem v3530 (inv : Invariant heawood h) : residual h 3530 = residual h 1431 :=
  orbit_step inv 1431 3530 164 (by decide +kernel)
private theorem v3534 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 3534 = residual h 1951 :=
  Eq.trans (drop_island H 3534 512 4046 (by decide +kernel)) (orbit_step inv 1951 4046 141 (by decide +kernel))
private theorem v3555 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 3555 = residual h 1951 :=
  Eq.trans (drop_island H 3555 4096 7651 (by decide +kernel)) (orbit_step inv 1951 7651 133 (by decide +kernel))
private theorem v3599 (inv : Invariant heawood h) : residual h 3599 = residual h 1431 :=
  orbit_step inv 1431 3599 296 (by decide +kernel)
private theorem v3607 (inv : Invariant heawood h) : residual h 3607 = residual h 1431 :=
  orbit_step inv 1431 3607 273 (by decide +kernel)
private theorem v3663 (inv : Invariant heawood h) : residual h 3663 = residual h 1439 :=
  orbit_step inv 1439 3663 296 (by decide +kernel)
private theorem v3671 (inv : Invariant heawood h) : residual h 3671 = residual h 1439 :=
  orbit_step inv 1439 3671 230 (by decide +kernel)
private theorem v3719 (inv : Invariant heawood h) : residual h 3719 = residual h 923 :=
  orbit_step inv 923 3719 128 (by decide +kernel)
private theorem v3727 (inv : Invariant heawood h) : residual h 3727 = residual h 1947 :=
  orbit_step inv 1947 3727 143 (by decide +kernel)
private theorem v3751 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 3751 = residual h 3999 :=
  Eq.trans (drop_island H 3751 4160 7911 (by decide +kernel)) (orbit_step inv 3999 7911 148 (by decide +kernel))
private theorem v3791 (inv : Invariant heawood h) : residual h 3791 = residual h 1951 :=
  orbit_step inv 1951 3791 304 (by decide +kernel)
private theorem v4096 (inv : Invariant heawood h) : residual h 4096 = residual h 1 :=
  orbit_step inv 1 4096 24 (by decide +kernel)
private theorem v4098 (inv : Invariant heawood h) : residual h 4098 = residual h 129 :=
  orbit_step inv 129 4098 48 (by decide +kernel)
private theorem v4099 (inv : Invariant heawood h) : residual h 4099 = residual h 131 :=
  orbit_step inv 131 4099 218 (by decide +kernel)
private theorem v4100 (inv : Invariant heawood h) : residual h 4100 = residual h 129 :=
  orbit_step inv 129 4100 25 (by decide +kernel)
private theorem v4103 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 4103 = residual h 409 :=
  Eq.trans (drop_island H 4103 1024 5127 (by decide +kernel)) (orbit_step inv 409 5127 243 (by decide +kernel))
private theorem v4104 (inv : Invariant heawood h) : residual h 4104 = residual h 129 :=
  orbit_step inv 129 4104 49 (by decide +kernel)
private theorem v4105 (inv : Invariant heawood h) : residual h 4105 = residual h 131 :=
  orbit_step inv 131 4105 219 (by decide +kernel)
private theorem v4107 (inv : Invariant heawood h) : residual h 4107 = residual h 141 :=
  orbit_step inv 141 4107 266 (by decide +kernel)
private theorem v4112 (inv : Invariant heawood h) : residual h 4112 = residual h 129 :=
  orbit_step inv 129 4112 24 (by decide +kernel)
private theorem v4121 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 4121 = residual h 409 :=
  Eq.trans (drop_island H 4121 256 4377 (by decide +kernel)) (orbit_step inv 409 4377 242 (by decide +kernel))
private theorem v4225 (inv : Invariant heawood h) : residual h 4225 = residual h 131 :=
  orbit_step inv 131 4225 53 (by decide +kernel)
private theorem v4227 (inv : Invariant heawood h) : residual h 4227 = residual h 387 :=
  orbit_step inv 387 4227 50 (by decide +kernel)
private theorem v4231 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 4231 = residual h 907 :=
  Eq.trans (drop_island H 4231 1024 5255 (by decide +kernel)) (orbit_step inv 907 5255 50 (by decide +kernel))
private theorem v4233 (inv : Invariant heawood h) : residual h 4233 = residual h 387 :=
  orbit_step inv 387 4233 51 (by decide +kernel)
private theorem v4235 (inv : Invariant heawood h) : residual h 4235 = residual h 403 :=
  orbit_step inv 403 4235 218 (by decide +kernel)
private theorem v4241 (inv : Invariant heawood h) : residual h 4241 = residual h 389 :=
  orbit_step inv 389 4241 26 (by decide +kernel)
private theorem v4245 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 4245 = residual h 923 :=
  Eq.trans (drop_island H 4245 8224 12469 (by decide +kernel)) (orbit_step inv 923 12469 194 (by decide +kernel))
private theorem v4249 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 4249 = residual h 907 :=
  Eq.trans (drop_island H 4249 256 4505 (by decide +kernel)) (orbit_step inv 907 4505 51 (by decide +kernel))
private theorem v4353 (inv : Invariant heawood h) : residual h 4353 = residual h 138 :=
  orbit_step inv 138 4353 1 (by decide +kernel)
private theorem v4369 (inv : Invariant heawood h) : residual h 4369 = residual h 393 :=
  orbit_step inv 393 4369 26 (by decide +kernel)
private theorem v4480 (inv : Invariant heawood h) : residual h 4480 = residual h 11 :=
  orbit_step inv 11 4480 51 (by decide +kernel)
private theorem v4481 (inv : Invariant heawood h) : residual h 4481 = residual h 139 :=
  orbit_step inv 139 4481 55 (by decide +kernel)
private theorem v4483 (inv : Invariant heawood h) : residual h 4483 = residual h 403 :=
  orbit_step inv 403 4483 50 (by decide +kernel)
private theorem v4488 (inv : Invariant heawood h) : residual h 4488 = residual h 139 :=
  orbit_step inv 139 4488 51 (by decide +kernel)
private theorem v4489 (inv : Invariant heawood h) : residual h 4489 = residual h 395 :=
  orbit_step inv 395 4489 51 (by decide +kernel)
private theorem v4497 (inv : Invariant heawood h) : residual h 4497 = residual h 397 :=
  orbit_step inv 397 4497 26 (by decide +kernel)
private theorem v4499 (inv : Invariant heawood h) : residual h 4499 = residual h 1430 :=
  orbit_step inv 1430 4499 130 (by decide +kernel)
private theorem v4609 (inv : Invariant heawood h) : residual h 4609 = residual h 131 :=
  orbit_step inv 131 4609 101 (by decide +kernel)
private theorem v4613 (inv : Invariant heawood h) : residual h 4613 = residual h 387 :=
  orbit_step inv 387 4613 101 (by decide +kernel)
private theorem v4867 (inv : Invariant heawood h) : residual h 4867 = residual h 405 :=
  orbit_step inv 405 4867 144 (by decide +kernel)
private theorem v4883 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 4883 = residual h 1947 :=
  Eq.trans (drop_island H 4883 2112 6995 (by decide +kernel)) (orbit_step inv 1947 6995 122 (by decide +kernel))
private theorem v5249 (inv : Invariant heawood h) : residual h 5249 = residual h 139 :=
  orbit_step inv 139 5249 53 (by decide +kernel)
private theorem v5253 (inv : Invariant heawood h) : residual h 5253 = residual h 397 :=
  orbit_step inv 397 5253 27 (by decide +kernel)
private theorem v5257 (inv : Invariant heawood h) : residual h 5257 = residual h 403 :=
  orbit_step inv 403 5257 51 (by decide +kernel)
private theorem v5261 (inv : Invariant heawood h) : residual h 5261 = residual h 1430 :=
  orbit_step inv 1430 5261 131 (by decide +kernel)
private theorem v5378 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 5378 = residual h 409 :=
  Eq.trans (drop_island H 5378 1 5379 (by decide +kernel)) (orbit_step inv 409 5379 50 (by decide +kernel))
private theorem v5383 (inv : Invariant heawood h) : residual h 5383 = residual h 921 :=
  orbit_step inv 921 5383 27 (by decide +kernel)
private theorem v5384 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 5384 = residual h 409 :=
  Eq.trans (drop_island H 5384 1 5385 (by decide +kernel)) (orbit_step inv 409 5385 51 (by decide +kernel))
private theorem v5388 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 5388 = residual h 907 :=
  Eq.trans (drop_island H 5388 1 5389 (by decide +kernel)) (orbit_step inv 907 5389 275 (by decide +kernel))
private theorem v5394 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 5394 = residual h 907 :=
  Eq.trans (drop_island H 5394 1 5395 (by decide +kernel)) (orbit_step inv 907 5395 274 (by decide +kernel))
private theorem v5399 (inv : Invariant heawood h) : residual h 5399 = residual h 923 :=
  orbit_step inv 923 5399 250 (by decide +kernel)
private theorem v5571 (inv : Invariant heawood h) : residual h 5571 = residual h 1431 :=
  orbit_step inv 1431 5571 150 (by decide +kernel)
private theorem v5577 (inv : Invariant heawood h) : residual h 5577 = residual h 1431 :=
  orbit_step inv 1431 5577 151 (by decide +kernel)
private theorem v5581 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 5581 = residual h 1951 :=
  Eq.trans (drop_island H 5581 512 6093 (by decide +kernel)) (orbit_step inv 1951 6093 131 (by decide +kernel))
private theorem v5587 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 5587 = residual h 1951 :=
  Eq.trans (drop_island H 5587 2048 7635 (by decide +kernel)) (orbit_step inv 1951 7635 130 (by decide +kernel))
private theorem v5895 (inv : Invariant heawood h) : residual h 5895 = residual h 923 :=
  orbit_step inv 923 5895 121 (by decide +kernel)
private theorem v5911 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 5911 = residual h 3999 :=
  Eq.trans (drop_island H 5911 2112 8023 (by decide +kernel)) (orbit_step inv 3999 8023 144 (by decide +kernel))
private theorem v6208 (inv : Invariant heawood h) : residual h 6208 = residual h 138 :=
  orbit_step inv 138 6208 0 (by decide +kernel)
private theorem v8192 (inv : Invariant heawood h) : residual h 8192 = residual h 1 :=
  orbit_step inv 1 8192 0 (by decide +kernel)
private theorem v8193 (inv : Invariant heawood h) : residual h 8193 = residual h 129 :=
  orbit_step inv 129 8193 1 (by decide +kernel)
private theorem v8194 (inv : Invariant heawood h) : residual h 8194 = residual h 129 :=
  orbit_step inv 129 8194 4 (by decide +kernel)
private theorem v8200 (inv : Invariant heawood h) : residual h 8200 = residual h 129 :=
  orbit_step inv 129 8200 5 (by decide +kernel)
private theorem v8203 (inv : Invariant heawood h) : residual h 8203 = residual h 149 :=
  orbit_step inv 149 8203 173 (by decide +kernel)
private theorem v8208 (inv : Invariant heawood h) : residual h 8208 = residual h 130 :=
  orbit_step inv 130 8208 24 (by decide +kernel)
private theorem v8224 (inv : Invariant heawood h) : residual h 8224 = residual h 130 :=
  orbit_step inv 130 8224 32 (by decide +kernel)
private theorem v8256 (inv : Invariant heawood h) : residual h 8256 = residual h 129 :=
  orbit_step inv 129 8256 0 (by decide +kernel)
private theorem v8267 (H : History heawood B M h) : residual h 8267 = 0 :=
  by rw [drop_island H 8267 1540 9807 (by decide +kernel), drop_island H 9807 2320 12127 (by decide +kernel), no_inside H 12127 (by decide +kernel)]
private theorem v8320 (inv : Invariant heawood h) : residual h 8320 = residual h 3 :=
  orbit_step inv 3 8320 4 (by decide +kernel)
private theorem v8336 (inv : Invariant heawood h) : residual h 8336 = residual h 131 :=
  orbit_step inv 131 8336 28 (by decide +kernel)
private theorem v8337 (inv : Invariant heawood h) : residual h 8337 = residual h 389 :=
  orbit_step inv 389 8337 1 (by decide +kernel)
private theorem v8338 (inv : Invariant heawood h) : residual h 8338 = residual h 387 :=
  orbit_step inv 387 8338 4 (by decide +kernel)
private theorem v8384 (inv : Invariant heawood h) : residual h 8384 = residual h 133 :=
  orbit_step inv 133 8384 0 (by decide +kernel)
private theorem v8401 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 8401 = residual h 923 :=
  Eq.trans (drop_island H 8401 4128 12529 (by decide +kernel)) (orbit_step inv 923 12529 168 (by decide +kernel))
private theorem v8448 (inv : Invariant heawood h) : residual h 8448 = residual h 3 :=
  orbit_step inv 3 8448 9 (by decide +kernel)
private theorem v8512 (inv : Invariant heawood h) : residual h 8512 = residual h 133 :=
  orbit_step inv 133 8512 8 (by decide +kernel)
private theorem v8576 (inv : Invariant heawood h) : residual h 8576 = residual h 11 :=
  orbit_step inv 11 8576 5 (by decide +kernel)
private theorem v8584 (inv : Invariant heawood h) : residual h 8584 = residual h 139 :=
  orbit_step inv 139 8584 5 (by decide +kernel)
private theorem v8597 (inv : Invariant heawood h) : residual h 8597 = residual h 1429 :=
  orbit_step inv 1429 8597 198 (by decide +kernel)
private theorem v8598 (inv : Invariant heawood h) : residual h 8598 = residual h 1430 :=
  orbit_step inv 1430 8598 44 (by decide +kernel)
private theorem v8704 (inv : Invariant heawood h) : residual h 8704 = residual h 3 :=
  orbit_step inv 3 8704 10 (by decide +kernel)
private theorem v8707 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 8707 = residual h 921 :=
  Eq.trans (drop_island H 8707 1028 9735 (by decide +kernel)) (orbit_step inv 921 9735 3 (by decide +kernel))
private theorem v8720 (inv : Invariant heawood h) : residual h 8720 = residual h 131 :=
  orbit_step inv 131 8720 38 (by decide +kernel)
private theorem v8784 (inv : Invariant heawood h) : residual h 8784 = residual h 387 :=
  orbit_step inv 387 8784 18 (by decide +kernel)
private theorem v8966 (inv : Invariant heawood h) : residual h 8966 = residual h 405 :=
  orbit_step inv 405 8966 20 (by decide +kernel)
private theorem v9030 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 9030 = residual h 1947 :=
  Eq.trans (drop_island H 9030 2064 11094 (by decide +kernel)) (orbit_step inv 1947 11094 18 (by decide +kernel))
private theorem v9216 (inv : Invariant heawood h) : residual h 9216 = residual h 3 :=
  orbit_step inv 3 9216 11 (by decide +kernel)
private theorem v9224 (inv : Invariant heawood h) : residual h 9224 = residual h 133 :=
  orbit_step inv 133 9224 15 (by decide +kernel)
private theorem v9280 (inv : Invariant heawood h) : residual h 9280 = residual h 133 :=
  orbit_step inv 133 9280 10 (by decide +kernel)
private theorem v9288 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 9288 = residual h 921 :=
  Eq.trans (drop_island H 9288 516 9804 (by decide +kernel)) (orbit_step inv 921 9804 2 (by decide +kernel))
private theorem v9621 (inv : Invariant heawood h) : residual h 9621 = residual h 1483 :=
  orbit_step inv 1483 9621 17 (by decide +kernel)
private theorem v9622 (inv : Invariant heawood h) : residual h 9622 = residual h 1438 :=
  orbit_step inv 1438 9622 44 (by decide +kernel)
private theorem v9623 (inv : Invariant heawood h) : residual h 9623 = residual h 1950 :=
  orbit_step inv 1950 9623 44 (by decide +kernel)
private theorem v9735 (inv : Invariant heawood h) : residual h 9735 = residual h 921 :=
  orbit_step inv 921 9735 3 (by decide +kernel)
private theorem v9799 (inv : Invariant heawood h) : residual h 9799 = residual h 923 :=
  orbit_step inv 923 9799 226 (by decide +kernel)
private theorem v9991 (inv : Invariant heawood h) : residual h 9991 = residual h 923 :=
  orbit_step inv 923 9991 17 (by decide +kernel)
private theorem v10007 (inv : Invariant heawood h) : residual h 10007 = residual h 1947 :=
  orbit_step inv 1947 10007 17 (by decide +kernel)
private theorem v10055 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 10055 = residual h 3999 :=
  Eq.trans (drop_island H 10055 2064 12119 (by decide +kernel)) (orbit_step inv 3999 12119 20 (by decide +kernel))
private theorem v10071 (H : History heawood B M h) (inv : Invariant heawood h) : residual h 10071 = residual h 3999 :=
  Eq.trans (drop_island H 10071 2048 12119 (by decide +kernel)) (orbit_step inv 3999 12119 20 (by decide +kernel))
private theorem v10256 (inv : Invariant heawood h) : residual h 10256 = residual h 138 :=
  orbit_step inv 138 10256 24 (by decide +kernel)
private theorem v10257 (inv : Invariant heawood h) : residual h 10257 = residual h 396 :=
  orbit_step inv 396 10257 176 (by decide +kernel)
private theorem v11671 (inv : Invariant heawood h) : residual h 11671 = residual h 1951 :=
  orbit_step inv 1951 11671 44 (by decide +kernel)
private theorem v11799 (inv : Invariant heawood h) : residual h 11799 = residual h 1947 :=
  orbit_step inv 1947 11799 20 (by decide +kernel)
private theorem v11863 (inv : Invariant heawood h) : residual h 11863 = residual h 1951 :=
  orbit_step inv 1951 11863 190 (by decide +kernel)
private theorem v12063 (inv : Invariant heawood h) : residual h 12063 = residual h 3999 :=
  orbit_step inv 3999 12063 17 (by decide +kernel)
private theorem v12191 (H : History heawood B M h) : residual h 12191 = 0 :=
  no_inside H 12191 (by decide +kernel)

end RhoFloor.Track92
