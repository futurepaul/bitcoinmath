module

public import RhoFloor.Frontier.Track85Rows

@[expose] public section
noncomputable section
namespace RhoFloor.Track85
open Track76 Board

def heawood : Board where
  edges := [(0,7),(0,11),(0,13),(1,7),(1,8),(1,12),(2,8),(2,9),(2,13),(3,7),(3,9),(3,10),(4,8),(4,10),(4,11),(5,9),(5,11),(5,12),(6,10),(6,12),(6,13)]
  pairs := [(0,8),(0,9),(0,10),(0,12),(1,9),(1,10),(1,11),(1,13),(2,7),(2,10),(2,11),(2,12),(3,8),(3,11),(3,12),(3,13),(4,7),(4,9),(4,12),(4,13),(5,7),(5,8),(5,10),(5,13),(6,7),(6,8),(6,9),(6,11)]
  offset := 21

variable {B M : ℕ} {h : ℕ → ℕ}

private theorem side0 (R : heawood.Rows B M h) :
    2 * h 965879 + h 2097144 + 20 * B ≤
      2 * h 7 + h 659576 + h 306816 + h 292944 + h 754848 + h 38352 + h 1976352 := by
  have r0 := common R 659576 306816 966392 43050336256 4 [] [6,1,6,6,6,6,6,6,8,6,6,6,12,6] [6,6,6,3,6,6,6,6,6,9,10,6,6,6] (by decide +kernel)
  have r1 := common R 292944 754848 1047792 14018773254144 4 [] [6,6,6,6,4,6,6,6,8,6,10,6,6,6] [6,6,6,6,6,5,6,6,6,9,6,6,12,6] (by decide +kernel)
  have r2 := R.combine 966392 1047792 1048312 965872 [] [] [] (by decide +kernel)
  have r3 := common R 38352 1976352 2014704 211111601242112 4 [] [6,6,2,6,6,6,6,6,8,9,6,6,6,6] [5,5,5,5,5,5,6,5,5,5,10,5,12,5] (by decide +kernel)
  have r4 := R.combine 1048312 2014704 2097144 965872 [] [] [] (by decide +kernel)
  have r5 := common R 965872 7 965879 31457280 4 [] [6,6,6,6,6,6,6,6,8,9,10,6,12,6] [0,6,6,6,6,6,6,6,6,6,6,6,6,6] (by decide +kernel)
  linarith only [r0, r1, r2, r3, r4, r5]

private theorem side7 (R : heawood.Rows B M h) :
    2 * h 2094025 + h 2096630 + 20 * B ≤
      2 * h 521 + h 258050 + h 1835460 + h 29136 + h 2064416 + h 230848 + h 1865728 := by
  have r0 := common R 258050 1835460 2093510 300168821866496 4 [] [6,6,6,6,4,5,6,6,6,6,6,11,6,6] [5,5,2,5,5,5,6,5,5,5,5,5,5,13] (by decide +kernel)
  have r1 := common R 29136 2064416 2093552 75320841469952 4 [] [6,6,2,6,4,6,6,6,8,6,6,6,6,6] [4,4,4,4,4,5,6,4,4,4,4,4,12,4] (by decide +kernel)
  have r2 := R.combine 2093510 2093552 2093558 2093504 [] [] [] (by decide +kernel)
  have r3 := common R 230848 1865728 2096576 149809533026304 4 [] [6,6,2,6,6,5,6,6,6,9,6,6,6,6] [5,5,5,5,4,5,6,5,5,5,10,5,5,5] (by decide +kernel)
  have r4 := R.combine 2093558 2096576 2096630 2093504 [] [] [] (by decide +kernel)
  have r5 := common R 2093504 521 2094025 37521371168768 4 [] [3,3,2,3,4,5,6,3,3,3,3,3,3,3] [6,6,6,6,6,6,6,7,6,6,6,6,6,6] (by decide +kernel)
  linarith only [r0, r1, r2, r3, r4, r5]

private theorem flag0 (R : heawood.Rows B M h) :
    2 * h 2097151 + h 2097144 + h 2096630 + 96 * B ≤
      h 7 + h 7 + h 659576 + h 306816 + h 292944 + h 754848 + h 38352 + h 1976352 + h 521 + h 521 + h 258050 + h 1835460 + h 29136 + h 2064416 + h 230848 + h 1865728 := by
  have r0 := side0 R
  have r1 := side7 R
  have r2 := common R 965879 2094025 2097151 562949951324160 28 [] [0,3,6,3,5,5,6,3,8,9,10,5,12,6] [0,1,2,3,4,5,6,7,1,3,3,0,1,0] (by decide +kernel)
  linarith only [r0, r1, r2]

private theorem side1 (R : heawood.Rows B M h) :
    2 * h 1437118 + h 2097095 + 20 * B ≤
      2 * h 56 + h 1130759 + h 306816 + h 1082820 + h 358402 + h 246914 + h 1845508 := by
  have r0 := common R 1130759 306816 1437575 85911928832 4 [] [0,6,6,6,6,6,6,6,6,6,6,11,6,13] [6,6,6,3,6,6,6,6,6,9,10,6,6,6] (by decide +kernel)
  have r1 := common R 1082820 358402 1441222 1377610760192 4 [] [6,6,2,6,6,6,6,6,6,9,6,6,6,13] [6,6,6,6,4,6,6,6,6,6,10,11,6,6] (by decide +kernel)
  have r2 := R.combine 1437575 1441222 1441735 1437062 [] [] [] (by decide +kernel)
  have r3 := common R 246914 1845508 2092422 448600744132608 4 [] [6,6,6,6,6,5,6,6,6,9,6,11,6,6] [5,5,5,5,5,5,6,5,5,5,10,5,5,13] (by decide +kernel)
  have r4 := R.combine 1441735 2092422 2097095 1437062 [] [] [] (by decide +kernel)
  have r5 := common R 1437062 56 1437118 503316480 4 [] [6,6,6,6,6,6,6,6,6,9,10,11,6,13] [6,1,6,6,6,6,6,6,6,6,6,6,6,6] (by decide +kernel)
  linarith only [r0, r1, r2, r3, r4, r5]

private theorem side8 (R : heawood.Rows B M h) :
    2 * h 2072151 + h 2092975 + 20 * B ≤
      2 * h 4176 + h 3599 + h 2064416 + h 233088 + h 1835271 + h 1846784 + h 245767 := by
  have r0 := common R 3599 2064416 2068015 37417771859968 4 [] [0,6,6,3,6,6,6,7,6,6,6,6,6,6] [4,4,4,4,4,5,6,4,4,4,4,4,12,4] (by decide +kernel)
  have r1 := common R 233088 1835271 2068359 158398398070784 4 [] [6,6,6,3,6,5,6,6,6,9,6,6,6,6] [0,5,5,5,5,5,6,5,5,5,5,5,5,13] (by decide +kernel)
  have r2 := R.combine 2068015 2068359 2068399 2067975 [] [] [] (by decide +kernel)
  have r3 := common R 1846784 245767 2092551 290288257990656 4 [] [5,5,5,3,5,5,6,5,5,5,10,5,5,5] [0,6,6,6,6,5,6,6,6,6,6,11,6,6] (by decide +kernel)
  have r4 := R.combine 2068399 2092551 2092975 2067975 [] [] [] (by decide +kernel)
  have r5 := common R 2067975 4176 2072151 74775382720512 4 [] [0,4,4,3,4,5,6,4,4,4,4,4,4,4] [6,6,6,6,6,6,6,6,8,6,6,6,6,6] (by decide +kernel)
  linarith only [r0, r1, r2, r3, r4, r5]

private theorem flag1 (R : heawood.Rows B M h) :
    2 * h 2097151 + h 2097095 + h 2092975 + 96 * B ≤
      h 56 + h 56 + h 1130759 + h 306816 + h 1082820 + h 358402 + h 246914 + h 1845508 + h 4176 + h 4176 + h 3599 + h 2064416 + h 233088 + h 1835271 + h 1846784 + h 245767 := by
  have r0 := side1 R
  have r1 := side8 R
  have r2 := common R 1437118 2072151 2097151 562949951324160 28 [] [3,1,4,3,4,6,6,3,4,9,10,11,6,13] [0,1,2,3,4,5,6,1,8,2,4,4,1,2] (by decide +kernel)
  linarith only [r0, r1, r2]

private theorem side2 (R : heawood.Rows B M h) :
    2 * h 1010667 + h 2096703 + 20 * B ≤
      2 * h 448 + h 655929 + h 358402 + h 273929 + h 770082 + h 82447 + h 1976352 := by
  have r0 := common R 655929 358402 1014331 687396093952 4 [] [6,1,6,6,6,6,6,7,6,6,6,6,12,6] [6,6,6,6,4,6,6,6,6,6,10,11,6,6] (by decide +kernel)
  have r1 := common R 273929 770082 1044011 11046655885312 4 [] [6,6,6,3,6,6,6,7,6,6,10,6,6,6] [6,6,6,6,6,5,6,6,6,6,6,11,12,6] (by decide +kernel)
  have r2 := R.combine 1014331 1044011 1048123 1010219 [] [] [] (by decide +kernel)
  have r3 := common R 82447 1976352 2058799 316659373965312 4 [] [0,6,6,6,6,6,6,7,6,6,6,11,6,6] [5,5,5,5,5,5,6,5,5,5,10,5,12,5] (by decide +kernel)
  have r4 := R.combine 1048123 2058799 2096703 1010219 [] [] [] (by decide +kernel)
  have r5 := common R 1010219 448 1010667 8053063680 4 [] [6,6,6,6,6,6,6,7,6,6,10,11,12,6] [6,6,2,6,6,6,6,6,6,6,6,6,6,6] (by decide +kernel)
  linarith only [r0, r1, r2, r3, r4, r5]

private theorem side13 (R : heawood.Rows B M h) :
    2 * h 1310524 + h 1048315 + 20 * B ≤
      2 * h 1048836 + h 3641 + h 258050 + h 28792 + h 233088 + h 294400 + h 753720 := by
  have r0 := common R 3641 258050 261691 2353776295936 4 [] [6,1,6,3,6,6,6,7,6,6,6,6,6,6] [6,6,6,6,4,5,6,6,6,6,6,11,6,6] (by decide +kernel)
  have r1 := common R 28792 233088 261880 4681547907072 4 [] [6,1,6,6,4,6,6,6,8,6,6,6,6,6] [6,6,6,3,6,5,6,6,6,9,6,6,6,6] (by decide +kernel)
  have r2 := R.combine 261691 261880 261883 261688 [] [] [] (by decide +kernel)
  have r3 := common R 294400 753720 1048120 9380275683328 4 [] [6,6,6,3,4,6,6,6,6,6,10,6,6,6] [6,1,6,6,6,5,6,6,6,6,6,6,12,6] (by decide +kernel)
  have r4 := R.combine 261883 1048120 1048315 261688 [] [] [] (by decide +kernel)
  have r5 := common R 261688 1048836 1310524 18760685584384 4 [] [6,1,6,3,4,5,6,6,6,6,6,6,6,6] [6,6,6,6,6,6,6,6,6,6,6,6,6,13] (by decide +kernel)
  linarith only [r0, r1, r2, r3, r4, r5]

private theorem flag2 (R : heawood.Rows B M h) :
    2 * h 2097151 + h 2096703 + h 1048315 + 96 * B ≤
      h 448 + h 448 + h 655929 + h 358402 + h 273929 + h 770082 + h 82447 + h 1976352 + h 1048836 + h 1048836 + h 3641 + h 258050 + h 28792 + h 233088 + h 294400 + h 753720 := by
  have r0 := side2 R
  have r1 := side13 R
  have r2 := common R 1010667 1310524 2097151 562949951324160 28 [] [6,4,2,5,4,5,6,7,4,5,10,11,12,6] [0,1,2,3,4,5,6,0,2,2,6,0,6,13] (by decide +kernel)
  linarith only [r0, r1, r2]

private theorem side3 (R : heawood.Rows B M h) :
    2 * h 1793910 + h 2093567 + 20 * B ≤
      2 * h 3584 + h 1130759 + h 659576 + h 1053140 + h 770082 + h 94290 + h 1966372 := by
  have r0 := common R 1130759 659576 1790335 421527552 4 [] [0,6,6,6,6,6,6,6,6,6,6,11,6,13] [6,1,6,6,6,6,6,6,8,6,6,6,12,6] (by decide +kernel)
  have r1 := common R 1053140 770082 1823222 21996675006464 4 [] [6,6,2,6,6,6,6,6,8,6,6,6,6,13] [6,6,6,6,6,5,6,6,6,6,6,11,12,6] (by decide +kernel)
  have r2 := R.combine 1790335 1823222 1823231 1790326 [] [] [] (by decide +kernel)
  have r3 := common R 94290 1966372 2060662 353492988329984 4 [] [6,6,6,6,4,6,6,6,8,6,6,11,6,6] [5,5,5,5,5,5,6,5,5,5,5,5,12,13] (by decide +kernel)
  have r4 := R.combine 1823231 2060662 2093567 1790326 [] [] [] (by decide +kernel)
  have r5 := common R 1790326 3584 1793910 128849018880 4 [] [6,6,6,6,6,6,6,6,8,6,6,11,12,13] [6,6,6,3,6,6,6,6,6,6,6,6,6,6] (by decide +kernel)
  linarith only [r0, r1, r2, r3, r4, r5]

private theorem side9 (R : heawood.Rows B M h) :
    2 * h 1897663 + h 2063231 + 20 * B ≤
      2 * h 33920 + h 28792 + h 1835271 + h 575 + h 1865728 + h 94215 + h 1966136 := by
  have r0 := common R 28792 1835271 1864063 71468526338048 4 [] [6,1,6,6,4,6,6,6,8,6,6,6,6,6] [0,5,5,5,5,5,6,5,5,5,5,5,5,13] (by decide +kernel)
  have r1 := common R 575 1865728 1866303 35321886539776 4 [] [0,1,6,6,6,6,6,7,6,6,6,6,6,6] [5,5,5,5,4,5,6,5,5,5,10,5,5,5] (by decide +kernel)
  have r2 := R.combine 1864063 1866303 1866623 1863743 [] [] [] (by decide +kernel)
  have r3 := common R 94215 1966136 2060351 282024883519488 4 [] [0,6,6,6,4,6,6,6,6,6,6,11,6,6] [5,1,5,5,5,5,6,5,5,5,5,5,12,5] (by decide +kernel)
  have r4 := R.combine 1866623 2060351 2063231 1863743 [] [] [] (by decide +kernel)
  have r5 := common R 1863743 33920 1897663 141012404011008 4 [] [0,1,5,5,4,5,6,5,5,5,5,5,5,5] [6,6,6,6,6,6,6,6,6,9,6,6,6,6] (by decide +kernel)
  linarith only [r0, r1, r2, r3, r4, r5]

private theorem flag3 (R : heawood.Rows B M h) :
    2 * h 2097151 + h 2093567 + h 2063231 + 96 * B ≤
      h 3584 + h 3584 + h 1130759 + h 659576 + h 1053140 + h 770082 + h 94290 + h 1966372 + h 33920 + h 33920 + h 28792 + h 1835271 + h 575 + h 1865728 + h 94215 + h 1966136 := by
  have r0 := side3 R
  have r1 := side9 R
  have r2 := common R 1793910 1897663 2097151 562949951324160 28 [] [1,1,5,3,6,5,6,1,8,5,6,11,12,13] [0,1,2,3,4,5,6,3,2,9,3,5,5,2] (by decide +kernel)
  linarith only [r0, r1, r2]

private theorem side4 (R : heawood.Rows B M h) :
    2 * h 1767341 + h 2068479 + 20 * B ≤
      2 * h 28672 + h 655929 + h 1082820 + h 36489 + h 1966372 + h 1049359 + h 754848 := by
  have r0 := common R 655929 1082820 1738749 5133828096 4 [] [6,1,6,6,6,6,6,7,6,6,6,6,12,6] [6,6,2,6,6,6,6,6,6,9,6,6,6,13] (by decide +kernel)
  have r1 := common R 36489 1966372 2002861 176024939659264 4 [] [6,6,6,3,6,6,6,7,6,9,6,6,6,6] [5,5,5,5,5,5,6,5,5,5,5,5,12,13] (by decide +kernel)
  have r2 := R.combine 1738749 2002861 2002941 1738669 [] [] [] (by decide +kernel)
  have r3 := common R 1049359 754848 1804207 19791230271488 4 [] [0,6,6,6,6,6,6,7,6,6,6,6,6,13] [6,6,6,6,6,5,6,6,6,9,6,6,12,6] (by decide +kernel)
  have r4 := R.combine 2002941 1804207 2068479 1738669 [] [] [] (by decide +kernel)
  have r5 := common R 1738669 28672 1767341 2061584302080 4 [] [6,6,6,6,6,6,6,7,6,9,6,6,12,13] [6,6,6,6,4,6,6,6,6,6,6,6,6,6] (by decide +kernel)
  linarith only [r0, r1, r2, r3, r4, r5]

private theorem side11 (R : heawood.Rows B M h) :
    2 * h 1921018 + h 2015229 + 20 * B ≤
      2 * h 81922 + h 3641 + h 1835460 + h 4600 + h 1846784 + h 36800 + h 1966136 := by
  have r0 := common R 3641 1835460 1839101 35253896871936 4 [] [6,1,6,3,6,6,6,7,6,6,6,6,6,6] [5,5,2,5,5,5,6,5,5,5,5,5,5,13] (by decide +kernel)
  have r1 := common R 4600 1846784 1851384 70378474962944 4 [] [6,1,2,6,6,6,6,6,8,6,6,6,6,6] [5,5,5,3,5,5,6,5,5,5,10,5,5,5] (by decide +kernel)
  have r2 := R.combine 1839101 1851384 1851389 1839096 [] [] [] (by decide +kernel)
  have r3 := common R 36800 1966136 2002936 140776176615424 4 [] [6,6,2,3,6,6,6,6,6,9,6,6,6,6] [5,1,5,5,5,5,6,5,5,5,5,5,12,5] (by decide +kernel)
  have r4 := R.combine 1851389 2002936 2015229 1839096 [] [] [] (by decide +kernel)
  have r5 := common R 1839096 81922 1921018 281494438281216 4 [] [5,1,2,3,5,5,6,5,5,5,5,5,5,5] [6,6,6,6,6,6,6,6,6,6,6,11,6,6] (by decide +kernel)
  linarith only [r0, r1, r2, r3, r4, r5]

private theorem flag4 (R : heawood.Rows B M h) :
    2 * h 2097151 + h 2068479 + h 2015229 + 96 * B ≤
      h 28672 + h 28672 + h 655929 + h 1082820 + h 36489 + h 1966372 + h 1049359 + h 754848 + h 81922 + h 81922 + h 3641 + h 1835460 + h 4600 + h 1846784 + h 36800 + h 1966136 := by
  have r0 := side4 R
  have r1 := side11 R
  have r2 := common R 1767341 1921018 2097151 562949951324160 28 [] [5,2,2,6,4,5,6,7,2,9,6,5,12,13] [0,1,2,3,4,5,6,0,4,5,4,11,5,0] (by decide +kernel)
  linarith only [r0, r1, r2]

private theorem side5 (R : heawood.Rows B M h) :
    2 * h 1555293 + h 1867775 + 20 * B ≤
      2 * h 229376 + h 1053140 + h 273929 + h 1049359 + h 292944 + h 4729 + h 1845508 := by
  have r0 := common R 1053140 273929 1327069 78920024064 4 [] [6,6,2,6,6,6,6,6,8,6,6,6,6,13] [6,6,6,3,6,6,6,7,6,6,10,6,6,6] (by decide +kernel)
  have r1 := common R 1049359 292944 1342303 1236961067008 4 [] [0,6,6,6,6,6,6,7,6,6,6,6,6,13] [6,6,6,6,4,6,6,6,8,6,10,6,6,6] (by decide +kernel)
  have r2 := R.combine 1327069 1342303 1343455 1325917 [] [] [] (by decide +kernel)
  have r3 := common R 4729 1845508 1850237 105553451810816 4 [] [6,1,6,6,6,6,6,7,8,6,6,6,6,6] [5,5,5,5,5,5,6,5,5,5,10,5,5,13] (by decide +kernel)
  have r4 := R.combine 1343455 1850237 1867775 1325917 [] [] [] (by decide +kernel)
  have r5 := common R 1325917 229376 1555293 32985348833280 4 [] [6,6,6,6,6,6,6,7,8,6,10,6,6,13] [6,6,6,6,6,5,6,6,6,6,6,6,6,6] (by decide +kernel)
  linarith only [r0, r1, r2, r3, r4, r5]

private theorem side12 (R : heawood.Rows B M h) :
    2 * h 688103 + h 1441759 + 20 * B ≤
      2 * h 655392 + h 3599 + h 29136 + h 36800 + h 94215 + h 294400 + h 1049031 := by
  have r0 := common R 3599 29136 32735 146567856128 4 [] [0,6,6,3,6,6,6,7,6,6,6,6,6,6] [6,6,2,6,4,6,6,6,8,6,6,6,6,6] (by decide +kernel)
  have r1 := common R 36800 94215 131015 294209454080 4 [] [6,6,2,3,6,6,6,6,6,9,6,6,6,6] [0,6,6,6,4,6,6,6,6,6,6,11,6,6] (by decide +kernel)
  have r2 := R.combine 32735 131015 131039 32711 [] [] [] (by decide +kernel)
  have r3 := common R 294400 1049031 1343431 1169313234944 4 [] [6,6,6,3,4,6,6,6,6,6,10,6,6,6] [0,6,2,6,6,6,6,6,6,6,6,6,6,13] (by decide +kernel)
  have r4 := R.combine 131039 1343431 1441759 32711 [] [] [] (by decide +kernel)
  have r5 := common R 32711 655392 688103 588427296768 4 [] [0,6,2,3,4,6,6,6,6,6,6,6,6,6] [6,6,6,6,6,6,6,6,6,6,6,6,12,6] (by decide +kernel)
  linarith only [r0, r1, r2, r3, r4, r5]

private theorem flag5 (R : heawood.Rows B M h) :
    2 * h 2097151 + h 1867775 + h 1441759 + 96 * B ≤
      h 229376 + h 229376 + h 1053140 + h 273929 + h 1049359 + h 292944 + h 4729 + h 1845508 + h 655392 + h 655392 + h 3599 + h 29136 + h 36800 + h 94215 + h 294400 + h 1049031 := by
  have r0 := side5 R
  have r1 := side12 R
  have r2 := common R 1555293 688103 2097151 562949951324160 28 [] [4,6,3,3,4,5,6,7,8,3,10,4,6,13] [0,1,2,3,4,5,6,1,1,5,6,5,12,6] (by decide +kernel)
  linarith only [r0, r1, r2]

private theorem side6 (R : heawood.Rows B M h) :
    2 * h 1955547 + h 262143 + 20 * B ≤
      2 * h 1835008 + h 36489 + h 94290 + h 4729 + h 246914 + h 82447 + h 38352 := by
  have r0 := common R 36489 94290 130779 438086664192 4 [] [6,6,6,3,6,6,6,7,6,9,6,6,6,6] [6,6,6,6,4,6,6,6,8,6,6,11,6,6] (by decide +kernel)
  have r1 := common R 4729 246914 251643 6597237538816 4 [] [6,1,6,6,6,6,6,7,8,6,6,6,6,6] [6,6,6,6,6,5,6,6,6,9,6,11,6,6] (by decide +kernel)
  have r2 := R.combine 130779 251643 261883 120539 [] [] [] (by decide +kernel)
  have r3 := common R 82447 38352 120799 2690646016 4 [] [0,6,6,6,6,6,6,7,6,6,6,11,6,6] [6,6,2,6,6,6,6,6,8,9,6,6,6,6] (by decide +kernel)
  have r4 := R.combine 261883 120799 262143 120539 [] [] [] (by decide +kernel)
  have r5 := common R 120539 1835008 1955547 527765581332480 4 [] [6,6,6,6,6,6,6,7,8,9,6,11,6,6] [5,5,5,5,5,5,6,5,5,5,5,5,5,5] (by decide +kernel)
  linarith only [r0, r1, r2, r3, r4, r5]

private theorem side10 (R : heawood.Rows B M h) :
    2 * h 502271 + h 1824767 + 20 * B ≤
      2 * h 272384 + h 575 + h 230848 + h 4600 + h 245767 + h 753720 + h 1049031 := by
  have r0 := common R 575 230848 231423 2199597875200 4 [] [0,1,6,6,6,6,6,7,6,6,6,6,6,6] [6,6,2,6,6,5,6,6,6,9,6,6,6,6] (by decide +kernel)
  have r1 := common R 4600 245767 250367 4400330309632 4 [] [6,1,2,6,6,6,6,6,8,6,6,6,6,6] [0,6,6,6,6,5,6,6,6,6,6,11,6,6] (by decide +kernel)
  have r2 := R.combine 231423 250367 251903 229887 [] [] [] (by decide +kernel)
  have r3 := common R 753720 1049031 1802751 17596766224384 4 [] [6,1,6,6,6,5,6,6,6,6,6,6,12,6] [0,6,2,6,6,6,6,6,6,6,6,6,6,13] (by decide +kernel)
  have r4 := R.combine 251903 1802751 1824767 229887 [] [] [] (by decide +kernel)
  have r5 := common R 229887 272384 502271 8797242261504 4 [] [0,1,2,6,6,5,6,6,6,6,6,6,6,6] [6,6,6,6,6,6,6,6,6,6,10,6,6,6] (by decide +kernel)
  linarith only [r0, r1, r2, r3, r4, r5]

private theorem flag6 (R : heawood.Rows B M h) :
    2 * h 2097151 + h 262143 + h 1824767 + 96 * B ≤
      h 1835008 + h 1835008 + h 36489 + h 94290 + h 4729 + h 246914 + h 82447 + h 38352 + h 272384 + h 272384 + h 575 + h 230848 + h 4600 + h 245767 + h 753720 + h 1049031 := by
  have r0 := side6 R
  have r1 := side10 R
  have r2 := common R 1955547 502271 2097151 562949951324160 28 [] [2,5,2,4,4,5,6,7,8,9,4,11,5,2] [0,1,2,3,4,5,6,3,4,3,10,4,6,6] (by decide +kernel)
  linarith only [r0, r1, r2]

private theorem packing0 (R : heawood.Rows B M h) :
    h 527 + h 4600 + h 306816 + h 258050 + h 1966372 ≤ h 2097151 + 12 * M := by
  have r0 : 0 + h 527 + h 4600 + h 306816 + h 258050 + h 1966372 ≤ h 2097151 + 12 * M :=
    R.glue [0,1,1,2,3,3,4,0,1,2,2,3,4,4] 4 [527,4600,306816,258050,1966372] 2097151 12 (by decide +kernel)
  linarith only [r0]

private theorem packing1 (R : heawood.Rows B M h) :
    h 81927 + h 4729 + h 1835460 + h 294400 + h 754848 ≤ h 2097151 + 12 * M := by
  have r0 : 0 + h 81927 + h 4729 + h 1835460 + h 294400 + h 754848 ≤ h 2097151 + 12 * M :=
    R.glue [0,1,2,3,3,4,2,1,1,4,3,0,4,2] 4 [81927,4729,1835460,294400,754848] 2097151 12 (by decide +kernel)
  linarith only [r0]

private theorem packing2 (R : heawood.Rows B M h) :
    h 575 + h 38352 + h 294400 + h 770082 + h 1835268 ≤ h 2097151 + 12 * M := by
  have r0 : 0 + h 575 + h 38352 + h 294400 + h 770082 + h 1835268 ≤ h 2097151 + 12 * M :=
    R.glue [0,0,1,2,2,3,4,0,1,1,2,3,3,4] 4 [575,38352,294400,770082,1835268] 2097151 12 (by decide +kernel)
  linarith only [r0]

private theorem packing3 (R : heawood.Rows B M h) :
    h 1049031 + h 569 + h 1846784 + h 94290 + h 754848 ≤ h 2097151 + 12 * M := by
  have r0 : 0 + h 1049031 + h 569 + h 1846784 + h 94290 + h 754848 ≤ h 2097151 + 12 * M :=
    R.glue [0,1,0,2,3,4,2,1,3,4,2,3,4,0] 4 [1049031,569,1846784,94290,754848] 2097151 12 (by decide +kernel)
  linarith only [r0]

private theorem packing4 (R : heawood.Rows B M h) :
    h 1049031 + h 753720 + h 36489 + h 94290 + h 1845248 ≤ h 2097151 + 12 * M := by
  have r0 : 0 + h 1049031 + h 753720 + h 36489 + h 94290 + h 1845248 ≤ h 2097151 + 12 * M :=
    R.glue [0,1,0,2,3,1,4,2,3,2,4,3,1,0] 4 [1049031,753720,36489,94290,1845248] 2097151 12 (by decide +kernel)
  linarith only [r0]

private theorem packing5 (R : heawood.Rows B M h) :
    h 3599 + h 28792 + h 1049028 + h 246914 + h 1976352 ≤ h 2097151 + 12 * M := by
  have r0 : 0 + h 3599 + h 28792 + h 1049028 + h 246914 + h 1976352 ≤ h 2097151 + 12 * M :=
    R.glue [0,1,2,0,1,3,4,0,1,3,4,3,4,2] 4 [3599,28792,1049028,246914,1976352] 2097151 12 (by decide +kernel)
  linarith only [r0]

private theorem packing6 (R : heawood.Rows B M h) :
    h 3599 + h 1966136 + h 1053140 + h 292864 + h 246914 ≤ h 2097151 + 12 * M := by
  have r0 : 0 + h 3599 + h 1966136 + h 1053140 + h 292864 + h 246914 ≤ h 2097151 + 12 * M :=
    R.glue [0,1,2,0,3,4,1,0,2,4,3,4,1,2] 4 [3599,1966136,1053140,292864,246914] 2097151 12 (by decide +kernel)
  linarith only [r0]

private theorem packing7 (R : heawood.Rows B M h) :
    h 94215 + h 4216 + h 1082820 + h 273929 + h 2064416 ≤ h 2097151 + 12 * M := by
  have r0 : 0 + h 94215 + h 4216 + h 1082820 + h 273929 + h 2064416 ≤ h 2097151 + 12 * M :=
    R.glue [0,1,2,3,0,4,4,3,1,2,3,0,4,2] 4 [94215,4216,1082820,273929,2064416] 2097151 12 (by decide +kernel)
  linarith only [r0]

private theorem packing8 (R : heawood.Rows B M h) :
    h 94215 + h 1966136 + h 1053140 + h 273929 + h 230528 ≤ h 2097151 + 12 * M := by
  have r0 : 0 + h 94215 + h 1966136 + h 1053140 + h 273929 + h 230528 ≤ h 2097151 + 12 * M :=
    R.glue [0,1,2,3,0,4,1,3,2,4,3,0,1,2] 4 [94215,1966136,1053140,273929,230528] 2097151 12 (by decide +kernel)
  linarith only [r0]

private theorem packing9 (R : heawood.Rows B M h) :
    h 245767 + h 4600 + h 36489 + h 292864 + h 1966372 ≤ h 2097151 + 12 * M := by
  have r0 : 0 + h 245767 + h 4600 + h 36489 + h 292864 + h 1966372 ≤ h 2097151 + 12 * M :=
    R.glue [0,1,1,2,3,0,4,2,1,2,3,0,4,4] 4 [245767,4600,36489,292864,1966372] 2097151 12 (by decide +kernel)
  linarith only [r0]

private theorem packing10 (R : heawood.Rows B M h) :
    h 245767 + h 655929 + h 29136 + h 36480 + h 1845508 ≤ h 2097151 + 12 * M := by
  have r0 : 0 + h 245767 + h 655929 + h 29136 + h 36480 + h 1845508 ≤ h 2097151 + 12 * M :=
    R.glue [0,1,2,3,2,0,4,1,2,3,4,0,1,4] 4 [245767,655929,29136,36480,1845508] 2097151 12 (by decide +kernel)
  linarith only [r0]

private theorem packing11 (R : heawood.Rows B M h) :
    h 1835271 + h 3641 + h 34240 + h 292944 + h 770082 ≤ h 2097151 + 12 * M := by
  have r0 : 0 + h 1835271 + h 3641 + h 34240 + h 292944 + h 770082 ≤ h 2097151 + 12 * M :=
    R.glue [0,1,2,1,3,4,0,1,3,2,3,4,4,0] 4 [1835271,3641,34240,292944,770082] 2097151 12 (by decide +kernel)
  linarith only [r0]

private theorem packing12 (R : heawood.Rows B M h) :
    h 82447 + h 753720 + h 29136 + h 36480 + h 1845508 ≤ h 2097151 + 12 * M := by
  have r0 : 0 + h 82447 + h 753720 + h 29136 + h 36480 + h 1845508 ≤ h 2097151 + 12 * M :=
    R.glue [0,1,2,3,2,1,4,0,2,3,4,0,1,4] 4 [82447,753720,29136,36480,1845508] 2097151 12 (by decide +kernel)
  linarith only [r0]

private theorem packing13 (R : heawood.Rows B M h) :
    h 1049359 + h 4216 + h 36800 + h 358402 + h 2064416 ≤ h 2097151 + 12 * M := by
  have r0 : 0 + h 1049359 + h 4216 + h 36800 + h 358402 + h 2064416 ≤ h 2097151 + 12 * M :=
    R.glue [0,1,2,2,3,4,4,0,1,2,3,3,4,0] 4 [1049359,4216,36800,358402,2064416] 2097151 12 (by decide +kernel)
  linarith only [r0]

private theorem packing14 (R : heawood.Rows B M h) :
    h 1049359 + h 655416 + h 38352 + h 1846784 + h 258050 ≤ h 2097151 + 12 * M := by
  have r0 : 0 + h 1049359 + h 655416 + h 38352 + h 1846784 + h 258050 ≤ h 2097151 + 12 * M :=
    R.glue [0,1,2,3,4,4,3,0,2,2,3,4,1,0] 4 [1049359,655416,38352,1846784,258050] 2097151 12 (by decide +kernel)
  linarith only [r0]

private theorem packing15 (R : heawood.Rows B M h) :
    h 1130759 + h 3641 + h 230848 + h 28752 + h 1976352 ≤ h 2097151 + 12 * M := by
  have r0 : 0 + h 1130759 + h 3641 + h 230848 + h 28752 + h 1976352 ≤ h 2097151 + 12 * M :=
    R.glue [0,1,2,1,3,2,4,1,3,2,4,0,4,0] 4 [1130759,3641,230848,28752,1976352] 2097151 12 (by decide +kernel)
  linarith only [r0]

private theorem packing16 (R : heawood.Rows B M h) :
    h 448 + h 521 + h 272384 + h 81922 + h 655392 + h 28792 + h 233088 + h 1835271 ≤ h 2097151 + 15 * M := by
  have r0 : 0 + h 448 + h 521 + h 272384 + h 81922 + h 655392 + h 28792 + h 233088 + h 1835271 ≤ h 2097151 + 15 * M :=
    R.glue [7,5,0,6,5,6,7,1,5,6,2,3,4,7] 7 [448,521,272384,81922,655392,28792,233088,1835271] 2097151 15 (by decide +kernel)
  linarith only [r0]

private theorem packing17 (R : heawood.Rows B M h) :
    h 3584 + h 4176 + h 81922 + h 655392 + h 1048836 + h 575 + h 230848 + h 1865728 ≤ h 2097151 + 15 * M := by
  have r0 : 0 + h 3584 + h 4176 + h 81922 + h 655392 + h 1048836 + h 575 + h 230848 + h 1865728 ≤ h 2097151 + 15 * M :=
    R.glue [5,5,6,0,7,6,7,5,1,6,7,2,3,4] 7 [3584,4176,81922,655392,1048836,575,230848,1865728] 2097151 15 (by decide +kernel)
  linarith only [r0]

private theorem packing18 (R : heawood.Rows B M h) :
    h 448 + h 28672 + h 229376 + h 1835008 + h 521 + h 1130759 + h 659576 + h 306816 ≤ h 2097151 + 15 * M := by
  have r0 : 0 + h 448 + h 28672 + h 229376 + h 1835008 + h 521 + h 1130759 + h 659576 + h 306816 ≤ h 2097151 + 15 * M :=
    R.glue [5,6,0,7,1,2,3,4,6,7,7,5,6,5] 7 [448,28672,229376,1835008,521,1130759,659576,306816] 2097151 15 (by decide +kernel)
  linarith only [r0]

private theorem packing19 (R : heawood.Rows B M h) :
    h 7 + h 3584 + h 229376 + h 1835008 + h 4176 + h 655929 + h 1082820 + h 358402 ≤ h 2097151 + 15 * M := by
  have r0 : 0 + h 7 + h 3584 + h 229376 + h 1835008 + h 4176 + h 655929 + h 1082820 + h 358402 ≤ h 2097151 + 15 * M :=
    R.glue [0,5,6,1,7,2,3,5,4,6,7,7,5,6] 7 [7,3584,229376,1835008,4176,655929,1082820,358402] 2097151 15 (by decide +kernel)
  linarith only [r0]

private theorem heawood_dual (R : heawood.Rows B M h) :
    32 * B ≤ 9 * M := by
  have r0 := R.combine 527 81927 82447 7 [] [] [] (by decide +kernel)
  have r1 := R.combine 569 4216 4729 56 [] [] [] (by decide +kernel)
  have r2 := R.combine 4216 655416 659576 56 [] [] [] (by decide +kernel)
  have r3 := R.combine 28752 292864 292944 28672 [] [] [] (by decide +kernel)
  have r4 := R.combine 34240 36480 36800 33920 [] [] [] (by decide +kernel)
  have r5 := R.combine 36480 230528 233088 33920 [] [] [] (by decide +kernel)
  have r6 := R.combine 292864 1845248 1865728 272384 [] [] [] (by decide +kernel)
  have r7 := R.combine 1049028 1835268 1835460 1048836 [] [] [] (by decide +kernel)
  have r8 := common R 2097144 2092975 2097151 562949951324160 28 [] [0,1,2,3,4,5,6,0,8,9,10,0,12,0] [0,4,4,3,4,5,6,7,4,9,10,11,12,13] (by decide +kernel)
  have r9 := common R 2097095 2063231 2097151 562949951324160 28 [] [0,1,2,3,4,5,6,1,1,9,10,11,1,13] [0,1,5,5,4,5,6,7,8,5,10,11,12,13] (by decide +kernel)
  have r10 := common R 2096703 2096630 2097151 562949951324160 28 [] [0,1,2,3,4,5,6,7,2,2,10,11,12,2] [3,3,2,3,4,5,6,3,8,9,10,11,12,13] (by decide +kernel)
  have r11 := common R 2093567 1441759 2097151 562949951324160 28 [] [0,1,2,3,4,5,6,3,8,3,3,11,12,13] [0,6,2,3,4,6,6,7,8,9,10,11,6,13] (by decide +kernel)
  have r12 := common R 2068479 1048315 2097151 562949951324160 28 [] [0,1,2,3,4,5,6,7,4,9,4,4,12,13] [6,1,6,3,4,5,6,7,8,9,10,11,12,6] (by decide +kernel)
  have r13 := common R 1867775 1824767 2097151 562949951324160 28 [] [0,1,2,3,4,5,6,7,8,5,10,5,5,13] [0,1,2,6,6,5,6,7,8,9,6,11,12,13] (by decide +kernel)
  have r14 := common R 262143 2015229 2097151 562949951324160 28 [] [0,1,2,3,4,5,6,7,8,9,6,11,6,6] [5,1,2,3,5,5,6,7,8,9,10,5,12,13] (by decide +kernel)
  have r15 := R.drop 2097151 562949951324160 [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel)
  have r16 := R.count 562949951324160 28 (by decide +kernel)
  linarith only [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, flag0 R, flag1 R, flag2 R, flag3 R, flag4 R, flag5 R, flag6 R, packing0 R, packing1 R, packing2 R, packing3 R, packing4 R, packing5 R, packing6 R, packing7 R, packing8 R, packing9 R, packing10 R, packing11 R, packing12 R, packing13 R, packing14 R, packing15 R, packing16 R, packing17 R, packing18 R, packing19 R]

theorem heawood_bound {A : ℕ → Type} {F : Type} [Field F]
    [∀ v, AddCommGroup (A v)] [∀ v, Module F (A v)]
    (C : (heawood.ports B M).LinearND A F) : 32 * B ≤ 9 * M :=
  heawood_dual (rows C)

end RhoFloor.Track85
