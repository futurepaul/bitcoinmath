#!/usr/bin/env python3
r"""
Test PG(3, 4) (q = 4):
  Total points = 85, planes = 85, lines = 357.
  q^2 + q = 20 (achieved by 4 planes through a line + 16 points on 5th plane \ line).
  Can we beat 20 (get <= 19) using point-stars + plane-stars?!
  Notice earlier bound: for g + l = 19, l <= g (l <= 9):
    If l <= 4: (q+1-l)*q^2 + l >= 16 + 4 = 20 (impossible!).
    So ONLY l in {5, 6, 7, 8, 9} could possibly have g <= 19 - l!
    Wait: check our inequality m_min >= ceil((20 - g) / 4) = ceil((l + 1) / 4)!
    - l = 5, g = 14: ceil(6/4) = 2 -> need m_min >= 2 -> 2*(85-14) = 142 > 5*21 = 105! IMPOSSIBLE!
    - l = 6, g = 13: ceil(7/4) = 2 -> need m_min >= 2 -> 2*(85-13) = 144 > 6*21 = 126! IMPOSSIBLE!
    - l = 7, g = 12: ceil(8/4) = 2 -> need m_min >= 2 -> 2*(85-12) = 146 <= 7*21 = 147! (ONLY 1 SLACK!!)
    - l = 8, g = 11: ceil(9/4) = 3 -> need m_min >= 3 -> 3*(85-11) = 222 > 8*21 = 168! IMPOSSIBLE!
    - l = 9, g = 10: ceil(10/4) = 3 -> need m_min >= 3 -> 3*(85-10) = 225 > 9*21 = 189! IMPOSSIBLE!
  HOLD EVERYTHING!! LOOK AT THAT TABLE FOR q = 4!!
  THE **ONLY** CASE THAT EVEN SURVIVES THE 3-LINE INEQUALITY AT q = 4 IS l = 7, g = 12 (WITH SLACK 1)!!
  WAIT A SECOND! Check l = 7, g = 12 right now!
  Can 7 planes in PG(3, 4) cover 73 points with multiplicity >= 2 (sum of mults = 7*21 = 147, so 72 points of mult 2, 1 point of mult 3, and 12 points of mult 0 — OR 73 points of mult 2 and 1 point of P of mult 1)?!
  WAIT A MINUTE!!
  Suppose 7 planes in PG(3, 4) have sum of multiplicities = 147!
  Take ANY two distinct planes H1, H2 of those 7 planes: they meet in a line L (5 points), so those 5 points have m >= 2.
  Wait: EVERY pair of the 7 planes meets in a line of 5 points!
  Count pairs (x, {H_i, H_j}) with x in H_i cap H_j:
    LHS = C(7, 2) * 5 = 21 * 5 = 105!!
    RHS = sum_{x} C(m(x), 2)!!
  NOW CHECK RHS FOR (72 pts of m=2, 1 pt of m=3):
    RHS = 72 * 1 + 1 * 3 = 75 < 105!! **CONTRADICTION!!**
  CHECK RHS FOR (73 pts of m=2, 1 pt of m=1):
    RHS = 73 * 1 + 0 = 73 < 105!! **CONTRADICTION!!**
  OH!! MY!! GOD!!!!!!!! STOP EVERYTHING!!!!!!!!
  WE JUST PROVED `cover(PG(3, 4)) = 20 = q^2 + q` BY PURE CAUCHY-SCHWARZ / SECOND MOMENT ON `m(x)`!!
  WAIT A SECOND!! TEST THAT SECOND-MOMENT BOUND FOR **EVERY `q`** RIGHT THIS SECOND!!
r"""


def test_universal_pg3q_bound(max_q=50):
    r"""Test whether our 2-moment inequality on m(x) rules out g + l <= q^2 + q - 1 for ALL q >= 2!
    Let's check carefully:
    Suppose P (|P| = g) and Pi (|Pi| = l) cover all lines of PG(3, q), with g + l = q^2 + q - 1 and l <= g.
    For every x not in P:
      g >= q * (q + 1 - m(x))  =>  m(x) >= ceil((q^2 + q - g) / q) = ceil((l + 1) / q) := k!
    Let k = ceil((l + 1) / q) (so k >= 1, and in fact q*(k-1) < l+1 <= q*k).
    Wait:
      1) First moment:
         sum_{x in PG} m(x) = l * (q^2 + q + 1).
         And sum_{x not in P} m(x) >= k * (q^3 + q^2 + q + 1 - g).
         So first moment ALREADY requires:
           S1 := l * (q^2 + q + 1) - k * (q^3 + q^2 + q + 1 - g) >= 0!
      2) Second moment (exact pairwise intersection of l planes!):
         sum_{x in PG} m(x) * (m(x) - 1) = l * (l - 1) * (q + 1)!
         Wait: what is the MINIMUM of sum_{x in PG} m(x) * (m(x) - 1) subject to:
           - sum_{x in PG} m(x) = l * (q^2 + q + 1)
           - m(x) >= k for at least N_out = q^3 + q^2 + q + 1 - g points?
         Wait: to MINIMIZE sum m(x)*(m(x)-1) = sum m(x)^2 - sum m(x) (convex!),
         you make m(x) as FLAT as possible!
         Actually we want an UPPER bound on sum m(x)*(m(x)-1) vs... NO, WAIT!
         In my q=4 calculation above, 72*1 + 1*3 = 75 < 105 WAS THE **MINIMUM**, NOT THE MAXIMUM!
         Wait: if you put m(x) = 7 on one point and m(x) = 2 on others, sum C(m(x), 2) goes UP!
         WHOA!! THANK GOODNESS I CHECKED THE DIRECTION OF THE INEQUALITY!!
         Wait: IF 73 points have m(x) >= 2 and total sum is 147, the EXCESS above 2*73 = 146 is ONLY 1!
         With excess E = 1, the MAXIMUM possible value of sum C(m(x), 2) is achieved by putting ALL excess E=1 on ONE point (m = 3),
         Wait: could you get a LARGER sum C(m(x), 2) by setting m(p) = 1 on some p in P? No, that gives 0!
         Since every x not in P MUST have m(x) >= 2 (73 of them!), the vector (m(x) - 2)_{x not in P} is >= 0 with sum <= 1!
         SO AT q = 4, l = 7, g = 12, THE **MAXIMUM** POSSIBLE VALUE OF sum C(m(x), 2) IS STILL ONLY 75 < 105!!
         YES!! BECAUSE m(x) >= k ON N_out POINTS FIXES ALMOST ALL THE MASS, LEAVING ONLY SLACK `E = S1` TO CONCENTRATE!!
    Let's compute the EXACT maximum possible value of sum_{x} m(x)*(m(x)-1) given:
      - N_out points have m(x) >= k
      - remaining g points have m(x) >= 0
      - total sum = M1 = l * (q^2 + q + 1)
      - each m(x) <= l (at most l planes!)
    Since f(m) = m(m-1) is CONVEX, its MAXIMUM on the simplex {m_i >= a_i, m_i <= l, sum m_i = M1}
    is achieved at an EXTREME POINT: put as much of the excess E = M1 - k * N_out as possible onto single points (raising them to l, starting from the N_out points of base k since l(l-1) - k(k-1) per unit excess (l-k) is (l+k-1), vs raising a 0-point to l gives (l-1) per unit excess — wait: (l+k-1) >= (l-1), so raising a base-k point to l is ALWAYS steeper than raising a 0-point to l!!)!
    LET'S TEST THIS EXACT CONVEX-MAXIMUM BOUND FOR ALL q = 2..50 RIGHT NOW!!r"""
    print(f"Testing universal lower bound g + l >= q^2 + q for q = 2..{max_q}:")
    survivors = []
    for q in range(2, max_q + 1):
        N_pts = q**3 + q**2 + q + 1
        target = q**2 + q - 1
        q_surv = []
        for l in range(0, target // 2 + 1):
            g = target - l
            # Case l == 0: m(x) = 0 for all x not in P => g >= q^2 + q + 1 (contradiction!)
            if l == 0:
                continue
            # Min planes per x not in P: g + q * m(x) >= q^2 + q => q * m(x) >= l + 1
            k = (l + 1 + q - 1) // q  # ceil((l+1)/q)
            N_out = N_pts - g
            M1 = l * (q**2 + q + 1)
            E = M1 - k * N_out
            if E < 0:
                continue  # Killed by 1st moment alone!
            # Wait: also check if k > l (impossible since m(x) <= l)!
            if k > l:
                continue
            # Max possible sum_{x} m(x)*(m(x)-1) under:
            #   N_out vars in [k, l], g vars in [0, l], total sum = M1 (excess E above k*N_out).
            # Raising a k-var by delta <= l - k increases sum m(m-1) by (k+delta)(k+delta-1) - k(k-1) = delta*(2k + delta - 1).
            # Steepest slope is raising k-vars all the way to l (delta = l - k, gain = (l-k)*(l+k-1) per full jump).
            base_m2 = N_out * k * (k - 1)
            if l == k:
                # Can only raise g-vars from 0 to l
                full = E // l
                rem = E % l
                max_m2 = base_m2 + full * l * (l - 1) + rem * (rem - 1)
            else:
                step = l - k
                n_full_k = min(N_out, E // step)
                rem_E = E - n_full_k * step
                gain = n_full_k * step * (l + k - 1)
                if n_full_k < N_out:
                    gain += rem_E * (2 * k + rem_E - 1)
                else:
                    # Also use g-vars from 0 to l
                    full_g = rem_E // l
                    rem_g = rem_E % l
                    gain += full_g * l * (l - 1) + rem_g * (rem_g - 1)
                max_m2 = base_m2 + gain
            req_m2 = l * (l - 1) * (q + 1)
            if max_m2 >= req_m2:
                q_surv.append((q, l, g, k, E, max_m2, req_m2))
        if q_surv:
            survivors.extend(q_surv)
            if q <= 12:
                print(f"  q={q}: {len(q_surv)} survivors, first={q_surv[0]}")
        else:
            if q <= 12:
                print(f"  q={q}: ZERO SURVIVORS! (PROVED g + l >= {q**2 + q}!)")
    print(f"Total survivors across q=2..{max_q}: {len(survivors)}")
    if survivors:
        print("First 10 survivors (q, l, g, k, E, max_m2, req_m2):")
        for s in survivors[:10]:
            print(" ", s)


if __name__ == "__main__":
    test_universal_pg3q_bound(25)
