"""Replay both prices on peeled boxes and forward nominal budgets."""

from itertools import combinations, product

import audit_pivots62 as alt
from audit_120 import check


def windows(m):
    for kind, t, data in alt.domains(m):
        for pts, j in alt.outer64.corners(data, 85):
            for p in (25, 27):
                if p == 27:
                    target = 402 if m == 37 else 594 if (kind, t) == ("split", 17) else 564
                    unit = 6
                else:
                    target = 644 if m == 40 else 463 if (kind, t) == ("split", 13) else 480
                    unit = 7
                high = 12 * len(pts) + p * (9-j) - 84 + unit * 6
                if high <= target:
                    continue
                neighbors = {u: {v for v in pts if sum(abs(i-j) for i,j in zip(u,v)) == 2}
                             for u in pts}
                for k in range((high-target+11)//12):
                    for gone in combinations(pts, k):
                        left = pts.difference(gone)
                        if sum(len(set(col)) for col in zip(*left)) < j:
                            continue
                        deg = {a: len(neighbors[a] & left) for a in left}
                        chains = sum(6-i for i in deg.values()) // 2
                        cost = 12*len(left) - p*(chains-9) - 84
                        check(cost - 2*p + 6*unit <= target)
                        for loss in (0, 1):
                            choices = [a for a in left if loss or deg[a] == 5]
                            if cost - p*loss + unit*min(6, len(choices)) <= target:
                                continue
                            pivots = tuple(sorted({z for a in choices for z in data[a]}))
                            check(cost - p*loss + unit*alt.marks(m, kind, t, pivots) <= target)
    print("PASS alternate two-rate windows", m)


def profile():
    # Grow the maximum unmarked total by adjoining a piece of width j.
    # A total above the requested budget can only weaken this test.
    best = [0] * 61
    for i in range(1, 61):
        best[i] = max(best[j] + (((i-j+9)**2+3)//12 - 2*(i-j+9) + 11)
                      for j in range(i))
    return [42 + 12*x - next(i for i,b in enumerate(best) if b >= x) for x in range(61)]


def joined():
    prices = profile()
    for n,m,results in ((61,36,[747,747]),(61,37,[708,743,749]),(62,40,[797,831,854,872])):
        first = alt.joint.budgets(n, m)
        for a, target in enumerate(results, {36: 33, 37: 31, 40: 28}[m]):
            second = alt.joint.budgets(n, a)
            high = 0
            for h in range(10):
                outside = n-m-a+h
                if outside < 0:
                    continue
                x,y = m-h,a-h
                limit = n*(n-1) + n-4 - 3*m*(n-m) + 3*h*y + h*(h-1)
                slack = n-4 + x*(m-1) + y*(a-1) - y*(x-outside)
                for (u,d,p),(v,e,q) in product(first,second):
                    if 6*(u+v) > limit or 2*(d+e) > slack:
                        continue
                    cap = prices[p//6]
                    if m == 37:
                        cap = min(cap, 463 if slack - 2*e < 670 else 480)
                    if m == 40 and slack - 2*e < 818:
                        cap = min(cap, 644)
                    high = max(high, cap + prices[q//6])
            check(high == target, n, m, a, high, target)
            print("PASS all nominal budgets", m, a, high)


if __name__ == "__main__":
    windows(37)
    windows(40)
    joined()
