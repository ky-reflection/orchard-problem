"""Integer checks for the seven ranges of the 61-point reduction.

Run: python -I -B check61.py
Inputs: prices.tsv and the geometric lemmas listed in README.md. No solver.
"""
from math import comb, isqrt
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Use Python without -O")
sys.path.insert(0, str(Path(__file__).resolve().parent))
import stars61
import height61


def box(j):
    return (j*j+3)//12


def roof(v, j, s):
    return 12*v-25*j+141+7*s


def single(a, corners):
    # a is the actual circle size for 3 corners, an upper bound for 2.
    # Smaller sizes can be rounded up to 21, with the full six marks.
    limit = 6 if corners == 2 or a % 6 == 3 else 3+a % 2
    top = (a*a-15*a+60)//6
    high = 0
    for j in range(17, (12*top+183)//25+1):
        d = max(0, j-a+6)
        w, r = divmod(d, corners)
        core = corners*comb(w, 2)+r*w
        v = box(j)-core-d
        assert v <= top
        if v >= 24:
            high = max(high, roof(v, j, min(d, limit)))
    return high


def double(a):
    # Two complete blocks. Different classes pay disjoint closed stars.
    top = (a*a-15*a+60)//6
    budget = a*((a-1)//2)//3  # every vertex has disjoint pairs of partners
    high = 0
    for v in range(48, budget+1):
        if v > top and v + 24 + isqrt(12*(v-24)-4) > budget:
            continue
        for total in range(34, (12*v+324)//25+1):
            room = max(box(j)+box(total-j) for j in range(17, total-16))-v
            if room >= 0:
                high = max(high,12*v-25*total+282+7*min(room,6))
    return high


def other(a):
    # Full pseudoline + paths, or two full circles, on a split cubic.
    high = 0
    for x in range(5,a//2+1):
        for v in range(24, comb(x-4,2)+1):
            for j in range(17,(12*v+183)//25+1):
                if box(j) >= v:
                    high = max(high,roof(v,j,min(6,box(j)-v)))
    if a >= 25:
        high = max(high,(a-17)*(a-24))
    for n in range(8,a//2+1):
        assert roof(comb(n,2),4*n-3,6) <= 0
        v = (n-2)*(n-5)//2
        # For J >= 2n-1, A+B <= J+1-n and v <= A*B.
        for j in range(2*n-1,(12*v+183)//25+1):
            high = max(high,roof(min(v,(j+1-n)**2//4),j,6))
    return high


def secondary():
    # Three blocks cannot fit. Either three classes, a pair and a singleton,
    # or at least 72 centers in one class (at most 64).
    assert comb(27,2)//3 < min(3*44,75+44)
    assert (27**2-15*27+60)//6 == 64 < 72
    assert all(roof(v,j,s)<=0 for v in range(8,24) for s in range(7)
               for j in range(10,20) if v+s<=box(j))
    rows = [(single(a,2),single(a,3),double(a),other(a)) for a in range(21,28)]
    caps = [max(r) for r in rows]
    assert caps == [0,11,28,45,62,79,132]
    for m in range(43,50):
        k = 61-m
        side = caps[49-m]
        if k < 17:
            assert k+27 < 44
        else:
            count = 4*k//(169-9*k)
            assert 11*count+17*(k==18) <= side
    return caps


def root(u):
    return 1+isqrt(12*u+8)


def primary(m, h):
    # A single maximal block has at most four marks.
    if m > 43:
        x = next(i for i in range(14,m) if comb(i-12,2) >= h+1)
        outer = 2*((x-1)//3+2)
        adjacent = 4*((x-1)//6+1)
        assert m-x-5 < min(outer, adjacent)
    assert comb(m//2-12,2)-1 < h
    cap = 12*h+31-root(h+5)
    for z in range(h+1):
        for s in range(7):
            for b in range(1,z+s+1):
                if b == 1 and z == h and s > 4:
                    continue
                assert 12*z+7*s+5-8*b-root(z+s-b+1) <= cap
    return cap


def check():
    demand = stars61.verify()
    heights = height61.heights()
    assert heights == [60,64,66,67,69,70,71]
    assert all(root(x)+root(y) >= root(x+y-1)+5
               for x in range(1,78) for y in range(1,78-x))
    caps = secondary()
    print(" m    h   main   others   total")
    totals = []
    for m,h in enumerate(heights,43):
        a,b = primary(m,h),caps[49-m]
        totals.append(a+b)
        print(f"{m:2} {h:4} {a:6} {b:8} {a+b:7}")
    assert totals == [854,849,855,850,857,851,852]
    assert max(totals) < demand
    print("Minimum strict gap", demand-max(totals), "at m =",43+totals.index(max(totals)))


if __name__=="__main__":
    check()
