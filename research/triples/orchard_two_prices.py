"""Finite arithmetic for orchard-two-prices.md, Python 3.9+.

All integer or rational. No input files. The labels, local inequalities,
geometric arguments and the final arc lemma are mathematical inputs.
"""
from bisect import bisect_right
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import ceil, isqrt

# Scope of the long-path lemma, with the first excluded length K.
ENDS = {75: (59, 60, 58), 76: (57, 59, 58),
        77: (59, 61, 60), 79: (62, 63, 61)}


def f(n):
    return n - 4 - 2*(n % 3 == 0)


def demand(n, p):
    a = n*(n-1) - 2*f(n)
    lo = a - 64*f(n) + Q(2238, 11)
    hi = a - Q(3917*f(n)-11826, 52)
    if p <= 16:
        return ceil(lo + (hi-lo)*(p-12)/4)
    return ceil(a + (hi-a)*p/16)


@cache
def items(a, h, p):
    """First admissible width for each class size and best prefix rate."""
    weight, gain, best = [1]*24, [0]*24, [0]*24
    for j in range(17, 2*a+1):
        r, s = max(0, j-a+6), max(0, j-h+6)
        cap = (j*j + 3 - min(3*r*(r+2), 2*s*(s+3))) // 12
        for v in range(len(weight), cap+1):
            weight.append(v+j+3)
            gain.append(max(0, 6*v-p*(j-9)-42))
            i = best[-1]
            best.append(v if gain[v]*weight[i] > gain[i]*weight[v] else i)
    return weight, gain, best


@cache
def bill(n, a, p, primary=False, short=False):
    six = a*(a-3) + 6
    if primary:
        k = n-a
        six = min(six, n*(n-1)+f(n)-3*a*k)
        if a >= 3*k+12:
            six = min(six, (3*a*a+k*k)//4 + f(n)-n)
    U = six//6
    w, g, best = items(a, min(a, (n+3)//2), p)
    A = bisect_right(w, U)-1
    S = 2*A
    if short and p == 12:
        assert primary
        L = (n+35)//2
        A = min(A, ((L-6)**2+4)//8)
        S = ((a-9)**2+7)//8 + 4
    value = 0
    for i in range(24, A+1):
        left = U-w[i]
        limit = min(i, S-i, bisect_right(w, left)-1)
        j = best[max(0, limit)]
        value = max(value, g[i] + left*g[j]//w[j])
    return value


def compare(n, m, short=False):
    """All prices constrain the same second largest size 9+y."""
    k = n-m
    L = m+9*k
    low, high = 0, min(m-9, k)
    for p in range(12, 20):
        D = demand(n, p) - bill(n, m, p, True, short)
        if D <= 0:
            continue
        fees = {x: bill(n, x+9, p) for x in range(14, min(m-9, k)+1)
                if bill(n, x+9, p)}
        for x, c in fees.items():
            if D*((9+3*x)**2-9*L) <= c*x*L:
                low = max(low, x)
                break
        else:
            return "weight"
        if D > max(fees.values()):
            high = min(high, k+9-min(fees))
        if low > high:
            return "size"
    return None


def in_arc_lemma(n, m):
    k = n-m
    d = m-3*(k+1+(n % 2 == 0))
    if not (75 <= n <= 83 and 13 <= k <= 16):
        return False
    return (d == 6 or d >= 10) if n % 2 == 0 else k <= 15 and d >= 14


def check_long(n, m):
    """Endpoint tests in orchard-long.md and orchard-classes.md."""
    lo, hi, K = ENDS[n]
    L, k, T = (n+35)//2, n-m, f(n)
    assert lo <= m <= hi and 15 <= k <= 19
    g = ceil(Q(min((n-u)*(2*u-n+1) for u in (L+1, m))-T, 2*k))
    q = 8*g-45
    assert q >= 99
    for s in (L+1, min(m, K)):
        t = s*(s-1)-2*T+(n % 2 == 0)*(n-s)-(m-s)*s
        for order in (q, 3*(s-1)):
            z = 3*(s-1)-order
            assert 4*t-k*(order+45)-2*(z*z+3) > 0
    ell = n-K
    if n % 2 == 0:
        assert 6*(K-1-2*ell-6)+n-12 > 2*T
    else:
        assert 6*(K-2*ell-12) > T
    need = (demand(n, 12)+5)//6
    beta = (k-9)*(k-12)//6
    for x in range(L+1, min(m, K-1)+1):
        d = x-7
        score = (d*d+4)//8 - 3*d + 17
        if m-x >= 3:
            v = (m-x-2)*(x-2)//2
            score += v+10-isqrt(4*(12*v-3)-1)
        if (n, m, x) == (77, 59, 59):
            assert (need, score) == (207, 199)  # exterior-pair argument
        else:
            assert score+beta < need

    A = ((L-6)**2+4)//8
    assert (4*(m-6)**2+5)//40 <= A and A >= 288
    assert min((n-u)*(2*u-n+1)-T-30*k for u in (50, m)) > 0
    for t in (L+2, m):
        r = n-t
        for b in (1, 2):
            N = Q(n+1, 2) if b == 1 else Q(m+1, 2)+Q(k, 6)
            c = (N+2)/2 if b == 1 else (t+N+25)/6
            deficit = Q(t*(t-1), 2) - Q(3, 2)*((t-N)*(N-1)+1)
            assert deficit+t*r-r*(r-1)-T > 3*(k*c+(m-t)*N/2)


def main():
    counts = Counter()
    special = []
    for n in range(75, 114):
        assert demand(n, 12) > 0
        for m in range(23, (4*n+13)//5+1):
            result = compare(n, m)
            if result is None:
                if in_arc_lemma(n, m):
                    result = "arc"
                else:
                    check_long(n, m)
                    special.append((n, m))
                    result = compare(n, m, short=True)
                    assert result, (n, m)
            counts[result] += 1
    assert sum(counts.values()) == 2161 and len(special) == 10
    print(dict(counts))
    print("Class refinements included above:", special)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    main()
