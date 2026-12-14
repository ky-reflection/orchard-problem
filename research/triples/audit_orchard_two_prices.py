"""Independent numerical checks for orchard-two-prices.md (Python 3.9+).

Use the original angular ranges and the ten pairs of class bounds as
alternative inputs. The comparison does not import the main check.
Only the class bounds are read from path_middle.csv. The last test
verifies polynomial identities for the analytic tail.
"""

import csv
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from pathlib import Path


def require(ok, *where):
    if not ok:
        raise ArithmeticError(where)


def revenue(n, p):
    """An integer numerator over 11 * 52 * 16 suffices at every price."""
    f = n-6 if n % 3 == 0 else n-4
    a = n*(n-1) - 2*f
    q = 11*52*16
    left = (2238 - 704*f)*52
    right = (11826 - 3917*f)*11
    if p <= 16:
        change = 4*((16-p)*left + (p-12)*right)
    else:
        change = p*right
    return a - ((-change)//q)


@cache
def menu(a, h):
    """Intersect each integer width with both parabolas, keeping all sizes."""
    entries = {}
    for j in range(17, 2*a+1):
        top = j*j+3
        # Complete the squares, with twice the half-integral vertex.
        u = a-7
        first = top if j < a-6 else (3*u*u+12-(2*j-3*u)**2)//2
        b = h-6
        second = top if j < b else b*b+3+(b-3)**2-(j-2*b+3)**2
        for v in range(24+len(entries), max(first, second)//12+1):
            entries[v] = j
    return tuple(entries.items())


@cache
def packing(a, h, p, one, two):
    """Exact unbounded knapsack, with at most one item larger than two/2."""
    budget = a*(a-3)//6 + 1
    items = [(v, v+j+3, 6*v-p*j+9*p-42) for v, j in menu(a, h)
             if v <= one and v+j+3 <= budget and 6*v > p*(j-9)+42]
    small = [r for r in items if 2*r[0] <= two]
    large = [r for r in items if 2*r[0] > two]
    dp = [0]*(budget+1)
    out = dp.copy()
    i = 0
    # As the exceptional item shrinks, more small items become eligible.
    for v, weight, fee in list(reversed(large)) + [(0, 0, 0)]:
        while i < len(small) and small[i][0]+v <= two:
            _, cost, gain = small[i]
            i += 1
            for r in range(budget-cost+1):
                s = dp[r]+gain
                if s > dp[r+cost]:
                    dp[r+cost] = s
        for r in range(weight, budget+1):
            out[r] = max(out[r], fee + dp[r-weight])
    return out


def charge(n, a, p, cut=False, caps=None):
    budget = a*(a-3)//6 + 1
    if cut:
        k = n-a
        delta = 4 + 2*(n % 3 == 0)
        raw = n*n - delta - 3*a*k
        if a-3*k >= 12:
            budget = min(budget, (4*raw-(a-3*k)*(a-k))//24)
        else:
            budget = min(budget, raw//6)
    one, two = caps if caps is not None and p == 12 else (a*a, 2*a*a)
    h = min(a, (n+3)//2)
    return packing(a, h, p, one, two)[budget]


def possible(n, m, caps=None):
    """Fix the second set's size before choosing a price.

    y = 0 includes the case that there is no other set of size >= 23.
    A third set must satisfy both x <= y and x+y <= k+9.
    """
    k = n-m
    sizes = range(14, min(m-9, k)+1)
    remaining = {0, *sizes}
    for p in range(12, 20):
        need = revenue(n, p) - charge(n, m, p, True, caps)
        if need <= 0:
            continue
        remaining.discard(0)
        fee = {x: charge(n, 9+x, p) for x in sizes}
        paying = [x for x in sizes if fee[x] > 0]
        energy = m+9*k
        fails = [x for x in paying
                 if 9*need*((x+3)**2-energy) <= fee[x]*x*energy]
        for y in tuple(remaining):
            other = min(y, k+9-y)
            if (y not in fails and not any(x <= other for x in fails) or
                    need > fee[y] and not any(x <= other for x in paying)):
                remaining.remove(y)
        if not remaining:
            break
    return remaining


def original_classes():
    table = Path(__file__).with_name("path_middle.csv")
    with table.open(newline="") as f:
        data = {(int(r["n"]), int(r["m"])): (int(r["A"]), int(r["S"]))
                for r in csv.DictReader(f) if int(r["A"])}
    require(len(data) == 10, "class inputs")
    for (n, m), (a, s) in data.items():
        k = n-m
        require(15 <= k <= 19 and
                (m % 2 or (m//2-k)*(k-1) > n-4), "pair", n, m)
        d = (n+35)//2
        require(8*a <= (d-6)**2+4 and 8*(s-4) <= (m-9)**2+7,
                "class ceilings", n, m)
    return data


def check_tail():
    """Check the algebra of the two endpoints, without sampling large n.

    For fixed n, 5(t+3)G has degree at most 5 in t. Its degree in n is
    at most 2. The same degree bound in t holds along either endpoint.
    """
    def gap(n, t, branch):
        p = (9*t+24)/5
        rate = 5*p if branch else 28+3*p
        demand = n*(n-1) - (2+rate)*(n-4) + 200
        x, b = n-9-t*t, (3*t+33)/5
        return 5*(demand-(x-b)*(x-3*t)-t**3*(t*t-b)/(t+3))

    samples = list(map(Q, range(6)))
    for branch in (0, 1):
        for n in range(3):
            # Subtract a twice-integrated form of the stated curvature.
            # The residual must be affine.
            line = [gap(n, t, branch) + 10*t**4 - (10*n-153)*t*t
                    - 567/(t+3) for t in samples]
            require(all(y == line[0]+t*(line[1]-line[0])
                        for t, y in zip(samples, line)), "curvature", n, branch)

    # Rows of coefficients of 5(t+3)G, in descending degree.
    for a, b, branch, lower, coefficients in [
        (2, 9, 1, Q(36, 5), [10, -24, -249, -522, -262, 2130]),
        (5, 13, 0, Q(449, 100), [40, 75, -678, -1836, -976, -498]),
        (5, 13, 1, Q(449, 100), [40, -15, -488, -618, -634, 1986]),
    ]:
        require(a*lower**2+b <= 114, "left endpoint")
        for t in samples + [lower]:
            value = 0
            for c in coefficients:
                value = value*t+c
                if t == lower:
                    # Every prefix is positive and therefore stays positive
                    # as t increases, by induction in the Horner recurrence.
                    require(value > 0, "endpoint sign", a, branch, c)
            require(value == (t+3)*gap(a*t*t+b, t, branch),
                    "endpoint identity", a, branch, t)
    print("Tail curvature and three endpoint polynomials checked")


def main():
    bounds = original_classes()
    # Start of each original angular interval. An empty interval starts
    # one past the upper endpoint of the incidence comparison.
    angular = {75: 61, 76: 60, 77: 62, 78: 62, 79: 64,
               80: 63, 81: 67, 82: 66, 83: 68, 85: 70}
    counts = Counter()
    actual_arcs = []
    for n in range(75, 114):
        require(revenue(n, 12) > 0, "small maximum", n)
        for m in range(23, n):
            if m >= 4*(n-m)+14:
                break
            if not possible(n, m):
                counts["ordinary"] += 1
            elif (n, m) in bounds and not possible(n, m, bounds[n, m]):
                counts["classes"] += 1
            elif n in angular and angular[n] <= m <= max(69, (4*n+13)//5):
                actual_arcs.append((n, m))
                counts["angular"] += 1
            else:
                raise ArithmeticError("uncovered", n, m)
    require(counts == {"ordinary": 2130, "classes": 10, "angular": 21},
            "partition", counts)
    for n, m in actual_arcs:
        k = n-m
        d = m-3*(k+1+(n % 2 == 0))
        ok = (k < 16 and d >= 14) if n % 2 else (d == 6 or d >= 10)
        require(75 <= n <= 83 and 13 <= k <= 16 and ok, "arc range", n, m)
    print("Exact packing with separate second sizes", dict(counts))
    check_tail()


if __name__ == "__main__":
    main()
