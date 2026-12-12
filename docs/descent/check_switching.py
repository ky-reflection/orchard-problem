"""Local tests for switching-strips.md. Money is in quarters of J/2."""

from itertools import product


def require(value):
    if not value:
        raise AssertionError("local bound failed")


def corners():
    for f in range(2, 7):
        worst = -999
        total = 0
        for exc in product([0, 1], repeat=6):
            for bad in product([0, 1], repeat=6):
                if sum(bad) != f:
                    continue
                D = {
                    i
                    for j, x in enumerate(exc)
                    if x
                    for i in [(j - 1) % 6, j, (j + 1) % 6]
                } | {i for j, x in enumerate(bad) if x for i in [j, (j + 1) % 6]}
                c = 60 if not any(exc) else {3: 40, 4: 34, 5: 28, 6: 12}[len(D)]
                price = c
                for i, x in enumerate(bad):
                    if not x:
                        continue
                    for t, step in [(i, -1), ((i + 1) % 6, 1)]:
                        pay = 2
                        if not bad[(i + step) % 6]:
                            if exc[t]:
                                pay = 24
                            elif exc[(t + step) % 6] and not bad[(i + 2 * step) % 6]:
                                pay = 27 if bad[(i + 3 * step) % 6] else 8
                        price += pay
                worst = max(worst, price - 60 * f)
                total += 1
        require(worst <= 0)
        print("regular", f, total, "largest excess", worst)


def pairs():
    for transverse in range(3):
        claims = []
        for central in range(3):
            if central == transverse:
                continue
            for a in [(central - 1) % 6, (central + 1) % 6]:
                b = (a + 3) % 6
                if a % 3 == transverse:
                    claims.extend([(central, a), (central, b)])
        require(len(set(claims)) == len(claims) == 4 and len(claims) * 2 <= 4 * (5 - 3))
    # All local windows, including empty edges. A conflict on either
    # edge puts a cut on one of the two edges for either chosen side.
    for left, right in product(range(4), repeat=2):
        for chosen in (1, 2):
            both = left | right
            if both == 3:
                require(
                    any(edge & chosen and both & (3 - chosen) for edge in (left, right))
                )
    # Active pair at edges 1 and 2. Any opposite flag activates
    # an adjacent conflict with at least one of them.
    for mask in range(1, 16):
        require(any(abs(i - j) == 1 for i in (1, 2) for j in range(4) if mask >> j & 1))
    print("transverse capacities, windows and paired conflicts OK")


def ordinary():
    # Neighbor types regular / ordinary / high
    states = 0
    for nbr in product(range(3), repeat=4):
        for fail in product(range(2), repeat=4):
            f = sum(fail)
            if any(x == 1 and not (fail[i - 1] or fail[i]) for i, x in enumerate(nbr)):
                continue
            states += 1
            price = 8 - 60 * f
            for i, x in enumerate(nbr):
                if x or fail[i - 1] or fail[i]:
                    continue
                price += 17 if nbr[i - 1] or nbr[(i + 1) % 4] else 40
            if f >= 2:
                price += 8 * f + 10 * nbr.count(1)
            if 2 in nbr:
                require(price <= (28 if f else 82))
            elif f:
                if f == 1:
                    price -= {0: 48 + 2, 1: 17 + 10, 2: 10}[nbr.count(1)]
                require(price <= -22)
            else:
                for ext in product(range(2), repeat=4):
                    if any(not (ext[i] or ext[i + 2]) for i in range(2)):
                        continue
                    cost = 8 + sum([40, -8, -54][ext[i - 1] + ext[i]] for i in range(4))
                    require(cost <= -22)
    for i in range(5, 45):
        require(2 * (i * i - 44 * i + 360) <= 17 * i * (i - 1))
    print("ordinary states", states)


if __name__ == "__main__":
    pairs()
    corners()
    ordinary()
