"""Local tests for transverse-803.md. Money is in quarters of J/2."""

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
                        pay = 4
                        if not bad[(i + step) % 6]:
                            if exc[t]:
                                pay = 26
                            elif exc[(t + step) % 6] and not bad[(i + 2 * step) % 6]:
                                pay = 27 if bad[(i + 3 * step) % 6] else 11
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
        for end in (transverse, transverse + 3):
            require(sum(1 for _, a in claims if a == end) == 2)
    # G block of length 3 or 4. A double charge occurs only at
    # the central G of a length-three block. In either block each
    # interior letter has a D opposite.
    for length in (3, 4):
        for v in range(1, length - 1):
            require((v + 3) % 6 >= length)
            hits = sum(v in edge for edge in ((0, 1), (length - 2, length - 1)))
            require((hits == 2) == (length == 3))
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
                price += 8 * f + 16 * nbr.count(1)
            if 2 in nbr:
                require(price <= (28 if f else 82))
            elif f:
                if f == 1:
                    price -= {0: 48 + 8, 1: 17 + 16, 2: 16}[nbr.count(1)]
                require(price <= -28)
            else:
                for ext in product(range(2), repeat=4):
                    if any(not (ext[i] or ext[i + 2]) for i in range(2)):
                        continue
                    cost = 8 + sum(
                        [40, -11, -54][ext[i - 1] + ext[i]] for i in range(4)
                    )
                    singles = sum(ext[i - 1] != ext[i] for i in range(4))
                    require(cost <= -28 and cost + 2 * (singles // 2) <= -24)
    for i in range(5, 45):
        require(2 * (i * i - 38 * i + 360) <= 20 * i * (i - 1))
    print("ordinary states", states)


def special():
    states = 0
    worst = []
    for y in (2, 3):
        for ends in product("ABM", repeat=2):
            if y == 2 and "M" in ends:
                continue
            for tight in product((0, 1), repeat=2):
                A = ends.count("A")
                cost = -20 + 4 * A - 2 * ends.count("B") - 6 * (2 - sum(tight))
                tokens = tight[0] * tight[1] + sum(
                    t if s != "B" else 0 for t, s in zip(tight, ends)
                )
                if y == 2:
                    tokens += A
                else:
                    cost -= min(4 * A, 6)
                for g in range(tokens // 2 + 1):
                    states += 1
                    final = cost - 4 * (tokens - g)
                    require(final <= -24 and final <= -28 + 2 * g)
                    # Alternative price preserving seven omissions.
                    two_d = min(A, tokens - 2 * g) if y == 2 else 0
                    require(final + 2 * two_d <= -26 + 2 * g)
                    if final > -26:
                        worst.append((y, ends, tight, g, final))
    require(worst == [(2, ("A", "A"), (1, 1), 2, -24)])
    print("special states", states, "exceptions", worst)

    def price(u):
        return u if u <= 6 else max(6, (5 * u + 6) // 7)

    for w in range(2, 812):
        require(price(w) >= price(w - 2) and 7 * price(w) >= 5 * w)
    for m in range(1, 240):
        require(7 * m <= 2 * (2 * m + 3 * ((m + 1) // 2)))


if __name__ == "__main__":
    pairs()
    corners()
    ordinary()
    special()
