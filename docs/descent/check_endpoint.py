"""Local tests for endpoint-800.md. Money is in quarters of J/2."""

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
                                pay = 27 if bad[(i + 3 * step) % 6] else 12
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
                eligible = sum(
                    x == 1
                    and (
                        (not fail[i - 1] and nbr[i - 1] == 0)
                        or (not fail[i] and nbr[(i + 1) % 4] == 0)
                    )
                    for i, x in enumerate(nbr)
                )
                price += 8 * f + 18 * eligible
            if 2 in nbr:
                require(price <= (28 if f else 82))
            elif f:
                if f == 1:
                    price -= {0: 48 + 10, 1: 17 + 18, 2: 18}[nbr.count(1)]
                require(price <= -30)
            else:
                for ext in product(range(2), repeat=4):
                    if any(not (ext[i] or ext[i + 2]) for i in range(2)):
                        continue
                    for tight in (False, True):
                        table = [40, -12, -54] if tight else [34, -11, -54]
                        require(
                            8 + sum(table[ext[i - 1] + ext[i]] for i in range(4)) <= -30
                        )
    for i in range(5, 45):
        require(2 * (i * i - 36 * i + 360) <= 21 * i * (i - 1))
    print("ordinary states", states)


def special():
    states = 0
    reasons = {}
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
                    # A double assignment costs two quarters of J/2 after
                    # allowing the original penalty of one J per double.
                    final = cost - 4 * tokens + 2 * g
                    if final <= -30:
                        reason = "ordinary allowance"
                    elif all(tight):
                        reason = "middle pair"
                    else:
                        require(sum(tight) == 1)
                        loose = ends[tight.index(0)]
                        require(loose in ("M", "A"))
                        reason = "loose proposer" if loose == "M" else "split or slack"
                    require(final <= -28)
                    reasons[reason] = reasons.get(reason, 0) + 1
    print("special states", states, reasons)


def mixed():
    for ask in (11, 12):
        for first, second in product(range(2), repeat=2):
            if ask == 12 and not first:
                continue
            cost = 18 + 5 * (first + second) + 24 + ask
            if not (first and second):
                cost += 2
            require(cost - 4 * first <= 60)
    # In a split four-D star both G neighbors are opposite D.
    for i in (3, 5):
        require((i + 3) % 6 in (0, 2))
    for m in range(270):
        for d in range(m + 1):
            u = 2 * m + 2 * ((m + 1) // 2) + (d + 1) // 2
            require(7 * (m + d) <= 4 * u)
            if m:
                require(u >= 4 and u - m - d >= 3)
    print("mixed costs and support bounds OK")


if __name__ == "__main__":
    pairs()
    corners()
    ordinary()
    special()
    mixed()
