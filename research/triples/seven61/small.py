"""Optional checks for small.md. Standard library, no other data files."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import ceil, comb
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Use Python without -O")
sys.path.insert(0, str(Path(__file__).resolve().parent))
import check61 as C
import height61 as H
import stars61


def side28():
    row = (C.single(28,2), C.single(28,3), C.double(28), C.other(28))
    assert row == (125,135,129,131)
    assert 12*74-25*51+3*141+42 == 78
    cap = C.secondary()
    def overlap(a,s):
        return sum(i//a for i in range(s))
    for m in range(38,41):
        k = 57-m
        assert overlap(m,54)+overlap(k,78)>9*15
        peak = 0
        for r in range(2,6):
            for sizes in combinations_with_replacement(range(22,k+6),r):
                if sum(sizes[-2:])>k+27:
                    continue
                # Minimize over all possible numbers of incidences on the primary.
                if min(overlap(m,b)+overlap(k,sum(sizes)-b)
                       for b in range(9*r+1)) <= 9*comb(r,2):
                    peak = max(peak,sum(cap[z-21] for z in sizes))
        assert peak <= (135,132,79)[m-38]


def middle57(need):
    side28()
    assert max(max(H.profile(x,x,x,True,True).values())-1
               for x in range(23,38)) == 40
    assert all((n-13)*(x-6)<=81 for n in range(14,31)
               for x in range(7,38-n))
    # Exclude long pure full circles by the tangent and exterior-pair count.
    assert all((n*n+3*n)//6+comb(57-n,2)<515 for n in range(31,41))
    for m,side,single in ((38,135,40),(39,132,41),(40,79,45)):
        peak = 40
        for c in range(21,m+1):
            for lengths in H.partitions(c):
                if len(lengths)<2:
                    continue
                rows = sorted(H.layers(lengths))
                val = H.interval_cap(rows)
                if val>single:
                    val = max(a[1]+H.interval_cap([b for b in rows
                              if b[1]<=a[1] and H.coexist(a,b)]) for a in rows)
                peak = max(peak,val)
        assert peak == single and H.mixed(m)<=peak
        main = 12*peak+39-C.root(peak+6)
        assert main+side < need
        print("57, m =",m,"height",peak,"sum",main+side)


def deletion58():
    # Only the central ABC layer is kept, making the bound independent of all others.
    def degree(a,b,d):
        return sorted(sum(i+j+k==18 for j in range(b) for k in range(d))
                      for i in range(a))
    line = degree(13,13,13)
    assert [sum(line[:13-a])-(13-a)*(9-a) for a in range(3,10)] == [30,34,36,37,36,34,30]
    assert (comb(28,2)+comb(30,2)-533-2*111)//2==29
    assert (comb(26,2)+comb(32,2)-533-2*100-1)//2==43
    sizes = (13,13,14)
    rows = [degree(sizes[i],sizes[i-1],sizes[i-2]) for i in range(3)]
    feasible = {}
    for cut in product(range(9),repeat=3):
        if sum(cut)!=8:
            continue
        cost = max(sum(max(0,d-8+a) for d in row[:len(row)-a])
                   for a,row in zip(cut,rows))
        if cost<=43:
            feasible[cut] = cost
    assert feasible == {(8,0,0):41,(0,8,0):41}
    print("58, retained triples >= 30. Eight common points:",feasible)


@lru_cache(None)
def pure_degrees(a,q0):
    # All possible pure layers on one path, including none. Once the order
    # exceeds the spread of sums, its residue classes separate all sums.
    by_sum = defaultdict(Counter)
    for triple in combinations(range(a),3):
        by_sum[sum(triple)].update(triple)
    rows = {(0,)*a}
    for q in range(q0,max(q0+1,3*a-4)):
        residues = defaultdict(Counter)
        for s,counts in by_sum.items():
            residues[s%q].update(counts)
        rows.update(tuple(row[i] for i in range(a)) for row in residues.values())
    return rows


def margin(n,L,t):
    c = sum(L)
    k = n-c
    T = n*(n-3)//6+2
    f = comb(n,2)-3*T
    r = c-(n+3)//2
    budget = (comb(n,2)-T+f-c*k)//2
    q0 = c-max(L)-1
    assert q0>c-3-t>=t
    totals = {(0,0)}
    for i,a in enumerate(L):
        b,d = L[i-1],L[i-2]
        mixed = [max(0,min(b,d,t-j+1,b+d-1-t+j)) for j in range(a)]
        abc = sum(mixed)
        options = {(sum(max(0,r-x-y) for x,y in zip(mixed,row)),sum(row)//3)
                   for row in pure_degrees(a,q0)}
        # A smaller deficit AND fewer pure lines is always more favourable.
        options = {p for p in options if not any(
            u<=p[0] and v<=p[1] and (u,v)!=p for u,v in options)}
        totals = {(a0+d0,b0+u0) for a0,b0 in totals for d0,u0 in options}
    def excess(D,U):
        gamma = c-6+D
        p = max(0,k+gamma-f)
        return abc+U+gamma+(p-1)**2//4-budget
    return min(excess(D,U) for D,U in totals)


def paths():
    for n,low,expected in ((57,43,[34,101,223,485]),(59,44,[4,52,161,348])):
        values = []
        for c in range(low,low+4):
            values.append(min(margin(n,L,t) for L in H.partitions(c) if len(L)==3
                              for t,z in H.profile(*L,False,False).items()
                              if z>=52 and 2*t<=c-3))
        assert values==expected, values
        print(n,"three-path gaps",values)


if __name__=="__main__":
    stars61.verify()
    prices = stars61.read_prices(Path(__file__).with_name("prices.tsv"))
    required = [ceil(stars61.demand(n,n*(n-3)//6+2,prices)) for n in range(57,62)]
    assert required==[643,510,622,978,858]
    print("First excess, 57 to 61:",required)
    middle57(required[0])
    deletion58()
    paths()
