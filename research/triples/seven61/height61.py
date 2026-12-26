"""Finite height calculations for check61.py.

These check the arithmetic consequences of the geometric inputs, not the
geometric statements themselves. All point indices and all rank sums start at 0.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, isqrt

N, T, F = 61, 591, 57
CUT = (67,68,70,71,72)   # excluded heights for two paths, by c or m = 45,...,49


@lru_cache(None)
def profile(a,b,c,ab,bc):
    return Counter(i+j+k for i,j,k in product(range(3,a-3),range(3,b-3),range(3,c-3))
                   if (not ab or j-i>=7) and (not bc or k-j>=7))


def partitions(c, low=7):
    if c==0:
        yield ()
    for a in range(low,c+1):
        if a==c or 2*a<=c:
            for tail in partitions(c-a,a):
                yield (a,)+tail


def layers(lengths):
    # Split a layer's weight amongst its three pairs of slots, in proportion
    # to the squared multiplicities of the pairs (common denominator 15).
    for I in combinations_with_replacement(range(len(lengths)),3):
        i,j,k=I
        coeff=profile(lengths[i],lengths[j],lengths[k],i==j,j==k)
        mult=Counter(I[:l]+I[l+1:] for l in range(3))
        den=sum(v*v for v in mult.values())
        tickets=tuple((p,lengths[sum(I)-sum(p)],15*v*v//den) for p,v in mult.items())
        assert sum(w for p,length,w in tickets)==15
        for t,h in coeff.items():
            if h>1:
                yield t,h-1,I,tickets


def interval_cap(rows):
    best={}
    for t,h,I,tickets in rows:  # sorted by right endpoint
        for pair,length,w in tickets:
            v=best.setdefault(pair,[0])
            v.extend([v[-1]]*(t+1-len(v)))
            v[t]=max(v[t],w*h+(v[t-length] if t>=length else 0))
    return sum(v[-1] for v in best.values())//15


def coexist(a,b):
    return all(p!=r or a[0]-b[0]>=x or b[0]-a[0]>=y
               for p,x,w in a[3] for r,y,z in b[3])


def pure(c):
    return ((c-19)**2-4)//8 if c>=23 else 0


def circle(c):
    return (c-18)*(c-21)//6 if 21<=c<=32 else 0


def mixed(m):
    # A full pseudoline with any paths, or a full oval with either
    # two mixed layers or one such layer and one pure layer.
    p=max(circle(n)+comb(max(0,min(n,m-n)-12),2) for n in range(1,m+1))
    q=max(max((n-13)*(m-n-12)//2-1, ((n-13)*(m-n-13)-1)//2+pure(m-n))
          for n in range(14,m-13))
    return max(p,q)


def several():
    # Ignore paths not supporting a positive layer. If a pure layer on
    # one path is the only kind, the 43-window already gives c<=42.
    peaks=[0]*50
    exceptions=set()
    for c in range(21,50):
        for lengths in partitions(c):
            if len(lengths)==1 and c>=43:
                continue
            d=c-len(lengths)
            rows=sorted(layers(lengths))
            m=interval_cap(rows)
            assert m<=pure(c) and (d>29 or m<=d)
            if len(lengths)==1:
                if c==42:
                    # A second sum is >=42 away. In particular an interior
                    # maximum at this length cannot occur with a second layer.
                    assert max((a[1]+b[1] for a,b in combinations(rows,2)
                                if coexist(a,b)),default=0)<=60
                    assert 3*c-63<2*c
                continue
            if m<=60:
                continue
            for a in rows:
                rest=[b for b in rows if b[1]<=a[1] and coexist(a,b)]
                if not rest:
                    continue
                z=a[1]+interval_cap(rest)
                peaks[c]=max(peaks[c],z)
                if z>=72:
                    assert c==49 and a[2]==(0,1,1) and all(b[2]==(0,0,0) for b in rest)
                    y,x=lengths
                    exceptions.update((x,y,a[0],b[0]) for b in rest)
    assert max(peaks[:47])<=60 and peaks[47:]==[62,70,79]
    assert exceptions=={(x,49-x,t,u) for x in (25,26)
                        for t in (range(34,38) if x==25 else range(33,40))
                        for u in (range(32,38) if x==25 else range(32,35))}
    # AAB and BBB steps generate a self-completing coset of order >=90.
    # Every further triple, with l points of A and sum r, must satisfy
    # 2r-l*t-(2-l)*u == 0 in the integers. Odd l would identify two points.
    assert (8*49-278-89)*12 > 289
    for x,y,t,u in exceptions:
        for l in range(4):
            lo=comb(l,2)+comb(3-l,2)
            hi=l*(x-1)+(3-l)*(y-1)-lo
            assert all(abs(2*r-l*t-(2-l)*u)<90 for r in (lo,hi))
        assert abs(t-u)<2*min(x,y)
        degree=[0]*49
        for i,j in combinations(range(x),2):
            v=t-i-j
            if 0<=v<y:
                for r in (i,j,x+v):
                    degree[r]+=1
        for triple in combinations(range(y),3):
            if sum(triple)==u:
                for r in triple:
                    degree[x+r]+=1
        assert sum(max(0,18-e) for e in degree)>F
    for d in range(20,30):
        for n in range(14,d-5):
            assert (n-13)*(d-n-5)//2+pure(7*(d-n)//6)<=d
    for n in range(33,50):
        # A pure full circle is closed under completing pairs.
        assert (n*n+3*n)//6+comb(61-n,2)<T
    for n in range(23,27):
        # A full oval and at least 23 pseudoline points in the coupled grid.
        a=n+23
        assert (8*a-278-2*n)*(61-a)>289
    for m in (44,46,48):
        n,k=m//2,61-m
        assert (8*m-278-m)*k>289
        assert comb(n,2)+k*((n+2)//2)+comb(k,2)<591
    return [60]*4+[62,70,71]


def cutoff(c, cap):
    # Order bound for a closed grid with j additional original points.
    k=N-c
    return min((8*(T-comb(k-j,2)-cap-sum((c+i)//2 for i in range(j)))-c-j-1)//(k-j)-38
               for j in range(50-c))


def two_paths(x,y,t):
    c=x+y
    k=N-c
    r=c-32
    # Use the same perfect-point inequality for any provisional degree
    # deficit D. The external perfect count is only needed for c<=46.
    def bound(D):
        e=(39 if c<=47 else 33)+D
        p=max(0,k+e-F)
        w=max(0,(p-1)**2//4-(c-45)*(p//2)) if c<=46 else 0
        return (1296-c*k)//2-e-w
    g=cutoff(c,bound(0))

    # AAA or ABB. Fix an offset witnessed by such a triple.  Use upper
    # envelopes for BOTH extra sums, never iterating over possible periods.
    for d in range(min(3-t,t-x-2*y+4),max(3*x-6-t,t-1)+1):
        if -y<d<x:
            continue
        a,b=max(-d,0),max(d,0)
        R=set(range(a,a+x)) | set(range(b,b+y))
        end,s=max(R),2*a+b+t
        assert len(R)==c and end<2*c-1
        q=max(g,end+1)
        assert max(s,3*end-s)<2*q
        pairs=Counter(i+j for i,j in combinations(R,2))
        e={i:pairs[s-i]-(s-2*i in R and s!=3*i) for i in R}
        surplus=sum(max(0,z-r) for z in e.values())
        for _ in range(6):
            def upper(i):
                lo=max((pairs[j] for j in range(s-i-q+1)), default=0)
                hi=max((pairs[j] for j in range(s-i+q,2*end+1)), default=0)
                return e[i]+lo+hi
            D=sum(max(0,r-upper(i)) for i in R)
            if D>(18 if c<=47 else 24) or c*r-D+surplus>3*bound(D):
                break
            qnew=cutoff(c,bound(D))
            assert qnew>q
            q=qnew
        else:
            raise AssertionError((x,y,t,d))

    # BBB, no AAA or ABB. The two cosets together form a closed grid
    # of size at most twice the order. Only degrees on A are needed.
    q=(g+1)//2
    assert max(t,c+x-3-t)<2*q
    w=[max(0,min(x,y,t-i+1,c-1-t+i)) for i in range(x)]
    D=sum(max(0,r-w[i]-max(0,t-i-q+1)-max(0,c-1-t+i-q)) for i in range(x))
    surplus=sum(max(0,z-1-r) for z in w)
    assert D>(18 if c<=47 else 24) or c*r-D+surplus>3*bound(D),(x,y,t,D)



def open_pair(c, x, last_m):
    # Only AAB. Count all ordinary pairs and unused directions on A alone.
    k,y,r,b=N-c,c-x,c-31,c-45
    base=42-3*(c>=48)
    pool=(1296-c*k)//2
    def charge(w):
        return base+max(0,x*(r-1)-2*w)+max(0,y*(r-1)-w)
    def outside(p):
        return max(0,(p-1)**2//4-b*(p//2)) if c<=47 else 0
    # Order equal to x: a point must break the last step of the A circuit.
    if base+c-30<=F:
        assert base+c-30==F
        if c==45:
            assert y*((x-1)//2)+base+outside(k-1)>pool
        else:
            assert c==48 and charge((x*y-1)//2)>base
    worst=None
    for gap in (1,2):  # 2 also covers every larger gap and infinite order
        w=((x-gap-1)*y+1+gap*(gap+1))//2
        e=charge(w)
        if e>F or w+e+outside(max(0,k+e-F))>pool:
            assert e>base
            continue
        assert c<=47 and x<=31
        # Large orders have only one AAB sum. Pay for the two ends.
        assert base+sum(max(0,2*r-3-y-2*i) for i in range((x-1)//2))>F
        # In the remaining orders the first path runs along the oval.
        gamma=max(z for z in range(e,F+1) if w+z+outside(max(0,k+z-F))<=pool)
        # If q is even the adjacent sums may occur twice on odd residues.
        adjacent=x+1-y+int((x+1)%2==0) if gap==1 else x-1
        missed=b*(x+1-y if gap==1 else x-2)
        need=comb(x,2)-w-adjacent-missed-(last_m-c)*(x//2)
        allow=2*w-x*r+2*(gamma-y+1+b)
        assert need>allow
        if worst is None or worst>need-allow:
            worst=need-allow
    return worst


def coverage():
    # The first and third insets of a repeated and a single path.
    def peak(c,z):
        return ((2*c-12*z-1)**2+15)//40
    def max_cells(c,z):
        # Worst size of an antichain, by symmetric chains on pairs times a path.
        def bound(x):
            a,b=x-4*z,c-x-2*z
            return sum(min(length,b) for length in range(2*a-3,0,-4))
        return max(bound(x) for x in range(4*z+2,c-2*z))
    for c,z in [(44,3)]+[(c,1) for c in range(45,50)]:
        assert peak(c,z)==max_cells(c,z)
    assert peak(44,3)==65  # after deleting all uncovered ranks
    assert [peak(c,1) for c in range(45,50)]==[148,156,164,172,181]
    # v_i >= p_i+13+2 ceil(sqrt(12p_i+9)). Minimize jointly by
    # integer convolution, independently of the root inequality.
    @lru_cache(None)
    def least(h,b):
        if b==1:
            return h+13+2*(isqrt(12*h+8)+1)
        return min(least(h-i,b-1)+least(i,1) for i in range(1,h-b+2))
    assert [least(h,2) for h in CUT[:3]]==[161,162,164]
    assert least(67,3)==184>peak(49,1)
    # In the first three ranges there is a single connected patch.
    # In the last two, use two patches even when one would suffice.
    for c in range(45,50):
        e0=45-6*(1+(c>=48))
        k=61-c
        p=max(0,k+e0-F)
        reserve=max(0,(p-1)**2//4-(c-45)*(p//2)) if c<=46 else 0
        assert cutoff(c,(1296-c*k)//2-e0-reserve)==(70,77,84,87,93)[c-45]


def two():
    # h is at least CUT[m-45] in a putative violation.
    coverage()
    count=Counter()
    open_rows={}
    for c in range(43,50):
        for x in range(14,c-6):
            y=c-x
            ways=profile(x,x,y,True,False)
            if c<=44:
                assert max(ways.values(),default=0)-1 <= (59 if c==43 else 64)
                continue
            for t,h in ways.items():
                if h<=CUT[c-45] or 2*t>2*x+y-3:
                    continue
                count[c]+=1
                assert 26<=x<=36 and 31<=t<=2*x-2 and 0<=t-y+1
                assert 2*x+y-3-t<c-2 or x>31
                two_paths(x,y,t)
                if (c,x) not in open_rows:
                    last_m=46 if c==45 else 49
                    if c==45:
                        assert max(ways.values())<=70
                    gap=open_pair(c,x,last_m)
                    open_rows[c,x]=gap
    assert list(count.values())==[9,24,33,47,60]
    assert {p:z for p,z in open_rows.items() if z is not None} == {
        (45,28):10,(45,29):60,(45,30):115,(46,29):5,(46,30):46,(46,31):103,(47,31):95}
    print("Two paths:",sum(count.values()),"supports. Minimum open-case gap 5")
    return [59,64]+[h-1 for h in CUT]


def three():
    # Three distinct paths, clipped at the occupied widths of the closed star.
    # There is only one positive block. Each ordered triple of lengths is
    # considered in both directions, so its gaps may be sorted.
    for c in (48,49):
        k,r=N-c,c-32
        assert c+24>71 and ((47-18)**2+3)//12<c+24
        assert 71+36+2*(1+isqrt(12*71-4))>((c-6)**2+3)//12
        assert (c*(c-31)-56+2)//3+56+(k-2)**2//4>(1296-c*k)//2
        threshold=14 if c==48 else 16
        order=cutoff(c,(1296-c*k)//2-42)
        assert order==(93 if c==48 else 99)
        floors=[999]*9
        def record(i,z):
            floors[i]=min(floors[i],z)
        for L in partitions(c):
            if len(L)!=3:
                continue
            for A in set(permutations(L)):
                for t,n in profile(*A,False,False).items():
                    if n<c+24:
                        continue
                    u=c-3-t
                    assert 14<=min(A) and max(A)<=19 and min(t,u)>=21 and max(t,u)<=25
                    assert c-max(A)-2>=28
                    # Only ABC plus possible pure triples.
                    record(0,sum(max(0,c-65+2*a-2*i-(a+max(2*i+1,2*a-28))//2)
                                 for a in A for i in range(3)))

                    def rates(arrows):
                        z=[[min(t-i+1,A[j-1],A[j-2],A[j-1]+A[j-2]-1-t+i)
                            for i in range(a)] for j,a in enumerate(A)]
                        for i,j,g in arrows:
                            for b,w,sign in ((j,t-A[i]-g,1),(i,u-A[j]-g,-1)):
                                assert w<min(A)
                                for h in range(w+1):
                                    a=h if sign==1 else -1-h
                                    z[b][a]+=w+1-h-(2*h<=w)
                                    z[3-i-j][a]+=(w+1-h)//2
                        return z

                    # Two paths in one coset. If the last one has a pure
                    # triple, use a lower bound for the sum of the two gaps.
                    z=rates(((0,1,0),(1,0,0)))
                    record(1,sum(max(0,r-i) for row in z for i in row))
                    g=(order+1)//2-A[0]-A[1]
                    for gaps in ((0,g),(g,0)):
                        z=rates(((0,1,gaps[0]),(1,0,gaps[1])))
                        record(2,r*(A[0]+A[1])-sum(z[0])-sum(z[1]))

                    # All three in one coset. At least one short gap,
                    # otherwise the no-repeated-type bound applies.
                    for b in range(3):
                        x=4*b
                        for wide in (0,1):
                            # None is an unbounded endpoint. Only a lower
                            # bound on the sum of the gaps is necessary.
                            y,Y=(12,None) if wide else (x,11)
                            total=order-c-(x+3)
                            tail=max(y,(total+1)//2, total-Y if Y else 0)
                            low=(x,y,tail)
                            high=(x+3,Y,None)
                            z=rates((i,(i+1)%3,low[i]) for i in range(3))
                            d=0
                            for i,a in enumerate(A):
                                center=t+a-A[i-1]
                                lo,hi=3,3*a-6
                                if high[i-1] is not None:
                                    lo=max(lo,center+low[i]-high[i-1])
                                if high[i] is not None:
                                    hi=min(hi,center+high[i]-low[i-1])
                                for j in range(a):
                                    p=max(0,min(a-1,hi-j+1,2*a-1+j-lo)) if lo<=hi else 0
                                    d+=max(0,r-z[i][j]-p//2)
                            record(3+2*b+wide,d)
        assert min(floors)>=threshold
        print("Three paths:",c,"deficit bounds",*floors)


def heights():
    # Single-path window input: length <=42 and, at 42, smaller sum <=52.
    assert max(profile(40,40,40,True,True).values())<61
    at41=profile(41,41,41,True,True)
    assert [(t,v) for t,v in at41.items() if v>=61]==[(60,61)]
    assert max(v for t,v in profile(42,42,42,True,True).items() if t<=52)==51
    assert not [(u,r) for u in (19,20,21) for r in range(41) if u!=r and u+2*r==60]
    assert [n for n in range(14,35) if (n-13)*(35-n)>=121]==[24]
    assert min((4*(591-(1239-a*(61-a))//2)+3-a-(61-a)*(60-a)+61-a)//(62-a)
               for a in range(42,50))==56
    a,b=several(),two()
    circles=[mixed(m) for m in range(43,50)]
    assert circles==[39,45,49,56,59,69,71]
    three()
    abc=[((m-18)**2+3)//12-1 for m in range(43,48)]+[70,71]
    return [max(60,m,a[i],b[i],circles[i],abc[i]) for i,m in enumerate(range(43,50))]


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Use Python without -O")
    print("Height bounds",heights())
