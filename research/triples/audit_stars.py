"""Six-ray and edge checks. Symbols denote local costs and upper bounds only."""
from fractions import Fraction as Q
from itertools import product
from collections import Counter

count=Counter()


def need(ok,*msg):
    if not ok:raise ArithmeticError(msg)


def defects():
    # D is an obstructed neighbour. An opposite D pair is a singleton.
    for bits in product([0,1],repeat=6):
        D={i for i,b in enumerate(bits) if b}
        G=set(range(6))-D
        opp=lambda i:(i+3)%6
        singles={i for i in range(3) if {i,i+3}<=D}
        doub={i for i in G if {(i-1)%6,(i+1)%6}<=D}
        three={i for i in D if {(i-1)%6,(i+1)%6}<=D}
        for i in doub:
            inc=0
            for d in (-1,1):
                if (i+2*d)%6 in D:
                    inc+=1
                    need(opp((i-d)%6)==(i+2*d)%6)
                    need((i-d)%3 in singles)
            if inc==2:
                need(len(singles)>=2 and len(G)<=2 and len(doub)<=2)
                need(2*len(G)<=4)
                count['two designations at one end']+=1
        if not singles:
            if len(D)==3:
                need(three or doub,bits)
                for a in three:
                    for d in (-1,1):
                        need((a+2*d)%6 in G and opp((a+2*d)%6)==(a-d)%6)
            if not three and not doub:
                need(any(opp(i) in G for i in G),bits)
        # Opposite incident rays at v. The two edges are on one support.
        for i in G:
            if opp(i) not in G:continue
            for d in (-1,1):
                p=(i+d)%6
                if p not in D:continue
                if opp(p) in D:need(p%3 in singles)
                q=(i+2*d)%6
                if q in D:
                    need(len({i%3,p%3,q%3})==3)
                    if i in doub or opp(i) in doub:need(singles)
        count['G masks']+=1


def marks():
    # For a token on edges 0..l-1 test all opposite flags that
    # can conflict with it. Edge j has endpoints j and j+1.
    for l in [1,2]:
        for mask in product([0,1],repeat=l+2):
            opposite={i-1 for i,b in enumerate(mask) if b}
            conflicts=[(i,j) for i in range(l) for j in opposite if abs(i-j)<=1]
            centers=set()
            for i,j in conflicts:
                if i==j:centers.update([i,i+1])
                else:centers.add(max(i,j))
            if not centers:continue
            choices=[1] if l==2 and len(centers)>1 else centers
            for cut in choices:
                for i,j in conflicts:
                    need(cut in (i,i+1,j,j+1),l,mask,cut,i,j)
                if not any(i!=j and cut==max(i,j) for i,j in conflicts):
                    if not any(i==j and cut in (i,i+1) for i,j in conflicts):
                        need(l==2 and cut==1 and centers=={0,2},l,mask,cut)
                        need(len(set(conflicts))==2)
                count['mark choices']+=1


def opposite_cuts():
    # Central vertices -1,0,1. Edges -1 and 0 have the two flags of
    # the pair, no double. The other side has flags on -2 and 1.
    # They cannot be paired inward on edges -1 or 0.
    choices=[]
    for side in (-1,1):
        inner=side
        outer=2*side
        endpoints={inner,outer}
        cuts=set()
        for opposite in product([0,1],repeat=3):
            # edge adjacent outward, double on this flag, double farther on
            for paired_out in (False,True):
                marks={inner}
                if opposite[0]:marks.add(outer)
                if opposite[1]:marks.update(endpoints)
                if paired_out and opposite[2]:marks.update({outer,3*side})
                if paired_out:
                    allowed={outer} if len(marks)>1 else marks
                else:
                    allowed=marks
                need(allowed<=endpoints)
                cuts.update(allowed)
        need(cuts==endpoints)
        choices.append(cuts)
    for a,b in product(*choices):
        points=set(range(a+1,b))
        need(b-a+1<=5 and 0 in points and points-{0}<={-1,1})
        # At either cut, inward credit needs a D within three edges.
        # Even if D is as near as possible, it is at least four away.
        need(3-a>3 and b+3>3)
        need(3*(1+len(points-{-1,1}))<=9)
        count['complementary cut distances']+=1


def price(H,cover,complement=False,pentagon=False):
    if cover:
        q=H/2
        s=(H-3)/4
        spare=s+Q(1,2) if pentagon else s
        T=H+1+q
        R=3+2*(H-2)+1+q+(q-s)
    else:
        q=(H-2)/2
        s=(H-5)/4
        spare=q-s if pentagon else s if complement else s-Q(3,2)
        T=H+1+(q if pentagon else max(q,q-s+3))
        R=(11*H-7)/4
    r=q-s
    G=3+3*(H-2)/2+r
    U=3+(H-2)/2+r
    if not cover:
        # Short paths and repeated cuts, including zero, one or two credits.
        need(0<=spare and r>=3 and s>=Q(3,2) and r-Q(3,2)>=(0 if pentagon else spare))
        if pentagon:
            need(4*s>=6)
        elif complement:
            for claimed in range(5):
                for mutual in range(1+min(claimed,4-claimed)):
                    need(8*s-claimed*s-mutual*spare>=6)
        else:
            need(2*s>=s+spare+Q(3,2) and 8*s-4*(s+spare)>=6)
        for size in range(2,6):
            need(H-2>=3*(size-2))
            if size<=4:need(H-2-3*(size-2)>=3)
            if size<=3:need(H-2-3*(size-2)>=6)
        need(H-2>=3*3 and H-2-6>=0 and 2*(H-2-3)>=H-2)
        # At b/e<=1/2 and >=1/2 check the weaker endpoint of each line.
        need(q>=3 and q/2>=Q(9,4))
    # Symbols are G, regular D and exceptional D.
    for row in product("GDE",repeat=6):
        def letter(i):return row[i%6]
        exc=row.count("E")
        if not any(letter(i)!='G' and letter(i+1)!='G' for i in range(6)):continue
        if any(letter(i)=='E' and 'G' in (letter(i-1),letter(i+1)) for i in range(6)):continue
        g=row.count("G")
        z=sum(letter(i)==letter(i+3)=='G' for i in range(3))
        cost=3+g*(H-2)/2+(z if cover else 0)
        isolated=[]
        for i in range(6):
            if letter(i)!='G' or letter(i-1)=='G':continue
            length=1
            while letter(i+length)=='G':length+=1
            need(1<=length<=4)
            if length>=3:
                cost+=r+(length-3)*q
                continue
            allowed=sum(letter(i+t)=='D' and letter(i+t+d)!='G'
                        for t,d in [(-1,-1),(length,1)])
            # One acceptance at length two if any. All arrivals are
            # rejected at a length-one block.
            if length==2:
                cost+=max(q,r*allowed/2)
            elif cover:cost+=r*allowed/2
            else:
                isolated.append((i,allowed))
                cost+=max(3+(r-3)*j/2 for j in range(allowed+1))
        if pentagon and exc and len(isolated)==2:
            need(not cover and all(j<=1 for _,j in isolated))
            # Both isolated letters would require four G rays around
            # their intervening D, leaving only two opposite D rays.
            (i,_),(j,_)=isolated
            need((i-j)%6 in (2,4) and letter((i+3)%6)!='G')
            need(not any(t in (0,3) and (t+1)%6 in (0,3) for t in range(6)))
            cost-=Q(3,2)
        need(cost<=R,row,H,cover,cost,R)
        if g<=3:need(cost<=R-spare,row,H)
        if exc:need(g<=3 and cost<=G,row,H)
        if exc and g<=2:need(cost<=T,row,H)
        if exc>=2:need(g<=2)
        if g<=1:need(cost<=U,row,H)
        if not g:need(cost<=3,row,H)
        count['regular six-ray price tests']+=1


if __name__=='__main__':
    defects()
    marks()
    opposite_cuts()
    for h in [Q(4),Q(9,2)]:price(h,True)
    for h in [Q(11),Q(17),Q(37)]:price(h,False)
    for h in [Q(11),Q(17),Q(37)]:price(h,False,True)
    for h in [Q(4),Q(9,2)]:price(h,True,True,True)
    for h in [Q(11),Q(31,2)]:price(h,False,True,True)
    print('symbolic local checks',dict(count))
