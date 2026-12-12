"""Independent sign check of the polynomial tables in the Lean sources.

Only standard Python integers are needed. Parse the embedded data directly,
evaluate dual bounds by intersections of all pairs of lines, and prove the
polynomial signs by dyadic Bernstein subdivision. No LP or vertex formula.
"""
import re
import csv
from pathlib import Path
from fractions import Fraction as Q
from collections import Counter

ROOT=Path(__file__).resolve().parent


def check(test,*details):
    if not test:
        raise ArithmeticError(details)


def table(name):
    text=(ROOT/name).read_text(encoding='utf-8')
    text=text.split('def bands : List Band := [',1)[1].split(']',1)[0]
    return [tuple(map(int,line.split(','))) for line in re.findall('⟨([^⟩]+)⟩',text)]


def excess(a,p,lower):
    # Remaining line is the diagonal. The maximum is attained at a breakpoint.
    k=max(Q(lower),Q(293,500)*a-Q(67,10))
    lines=[(k-p,0),(-6-p,a*(a-3)+6-3*lower)]
    if 55<=a<=74:
        lines.append((k-p-3,Q(351 if a<=65 else 360,100)*a))
    if lower==18 and 49<=a<55:
        lines.append((k-p-Q(5,2),Q(57,20)*a))
    best=Q(0)
    for j,(h,c) in enumerate(lines):
        for g,d in lines[:j]:
            if g==h:continue
            x=Q(c-d,g-h)
            if x>=0:
                best=max(best,min(w*x+y for w,y in lines))
    return best


def positive(b0,b1,b2,depth=0):
    # Bernstein ordinates of a quadratic on [0,1]. After a midpoint
    # split both child rows below have an extra positive factor of 4.
    check(b0>0 and b2>0 and depth<35,b0,b1,b2,depth)
    if b1>=0:
        return depth
    mid=b0+2*b1+b2
    return max(positive(4*b0,2*(b0+b1),mid,depth+1),
               positive(mid,2*(b1+b2),4*b2,depth+1))


def audit(lower):
    rows=table('orchard_330.lean' if lower==18 else 'orchard_384.lean')
    if lower==18:
        with (ROOT/'bands330.csv').open(encoding='ascii') as h:
            data=list(csv.reader(h))
            check(rows==[tuple(map(int,l)) for l in data[1:]])
    else:
        import check_dual
        check(rows==[(n,l,r,price,top,reserve)
                     for n,hi,l,r,price,top,reserve in check_dual.windows()])
    count=Counter()
    for row in rows:
        if lower==18:
            n,hi,u,v,l,r,price,top,R=row
            p=Q(price,20)
            C=(n-4)*(79+Q(19,2)*p)-234-33*p
            slope=79+Q(19,2)*p
        else:
            n,l,r,price,top,R=row
            u=0
            p=Q(price,20)
            C=(n-4)*(Q(951,10)+Q(199,20)*p)-288-36*p
            slope=Q(951,10)+Q(199,20)*p
        G=n*(n-1)-C-R
        d=2*n-1-slope
        check(G>0 and d>0,row)
        for a in range(17,top+1):
            e=excess(a,p,lower)-(R if lower==22 and a>95 else 0)
            if e<=0:
                continue
            check(a>=(43 if lower==18 else 49))
            f=(a-9)*e
            check(r<100*a and d*(100*a-r)**2>=10000*f)
            def form(t):
                cost=Q(t*t,9)
                if u:
                    cost+=Q((100*u-t)**2,u-9)
                return G*(100*a-t)**2-f*(10000*n-cost)
            q0=form(l)
            q2=form(r)
            q1=2*form(Q(l+r,2))-(q0+q2)/2
            den=q0.denominator*q1.denominator*q2.denominator
            count[positive(int(q0*den),int(q1*den),int(q2*den))]+=1
    print('lower price',lower,'Lean rows',len(rows),'positive tests',sum(count.values()),
          'subdivision depth histogram',dict(count))


if __name__=='__main__':
    audit(22)
    audit(18)
    print('Independent sign and row checks OK')
