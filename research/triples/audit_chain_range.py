"""Recheck each size 258..281 without imports from other project files.

In particular this does not assume monotonicity in n, the transformed polynomial,
a particular division rounding convention, or the reference partition.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import groupby
from pathlib import Path
import csv
import re

ROOT=Path(__file__).resolve().parent
COUNT=Counter()
import argparse


def must(ok,*why):
    if not ok:raise ArithmeticError(why)


def read(name):
    with (ROOT/name).open(encoding="ascii") as file:
        return [tuple(map(int,s)) for i,s in enumerate(csv.reader(file)) if i]


def parse_lean(name):
    text=(ROOT/f"orchard_{name}_data.lean").read_text(encoding="utf-8")
    pre,post=text.split("def boxes : List Box := [")
    prof=[]
    for a,hull in re.findall(r"⟨(\d+), 0, \[(.*?)\]⟩",pre):
        prof.append((int(a),0,0,0))
        prof.extend((int(a),0,int(j),int(w)) for j,w in re.findall(r"\((\d+),(\d+)\)",hull))
    rows=[]
    for prefix,block in re.findall(r"⟨([\d,]+),\[([^\]]+)\]⟩",post):
        for suffix in re.findall(r"⟨([\d,]+)⟩",block):
            rows.append(tuple(map(int,(prefix+","+suffix).split(","))))
    return prof,rows


@cache
def phi(k,x):
    return min(9*h+max(0,k-h*x) for h in range(k+1))


def inspected(n,a,x):
    # Solve for the first integer total charge meeting each unrounded inequality.
    k=n-a
    cover=phi(k,x)
    missing=max(0,a*k-k*(k-1))
    payment=max(a*cover,missing)
    if x>33:payment=max(payment,(a-9)*x+9*cover)
    # At residual cost R a most generous number of alternative strips is R-missing.
    def allowed(R):return R+(x-9)*(R-missing)>=a*k
    if not allowed(payment):
        lo,hi=payment,a*k
        while hi-lo>1:
            mid=(lo+hi)//2
            if allowed(mid):hi=mid
            else:lo=mid
        payment=hi
    n0=n-2 if n%3==0 else n
    budget2=193*n0-1402-2*a*k
    if n<261:budget2-=2*(n0-4)
    cap=max(0,(budget2-2*payment)//9)
    must(9*(cap+1)+2*payment>budget2)
    if cap>0:must(9*cap+2*payment<=budget2)
    return budget2,cap


def prove(f,a,b,c,level=0):
    # a,b,c are the polynomial at the two ends and the midpoint, in that order.
    must(min(a,b,c)>0,'nonpositive value',f,a,b,c)
    d=4*c-a-b
    if d>0:
        COUNT['max depth']=max(level,COUNT['max depth'])
        return
    must(level<40,'subdivision too deep',f)
    prove(f,a,c,(3*a+6*c-b)/8,level+1)
    prove(f,c,b,(3*b+6*c-a)/8,level+1)


def inspect_all(mesh=False,credit=False,scale=False):
    credit=credit or scale
    mesh=mesh or credit
    label='scale' if scale else 'credit' if credit else 'mesh' if mesh else 'chain'
    tag='mesh' if mesh else 'chains'
    OUT=ROOT/f'every-{label}-n.csv'
    prof,rows=parse_lean(label)
    if credit:
        must(not prof)
        prof=parse_lean('mesh')[0]
    price_tag=label if credit else tag
    must(prof==read(f'curves_{tag}.csv') and rows==read(f'bands_{price_tag}.csv'))
    terms=defaultdict(list)
    for a,unused,j,w in prof:
        terms[a].append((j,w))
    must(set(terms)==set(range(42,161)))
    @cache
    def pay(a,price,tax):
        return max(100*w-price*j-100*tax*max(0,j-a) for j,w in terms[a])
    @cache
    def fits(a,price,tax,cap,money):
        if 100*tax*cap>200*money:return False
        ok1,ok2=True,True
        for j,w in terms[a]:
            gain=100*w-price*j
            if 2*gain+100*tax*(cap-2*j)>200*money:ok1=False
            if j and cap*gain>200*money*j:ok2=False
        return ok1 or ok2
    def area(t,n,u):
        return n-t*t/9-((u-t)**2/(u-9) if u else 0)

    info=[]
    @cache
    def at_eighteen(n,a):
        Z=a*(a-1)+(n-a)*(n-a-1)-a*(n-a)+n-4-2*(n%3==0)
        H=n*(n-1)-(n-4-2*(n%3==0))*((209 if n<264 else 212) if credit else 215)+24*Q(11*11-7,4)
        return Z,H

    @cache
    def mixed(n,a,price,money):
        mu=Q(12,7)
        Z,H=at_eighteen(n,a)
        spare=mu*Z-H
        must(spare>=0)
        for j,w in terms[a]:
            if w*100<=j*price:continue
            ratio=(w-j*Q(price,100))/(mu*(w+4*j)-(w-18*j))
            if ratio*spare>money:return False
        return True

    def direct(n,a):
        Z,H=at_eighteen(n,a)
        k=n-a
        c=Q(16,21)
        for j,w in terms[a]:
            must(max(0,w-18*j)<=c*(w+4*j))
        J=87*(n-2*(n%3==0))-630
        U=a*k-2*(k*(k-1)//2)
        L=Q(3*a-23,5)+8
        remain=J-Q(8*a*k,9)-U-8*(a*(a-1)-U)/L
        # Coefficients of L_O and nu in the payment after removing b.
        d1=1-8/L
        d2=Q(4,5)-24/L
        must(min(d1,d2)>0)
        upper=c*Z+max(Q(0),remain)*max((Q(12,7)-c)/d1,(1-c)/d2)
        must(upper<H,'direct',n,a,upper,H)
        COUNT['direct bounds']+=1

    def scaled(n,a):
        # Eliminate b separately using the two original price-nine bills.
        # The pure outsider count and the two kinds of omissions can differ.
        q=n-2*(n%3==0)
        k=n-a
        raw=Q(191*q,2)-697-a*k
        U=k*(a-k+1)
        l=a*(a-1)-U
        rho=Q(3*a-33,5)
        # Eliminate the uncovered cross count v using v+g/2 <= q-4.
        # g is the number of ordered A-A nontriple partners.
        remain=raw-Q(9,8)*U+Q(q-4,8)-9*l/(rho+8)
        omission=Q(9,8)-9/(rho+8)
        missing=Q(9,10)-27/(rho+8)
        must(omission>Q(1,16) and missing>0)
        if a>=156:
            must(remain<0,n,a)
            COUNT['large size payment']+=1
            return
        Z,H=at_eighteen(n,a)
        c=max(Q(w-18*j,w+4*j) for j,w in terms[a] if j)
        secondary=max(Q(w,j) for i in range(42,50) for j,w in terms[i] if j)
        must(secondary<=23)
        # Reprice with the exact slope rather than rounding to 5/3.
        mu=Q(80,47)*(secondary-18)/(secondary-Q(840,47))
        upper=c*Z+max(0,remain)*max((mu-c)/omission,(1-c)/missing)
        must(upper<H,n,a,upper,H)
        COUNT['direct bounds']+=1

    start=88 if scale else 90
    for n in (range(258,261) if scale else range(261,267) if credit else range(267,270) if mesh else range(270,282)):
        picked=[r for r in rows if r[0]-1<=n<=r[1]]
        cases=Counter()
        raw=0
        zero=0
        demand=[]
        ntests=0
        for prefix,blocks in groupby(picked,key=lambda q:q[:7]):
            first,end,u,v,xmin,xmax,other=prefix
            must(first%3==1 and 33<=xmin<=xmax<=160)
            nref=max(n,first)
            lines=list(blocks)
            if u:
                must(start<=u<=v<=(155 if scale else 160) and 9*n<u*u)
                for a in range(u,v+1):
                    for x in range(xmin,xmax+1):
                        cases[a,x]+=1
                        budget,cap=inspected(n,a,x)
                        must(min(a,x+9)<=other or budget<2*((a-9)*(other+1)+162),
                             "second",n,a,x,other)
                        for entry in lines:
                            price,money,tax=entry[-3:]
                            if not fits(a,price,tax,cap,money):
                                must(mesh and x<=42 and tax==0 and mixed(n,a,price,money),
                                     "reserve",n,a,x,entry)
                                COUNT['mixed price uses']+=1
                            raw+=1
            else:
                must(v==0 and other==start-1 and xmin==33 and xmax==160)
                for a in range(start):cases[a,0]+=1
            edge=Q(0)
            for row in lines:
                w,z,price,money,tax=row[-5:]
                must(1800<=price<=2700 and tax>=0 and money>=0)
                must(u or (money==tax==0))
                left,right=Q(w,1000),Q(z,1000)
                must(left==edge<right)
                edge=right
                p=Q(price,100)
                actual=n*(n-1)-(n-4-(2 if n%3==0 else 0))*(((38 if n<264 else 41) if credit else 44)+Q(19,2)*p)+24*(11*(2+p/2)-7)/4
                # Euler subtracts 24R in the price bound.
                need=nref**2-45*nref+266-p*Q(19*nref-142,2)-money+(1530 if scale else (1548 if n<264 else 783) if credit else 0)
                must(actual-money>=need>0,n,row,need,actual-money)
                demand.append(need)
                tested=False
                for a in range(42,other+1):
                    y=pay(a,price,tax)
                    if not y:continue
                    must(right<a,row,a)
                    def diff(t):
                        return need*(a-t)**2-Q(y,100)*(a-9)*area(t,nref,u)
                    prove((n,row,a),diff(left),diff(right),diff((left+right)/2))
                    ntests+=1
                    tested=True
                if not tested:zero+=1
            must(edge>=9 and area(edge,nref,u)<=0,n,prefix,edge)
        if scale:
            for a in range(148,161):
                scaled(n,a)
                for x in range(33,41 if a<156 else 161):cases[a,x]+=1
        elif mesh:
            for a in range(154,161):
                direct(n,a)
                for x in range(33,43):cases[a,x]+=1
        expect={(a,x) for a in range(start,161) for x in range(33,161)}|{(a,0) for a in range(start)}
        must(set(cases)==expect and set(cases.values())=={1},n)
        COUNT['size cases']+=len(cases)
        COUNT['reserve checks']+=raw
        COUNT['unshifted quadratics']+=ntests
        COUNT['zero rows']+=zero
        info.append([n,len(picked),len(cases),raw,ntests,zero,str(min(demand)),'PASS'])
    with OUT.open('w',encoding='ascii',newline='') as f:
        writer=csv.writer(f,lineterminator='\n')
        writer.writerow('n rows cases reserves quadratics zero minimum_demand result'.split())
        writer.writerows(info)
    print('Lean and CSV records',len(prof),len(rows))
    print('individual checks',info[0][0],info[-1][0],dict(COUNT))
    print('least demand',min(Q(r[-2]) for r in info))


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    group=parser.add_mutually_exclusive_group()
    group.add_argument('--mesh',action='store_true')
    group.add_argument('--credit',action='store_true')
    group.add_argument('--scale',action='store_true')
    args=parser.parse_args()
    inspect_all(args.mesh,args.credit,args.scale)
