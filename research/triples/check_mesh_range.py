"""Exact rational verification of 267..269 or, with --credit, 261..266, or --scale for 258..260."""
import argparse
from collections import Counter,defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import groupby
from check_chain_range import bound, H, top2

from check_318 import read_csv
from check_chain_caps import record,require

def coefficient(credit,n):
    return (6 if n<=263 else 3) if credit else 0


@cache
def profiles():
    pp=defaultdict(list)
    for a,g,j,w in read_csv('curves_mesh.csv'):
        require(g==0 and j>=0 and w>=0 and w%6==0)
        pp[a].append((j,w))
    require(set(pp)==set(range(42,161)))
    require(all(rows[0]==(0,0) for rows in pp.values()))
    return pp


@cache
def price(a,q,tax):
    return max(Q(100*w-q*j,100)-tax*max(0,j-a) for j,w in profiles()[a])


@cache
def removed(a,q,tax,twice):
    p=Q(q,100)
    cap=Q(twice,2)
    rows=profiles()[a]
    rate=max(Q(w,m) for m,w in rows if m)
    flat=max(w-(p+tax)*m for m,w in rows)+tax*cap
    return min(flat,max(tax,rate-p)*cap)


def loss(n,a,credit):
    delta=2*(n%3==0)
    Z=n*n-3*a*(n-a)-4-delta
    return 12*Z-7*(H(n,18)+215*delta+coefficient(credit,n)*(n-4-delta))


def mixed(a,q,n,hi,credit):
    deficit=max(loss(b,a,credit) for b in range(n-1,hi+1))
    require(deficit>0)
    return deficit*max(Q(100*w-q*j,100*(5*w+174*j)) for j,w in profiles()[a] if j)


def direct(n,a,mins,credit):
    k=n-a
    delta=2*(n%3==0)
    w=9*a+51
    J=87*(n-delta)-630
    Z=n*n-3*a*k-4-delta
    U=k*(a-k+1)
    cap=Q((9*J-8*a*k)*w-1080*a*(a-1),9*(w-120))-U
    require(w>=1000 and U>=0)
    require(all(5*y<=442*j for j,y in profiles()[a]))
    record(mins,'direct',H(n,18)+215*delta+coefficient(credit,n)*(n-4-delta)-Q(16*Z+20*max(0,cap),21),n,a)


# The constants rounded upward here are checked against *every* hull entry.
COSTS=(7404,7422,7439,7453,7474,7491,7507,7524)


def scaled_direct(n,a,mins):
    q=n-2*(n%3==0)
    k=n-a
    w=9*a+21
    J=85*q-620
    slack=Q((9*J-8*a*k)*w-1080*a*(a-1),9*(w-120))-k*(a-k+1)
    require(1200<=w<=1500)
    if a>=156:
        record(mins,'payment',-slack,n,a)
        return
    c=Q(COSTS[a-148],10000)
    require(all(w0-18*j<=c*(w0+4*j) for j,w0 in profiles()[a]))
    require(all(y<=23*j for size in range(42,50) for j,y in profiles()[size]))
    mu=Q(5,3)
    require(7000<=10000*c<=8000 and 3*(1-c)<=mu-c)
    require(Q(4*w-1800,5*(w-120))>=Q(1,3))
    Z=n*(n-1)-3*a*k+q-4
    record(mins,'direct',n*n-210*n+1520+209*(n-q)-c*Z-(mu-c)*slack,n,a)


def main(credit=False,scale=False):
    credit=credit or scale
    start,stop,pivot,xstop=(88,155,148,40) if scale else (90,160,154,42)
    counts,mins=Counter(),{}
    rows=read_csv("bands_scale.csv" if scale else "bands_credit.csv" if credit else "bands_mesh.csv")
    for ref,last in (((259,260),) if scale else ((262,263),(265,266)) if credit else ((268,269),)):
        covers=Counter()
        group=[r for r in rows if r[:2]==(ref,last)]
        for key,chunk in groupby(group,lambda r:r[:7]):
            n,hi,u,v,x0,x1,top=key
            counts['boxes']+=1
            require(33<=x0<=x1<=160 and 42<=top<=160)
            limits={}
            if u==0:
                require(v==0 and top==start-1)
                covers[0,33]+=1
            else:
                require(start<=u<=v<=stop and u*u>9*hi)
                for a in range(u,v+1):
                    limits[a]=0
                    for x in range(x0,x1+1):
                        covers[a,x]+=1
                        for actual in range(n-1,hi+1):
                            require(top>=min(a,x+9,top2(actual,a,scale)),key,actual,a,x)
                            limits[a]=max(limits[a],bound(actual,a,x,scale))
                            counts['residual comparisons']+=1
            edge=0
            for row in chunk:
                _,_,_,_,_,_,_,left,right,q,reserve,tax=row
                require(0<=tax and 1800<=q<=2700 and reserve>=0)
                require(edge==left<right,key)
                edge=right
                counts['rows']+=1
                p=Q(q,100)
                bonus=coefficient(credit,n)*(n-4)
                require((n-1)%3==0 and H(n-1,p)+2*(44+Q(19,2)*p)+coefficient(credit,n)*(n-7)>=H(n,p)+bonus)
                if not u:
                    require(tax==reserve==0)
                for a,cnt in limits.items():
                    if removed(a,q,tax,cnt)>reserve:
                        require(x1<=42 and tax==0 and mixed(a,q,n,hi,credit)<=reserve,key,p,a)
                        counts['mixed reserves']+=1
                    else:
                        counts['regular reserves']+=1
                G=H(n,p)+bonus-reserve
                d=2*n-45-Q(19,2)*p
                record(mins,'demand',G,*row)
                require(d>0)
                c=Q(9*(u-9),u) if u else Q(9)
                shift=9 if u else 0
                l,r=Q(left,1000)-shift,Q(right,1000)-shift
                positive=False
                for a in range(42,top+1):
                    e=price(a,q,tax)
                    if e<=0:continue
                    positive=True
                    j=a-shift
                    f=(a-9)*e
                    require(j>r,row,a)
                    record(mins,'derivative',d*(j-r)**2-f,n,u,v,x0,x1,a,p,tax,r+shift)
                    t=max(l,min(r,G*j/(G+f/c)))
                    val=G*(j-t)**2-f*(n-u-t*t/c)
                    record(mins,'quadratic',val,n,u,v,x0,x1,a,p,tax,t+shift)
                    counts['profile comparisons']+=1
                if not positive:counts['zero rows']+=1
            require(edge>1000*shift and (Q(edge,1000)-shift)**2>=c*(hi-u),key)
        for a in range(pivot,stop+1):
            for x in range(33,xstop+1):
                covers[a,x]+=1
            for actual in range(ref-1,last+1):
                if scale:scaled_direct(actual,a,mins)
                else:direct(actual,a,mins,credit)
                counts['direct tests']+=1
        if scale:
            for actual in range(ref-1,last+1):
                for a in range(156,161):
                    scaled_direct(actual,a,mins)
                    counts['payment tests']+=1
        expect={(a,x) for a in range(start,stop+1) for x in range(33,161)}|{(0,33)}
        require(set(covers)==expect and set(covers.values())=={1})
        print('range',ref-1,last,len(group),'rows',len(covers),'cases')
    require(len(rows)==counts['rows'])
    print('all mesh checks',dict(counts))
    for k,val in mins.items():print('least',k,*val)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    group=parser.add_mutually_exclusive_group()
    group.add_argument('--credit',action='store_true')
    group.add_argument('--scale',action='store_true')
    args=parser.parse_args()
    main(args.credit,args.scale)
