"""Exact rational verification of all parameter boxes below 282."""
from collections import Counter,defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import groupby
from math import comb

from check_318 import read_csv
from check_chain_caps import record,require

FRAMES=((271,272),(274,275),(277,281))


def H(n,p):
    return n*n-45*n+266-(Q(19*n,2)-71)*p


@cache
def profiles():
    pp=defaultdict(list)
    for a,g,j,w in read_csv('curves_chains.csv'):
        require(g==0 and j>=0 and w>=0 and w%6==0)
        pp[a].append((j,w))
    require(set(pp)==set(range(42,161)))
    require(all(rows[0]==(0,0) for rows in pp.values()))
    return pp


def bound(n,a,x,scaled=False):
    # Twice the mean count of the main strips and all extra paths.
    k=n-a
    phi=9*(k//x)+min(9,k%x)
    hit=0 if x==33 else x
    mixed=max(0,a*k-k*(k-1))
    f=max(a*phi,(a-9)*hit+9*phi,mixed+(a*k-mixed+x-9)//(x-8))
    require(phi<=54 and k<=191 and 4*phi<=400 and a*phi<=75*comb(17,2))
    require(k<=(x-8)*phi and x>=33)
    d=2*(n%3==0)
    budget=(191*(n-d)-1394 if scaled else 193*(n-d)-1402)
    return (budget-2*a*k-2*f)//9


def top2(n,a,scaled=False):
    d=2*(n%3==0)
    budget=(191*(n-d)//2-697 if scaled else 193*(n-d)//2-701)
    return (budget-a*(n-a)-162)//(a-9)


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


def main():
    counts,mins=Counter(),{}
    rows=read_csv("bands_chains.csv")
    for ref,last in FRAMES:
        covers=Counter()
        group=[r for r in rows if r[:2]==(ref,last)]
        for key,chunk in groupby(group,lambda r:r[:7]):
            n,hi,u,v,x0,x1,top=key
            counts['boxes']+=1
            require(33<=x0<=x1<=160 and 42<=top<=160)
            limits={}
            if u==0:
                require(v==0 and top==89)
                covers[0,33]+=1
            else:
                require(90<=u<=v<=160 and u*u>9*hi)
                for a in range(u,v+1):
                    limits[a]=0
                    for x in range(x0,x1+1):
                        covers[a,x]+=1
                        for actual in range(n-1,hi+1):
                            require(top>=min(a,x+9,top2(actual,a)),key,actual,a,x)
                            limits[a]=max(limits[a],bound(actual,a,x))
                            counts['residual comparisons']+=1
            edge=0
            for row in chunk:
                _,_,_,_,_,_,_,left,right,q,reserve,tax=row
                require(0<=tax and 1800<=q<=2700 and reserve>=0)
                require(edge==left<right,key)
                edge=right
                counts['rows']+=1
                p=Q(q,100)
                require((n-1)%3==0 and H(n-1,p)+2*(44+Q(19,2)*p)>=H(n,p))
                if not u:
                    require(tax==reserve==0)
                for a,cnt in limits.items():
                    require(removed(a,q,tax,cnt)<=reserve,key,p,tax,a,cnt)
                G=H(n,p)-reserve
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
        expect={(a,x) for a in range(90,161) for x in range(33,161)}|{(0,33)}
        require(set(covers)==expect and set(covers.values())=={1})
        print('range',ref-1,last,len(group),'rows',len(covers),'cases')
    require(len(rows)==counts['rows'])
    print('all chain checks',dict(counts))
    for k,val in mins.items():print('least',k,*val)


if __name__=='__main__':
    main()
