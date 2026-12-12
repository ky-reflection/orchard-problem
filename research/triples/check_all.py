"""Rational certificate for the six-direction comparison."""
from fractions import Fraction as Q
from itertools import groupby
from collections import Counter,defaultdict
from functools import cache

from check_components import require,second,GROUPS
from check_318 import read_csv


@cache
def profiles():
    data=defaultdict(list)
    for a,g,m,w in read_csv('curves282.csv'):
        require(g==0 and m>=0 and w>=0)
        data[a,g].append((m,w))
    require(set(data)=={(a,0) for a in range(42,166)})
    require(all(v[0]==(0,0) for v in data.values()))
    return data


@cache
def values(q):
    return {k:Q(max(100*w-q*m for m,w in lst),100) for k,lst in profiles().items()}


def reserve(n,a,q):
    e=values(q)[a,0]
    if a<130:return e
    return min(e,max(0,Q(60*a-460-q,100))*max(0,Q((193*n-1402-2*a*(n-a+36)+612)//9,2)))


def demand(n,p):
    return n*n-45*n+266-(Q(19,2)*n-71)*p


def coverage(rows):
    covered=[]
    params={(n,hi):(low,cap,p) for n,hi,low,cap,p in GROUPS}
    for (n,hi,u,v,small),chunk in groupby(rows,lambda r:r[:5]):
        cutoff,cap,pmin=params[n,hi]
        require(small in (0,1))
        if small:
            require(u==v==0)
            covered.extend((n,i) for i in range(0,cutoff+1))
        else:
            require(cutoff<u<=v<=cap)
            covered.extend((n,i) for i in range(u,v+1))
        z=0
        for _,_,_,_,_,top,l,r,q,R in chunk:
            p=Q(q,100)
            require(z==l<r and pmin<=p<=(30 if n<384 else 70) and 0<=R)
            z=r
            require(demand(282,p)+2*(44+Q(19,2)*p)>=demand(283,p))
            if small:
                require(top==cutoff and R==0)
            else:
                require(top>=max(min(i,second(n,i)) for i in range(u,v+1)))
                require(R>=max(reserve(n,i,q) for i in range(u,v+1)))
        if u:
            require(z>9000 and (z-9000)**2*u>=9000000*(hi-u)*(u-9))
        else:
            require(z*z>=9000000*hi)
    require(sorted(covered)==[(n,i) for n,_,_,cap,_ in GROUPS for i in range(cap+1)])


def main():
    data=read_csv('bands_all.csv')
    coverage(data)
    counts=Counter()
    least={i:(10**20,) for i in (0,1)}
    slope_min=(10**20,)
    for n,hi,u,v,small,top,l,r,q,R in data:
        p=Q(q,100)
        G=demand(n,p)-R
        d=2*n-45-Q(19,2)*p
        require(G>0 and d>0)
        shift=9 if u else 0
        c=Q(9*(u-9),u) if u else Q(9)
        lo,up=Q(l,1000)-shift,Q(r,1000)-shift
        for (a,g),value in values(q).items():
            if a>top or value<=0:continue
            x=a-shift
            f=(a-9)*value
            slack=d*(x-up)**2-f
            require(x>up and slack>=0,n,u,v,small,a,g,q,'growth',slack)
            t=max(lo,min(up,G*x/(G+f/c)))
            diff=G*(x-t)**2-f*(n-u-t*t/c)
            require(diff>0,n,u,v,small,a,g,q,'minimum',diff)
            counts[n,small]+=1
            least[small]=min(least[small],(diff,n,u,v,a,g,p,t+shift))
            slope_min=min(slope_min,(slack,n,small,u,v,a,g,p,up+shift))
    print('intervals',len(data),'comparisons',sum(counts.values()),dict(counts))
    for i in range(2):
        print('small',i,'minimum with n,u,v,size,closed,price,t',*least[i])
    print('derivative minimum with n,small,u,v,size,closed,price,t',*slope_min)
    print('intervals 282..1399 exact comparisons OK')


if __name__=='__main__':
    main()
