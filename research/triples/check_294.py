"""Exact finite proof of the weighted comparison at 294..317."""
from fractions import Fraction as Q
from itertools import groupby
from collections import defaultdict,Counter
from math import comb
from pathlib import Path
from functools import cache
import csv
from check_294_cap import require,second

ROOT=Path(__file__).resolve().parent


def read_csv(name):
    with (ROOT/name).open(encoding='ascii') as h:
        return [tuple(map(int,row)) for row in list(csv.reader(h))[1:]]


def weights(a,g,mode):
    if mode!=1 or not g: return Q(a),Q(a-9)
    if a==54:
        return a+Q(2,5)-Q(36,200),a-9+Q(2,25)-Q(18*399+9*796,40000)
    if a==55:
        return a+Q(2,5)-Q(11,200),a-9+Q(2,25)-Q(11*399,40000)
    return a+Q(2,5),a-9+Q(2,25)


@cache
def profiles():
    result=defaultdict(list)
    for a,g,m,w in read_csv('curves294.csv'):
        result[a,g].append((m,w))
    require(set(result)=={(a,0) for a in range(43,133)}|{(a,1) for a in range(53,60)})
    require(all(l[0]==(0,0) for l in result.values()))
    return result


@cache
def values(q):
    return {(a,g):Q(max(100*w-q*m for m,w in lst),100)
            for (a,g),lst in profiles().items()}


def demand(n,p):
    return n*n-70*n+438-(Q(19,2)*n-71)*p


def coverage(rows):
    covered=[]
    for (n,hi,u,v,mode),chunk in groupby(rows,lambda r:r[:5]):
        require((n,hi) in ((295,303),(304,317)) and mode in ((0,1,2) if n==295 else (0,3)))
        if mode:
            require(u==v==0)
            covered.extend((n,i,k) for i in range(0,99) for k in ((1,2) if mode==3 else (mode,)))
        else:
            require(99<=u<=v<=127)
            covered.extend((n,i,k) for i in range(u,v+1) for k in (1,2))
        z=0
        for _,_,_,_,_,top,l,r,q,R,lam in chunk:
            p=Q(q,100)
            require(z==l<r and 18<=p<=32 and 0<=lam and 0<=R)
            z=r
            require(demand(294,p)+2*(67+Q(19,2)*p)>=demand(295,p))
            if mode:
                require(top==98 and R==0)
                if lam:
                    # r sizes 72..98, pairwise overlap at most nine.
                    require(7*72>hi+9*comb(7,2))
                    for j in range(7):
                        require(min(j*27,hi+9*comb(j,2)-71*j)<=81)
            else:
                require(lam==0)
                require(top>=max(min(i,second(n,i)) for i in range(u,v+1)))
                require(R>=max(e for (a,g),e in values(q).items() if u<=a<=v))
        if u:
            require(z>9000 and (z-9000)**2*u>=9000000*(hi-u)*(u-9))
        else:
            require(z*z>=9000000*(hi+2*(mode==1)))
    require(sorted(covered)==[(n,i,k) for n in (295,304) for i in range(128) for k in (1,2)])


def main():
    data=read_csv('bands294.csv')
    coverage(data)
    counts=Counter()
    least={i:(10**20,) for i in range(4)}
    slope_min=(10**20,)
    for n,hi,u,v,mode,top,l,r,q,R,lam in data:
        p=Q(q,100)
        G=demand(n,p)-R-81*lam+140*(mode==2)
        d=2*n-70-Q(19,2)*p
        require(G>0 and d>0)
        shift=9 if u else 0
        c=Q(9*(u-9),u) if u else Q(9)
        lo,up=Q(l,1000)-shift,Q(r,1000)-shift
        for (a,g),value in values(q).items():
            value-=lam*max(0,a-71)
            if a>top or value<=0:continue
            x,h=weights(a,g,mode)
            x-=shift
            f=h*value
            slack=d*(x-up)**2-f
            require(x>up and slack>=0,n,u,v,mode,a,g,q,'growth',slack)
            t=max(lo,min(up,G*x/(G+f/c)))
            diff=G*(x-t)**2-f*(n-u+2*(mode==1)-t*t/c)
            require(diff>0,n,u,v,mode,a,g,q,'minimum',diff)
            counts[n,mode]+=1
            least[mode]=min(least[mode],(diff,n,u,v,a,g,p,t+shift))
            slope_min=min(slope_min,(slack,n,mode,u,v,a,g,p,up+shift))
    print('intervals',len(data),'comparisons',sum(counts.values()),dict(counts))
    for i in range(4):
        print('mode',i,'minimum with n,u,v,size,closed,price,t',*least[i])
    print('derivative minimum with n,mode,u,v,size,closed,price,t',*slope_min)
    print('intervals 294..317 exact comparisons OK')


if __name__=='__main__':
    main()
