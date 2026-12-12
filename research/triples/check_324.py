"""Exact finite proof of the weighted comparison at 324..329."""
from fractions import Fraction as Q
from itertools import groupby
from collections import defaultdict,Counter
from math import comb
from pathlib import Path
from functools import cache
import csv
from check_324_cap import require,second

ROOT=Path(__file__).resolve().parent


def read_csv(name):
    with (ROOT/name).open(encoding='ascii') as h:
        return [tuple(map(int,row)) for row in list(csv.reader(h))[1:]]


def weights(a,g,mode):
    if mode!=1 or not g:
        return Q(a),Q(a-9)
    if a==55:
        return a+Q(9,10)-11*Q(3,50),a-8-11*(1-Q(47,50)**2)
    return a+Q(9,10),Q(a-8)


@cache
def profiles():
    result=defaultdict(list)
    for a,g,m,w in read_csv('curves324.csv'):
        result[a,g].append((m,w))
    require(set(result)=={(a,0) for a in range(43,131)}|{(a,1) for a in range(55,60)})
    require(all(l[0]==(0,0) for l in result.values()))
    return result


@cache
def values(q):
    return {(a,g):Q(max(100*w-q*m for m,w in lst),100)
            for (a,g),lst in profiles().items()}


def rich(n,p,gain):
    # One expensive ray and its cyclic successor together cost at most
    # (19H-19)/4 + T/2. Remaining rays are cheaper.
    H=4+p/2
    T=(3*H+1)/2
    A=(19*H-19)/4
    B=(9*H-15)/4
    require(A+T/2>=2*B and (7*H+1)/4<=B)
    require(80*H+64+8*(B-T/2)==92*H+32)
    x=Q(82,5)*H+Q(15,2)
    z=max(min((116-p)*m,n-4-(6+p)*m) for m in range(1,n))
    require(92*H+32-4*z>=gain and 10*(x-z/2)>=gain,n,p,gain)
    for l in range(14,27):
        b=comb(l,2)
        require(x*b-z*l-max(0,2*l-8-p)*Q(106*n-784-87*b,10)>=gain,l,p)


def demand(n,p):
    return n*n-80*n+550-(Q(19,2)*n-71)*p


def coverage(rows):
    covered=[]
    for (n,hi,u,v,mode),chunk in groupby(rows,lambda r:r[:5]):
        require(n==325 and hi==329 and mode in (0,1,2))
        if mode:
            require(u==v==0)
            covered.extend((i,mode) for i in range(0,104))
        else:
            require(104<=u<=v<=130)
            covered.extend((i,t) for i in range(u,v+1) for t in (1,2))
        z=0
        for _,_,_,_,_,top,l,r,q,R,gain in chunk:
            p=Q(q,100)
            require(z==l<r and 18<=p<=32 and 0<=gain and 0<=R)
            z=r
            require(demand(324,p)+2*(79+Q(19,2)*p)>=demand(325,p))
            if mode:
                require(top>=103 and R==0)
            else:
                require(top>=max(min(i,second(325,i)) for i in range(u,v+1)))
                require(R>=max(e for (a,g),e in values(q).items() if u<=a<=v))
            if mode==2:
                rich(hi,p,gain)
            else:
                require(gain==0)
        if u:
            require(z>9000 and (z-9000)**2*u>=9000000*(hi-u)*(u-9))
        else:
            require(z*z>=9000000*hi+7290000*(mode==1))
    require(sorted(covered)==[(i,t) for i in range(131) for t in (1,2)])


def main():
    data=read_csv('bands324.csv')
    coverage(data)
    counts=Counter()
    least={i:(10**20,) for i in (0,1,2)}
    slope_min=(10**20,)
    for n,hi,u,v,mode,top,l,r,q,R,gain in data:
        p=Q(q,100)
        G=demand(n,p)-R+gain
        d=2*n-80-Q(19,2)*p
        require(G>0 and d>0)
        adj=Q(81,100) if mode==1 else Q(0)
        shift=9 if u else 0
        c=Q(9*(u-9),u) if u else Q(9)
        lo,up=Q(l,1000)-shift,Q(r,1000)-shift
        for (a,g),value in values(q).items():
            if a>top or value<=0:continue
            x,h=weights(a,g,mode)
            x-=shift
            f=h*value
            slack=d*(x-up)**2-f
            require(x>up and slack>=0,n,u,v,mode,a,g,q,'growth',slack)
            t=max(lo,min(up,G*x/(G+f/c)))
            diff=G*(x-t)**2-f*(n+adj-u-t*t/c)
            require(diff>0,n,u,v,mode,a,g,q,'minimum',diff)
            counts[mode]+=1
            least[mode]=min(least[mode],(diff,u,v,a,g,p,t+shift))
            slope_min=min(slope_min,(slack,mode,u,v,a,g,p,up+shift))
    print('intervals',len(data),'comparisons',sum(counts.values()),dict(counts))
    for i in range(3):
        print('mode',i,'minimum with u,v,size,closed,price,t',*least[i])
    print('derivative minimum with mode,u,v,size,closed,price,t',*slope_min)
    print('intervals 324..329 exact comparisons OK')


if __name__=='__main__':
    main()
