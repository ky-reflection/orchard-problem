"""Rational certificate of the 330..383 scalar comparisons."""
import csv
from fractions import Fraction as Q
from pathlib import Path
from itertools import groupby
from check_near import second, require


def residual(a,p):
    k=Q(293*a-3350,500)
    if k<=p:
        return Q(0)
    A=a*a-3*a-48
    if not 49<=a<=74:
        return A*(k-p)/(k+6)
    L=Q(114 if a<55 else 117 if a<=65 else 120,100)*a
    h=Q(5,2) if a<55 else Q(3)
    m=(A-h*L)/(k+6-h)
    require(m>=L)
    return max((k-p)*L,(k-p-h)*m+h*L)


def demand(n,p):
    return n*n-80*n+550-(Q(19,2)*n-71)*p


def bands():
    with Path(__file__).with_name('bands330.csv').open(encoding='ascii') as f:
        rows=list(csv.reader(f))
    return [tuple(map(int,r)) for r in rows[1:]]


def verify_coverage(data):
    require(Q(293*42-3350,500)<=18)
    last=330
    for (n,hi),block in groupby(data,lambda r:r[:2]):
        require(last+1==n<=hi)
        last=hi
        prev=0
        for (u,v),part in groupby(block,lambda r:r[2:4]):
            require((u==v==0 and prev==0) or (u==prev+1 and 109<=u<=v<=135))
            prev=v if u else 108
            x=0
            for _,_,_,_,l,r,q,top,R in part:
                require(l==x<r)
                x=r
                p=Q(q,20)
                lo=18 if hi<=350 else 19 if hi<=360 else 20 if hi<=370 else 21
                require(lo<=p<=32 and R>=0)
                if n==331:
                    require(demand(330,p)+2*(79+Q(19,2)*p)>=demand(331,p))
                if u:
                    require(top>=max(second(n,j) for j in range(u,v+1)))
                    require(R>=max(residual(j,p) for j in range(u,v+1)))
                else:
                    require(top>=108 and R==0)
            if u:
                require(x>900 and (x-900)**2*u>=90000*(hi-u)*(u-9))
            else:
                require(x*x>=90000*hi)
        require(prev==135)
    require(last==383)


def main():
    data=bands()
    verify_coverage(data)
    count=0
    minimum=(10**15,)
    S=(10**15,)
    for n,hi,u,v,l,r,q,top,R in data:
        p=Q(q,20)
        G=demand(n,p)-R
        d=2*n-80-Q(19,2)*p
        require(G>0 and d>0)
        shift=9 if u else 0
        c=Q(9*(u-9),u) if u else Q(9)
        lo,up=Q(l,100)-shift,Q(r,100)-shift
        for a in range(43,top+1):
            f=(a-9)*residual(a,p)
            if not f:
                continue
            b=a-shift
            slope=d*(b-up)**2-f
            require(up<b and slope>=0,n,u,v,a,l,r,q,'slope')
            t=max(lo,min(up,G*b/(G+f/c)))
            gap=G*(b-t)**2-f*(n-u-t*t/c)
            require(gap>0,n,u,v,a,l,r,q,t,gap)
            minimum=min(minimum,(gap,n,u,v,a,p,t+shift))
            S=min(S,(slope,n,u,v,a,p,up+shift))
            count+=1
    print('bands',len(data),'positive residual comparisons',count)
    print('minimum polynomial with n,u,v,a,p,t',*minimum)
    print('minimum derivative slack with n,u,v,a,p,t',*S)
    print('intervals 330..383 exact comparisons OK')


if __name__=='__main__':
    main()
