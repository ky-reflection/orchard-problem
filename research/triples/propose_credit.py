"""Optional search for rational certificate rows. Only the integer checkers are authoritative."""
from collections import defaultdict
from functools import cache
import math
import csv
from pathlib import Path
import numpy as np
from check_318 import read_csv

PP=defaultdict(list)
for a,g,m,w in read_csv("curves_mesh.csv"):
    PP[a].append((m,w))


def budget(n):
    b=n-2*(n%3==0)
    return 191*b-1394 if n<=260 else 193*b-1402


def second(n,a):
    return (budget(n)//2-a*(n-a)-162)//(a-9)


# Nonnegative prices for additional paths at the same pivot and on the same cubic.
upl=np.asarray([0,1,3,14])
q0=np.arange(1800,2691,5)
q=np.tile(q0,len(upl))
tax=np.repeat(upl,len(q0))
p=q.astype(float)/100
T=np.asarray(sorted(PP))
E=np.asarray([np.maximum.reduce([w-p*m-tax*max(0,m-a) for m,w in PP[a]]) for a in T]).T


@cache
def limits(a,x,N,HIGH):
    def calc(n):
        k=n-a
        phi=9*(k//x)+min(9,k%x)
        b=0 if x==33 else x
        mixed=max(0,a*k-k*(k-1))
        f=max(a*phi,(a-9)*b+9*phi,mixed+(a*k-mixed+x-9)//(x-8))
        return (budget(n)-2*a*k-2*f)//9
    return max(calc(n) for n in range(N-1,HIGH+1))


@cache
def charge(a,twice):
    lim=twice/2
    z=np.maximum.reduce([w-(p+tax)*m for m,w in PP[a]])+tax*lim
    rate=max(w/m for m,w in PP[a] if m)
    return np.minimum(z,lim*np.maximum(tax,rate-p))


@cache
def cost(a,l,r,N,HIGH):
    regular=charge(a,max(0,max(limits(a,x,N,HIGH) for x in range(l,r+1))))
    if r>42:
        return regular
    def value(n):
        delta=2*(n%3==0)
        Z=n*n-3*a*(n-a)-4-delta
        H=n*n-213*n+1532+212*delta+3*(n-4-delta)*(n<264)
        return 12*Z-7*H
    loss=max(value(n) for n in range(N-1,HIGH+1))
    mix=loss*np.maximum.reduce([(w-p*m)/(5*w+174*m) for m,w in PP[a] if m])
    return np.where(tax==0,np.minimum(regular,mix),regular)


def generate(N,HIGH,u,v,lx,rx):
    top=min(v,rx+9,max(second(n,a) for n in range(N-1,HIGH+1) for a in range(u,v+1))) if u else (87 if N==259 else 89)
    top=max(42,top)
    cap=(T<=top)
    shift=9 if u else 0
    c=9*(u-9)/u if u else 9
    x=T[cap]-shift
    h=T[cap]-9
    reserve=np.ceil(np.maximum.reduce([cost(a,lx,rx,N,HIGH) for a in range(u,v+1)])-1.e-6) if u else 0*p
    G=N*N-42*N+254-(9.5*N-71)*p-reserve+3*(N-4)*(N<264)
    D=2*N-45-9.5*p
    force=h[None,:]*E[:,cap]
    tlim=np.min(np.where(force>0,x[None,:]-np.sqrt(force / D[:,None]),1e5),axis=1)
    upper=G[:,None]+force/c
    rad=force*((N-u)*upper-G[:,None]*x[None,:]**2/c)
    at=(G[:,None]*x[None,:])/np.maximum(1e-6,upper)
    half=np.sqrt(np.maximum(rad,0))/np.maximum(1e-6,upper)
    l1=np.where((force>0)&(rad>=-1e-6),at-half,1e5)
    r1=np.where((force>0)&(rad>=-1e-6),at+half,-1e5)
    last=math.ceil((shift+math.sqrt(c*(HIGH-u)))*1000)
    rows=[]
    left=0
    while left<last:
        L=left/1000-shift
        bounds=np.minimum(np.min(np.where(r1<L-1e-7,1e5,l1),axis=1),tlim)
        good=np.where((G>0)&((tax==0) if not u else True),bounds,-1e9)
        j=np.argmax(good)
        right=min(last,math.floor((good[j]-1e-7+shift)*1000))
        if right<=left:
            return None
        rows.append((N,HIGH,u,v,lx,rx,top,left,right,int(q[j]),int(reserve[j]),int(tax[j])))
        left=right
    return rows

def boxes(N,H):
    @cache
    def guess(u,v,l,r):
        return generate(N,H,u,v,l,r)

    def part(u,v,l,r):
        z=guess(u,v,l,r)
        if z:return [z]
        if l==r and u==v:
            raise RuntimeError((N,H,u,l))
        U=next((i for i in range(v,u-1,-1) if guess(u,i,l,r)),u-1)
        if U>=u:
            return [guess(u,U,l,r)]+part(U+1,v,l,r)
        R=next((i for i in range(r,l-1,-1) if guess(u,v,l,i)),l-1)
        if R>=l:
            return [guess(u,v,l,R)]+part(u,v,R+1,r)
        if v>u and (v-u>=5 or r-l<4):
            m=(u+v)//2
            return part(u,m,l,r)+part(m+1,v,l,r)
        m=(l+r)//2
        return part(u,v,l,m)+part(u,v,m+1,r)

    ans=[guess(0,0,33,160)]
    ans+=part(88,147,33,40)+part(88,155,41,160) if N==259 else part(90,153,33,42)+part(90,160,43,160)
    print('frame',N,H,len(ans),sum(map(len,ans)),guess.cache_info(),flush=True)
    guess.cache_clear()
    cost.cache_clear()
    return ans


def main():
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--scale',action='store_true')
    scaled=parser.parse_args().scale
    frames=((259,260),) if scaled else ((262,263),(265,266))
    rows=[row for frame in frames for box in boxes(*frame) for row in box]
    path=Path(__file__).with_name('bands_scale.csv' if scaled else 'bands_credit.csv')
    with path.open('w',newline='',encoding='ascii') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow("ref last largest_lo largest_hi x_lo x_hi other_cap t_lo_1000 t_hi_1000 price_100 reserve repeat".split())
        w.writerows(rows)
    print('total rows',len(rows))


if __name__=='__main__':
    main()
