"""Optional numerical proposals for the exact six-direction certificate."""
import numpy as np,math,csv
from pathlib import Path
from check_318 import read_csv
from collections import defaultdict
PP=defaultdict(list)
for a,g,m,w in read_csv("curves282.csv"): PP[(a,g)].append((m,w))
def floorJ(n):return 193*n//2-701
def second(n,a):return (floorJ(n)-a*(n-a)-162)//(a-9)
def count(n,a):return ((193*n-1402-2*a*(n-a+36)+612)//9)/2
def perm(a):return .60*a-4.6

V=list(PP)
q=np.arange(1800,7001)
p=q.astype(float)/100
E=np.array([[max(100*w-r*m for m,w in PP[k]) for k in V] for r in q])/100.
T=np.asarray([k[0] for k in V])
S=1000

def generate(N,HIGH,u,v,small,pmin):
    top=max(42,max(min(i,second(N,i)) for i in range(u,v+1))) if u else small
    cap=(T<=top)
    shift=9 if u else 0
    c=9*(u-9)/u if u else 9
    x=T[cap]-shift
    h=T[cap]-9
    def charge(a):
        z=E[:,T==a].max(axis=1)
        if a>=130:
            z=np.minimum(z,max(0,count(N,a))*np.maximum(0,perm(a)-p))
        return z
    reserve=np.ceil(np.max([charge(a) for a in range(u,v+1)],axis=0)-1.e-6) if u else 0*p
    G=N*N-45*N+266-(9.5*N-71)*p-reserve
    D=2*N-45-9.5*p
    force=h[None,:]*E[:,cap]
    tlim=np.min(np.where(force>0,x[None,:]-np.sqrt(force / np.maximum(1.e-12,D[:,None])),1e5),axis=1)
    upper=G[:,None]+force/c
    rad=force*((N-u)*upper-G[:,None]*x[None,:]**2/c)
    at=(G[:,None]*x[None,:])/np.maximum(1e-6,upper)
    half=np.sqrt(np.maximum(rad,0))/np.maximum(1e-6,upper)
    l1=np.where((force>0)&(rad>=-1e-6),at-half,1e5)
    r1=np.where((force>0)&(rad>=-1e-6),at+half,-1e5)
    last=math.ceil((shift+math.sqrt(c*(HIGH-u)))*S)
    lst=[]
    left=0
    while left<last:
        L=left/S-shift
        bounds=np.minimum(np.min(np.where(r1<L-1e-7,1e5,l1),axis=1),tlim)
        good=np.where((G>0)&(p>=pmin)&(p<=(30 if N<384 else 70)),bounds,-1e9)
        j=np.argmax(good)
        right=min(last,math.floor((good[j]-1e-7+shift)*S))
        if right<=left:
            return None
        lst.append((N,HIGH,u,v,int(u==0),top,left,right,int(q[j]),int(reserve[j])))
        left=right
    return lst



def group(N,HIGH,top,cap,pmin):
    small=generate(N,HIGH,0,0,top,pmin)
    if small is None:raise ArithmeticError(('small',N,top))
    score={cap+1:[]}
    for u in range(cap,top,-1):
        opt=[]
        for v in range(u,min(cap,u+15)+1):
            g=generate(N,HIGH,u,v,top,pmin)
            if g is None:break
            if v+1 in score:opt.append(g+score[v+1])
        if not opt:raise ArithmeticError(('big',N,u))
        score[u]=min(opt,key=len)
    print('reference, last, small and large rows',N,HIGH,len(small),len(score[top+1]),flush=True)
    return small+score[top+1]


def main():
    rows=(group(384,480,129,129,26)+group(481,700,129,129,34)
          +group(701,1399,129,129,50))
    rows=read_csv('bands282.csv')+rows
    with Path(__file__).with_name('bands_all.csv').open('w',newline='',encoding='ascii') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow('first,last,largest_lo,largest_hi,small,other_cap,t_lo_1000,t_hi_1000,price_100,reserve'.split(','))
        w.writerows(rows)




if __name__=='__main__':
    main()
