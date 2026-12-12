"""Optional floating-point proposal of rows for check_294.py."""
from check_294_cap import second
from check_294 import profiles,weights
import numpy as np
import math,csv
from pathlib import Path

PP=profiles()
V=list(PP)
q=np.r_[np.arange(1800,2851),np.full(81,1800)]
p=q.astype(float)/100
E=np.array([[max(100*w-r*m for m,w in PP[k]) for k in V] for r in q])/100.
T=np.asarray([k[0] for k in V])
S=1000

def generate(N,HIGH,u,v,mode=0):
    top=max(min(i,second(N,i)) for i in range(u,v+1)) if u else 98
    cap=(T<=top)
    shift=9 if u else 0
    c=9*(u-9)/u if u else 9
    x,h=np.array([list(map(float,weights(*k,mode))) for k in V]).T[:,cap]
    x-=shift
    add=2 if mode==1 else 0
    reserve=np.ceil(np.max(E[:,(T>=u)&(T<=v)],axis=1)-1.e-6) if u else 0*p
    lam=np.r_[np.zeros(len(p)-81),np.arange(81)] if not u and HIGH<=311 else p*0
    G=N*N-70*N+438-(9.5*N-71)*p-reserve-lam*81+140*(mode==2)
    D=2*N-70-9.5*p
    force=h[None,:]*np.maximum(E[:,cap]-lam[:,None]*np.maximum(T[None,cap]-71,0),0)
    tlim=np.min(np.where(force>0,x[None,:]-np.sqrt(force / D[:,None]),1e5),axis=1)
    upper=G[:,None]+force/c
    rad=force*((N-u+add)*upper-G[:,None]*x[None,:]**2/c)
    at=(G[:,None]*x[None,:])/np.maximum(1e-6,upper)
    half=np.sqrt(np.maximum(rad,0))/np.maximum(1e-6,upper)
    l1=np.where((force>0)&(rad>=-1e-6),at-half,1e5)
    r1=np.where((force>0)&(rad>=-1e-6),at+half,-1e5)
    last=math.ceil((shift+math.sqrt(c*(HIGH-u+add)))*S)
    lst=[]
    left=0
    while left<last:
        L=left/S-shift
        bounds=np.minimum(np.min(np.where(r1<L-1e-7,1e5,l1),axis=1),tlim)
        good=np.where(G>0,bounds,-1e9)
        j=np.argmax(good)
        right=min(last,math.floor((good[j]-1e-7+shift)*S))
        if right<=left:
            if u==v:print('stuck',N,u,v,mode,left)
            return None
        lst.append((N,HIGH,u,v,mode,top,left,right,int(q[j]),int(reserve[j]),int(lam[j])))
        left=right
    return lst


def group(N,HIGH):
    small=generate(N,HIGH,0,0,1)+generate(N,HIGH,0,0,2) if HIGH<=303 else generate(N,HIGH,0,0,3)
    score={128:[]}
    for u in range(127,98,-1):
        opt=[]
        for v in range(u,min(127,u+10)+1):
            g=generate(N,HIGH,u,v)
            if g is None:break
            if v+1 in score:opt.append(g+score[v+1])
        score[u]=min(opt,key=len)
    print('reference, last, small and large rows',N,HIGH,len(small),len(score[99]))
    return small+score[99]


def main():
    rows=group(295,303)+group(304,317)
    with Path(__file__).with_name('bands294.csv').open('w',newline='',encoding='ascii') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow('first,last,largest_lo,largest_hi,mode,other_cap,t_lo_1000,t_hi_1000,price_100,reserve,levy'.split(','))
        w.writerows(rows)


if __name__=='__main__':
    main()
