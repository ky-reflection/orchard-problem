"""Propose scalar intervals by the roots of quadratics. Verify separately in integers."""
from check_318 import profiles, weights, second
import numpy as np
import math,csv
from pathlib import Path
N,HIGH=319,323
PP=profiles()
V=list(PP)
q=np.arange(1800,2851)
p=q.astype(float)/100
E=np.array([[max(100*w-r*m for m,w in PP[k]) for k in V] for r in q])/100.
T=np.asarray([k[0] for k in V])
S=1000

def generate(u,v,mode,show=False):
    top=max(min(i,second(N,i)) for i in range(u,v+1)) if u else 103
    cap=(T<=top)
    eta=.81 if mode==1 else 0
    shift=9 if u else 0
    c=9*(u-9)/u if u else 9
    x,h=np.array([list(map(float,weights(*k,mode))) for k in V]).T[:,cap]
    x-=shift
    rich=0*p
    if mode==2:
        H=4+p/2
        z=np.max([np.minimum((116-p)*j,HIGH-4-(6+p)*j) for j in range(1,17)],axis=0)
        rich=np.floor(92*H+32-4*z-1e-5)
    reserve=np.ceil(np.max(E[:,(T>=u)&(T<=v)],axis=1)-1.e-6) if u else 0*p
    G=N*N-82*N+558-(9.5*N-71)*p-reserve+rich
    D=2*N-82-9.5*p
    force=h[None,:]*E[:,cap]
    tlim=np.min(np.where(force>0,x[None,:]-np.sqrt(force / D[:,None]),1e5),axis=1)
    upper=G[:,None]+force/c
    rad=force*((N-u+eta)*upper-G[:,None]*x[None,:]**2/c)
    at=(G[:,None]*x[None,:])/np.maximum(1e-6,upper)
    half=np.sqrt(np.maximum(rad,0))/np.maximum(1e-6,upper)
    l1=np.where((force>0)&(rad>=-1e-6),at-half,1e5)
    r1=np.where((force>0)&(rad>=-1e-6),at+half,-1e5)
    last=math.ceil((shift+math.sqrt(c*(HIGH-u+eta)))*S)
    lst=[]
    left=0
    while left<last:
        L=left/S-shift
        bounds=np.minimum(np.min(np.where(r1<L-1e-7,1e5,l1),axis=1),tlim)
        good=np.where((G>0)&(rich>=0),bounds,-1e9)
        j=np.argmax(good)
        right=min(last,math.floor((good[j]-1e-7+shift)*S))
        if right<=left:
            if show:print('stuck',u,v,mode,top,left,q[j],right)
            return None
        lst.append((N,HIGH,u,v,mode,top,left,right,int(q[j]),int(reserve[j]),int(rich[j])))
        left=right
    return lst

def main():
    rows=[]
    for m in [1,2]:
        group=generate(0,0,m,True)
        if not group:return
        print(m,len(group))
        rows.extend(group)
    score={133:[]}
    for u in range(132,103,-1):
        opt=[]
        for v in range(u,min(132,u+9)+1):
            group=generate(u,v,0,True) if u==v else generate(u,v,0)
            if group is None:break
            if v+1 in score:opt.append(group+score[v+1])
        if not opt:return
        score[u]=min(opt,key=len)
    rows.extend(score[104])
    print('total intervals',len(rows))
    with Path(__file__).with_name('bands318.csv').open('w',newline='',encoding='ascii') as f:
        z=csv.writer(f,lineterminator='\n')
        z.writerow('first,last,largest_lo,largest_hi,mode,other_cap,t_lo_1000,t_hi_1000,price_100,reserve,gain'.split(','))
        z.writerows(rows)

if __name__=='__main__':main()
