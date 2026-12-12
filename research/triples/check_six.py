"""All six directions at every recognised triple. The numbers are label counts."""
import argparse
from collections import Counter
from functools import cache
from pathlib import Path
import csv
import check_labels as L
from check_four import other,prune

S=L.S
A=165
CHECKS=Counter()
require=L.require
J=(A*(A-3)+6)//20


def rate(a):
    return max(18*S,300*a-2300)


@cache
def cuts(a):
    ks=set(range(9000,min(15000,300*a-1000),250))
    ks.update(293*a-i for i in [3000,2800,2700,2600,2500,2400,2200,2100])
    ks.update(range(14000,300*a,1800))
    return sorted({rate(a)}|{p for p in ks if 9000<=p<rate(a)})


def weight(rows):
    return [(6,i,j,k) for w,i,j,k in rows if w>0]


def cost(rows,p):
    CHECKS['flows']+=1
    total=6*S*len(rows)
    return total-L.allocate(rows,p,total,('six',p))


def model(a,prior):
    # First circle estimates, allowing all lower bounds through a.
    blocks=[weight(L.arc(a,r)) for r in range(3)]
    lines=[(p,max(cost(rows,p) for rows in blocks)) for p in cuts(a)]
    require(lines[-1][1]==0,a,lines[-1])
    cap=[max(prior[j],min((j*j+3)//2,min((p*j+e)//S for p,e in lines)))
         for j in range(J+1)]
    for name,raw in other(a,False):
        CHECKS['other']+=1
        rows=weight(raw)
        if len(rows)<=3:continue
        require(cost(rows,rate(a))==0,a,name)
        bound=[min(6*len(rows),(j*j+3)//2,rate(a)*j//S)
               for j in range(J+1)]
        todo=set(p for p,_ in lines)
        while todo:
            bad=[j for j in range(1,J+1) if bound[j]>max(cap[j],18*j)]
            if not bad:break
            j=bad[len(bad)//2]
            _,p=min((d+p*j,p) for p,d in lines if p in todo)
            e=cost(rows,p)
            todo.remove(p)
            bound=[min(x,(p*j+e)//S) for j,x in enumerate(bound)]
        for j,x in enumerate(bound):
            if x>max(cap[j],18*j):
                cap[j]=x
                CHECKS['exceptions']+=1
    return cap


def cycles(n):
    result = Counter()
    def ext(u,k):
        v=min(u,n-u)
        return min(v,k)*(2*k+1-min(v,k))
    for s in range(1,n+1):
        for w in range(s+1):
            t=s-w
            z=max(s*s-u*u-(t-u)**2-7*w+min((n-s)*s,6*(n-s))-ext(u,3)-ext(t-u,3) for u in range(t//2+1))
            z1=s*s-(t*t+1)//2-w-w*max(0,s+6-n)-max(0,ext(w,3)-w*(n-s))
            c=min(z,z1)
            for r in range(1,n+1):
                b=r*(n-7) if n%2 else min(r*(n-6),r*(n-8)+n)
                m=r+s+w
                result[m]=max(result[m],3*min(c,b))
    return result

def combine(a,cap,cyclic):
    aa=a*a-3*a+6
    diag=min(aa-54,(a-3)*aa//(a-1))
    h=diag//20
    require(h<=J)
    val=[0]
    prev=0
    used=[]
    for j in range(1,h+1):
        prev=max(prev,cyclic[j])
        x=6*(max(prev,cap[j])//6)
        if x>18*j:used.append((j,x))
        val.append(max([val[-1]]+[w+val[j-i] for i,w in used]))
    return [min(w,diag-2*m)//6*6 for m,w in enumerate(val)]


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,default=Path(__file__).with_name('curves282.csv'))
    path=parser.parse_args().output
    data=[]
    prior=[0]*(J+1)
    cyclic=Counter()
    for a in range(13,A+1):
        if a>=24 and a%2==0:cyclic|=cycles(a//2)
        prior=model(a,prior)
        require(all(x*S<=max(rate(a),18*S)*i for i,x in cyclic.items()),'cycle',a)
        v=combine(a,prior,cyclic)
        if a<42:
            require(max(w-18*j for j,w in enumerate(v))==0,a)
        else:
            data.extend((a,0,m,w) for m,w in prune(v))
        if a%10==0:print('through',a,dict(CHECKS),flush=True)
    with path.open('w',newline='',encoding='ascii') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(['size','closed','occurrences','directions'])
        w.writerows(data)
    print('six-direction profiles',len(data),'records',dict(CHECKS))


if __name__=='__main__':
    main()
