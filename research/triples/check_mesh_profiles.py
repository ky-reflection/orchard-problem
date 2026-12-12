"""Chain profiles with a loss from a near-complete grid on the smooth cubic."""
import argparse
from collections import Counter
from pathlib import Path
import csv
from check_six import CHECKS, J, S, cycles, model, rate, require

A = 160
DEFAULT = Path(__file__).with_name('curves_mesh.csv')

def loss(a):
    if a < 42:
        return 0
    return min(r*(a-r-12)+max(0,4*a-30-36*r-2*r*(r-1)) for r in range(9))


def combine(a,cap,cyclic):
    diag=a*a-3*a+6-loss(a)
    h=diag//22
    require(h<=J)
    val=[0]
    prev=0
    used=[]
    for j in range(1,h+1):
        prev=max(prev,cyclic[j])
        x=6*(max(prev,cap[j])//6)
        if x>18*j:used.append((j,x))
        val.append(max([val[-1]]+[w+val[j-i] for i,w in used]))
    return [min(w,diag-4*m)//6*6 for m,w in enumerate(val)]


def segments(a,values):
    # The residual charge changes slope at j=a. Keep a separate upper
    # hull on each side, including both endpoints of each nonempty hull.
    for left,right in ((0,min(a+1,len(values))), (a+1,len(values))):
        hull=[]
        for j in range(left,right):
            w=values[j]
            if j and w<=18*j:
                continue
            while len(hull)>1:
                (r,u),(s,v)=hull[-2:]
                if (v-u)*(j-s)>(w-v)*(s-r):
                    break
                hull.pop()
            hull.append((j,w))
        for (r,u),(s,v) in zip(hull,hull[1:]):
            for j in range(r+1,s):
                require(values[j]<=18*j or (values[j]-u)*(s-r)<=(v-u)*(j-r))
        yield from hull


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,default=DEFAULT)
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
            data.extend((a,0,m,w) for m,w in segments(a,v))
        if a%10==0:print('through',a,dict(CHECKS),flush=True)
    with path.open('w',newline='',encoding='ascii') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(['size','closed','occurrences','directions'])
        w.writerows(data)
    print('mesh profiles',len(data),'records',dict(CHECKS))


if __name__=='__main__':
    main()
