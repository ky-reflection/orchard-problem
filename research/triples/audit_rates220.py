"""Reverse flows and separate model construction for the large-size linear price."""
from audit_282 import CHECKS, arc, cycles, split, require
from audit_range import cost


def main():
    for a in range(220,165,-1):
        target=300*a-2300
        for rows in arc(a):
            require(cost(rows,target)==0,'circle',a)
        for raw in split(a):
            rows=[(6,i,j,k) for w,i,j,k in raw if w]
            require(cost(rows,target)==0,'model',a)
        if a%2==0:
            require(all(500*w<=target*j for j,w in cycles(a//2).items()),a)
            CHECKS['two cycles']+=1
        if a%10==0:
            print('down to',a,dict(CHECKS),flush=True)
    print('rates 166 through 220',dict(CHECKS))


if __name__=='__main__':
    main()
