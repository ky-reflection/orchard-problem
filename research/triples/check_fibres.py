"""Intersection calculation at orders 53 and 54, using only fibre sizes."""
from functools import cache
from itertools import product
from fractions import Fraction as Q
from check_nine import weights
from check_294_cap import require


@cache
def bound(n,a,b,c):
    if min(a,b,c)==0:return 0
    if n in (3,53):
        x,y,z=sorted((a,b,c))
        return min(x*y-t*(min(n,x+y-t)-z) for t in range(x+1))
    require(n in (9,27))
    h=n//3
    # Translate the third set at the quotient level to make the target zero.
    return max(sum(bound(h,x[i],y[j],z[(-i-j)%3]) for i,j in product(range(3),repeat=2))
               for x,y,z in product(*(list(weights(3,h,t)) for t in [a,b,c])))


def main():
    require(bound(53,9,9,9)==61)
    parity=[bound(27,x,x,x)+3*bound(27,x,9-x,9-x) for x in range(1,10,2)]
    require(parity==[25,63,61,51,81])
    print('same parity sizes 1,3,5,7,9 give',parity)
    hits=checked=0
    for w in weights(9,3,9):
        s=sum(i*j for i,j in enumerate(w))
        for z in range(9):
            if (s-3*z)%9: continue
            checked+=1
            U=sum(bound(3,w[i],w[j],w[(z-i-j)%9]) for i,j in product(range(9),repeat=2))
            if U<=63:continue
            hits+=1
            q=next((h for h in range(3) if all(w[i]==3 for i in range(h,9,3))),None)
            require(w==(1,)*9 or (q is not None and z%3==0),w,z,U)
    require(hits==12)
    print('quotient of order 9, tests and cases above 63',checked,hits)
    require(9*Q(199,200)**2<=9-Q(2,25))
    require(9*Q(198,200)<=9-Q(2,25))
    print('the weighted nine-member bounds at 53..59 pass')


if __name__=='__main__':
    main()
