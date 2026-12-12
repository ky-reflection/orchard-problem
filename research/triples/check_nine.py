"""Projection inequalities for intersections of two complete cyclic grids.
Only residue class *counts* in quotient groups of order <=7 are used.
No realization, collinearity pattern, arrangement or cyclic order is sought.
"""
from functools import cache
from itertools import product
from check_324_cap import require


@cache
def bound(p,a,b,c):
    if min(a,b,c)==0:
        return 0
    if p in (2,11,19,29,59):
        x,y,z=sorted((a,b,c))
        return min(x*y-t*(min(p,x+y-t)-z) for t in range(x+1))
    # Split into two fibres in the cyclic kernels of orders eight and four.
    require(p in (4,8))
    h=p//2
    def part(x):
        for i in range(max(0,x-h),min(h,x)+1):
            yield i,x-i
    return max(sum(bound(h,A[i],B[j],C[(i+j)%2]) for i,j in product(range(2),repeat=2))
               for A,B,C in product(part(a),part(b),part(c)))


def weights(d,h,m):
    if d==1:
        if m<=h:
            yield (m,)
        return
    for i in range(min(m,h)+1):
        for tail in weights(d-1,h,m-i):
            yield (i,)+tail


def projection(d,h):
    best=0
    n=0
    for w in weights(d,h,9):
        for z in range(d):
            if (sum(i*j for i,j in enumerate(w))-3*z)%d:
                continue
            n+=1
            b=sum(bound(h,w[i],w[j],w[(z-i-j)%d]) for i,j in product(range(d),repeat=2))
            if b>61:
                require((d==5 and max(w)==9 and b<=67 and (3*w.index(9)-z)%d==0)
                        or (d==3 and w==(3,3,3) and b==63),d,h,w,z,b)
            best=max(b,best)
    print('order, quotient, kernel, count bounds, maximum',d*h,d,h,n,best)


if __name__=='__main__':
    for d,h in [(5,11),(7,8),(3,19),(2,29),(1,59)]:
        projection(d,h)
    require(min(k for k in range(1,19) if pow(-2,k,19)==1)==9)
    require(bound(19,9,9,9)==61)
    require(9*47**2<8*50**2)
    print('nine-point tests OK')
