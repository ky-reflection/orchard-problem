"""Independent integer calculation for the outer pentagon.

Use interpolation on the two coefficients of 1,U. With weights 2 for d
and 3 for U, reduction U^2=U-d^2(d+1) never raises weight. The two
incidence polynomials have t-degree at most 5 and weight at most 35.
The 8 by 8 Sylvester determinant has weight at most 280. Evaluating
at 141 consecutive integers d verifies both coefficients as polynomials
of degree at most 140. No general-position sampling is involved.
"""
from math import factorial

if not __debug__:
    raise RuntimeError('This verifier requires assertions')


class B:
    # numbers a+b U, U^2=U-D
    __slots__=('a','b')
    def __init__(self,a=0,b=0):
        self.a=a
        self.b=b
    def __mul__(x,y):
        if type(y)==int:return B(x.a*y,x.b*y)
        return B(x.a*y.a-D*x.b*y.b,x.a*y.b+x.b*(y.a+y.b))
    __rmul__=__mul__
    def __add__(x,y):
        if type(y)==int:return B(x.a+y,x.b)
        return B(x.a+y.a,x.b+y.b)
    __radd__=__add__
    def __neg__(x): return B(-x.a,-x.b)
    def __sub__(x,y):return x+-y
    def __rsub__(x,y):return -x+y
    def div(x,s):
        assert x.a%s==0 and x.b%s==0
        return B(x.a//s,x.b//s)
    def __repr__(x):return f'({x.a}+{x.b}U)'


def L(a,b):
    return tuple(a[i]*b[j]-a[j]*b[i] for i,j in [(1,2),(2,0),(0,1)])


def I(a,b,c,d):return L(L(a,b),L(c,d))


def triple(a,b,c):return sum(i*j for i,j in zip(L(a,b),c))


def outer(d,t):
    global D
    D=d*d*(d+1)
    U=B(0,1)
    u,v=U+d,1-U+d
    w,a,b,z,y=(1,0,1),(0,1,1),(-1,0,1),(0,-1,1),(u,-v,1)
    X=(0,0,1)
    v0=(U-1,-v,-d)
    v1=(-1,1,0)
    v2=(-u,-U,d)
    v3=(d,-1-d,1)
    v5=(1+d,-d,1)
    W,A,F,Z=(U-1,0,t*v-d),(0,1,t),(1,0,t),(0,-U,t*u+d)
    J=I(y,w,Z,v3)
    K=I(y,z,W,v5)
    B0=L(I(v5,W,a,b), I(v1,A,y,w))
    B2=L(I(v1,F,y,z), I(v3,Z,a,b))
    B5=L(I(J,K,w,a), I(v0,W,v5,y))
    B3=L(I(v2,Z,v3,y), I(J,K,z,b))
    return triple(B5,B0,L(w,X)),triple(B2,B3,L(z,X))


def coeff(values):
    # ascending
    a=list(values)
    n=len(a)
    ans=[B() for i in range(n)]
    row=[1]
    for i in range(n):
        c=a[0].div(factorial(i))
        for j,z in enumerate(row):ans[j]+=z*c
        row=[y-i*x for y,x in zip([0]+row,row+[0])]
        a=[y-x for x,y in zip(a,a[1:])]
    return ans


def det(rows):
    now={0:B(1)}
    for row in rows:
        nxt={}
        for used,s in now.items():
            for j,c in enumerate(row):
                if c==0 or (used>>j)&1:continue
                sign=(-1)**((used>>(j+1)).bit_count())
                k=used|(1<<j)
                nxt[k]=nxt.get(k,0)+sign*s*c
        now=nxt
    return now[(1<<len(rows))-1]


def divide(poly,s):
    run=B()
    out=[]
    for a in reversed(poly):
        run=a+s*run
        out.append(run)
    assert not run.a and not run.b
    return out[:-1]


def syl(x,y):
    n=len(x)-1
    return [[0]*i+v+[0]*(n-1-i) for v in [x,y] for i in range(n)]


def rt(d):
    P,Q=map(coeff,zip(*(outer(d,t)for t in range(6))))
    return det(syl(divide(P,1),divide(Q,-1)))


def F(d):
    return (d-1)*(2*d+1)*(d**3-2*d+2)*(d**3-d**2+d+1)*(4*d**5+11*d**4+10*d**3+8*d**2+7*d+3)

if __name__ == '__main__':
    for d in range(-70,71):
        q=rt(d)
        assert q.a==2**32*d**67*(d+1)**45*F(d) and q.b==0, (d,q)
    print('PASS independent Sylvester identity at 141 integer arguments')
