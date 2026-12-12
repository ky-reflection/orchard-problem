"""Exact polynomial certificate for the excluded pentagon.

All operations use sparse polynomials over Z. The first stage keeps all
six variables. The second works modulo U^2-U+d^2*(d+1). A 4 by 4
Bezout matrix rules out a common root. No order types are searched.
"""
from itertools import permutations

if not __debug__:
    raise RuntimeError('This verifier needs assertions')


class Poly:
    """Formal integer polynomial in six variables, or in d,U,t."""
    n = 6

    def __init__(self, coeff):
        if isinstance(coeff,int):
            coeff = {(0,)*Poly.n: coeff}
        self.z = {m:c for m,c in coeff.items() if c}

    def __bool__(self):
        return bool(self.z)

    def __add__(self,other):
        if isinstance(other,int):
            other=Poly(other)
        z=self.z.copy()
        for m,c in other.z.items():
            z[m]=z.get(m,0)+c
        return Poly(z)

    __radd__=__add__

    def __neg__(self):
        return Poly({m:-c for m,c in self.z.items()})

    def __sub__(self,other):
        return self+-other

    def __rsub__(self,other):
        return -self+other

    def __mul__(self,other):
        if isinstance(other,int):
            return Poly({m:c*other for m,c in self.z.items()})
        z={}
        def inc(key,value):
            z[key]=z.get(key,0)+value
        for m,x in self.z.items():
            for k,y in other.z.items():
                if Poly.n==3:
                    a=m[0]+k[0]
                    b=m[1]+k[1]
                    c=m[2]+k[2]
                    if b==2:
                        inc((a,1,c),x*y)
                        inc((a+2,0,c),-x*y)
                        inc((a+3,0,c),-x*y)
                    else:
                        inc((a,b,c),x*y)
                else:
                    inc(tuple(i+j for i,j in zip(m,k)),x*y)
        return Poly(z)

    __rmul__=__mul__

    def __pow__(self,n):
        assert n>=0
        p=Poly(1)
        for _ in range(n):
            p=p*self
        return p


def variables(n):
    Poly.n=n
    return [Poly({tuple(int(i==j) for i in range(n)):1}) for j in range(n)]


def cross(a,b):
    x,y,z=a
    u,v,w=b
    return y*w-z*v,z*u-x*w,x*v-y*u


def meet(a,b,c,d):
    return cross(cross(a,b),cross(c,d))


def incidence(a,b,c):
    return sum(x*y for x,y in zip(cross(a,b),c))


def constraints(k,u,v,t,d,e):
    X=(0,0,1)
    W,A,B,Z,Y=(1,0,1),(0,1,1),(-1,0,1),(0,-1,1),(u,-v,k)
    C=[W,A,B,Z,Y,Y]
    V=[(u-v-k,-2*v,k-u-v),(-1,1,0),(-2*u,v-u-k,u+v-k),
       (e,-1-e,1),None,(1+d,-d,1)]
    T=[(u-v-k,0,k+2*t*v-u-v),(0,1,t),(1,0,t),(0,v-u-k,2*t*u+u+v-k)]
    if Poly.n==3:
        # k=1, u=d+U, v=d+1-U. Halve these four representatives.
        for value in (V[0],V[2],T[0],T[3]):
            assert all(not isinstance(x,Poly) or all(c%2==0 for c in x.z.values()) for x in value)
        def half(row):
            return tuple(Poly({m:c//2 for m,c in x.z.items()}) if isinstance(x,Poly)
                         else x//2 for x in row)
        V[0],V[2],T[0],T[3]=map(half,(V[0],V[2],T[0],T[3]))
    T.extend([meet(Y,W,T[3],V[3]),meet(Y,Z,T[0],V[5])])
    # The exterior apices for an edge C_i C_j are on the two
    # continuations V_i C_j, V_i C_i and the previous/next ring edge.
    # When a continuation is one of the six known supports, use the
    # fixed pair on that support, avoiding arbitrary scale factors.
    fixed=[((A,B),(Y,W)),((B,Z),(W,A)),((Y,Z),(A,B)),
           ((V[3],Y),(Z,B)),None,((W,A),(V[5],Y))]
    def outer(i):
        j=(i+1)%6
        left=V[i-1] or T[i-1]
        right=V[j] or T[(j+1)%6]
        p,q=fixed[i]
        assert not incidence(V[i],C[j],p[0]) and not incidence(V[i],C[i],q[0])
        return cross(meet(left,T[i],*p),meet(right,T[j],*q))
    lines={i:outer(i) for i in ([0,1,2] if Poly.n==6 else [0,2,3,5])}
    tests=[1,2] if Poly.n==6 else [0,3]
    return [incidence(lines[(i-1)%6],lines[i],cross(C[i],X)) for i in tests]


def first():
    k,u,v,t,d,e=variables(6)
    left,right=constraints(k,u,v,t,d,e)
    common=2*(t-1)*(t+1)
    def factor(h):
        return h*((u+v)**2-k*k)+(u-v)**2-k*k
    assert not (left-common*(k+t*v-u)*(-k*t-k+t*u-3*t*v+u+v)*factor(d)).z
    assert not (right+common*(-k+t*u+v)*(k*t-k+3*t*u-t*v+u+v)*factor(e)).z
    print('PASS homogeneous comparisons at A and B',len(left.z),len(right.z))


def quotient(poly,root):
    terms=[Poly(0) for _ in range(6)]
    for (i,j,k),v in poly.z.items():
        assert 0<=k<=5
        terms[k].z[i,j,0]=v
    out=[Poly(0) for _ in range(5)]
    for i in range(5,0,-1):
        out[i-1]=terms[i]
        terms[i-1]+=root*out[i-1]
    assert not terms[0].z
    return out


def second():
    d,U,t=variables(3)
    left,right=constraints(1,d+U,d+1-U,t,d,d)
    p,q=quotient(left,1),quotient(right,-1)
    # (p(X)q(Y)-q(X)p(Y))/(X-Y), coefficient order ascending.
    M=[[Poly(0) for _ in range(4)] for _ in range(4)]
    for i in range(1,5):
        for j in range(i):
            c=p[i]*q[j]-p[j]*q[i]
            for k in range(i-j):
                M[i-1-k][j+k]+=c
    determinant=Poly(0)
    for perm in permutations(range(4)):
        mon=Poly((-1)**sum(perm[i]>perm[j] for i in range(4) for j in range(i+1,4)))
        for i,j in enumerate(perm):
            mon=mon*M[i][j]
        determinant+=mon
    wanted=(2**32*d**67*(d+1)**45*(d-1)*(2*d+1)*(d**3-2*d+2)*(d**3-d**2+d+1)
            *(4*d**5+11*d**4+10*d**3+8*d**2+7*d+3))
    assert determinant.z==wanted.z
    print('PASS degree in d, nonzero terms',max(i for i,j,k in determinant.z),len(determinant.z))


if __name__=='__main__':
    first()
    second()
