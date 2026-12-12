"""Sparse polynomial identity in six formal variables over the integers."""
from collections import Counter


def mul(*polys):
    z=Counter({(0,)*6:1})
    for p in polys:
        w=Counter()
        for i,k in z.items():
            if k:
                for j,l in p.items():
                    w[tuple(u+v for u,v in zip(i,j))]+=k*l
        z=w
    return z


def sub(*polys):
    z=polys[0].copy()
    for p in polys[1:]:z.subtract(p)
    return z


def normal(p):
    for i in range(3):
        while any(v and e[i+3]>=2 for e,v in p.items()):
            w=Counter()
            for e,v in p.items():
                if e[i+3]<2:w[e]+=v
                else:
                    t=list(e)
                    t[i+3]-=2
                    w[tuple(t)]+=v
                    t[i]+=2
                    w[tuple(t)]-=v
            p=w
    return {k:v for k,v in p.items() if v}


def prove():
    a,b,c,x,y,z=[Counter({tuple(int(i==j) for i in range(6)):1}) for j in range(6)]
    left=mul(a,y,c,c,c)+mul(b,z,a,a,a)+mul(c,x,b,b,b)
    left=sub(left,mul(b,x,c,c,c),mul(c,y,a,a,a),mul(a,z,b,b,b))
    ss=sub(mul(a,y,z)+mul(b,x,z)+mul(c,x,y),mul(a,b,c))
    right=mul(sub(mul(a,y),mul(b,x)),sub(mul(a,z),mul(c,x)),sub(mul(b,z),mul(c,y)),ss)
    diff=normal(sub(left,right))
    if diff:raise ArithmeticError(diff)
    print('determinant factorisation modulo three unit-circle equations OK')


if __name__=='__main__':
    prove()
