"""The two endpoints of linear local inequalities and reducible allowances."""
from fractions import Fraction as Q
from collections import Counter
from math import comb
def require(test,*msg):
    if not test: raise ArithmeticError(msg)

def bit(w,i):
    return (w>>(i%6))&1

def corners(H):
    R=(11*H-5)/4
    G=(7*H+1)/4
    T=(3*H+1)/2
    U=(3*H+9)/4
    s=(H-3)/4
    q=(H-1)/2
    r=q-s
    P=R-G
    B=P+s/2
    D=(3*P+s)/4
    F=1+4*G-3*R-s
    d=2*(H-3)+T-R
    unused=s/2
    require(q>=6 and H-2>=9 and 2*s<=q and (H-3)==4*s)
    require(R==3+2*(H-2)+q+r and G==3+3*(H-2)/2+r)
    require(3+3*(H-2)/2+q+r/2<=R-s)
    require(H+1+2*r<=R-s and H+1+q<=T and H+1+r<=T)
    require(3+(H-2)/2+r==U and 3<=U<=T<=G-s)
    require(B>=D>=unused and B>=H-3>=unused)
    require(1+G+T-F==(19*H-19)/4 and 1-R+2*G-F==(9*H-15)/4)
    require(G<=(9*H-15)/4)
    print('H',H,'face',R,'baseline',F,'boundary',B,'apex',D)
    minslack=(10**9,)
    for f in range(1,64):
        if f.bit_count()<2: continue
        for x in range(64):
            mark=[any(bit(f,j) for j in (i-1,i)) or any(bit(x,j) for j in (i-1,i,i+1)) for i in range(6)]
            g=6-sum(mark)
            c=R if not x else [3,U,T,G][g]
            total=c
            for i in range(6):
                if not bit(f,i): continue
                for t,sign in [(i,-1),(i+1,1)]:
                    if bit(x,t) and not bit(f,i+sign): total+=B
                    elif not bit(x,t) and bit(x,t+sign) and not (bit(f,i+sign) or bit(f,i+2*sign)): total+=D
                    else: total+=unused
            minslack=min(minslack,(R*f.bit_count()-total,f,x,g))
            require(total<=R*f.bit_count(),H,f,x,g,total,R*f.bit_count())
    print('multiple failures slack',minslack)
    for f in range(2,5): require(1-f*R+G+4*s+f*d<=F,H,f)
    require(1-R+2*G-2*B==F and 1-R+G+T/2-(H-3)-s==F and 1-R+T-s<=F)
    require(1+G-4*D==F and P-D>=s/2 and 3+2*D<=R and U+B+D<=R)
    require(T+B+s/2<=R and G+B==R+s/2 and G+H-3<=R)
    require(2*B+T-R<=3*R/5 and 2*B+T-R<=G)
    require(8*R+2*F==19*H+3)
    for i in range(4,31):
        deduction=(19*H+3)*comb(i,2)-i*(i-1)-2*i*(7*H-Q(17,2))+8*R*(i-3)
        require(deduction==(80*H+64) if i==4 else deduction>=(Q(82,5)*H+Q(15,2))*comb(i,2),H,i,deduction)


def deductions():
    for n,p,z in [(350,18,274),(360,19,281),(370,20,288),(383,21,285)]:
        require(max(min(m*(116-p),n-4-(6+p)*m) for m in range(1,n+1))<=z)
        H=Q(p+8,2)
        x=Q(82,5)*H+Q(15,2)
        y=80*H+64
        require(z<=2*x and 4*z<=y)
        slack=[]
        for l in range(14,29):
            b=comb(l,2)
            # It suffices here to use the plain first price for B.
            v=x*b-z*l-max(0,2*l-8-p)*Q(106*n-784-87*b,10)
            require(v>=0,n,l,v)
            slack.append((v,l))
        print('last n, minimum price, off-conic, y slack, least line slack',n,p,z,y-4*z,min(slack))


if __name__=='__main__':
    for h in (13,20):
        corners(Q(h))
    deductions()
    print('local linear tests for all prices 18..32 OK')
