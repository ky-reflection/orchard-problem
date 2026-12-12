"""Endpoint arithmetic for the five-column cover and for the extended strips.

The binary masks describe only one six-ray star and allow extra requests.
"""
from fractions import Fraction as Q
from math import comb

from check_294_cap import require


def bit(w,i):
    return (w>>(i%6))&1


def corners(H,cover):
    s=(H-3)/4
    if cover:
        q=H/2
        r=q-s
        bonus=s
        R=3+2*(H-2)+1+q+r
        U=3+(H-2)/2+r
        require(H==Q(9,2) and q>=2 and H>=4 and 2*s<=q)
        require(3+3*(H-2)/2+1+q+r/2<=R-bonus)
        require(H+2+2*r<=R-bonus and H+1+r<=H+1+q)
    else:
        q=(H-2)/2
        r=s
        bonus=s-1
        R=3+2*(H-2)+2*s-1+r
        U=3+(H-2)/2+r+1
        require(s>=Q(5,2) and 2*s-1>=2 and H-2>=11)
        require(2*(H-3-3)>=H-1 and H-2-6>=2+3)
        require(3+3*(H-2)/2+q+r/2+Q(1,2)<=R-bonus)
        require(H+1+2*r+2<=R-bonus and H+1+r+1<=H+1+q)
    G=3+3*(H-2)/2+r
    T=H+1+q
    P=R-G
    B=P+bonus/2
    D=(3*P+bonus)/4
    F=1+4*G-3*R-bonus
    Q0=1-R+G+T/2-bonus-F
    d=2*Q0+T-R
    unused=bonus/2
    A=1+G+T-F
    B1=1-R+2*G-F
    require(3<=U<=T<=G-bonus and G<=R-bonus)
    require(B>=D>=unused and B>=Q0>=unused and d>=0)
    require(A>=max(B1,G) and A+T/2>=2*max(B1,G))
    single=Q(3,2) if cover else D
    double=2*D-single
    require(double>=single>=unused and 2*single+2*double==4*D)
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
                for ray,sign in [(i,-1),(i+1,1)]:
                    if bit(x,ray) and not bit(f,i+sign):
                        total+=B
                    elif not bit(x,ray) and bit(x,ray+sign) and not (bit(f,i+sign) or bit(f,i+2*sign)):
                        total+=double if bit(f,i+3*sign) else single
                    else:
                        total+=unused
            minslack=min(minslack,(R*f.bit_count()-total,f,x,g))
            require(total<=R*f.bit_count(),H,f,x,g,total,R*f.bit_count())
    print('H, R, G, F, minimum mask slack',H,R,G,F,minslack[0])
    for f in range(2,5): require(1-f*R+G+4*bonus+f*d<=F,H,f)
    require(1-R+2*G-2*B==F and 1-R+G+T/2-Q0-bonus==F and 1-R+T-bonus<=F)
    require(1+G-4*D==F and P-single>=bonus/2 and 3+2*single<=R and U+B+single<=R)
    require(T+B+bonus/2<=R and G+B==R+bonus/2 and G+Q0<=R)
    require(2*B+T-R<=3*R/5 and 2*B+T-R<=G)
    alpha=8*R+2*F
    if cover:
        require(alpha==Q(193,2) and 4*alpha+24*R==701)
    else:
        require(alpha==19*H-9 and 4*alpha+24*R==142*H-138)
    for i in range(4,27):
        d=alpha*comb(i,2)-i*(i-1)-2*i*(A+max(G,B1))+8*R*(i-3)
        if cover:
            require(d>=(400 if i==4 else 75*comb(i,2)),i,d)
        else:
            for n,z,gain in [(303,239,140),(317,253,0)]:
                require(max(min(98*m,n-4-20*m) for m in range(1,n))<=z)
                require(d>=i*(z+(2*n if i>=14 else 0))+gain,H,n,i,d)


if __name__=='__main__':
    corners(Q(9,2),True)
    corners(Q(13),False)
    corners(Q(20),False)
    print('local costs, ray masks and line deductions OK')
