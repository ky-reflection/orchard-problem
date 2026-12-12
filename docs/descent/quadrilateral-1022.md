# A quadrilateral obstruction

Start with [one-sided strips](one-sided-strips.md) through the pairing of flags. Use its conventions for charges in half units of $10b+u$, before the multiplicity correction. The changes begin at the payments at exceptional centers.

## 1. A smaller allowance at ordinary centers

Use the same 15 units per nontriangular corner. A regular D vertex $w$ with an exceptional neighbor costs at most ten. We need two details from the local cases.

* With an exceptional neighbor and at least four D neighbors the cost is at most $17/2$. In the case of four split D letters, three are consecutive, the other is isolated, the two G letters are not opposite and there are at most two incoming proposals.
* Five or six D neighbors cost at most seven, with cost three when all six are D.

Call an ordinary center special if all four neighbors are regular and exactly one incident face is nontriangular. Change the side requests at regular corners of nontriangular faces as follows.

* A boundary request from a special center takes four.
* Other boundary requests take $5/2$.
* An apex request takes four. As before it is made only when the ordinary apex has four regular neighbors and four triangular inner faces.

These requests are exclusive along a side at a fixed corner. For two requests at the same corner write the two rays along the face as positions 0 and 1. A boundary requester uses ray 0 or 1. A requester across the side at 0 uses position 5 and one across the side at 1 uses position 2. Hence the requesters are distinct. Each exceptional neighbor forces both adjacent letters to be D as well.

A single request is covered by $15-10=5$. Two apex requests force all six D letters, and a mixed pair forces at least five. In either case there are at least eight units for the requests. Two boundary requests force four consecutive D letters, leaving $15-17/2=13/2$. Only **two special boundary requests** can leave a deficit, at most $3/2$ per corner.

For an $s$-gon with $s\ge5$ keep the Euler surplus $15(4(s-3)-s)$ before using the face bound. This covers all possible deficits on that face since $15(3s-12)\ge3s/2$. We now treat quadrilaterals.

## 2. The two opposite special centers cannot both be extremal

Suppose a quadrilateral needs the deficit payment at a corner. Its cyclic vertices must be $x,w,y,z$, where $x,y$ are special and $w,z$ regular. In particular the opposite corners $x,y$ account for the same two possible deficit payments, at $w,z$. Each special center has only one failed face.

The other two neighbors of $x$ are $r,s$, named so that the remaining three triangular sectors give the path of sides $w r, r s, s z$. At $y$ similarly write the path $w r', r's',s'z$. At $w$ the two outside adjacent rays to $r,r'$ are opposite because the rays to $x,y$ are consecutive in a six-cycle. In particular $r,r'$ are distinct since there are at least fifteen vertices along their common support. Similarly $s,z,s'$ are collinear. The two supports $wr$ and $zs$ are distinct, since otherwise the side $rs$ would use the same line as $rw$ in a triangular face at $r$.

If the face across $rs$ from $x$ is triangular, its apex lies at the intersection of the continuations of $rw$ and $sz$. This follows from the six-ray order at both regular endpoints, as in the opposite-side argument of the one-sided note. Across $r's'$ the apex would be the intersection of the **same two supports**. Thus if both triangles existed their common apex $p$ would be adjacent to both $r$ and $r'$ on the supporting line through $w$. It differs from $w$ because it is on the other side of $r$ from $w$. The cycle $w,r,p,r',w$ would have length four on a support with at least fifteen vertices. This is impossible.

Consequently at least one of the two opposite edges $rs,r's'$ has a nontriangular exterior face. Both of its endpoints already have their regular D costs paid by that face. They make **no charge** to the corresponding special center. This saves twenty over the two ten-unit allowances for its untouched neighbors, more than the three required for deficits at $w,z$. Even the weaker saving of $2(10-17/2)=3$ would suffice. The two allowances are specific to that special center in the upper estimate, and each center has only one failed face. No actual charge at a regular vertex is deducted twice.
