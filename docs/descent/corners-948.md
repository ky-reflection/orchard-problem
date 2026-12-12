# Corner allocation

## Allocation at faces

Use [one-sided strips](one-sided-strips.md) through the pairing of flags. Work in half units of $J=10b+u$ before the multiplicity correction. Ordinary means multiplicity two, regular means three, high means at least four. An ordinary or high neighbor is exceptional. A failed sector belongs to a nontriangular face. Reserve 15 units for every corner of such a face.

As before, a regular defective vertex with no failed sector and at least one exceptional neighbor divides its cost equally among those neighbors. Such a vertex costs at most 10 with one exceptional neighbor, at most $17/2$ with more. A regular defective vertex with a failed sector uses its own corner reserve. At a regular vertex incident to an exceptional neighbor, five or six defective neighbors give cost at most 7 or 3 respectively. All these bounds follow from the six-ray calculation.

Make the following requests **from ordinary centers with no high neighbor** to the reserves at neighboring regular vertices.

* For exactly one failed sector and four regular neighbors take 5 at each of its two boundary neighbors. Call this a special center.
* For exactly one failed sector and exactly one ordinary neighbor take $17/4$ at the regular boundary neighbor. The ordinary neighbor must be on the failed sector, by the two-intersections obstruction in the strip proof.
* With no failed sector, all four neighbors are regular. Consider the sides joining consecutive neighbors. For **every** side with a nontriangular exterior face request 3 at each of its endpoints, increased to $9/2$ at an endpoint common to two such sides. Each request uses the corresponding exterior corner. Call these apex requests.
* There are no further requests.

For a fixed side of a failed face and a fixed regular endpoint, a boundary requester is the other endpoint and an apex requester needs both endpoints regular. They are exclusive. Each corner receives at most two requests and each requester is a neighboring exceptional vertex.

If a regular vertex has $f\ge2$ failed sectors, all requests there are covered since they cost at most $10f$ and its own cost when requested is at most $10\le5f$. For $f=1$, no apex request can be increased, as that would require two different failed sectors there. A single request fits. By the [ray positions](quadrilateral-1022.md#1-a-smaller-allowance-at-ordinary-centers), two apex requests force six defective neighbors and a mixed pair forces at least five. The costs including requests are at most $3+6$ and $7+5+3$ respectively. Two boundary requests can cost up to $17/2+10$, a deficit of at most $7/2$. On a face of length $j\ge5$ the Euler surplus $15(4(j-3)-j)$ covers even $7j/2$.

## The quadrilateral with three ordinary corners

A deficit on a quadrilateral $x,w,y,z$ requires two boundary requesters $x,y$ at a regular $w$.

If $z$ is regular, both requesters are special. The [opposite-center proof](quadrilateral-1022.md#2-the-two-opposite-special-centers-cannot-both-be-extremal) gives a saving of 20 from two untouched neighbors at one requester. This covers the combined deficits of at most 7 at $w,z$. Each special center has a unique failed sector.

Otherwise $z$ must be ordinary since neither requester has a high neighbor. The two requests at $w$ cost $17/4$ each, so the deficit is at most 2. We claim that $z$ has **at least two failed sectors**.

In fact the edge $xz$ has a triangle $xzr$ across it, since $x$ has just one failed sector. The neighbor $r$ of $x$ is regular because $z$ is its only ordinary neighbor. Extend the supporting line of $xz$ one step beyond $x$ to $a$ and beyond $z$ to $b$. If $z$ also has just one failed sector, the sectors next to the triangle on the $r$ side give triangles $axr$ and $rzb$. At $r$ the rays toward $a,x,z,b$ are consecutive by the three triangular sectors. In a six-ray star the first and last are opposite. Thus $a,r,b$ are collinear, whereas the distinct $a,b$ already lie on $xz$ and $r$ is off that support. The distinctness of the four consecutive vertices on $xz$ follows from the pencil bound. This proves the claim.

With $f\ge2$ failed sectors at an ordinary vertex, at most one neighbor is untouched. Allow an extra 2 per failed sector to cover the preceding deficits. Even including these payments its cost is at most
$$2-15f+10+2f\le-14.$$
This payment is local to the corner at $z$, and there is at most one opposite corner per quadrilateral. It also applies when $z$ itself has a high neighbor.
