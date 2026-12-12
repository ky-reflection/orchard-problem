# Ordinary neighbors and high vertices

## Two local reserves

Use half units of $J$ in this section, before the partner correction. In the dual arrangement call a sector failed if nontriangular. A D vertex is one whose star fails the good-star test. Ordinary, regular and high mean multiplicities two, three and at least four.

**Adjacent ordinary vertices.** Set aside one half unit for each edge with ordinary ends. Every such edge has a failed incident face, since the other two supports at its ends cannot intersect on both sides. If both ends have only one failed sector, the triangle across the edge has a high apex. In fact the apex cannot be ordinary, since an edge from an end to the apex would have triangles on both sides. If regular, let $x,z$ be the ends and $a,x,z,b$ consecutive on their support. At the apex the rays to $a,x,z,b$ are consecutive by the three triangles. Opposite rays in a six-ray star would put the apex on $ab$, impossible. The pencil bound ensures distinctness.

Assign the payment to an end with at least two failed sectors if available. Such an ordinary end costs at most $-14$ even after the quadrilateral payments, leaving eleven above the required saving of three. There are at most four assignments. Otherwise assign to an end with a high neighbor and one failed sector. Its cost before these assignments is at most $2-15+20=7$, and at most two adjacent ordinary edges are possible since both must touch the unique failed sector. It still costs at most nine, below the old high-neighbor allowance $41/2$. Keep that old allowance when using this reserve.

**One regular vertex between ordinary vertices.** Reserve another half of a half unit at a regular vertex for each opposite pair of ordinary neighbors. Such a vertex has all six neighbors D because the two exceptional rays force the two adjacent rays on each side to have D neighbors. Its own cost is three. At most three opposite pairs are possible. If it has no failed sectors, the enlarged cost is at most $9/2$, below the existing $17/2$ allowance for multiple exceptional neighbors. Thus its cost can still be divided as before. If it has $f\ge1$ failed sectors even $3+3/2+10f\le15f$ pays all requests and reserves. This leaves the earlier quadrilateral and longer-face arguments valid. In particular an untouched neighbor paid at its own failed face still makes no charge to an ordinary center.

The two reserves use disjoint vertex types. They give a deduction in the $J$ budget of two per adjacent ordinary pair and one per gap containing just one regular vertex. Below we only collect them on clean supports. They are separate from the high-neighbor refinement used for $X>0$.

## High vertices and positive $X$

Use the original unmodified half-unit corner costs in this branch. An ordinary vertex with a high neighbor and at least one failed sector costs at most seven, hence its excess over the baseline $-3$ is at most ten. Without a failed sector its excess is at most $47/2$. Assign the excess to one high neighbor as before.

Around a high vertex of multiplicity $i$, the rays charged at the more expensive rate cannot be consecutive. Indeed a requester with no failed sector has a triangle on each side of the edge to the high vertex. If a neighboring ray also led to an ordinary vertex, these two ordinary vertices would be adjacent, impossible at an ordinary vertex without a failed sector. Thus at most $i$ of the $2i$ rays cost $47/2$ and all remaining rays cost at most ten, including payments to regular neighbors. Together with the high vertex itself the allowance is at most $(1+47/2+10)i=34.5i$ in half units instead of $48i$. Doubling gives
$$\sum J\le112t_2-360+\sum_{i\ge4}(i^2-54i+360)t_i.$$
