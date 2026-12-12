# Intersections of strips at different pivots

Use the [four-row strips](one-sided-strips.md). Here $S$ avoids lines of size at least five. A clean pivot avoids lines of size at least four.

## Crossing lemma

For each covered partner choose one covering strip. A central vertex is interior if there is at least one column on either side, deep if there are at least two on either side. At clean pivots every strip has a nonlinear component through its pivot. If clean $p,q$ cover one another at a triple $p,q,r$ with $r\in S$, both chosen cubics are irreducible. Indeed a conic strip must put one of the two other points on a line with at least six points.

Work in the dual arrangement, naming supports by their primal points. The vertex $v$ is the intersection of $p,q,r$. The following two conclusions concern the actual strip cubics.

1. If one occurrence is deep and the other interior, the cubics coincide.
2. At each endpoint of a strip at $p$, **at most one** of the two partners can have a deep reverse occurrence with $r$ and $q$ in $S$, both reverse pivots clean when tested, and a different cubic.

Here are details of the local incidence check. Use the [hexagon indexing](../derivations.tex), renumbering the central column as zero and abbreviating the old $q_{-j}$ by $q_j$. Thus $p_0=p$, $q_0=q$, $r_0=r$, and the shifted triples are $p_i,q_j,r_{j-i}$. We use two local facts.

* At a G central vertex, the six neighbors form a hexagon. In addition to $p,q,r$, the six supports joining consecutive neighbors are $p_{\pm1},q_{\pm1},r_{\pm1}$. For an interior column the central partners one step away and the two continuous first rows give all six. This description is invariant under changing the central family.
* On any interior edge with a G apex, the outer row through the two exterior apices flanking that apex belongs to the strip cubic. Indeed, the four columns starting one before the edge supply the required central partners. Apply the hexagon on rows $0,1,2$ (or with signs reversed) to recover the outer row from the other eight points. The G apex supplies the two triangles and their common outer support. In particular if the edge starts at $v$ and its apex is on a transverse support, the outer support meets that transverse support at the **second** step from $v$ through the apex. This follows by continuing the triangle side through the apex to the next vertex. Only this local row is needed.

For (1) take $p$ deep and $q$ interior. Both cubics contain the nine points of the first fact. These are distinct by regularity, disjoint central partner pairs and the first-row distinctness in the strip construction. Choose an interior edge at $v$ on $q$ (there is at least one). The triangle on the side whose apex lies on $p$ has G apex because that neighbor is interior on $p$. The second fact gives a point of the $q$ cubic which is a partner two steps away on $p$. It differs from all nine by the same first-row and central-partner distinctness on $p$. Bézout gives equality.

For (2) read the $p$ strip from its endpoint $v$ towards columns $1,2,3$. At edge $1,2$ at least one apex is G. Name the two transverse families so this apex is $q_1\cap r_2$ on row $p_{-1}$. We show the partner $q_0$ cannot give an exception. Suppose its reverse occurrence is deep. In particular $v$ is G. Both cubics contain
$$p_0,p_{-1},p_1,q_0,r_0,q_1,r_1.$$
Indeed the reverse strip has the full six-neighbor hexagon. Its central line $q_0$ continues from $v$ through $q_0\cap r_1$ to $q_0\cap r_2$. The latter is the first exterior apex from the G vertex $q_1\cap r_2$ of the $p$ strip. The second fact puts $p_{-2}$ through this vertex on the $p$ cubic, so both cubics also contain $r_2,p_{-2}$. Finally the edge of $q_0$ from $v$ to $q_0\cap r_1$ is interior, with G apex $p_0\cap r_1$. Its outer support through the next point on $p_0$ is $q_2$. This is the tenth point. The seven central points of $p$ through column two and its two first rows are distinct. The extra $p_{-2}$ is distinct from $q_0,r_2$ by regularity, from $p_0,p_{\pm1},r_0,r_1$ by distinct intersections along $q_0$ or regularity at $v$, and from $q_1,q_2$ since these already meet $r_2$ on $p_{-1},p_0$ respectively. The same Bézout conclusion follows. Interchanging the two transverse names handles the other choice of side.
