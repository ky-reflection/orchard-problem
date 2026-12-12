# Counting exterior and interior conic partners

## Starting component cap

Use the [strip factor tests](one-sided-strips.md). Write $y=t_4$ and $X=\sum_{i\ge5}\binom i2 t_i$.

Let $a'$ be the number of **all** original points on $C$. Use $a'$ for this paragraph throughout. At least $n-4y-X/2-a'$ exterior pivots avoid lines of size four or greater. Each costs at least $a'$ since a strip with component $C$ through such an exterior pivot would require a line of size at least four there. Each of the $a'$ interior pivots costs at least $a'-1-2X/5$. To see this, an ordinary strip cubic without $C$ meets $C$ at most six times. A strip with component $C$ at an interior pivot must pair a conic partner with a point of the accompanying line, which contains at least six original points. The latter partners are distinct across distinct central triples at the pivot, even if strips overlap. Lines of size $i\ge6$ together contain at most $2X/5$ points by $i\le(2/5)\binom i2$. This bounds the loss for all strips with component $C$ together.
