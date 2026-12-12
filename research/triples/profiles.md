# Keeping the class size through the calculation

Use [the integer labels](labels.md) for the same whole-triple statistic.
The previous estimates replace the maximum at each number of occurrences
by one or two lines. We now retain the dependence on that number until
after combining different classes on the same cubic.

Write $a$ for the number of original smooth points, $43\le a\le130$.
For $a<43$ the price 18 suffices by the earlier label check. In the
[table](curves324.csv) the field 'closed' is one for a selected cubic
in the sense of the [nine-point lemma](nine.md). For all other cases
it is zero. The label bound itself does not require the no-four
assumption. In particular for $55\le a\le59$ one can always use the
larger bound given by the rows with field one.

## Where every occupied coset is incomplete

The first model in the label proof admits a useful special case.
Concatenate the maximal runs as before but keep a fixed cut between
two runs, or at the missing position of a single incomplete orbit.
Number the $b$ occupied positions from zero to $b-1$. Every unit step
between occupied positions in the group stays inside a run. In
particular no step wraps at the cut. A pivot and its two partners in
a recognised triple all have their two first rows, so all three
positions are in $[1,b-2]$.

Use the three positions $i<j<k$ themselves as entries. Throughout an
occurrence the pivot's rank among the three is constant, as is the
literal sum $\sigma=i+j+k$. The other two cannot exchange without
coinciding or reusing the column. The same $\sigma$ holds at the triple
for all three occurrences. With $x=j-i,y=k-j,z=b+i-k$ we still have
$x,y,z\ge4$ as in the circular proof. Deep directions are bounded by
$$2\big([y>4,\ k<b-2]+[x>4,\ i>1]+[z>4,\ i>1,\ k<b-2]\big).$$
For instance a deep pivot at $i$ needs two further positions for the
partner at $k$ in the increasing direction. The other conditions follow
in the same way. All triples with these constraints are in the function
'incomplete'. Every possible sum is included since the minimum is 15
and the maximum is at most $3b-18$.

This sharper classification is needed only when $55\le b=a\le59$
and the curve is not selected. The single-coset case with a complete
orbit using all $a$ would be a closed coset by the sum of any recognised
triple. If there is no recognised triple then its contribution is zero.
Cases with more than one coset and a complete one still use the other
models in the label proof, including the separate cycle estimate.

## Constructing size bounds

For each model use the valid allocations at the prices of
[check_profiles.py](check_profiles.py). A verified remainder $R$
at price $p$ gives $pj+R$ on $j$ occurrences. Allow the full price
per occurrence even when several supply the same entry. Take the
minimum over the available lines and the bound $(j^2+3)/2$ for the
integer equation. The latter comes from the increasing chains in
[the label proof](labels.md#paying-the-allowance-once). The literal
sum model has that same property. In the circular case take the
largest remainder over the three residues before taking the minimum.

For the other models, the previously verified ordinary price suffices
on many sizes. The program takes further allocations when the first
bound could exceed the current upper bound. Taking the larger verified
bound for each additional family is always valid. It also takes the
maximum over all lower size bounds $b\le a$ already reached. In the
nonselected case at 55 through 59, insert the literal-sum model for
$b=a$ in place of the full circle. In all cases finish by including
$\max_{i\le j} C_i$ from the two-complete-coset model in
[the earlier checker](check_labels.py). Those $C_i$ use a **minimum**
number of occurrences $i$. Call the resulting upper bound $V_a(j)$,
rounded down to an even integer, since deep pivots contribute in twos.

## Combining classes

At a single price $p\ge18$ discard any class with $M\le18j$ if desired,
where $M$ is its contribution. Its removal cannot decrease the total
excess. For the retained classes put $M$ for their sum, $m$ for their
total occurrences and $v$ for distinct users. The shallow-column
argument works on just these occurrences. It gives
$$M+6m+2v\le\min(A,(a-1)v),\qquad A=a(a-3)+6.$$
Indeed every one of these charged partners belongs to the smooth set,
and each belongs to a triple there. The
[three-colour estimate](whole.md#the-diagonal-available-on-each-cubic)
on each retained class gives $M\le 2vm/3$. For $m>0$, $2v>54$. Also
$M+6m\le(a-3)v$. Thus
$$M+6m\le D_a=\min(A-54,\lfloor A(a-3)/(a-1)\rfloor),\qquad
m\le\lfloor D_a/24\rfloor.$$
The starting model with $b\le42$ has no retained class by its verified
price. The entire range required above is within the limit of the
size program.

Put $U(0)=0$. For $j$ increasing through the permitted interval, take
$$U(j)=\max\left(\{U(j-1)\}\cup
 \{U(j-i)+V_a(i):1\le i\le j,\ V_a(i)>18i\}\right).$$
This bounds the sum by induction on the number of available occurrences.
Take $W(j)=2\lfloor\min(U(j),D_a-6j)/2\rfloor$. We have proved
$$ (M_C-pm_C)_+\le E_p(a)=\max_j(W(j)-pj).$$
Here the value at zero is included. The program keeps only extreme
points of the upper hull, verifying that every omitted point is under
a chord or satisfies $W(j)\le18j$. These are the 751 rows for 93 types
in the table.

The [second pass](audit_324.py) builds the labels in another order,
checks the noncircular bounds directly, computes the two-cycle envelope
using singles instead of repeated users, processes the class sizes in
the outer loop of an unbounded knapsack calculation, and compares the
uncompressed answer at all 69 used prices. The two passes share the
integer allocation verifier, which checks every share without relying
on a flow optimality assertion.
