# Quadratic exclusions for distinct-neighbor charts

Send the three selected leaves to infinity. Each of the first two
directions gives eight finite pairs and a singleton. With four-point
lines excluded, the nine coordinate classes in each direction have
distinct values. The third direction can be normalized to slope 1.

Every certificate forms an integer combination of finite collinearity
determinants and diagonal equalities multiplied by a coordinate gap.
The result is a nonzero monomial in nonzero gaps or a same-sign sum
of squares. Either forces a contradiction without choosing a coordinate
order. The clause retains both axis matchings and the incidences used
by the identity.

The degree-three subdirectories record searches that revalidated their
complete 3+5 archive before using a shorter cycle clause. Once a 3-cycle
is fixed, the other five rows can only complete it to 3+5 or 2+3+3.
Both supports are excluded at degree three by the cited commit.
The four-cycle runs also verified 4+4 and 2+2+4 at both degrees.
A fixed 4-cycle leaves four rows, which must form 4 or 2+2.
Runs using the additional 2+2+2+2 archive can also exclude two fixed
2-cycles, which leave the same four rows.

Replay a witness archive with `python research/leave_quadratic_gaps.py
PATH --verify`. The status file reports the bounded searches and their
termination conditions. The witness files certify individual cuts.
