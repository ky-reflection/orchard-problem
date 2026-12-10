"""Certify an impossible collinearity pattern with a positive quadratic."""

from collections import defaultdict
from itertools import combinations_with_replacement
from math import gcd


def gap_difference(a, b, offset):
    sign = 1 if b > a else -1
    return {offset + i: sign for i in range(min(a, b), max(a, b))}


def product(left, right):
    polynomial = defaultdict(int)
    for i, a in left.items():
        for j, b in right.items():
            polynomial[min(i, j), max(i, j)] += a * b
    return polynomial


def equation(triple, gap, x, y, slope):
    a, b, c = triple
    finite = len(x)
    offset = max(x)
    if not 0 <= a < b < finite:
        raise ValueError("An incidence identity requires two finite points")
    dx = gap_difference(x[a], x[b], 0)
    dy = gap_difference(y[a], y[b], offset)
    if c == finite + 2 and type(gap) is int and 0 <= gap < offset + max(y):
        diagonal = {**{i: -slope * value for i, value in dx.items()}, **dy}
        return product(diagonal, {gap: 1})
    if b < c < finite and gap is None:
        ex = gap_difference(x[a], x[c], 0)
        ey = gap_difference(y[a], y[c], offset)
        determinant = product(dx, ey)
        for term, value in product(ex, dy).items():
            determinant[term] -= value
        return determinant
    raise ValueError("Expected a finite determinant or a diagonal multiplied by one gap")


def contradicts_gaps(polynomial, ordered):
    terms = {monomial: value for monomial, value in polynomial.items() if value}
    if not terms or any(value < 0 for value in terms.values()):
        return False
    return ordered or len(terms) == 1 or all(i == j for i, j in terms)


def positive_gap_clause(witness, x, y, slope, variables, *, ordered=True):
    """Replay an integer identity in positive gaps or in gaps known only to be nonzero."""
    polynomial = defaultdict(int)
    triples = set()
    for term in witness:
        triple = tuple(term["triple"])
        coefficient = term["coefficient"]
        if triple not in variables or type(coefficient) is not int or coefficient == 0:
            raise ValueError("Invalid term in a positive-gap identity")
        for monomial, value in equation(triple, term.get("gap"), x, y, slope).items():
            polynomial[monomial] += coefficient * value
        triples.add(triple)
    if not contradicts_gaps(polynomial, ordered):
        raise ValueError("The incidence combination does not contradict the coordinate gaps")
    return [-variables[triple] for triple in sorted(triples)]


def find_positive_gap_witness(triples, x, y, slope, *, ordered=True):
    """Search the quadratic consequences of the model's incidences by exact elimination."""
    finite = len(x)
    gap_count = max(x) + max(y)
    monomials = list(combinations_with_replacement(range(gap_count), 2))
    sources = []
    for triple in triples:
        if triple[2] < finite:
            sources.append((triple, None))
        elif triple[1] < finite and triple[2] == finite + 2:
            sources.extend((triple, gap) for gap in range(gap_count))
    rows = []
    for index, (triple, gap) in enumerate(sources):
        polynomial = equation(triple, gap, x, y, slope)
        rows.append([polynomial[term] for term in monomials] + [int(j == index) for j in range(len(sources))])

    rank = 0
    for column in range(len(monomials)):
        pivot = next((i for i in range(rank, len(rows)) if rows[i][column]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        basis = rows[rank]
        for i, row in enumerate(rows):
            if i == rank or not row[column]:
                continue
            reduced = [basis[column] * a - row[column] * b for a, b in zip(row, basis)]
            divisor = gcd(*reduced)
            rows[i] = [v // divisor for v in reduced] if divisor > 1 else reduced
        rank += 1

    width = len(monomials)
    witnesses = []
    for row in rows[:rank]:
        polynomial = row[:width]
        if min(polynomial) < 0 < max(polynomial):
            continue
        sign = 1 if max(polynomial) > 0 else -1
        if not contradicts_gaps({term: sign * value for term, value in zip(monomials, polynomial)}, ordered):
            continue
        witnesses.append([dict(triple=triple, gap=gap, coefficient=sign * coefficient)
                          for (triple, gap), coefficient in zip(sources, row[width:]) if coefficient])
    return min(witnesses, key=lambda witness: (len({term["triple"] for term in witness}), len(witness)), default=None)
