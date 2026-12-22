"""Numerical cross-checks for OUTSIDE.md, using only the standard library.

Prescribe the contacts from the proof, then independently sort the projected
directions of all M labels. This is a floating-point diagnostic, not a proof.
"""

from math import asin, atan2, cos, fsum, pi, sin, sqrt


def bisect(f, target, left, right):
    if not f(left) <= target <= f(right):
        raise ValueError("target outside bracket")
    for _ in range(54):
        mid = (left + right) / 2
        if f(mid) < target:
            left = mid
        else:
            right = mid
    return (left + right) / 2


def integral(f, x, n=64):
    # Simpson quadrature. The end-of-sector singularity is removed below.
    step = x / (2 * n)
    return step / 3 * (f(0) + f(x) + fsum(
        (4 if i % 2 else 2) * f(i * step) for i in range(1, 2 * n)))


class Arc:
    def __init__(self, a, n):
        self.a = a
        self.n = n
        self.L = bisect(lambda s: s**3 - 3*a*s, 1, 0, 2)
        self.period = 6 * self.mass(pi/2)

    def mass(self, angle):
        # s = L sin(angle). Use f(L)^2 - f(s)^2 to avoid cancellation.
        def density(v):
            s = self.L * sin(v)
            return 1 / sqrt((self.L**2 + s*s - 3*self.a)**2 - (self.L*s)**2)
        return integral(density, angle, self.n)

    def point(self, fraction):
        a = self.a
        z = abs(fraction)
        if z > 1/6 + 1e-13:
            raise ValueError("point outside sector")
        # Newton inversion of the regularized Abel integral.
        v = 3*pi*z
        for _ in range(12):
            s = self.L*sin(v)
            error = self.mass(v) - self.period*z
            if abs(error) < 2e-15:
                break
            v -= error * sqrt((self.L**2 + s*s - 3*a)**2 - (self.L*s)**2)
        if abs(self.mass(v) - self.period*z) > 1e-12:
            raise ArithmeticError("Abel inversion failed")
        s = self.L*sin(v) * (-1 if fraction < 0 else 1)
        theta = asin(max(-1, min(1, s**3 - 3*a*s))) / 3
        return s, theta


def six(m, n):
    def offset(t):
        arc = Arc(t*t, n)
        return arc.mass(asin(t/arc.L)) / arc.period
    t = bisect(offset, 1/m, 0, 0.7936)
    return t*t, 0., 0.


def prescribed(m, r, n):
    a = x = y = 0.
    for _ in range(60):
        arc = Arc(a, n)
        da = dx = dy = 0.
        for i, step in enumerate(r):
            phi = 2*pi*i/3
            s, theta = arc.point(step/m)
            # Tangent test from the homogeneous gradient, divided by 3.
            u, v = cos(phi + theta), sin(phi + theta)
            err = s*s-a - 2*x*u*(v+a*s) + y*(v*v-u*u-2*a*s*v)
            da += err/3
            dx -= 2*sin(phi)*err/3
            dy += 2*cos(phi)*err/3
        if max(abs(da), abs(dx), abs(dy)) < 1e-15:
            return a, x, y
        a, x, y = a+da, x+dx, y+dy
    raise ArithmeticError("contact iteration failed")


def fibers(m, params, n):
    a, x, y = params
    arc = Arc(a, n)
    directions = []
    for j in range(m):
        i = -((6*j + m) // (2*m))
        s, theta = arc.point((3*j + i*m)/(3*m))
        phi = theta + 2*pi*i/3
        angle = atan2(sin(phi)-s*y, cos(phi)-s*x) % pi
        directions.append((angle, j))
    directions.sort()
    gaps = [((v-u) % pi, j, k) for (u, j), (v, k) in
            zip(directions, directions[1:] + directions[:1])]
    near = [(j, k) for gap, j, k in gaps if gap < 1e-11]
    if any(1e-11 <= gap < 1e-9 for gap, _, _ in gaps):
        raise ArithmeticError("ambiguous angular gap")
    if len({z for pair in near for z in pair}) != 2*len(near):
        raise ArithmeticError("projected fiber contains at least three labels")
    if any((2*j+k) % m and (j+2*k) % m for j, k in near):
        raise ArithmeticError("candidate pair is not a tangent")
    return {tuple(sorted(pair)) for pair in near}


def check(m, expected, steps=None):
    previous = None
    for n in (128, 256):
        params = six(m, n) if steps is None else prescribed(m, steps, n)
        pairs = fibers(m, params, n)
        if len(pairs) != expected or (previous is not None and pairs != previous):
            raise ArithmeticError((m, expected, params, pairs, previous))
        previous = pairs
    print(f"M={m}, j={expected}, k=0, (a,bx,by)={params}, pairs={sorted(pairs)}")


if __name__ == "__main__":
    check(15, 6)
    check(18, 6)
    check(90, 6)
    check(90, 3, (1, 2, 3))
    check(90, 4, (1, 2, -2))
    for m, sign in ((91, 1), (92, -1)):
        check(m, 3, (1, sign/3, 2*sign/3))
        check(m, 4, (1, sign/3, -sign/3))
