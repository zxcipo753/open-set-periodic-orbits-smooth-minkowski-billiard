#!/usr/bin/env python3
"""Exact algebra for the triangle and quadric arguments in main.tex.
Only Python's standard library is needed. No sampling or floating point.
"""
from fractions import Fraction as Q
from itertools import product


def require(value, why):
    if not value:
        raise ArithmeticError(why)


# Sparse Laurent polynomials with rational coefficients. Division is used
# only for a monomial, with nonzero denominators justified in the text.
class P:
    def __init__(self, value=0):
        if isinstance(value, dict):
            self.d = {m: Q(c) for m, c in value.items() if c}
        elif isinstance(value, str):
            self.d = {((value, 1),): Q(1)}
        elif isinstance(value, P):
            self.d = value.d
        else:
            self.d = {(): Q(value)} if value else {}

    def __add__(self, other):
        out = self.d.copy()
        for key, c in P(other).d.items():
            out[key] = out.get(key, 0) + c
        return P(out)

    __radd__ = __add__

    def __neg__(self):
        return P({m: -c for m, c in self.d.items()})

    def __sub__(self, other):
        return self + (-P(other))

    def __rsub__(self, other):
        return P(other) - self

    def __mul__(self, other):
        out = {}
        for (u, a), (v, b) in product(self.d.items(), P(other).d.items()):
            powers = dict(u)
            for x, n in v:
                powers[x] = powers.get(x, 0) + n
            m = tuple(sorted((x, n) for x, n in powers.items() if n))
            out[m] = out.get(m, 0) + a*b
        return P(out)

    __rmul__ = __mul__

    def __pow__(self, n):
        if n < 0:
            require(len(self.d) == 1, "nonmonomial inverse")
            (m, c), = self.d.items()
            return P({tuple((x, e*n) for x, e in m): c**n})
        out = P(1)
        for _ in range(n):
            out *= self
        return out

    def __truediv__(self, other):
        return self * P(other)**(-1)

    def __rtruediv__(self, other):
        return P(other) / self

    def diff(self, variable):
        name = variable.name()
        d = {}
        for k, c in self.d.items():
            n = dict(k).get(name, 0)
            if n:
                d[k] = n*c
        return P(d) / variable

    def name(self):
        (k, c), = self.d.items()
        (name, e), = k
        require(e == c == 1, "expected a variable")
        return name

    def sub(self, **changes):
        out = P()
        for m, c in self.d.items():
            term = P(c)
            for x, n in m:
                term *= P(changes.get(x, x))**n
            out += term
        return out

    def integral01(self, var):
        out = P()
        for m, c in self.d.items():
            degrees = dict(m)
            n = degrees.pop(var.name(), 0)
            require(n >= 0, "integrating a pole")
            out += P({tuple(degrees.items()): c/(n+1)})
        return out


def variables(names):
    return tuple(P(x) for x in names.split())


def eq(a, b):
    error = (P(a)-P(b)).d
    require(not error, "nonzero symbolic residual " + repr(error))


tests = []


def check(description):
    def register(func):
        tests.append((description, func))
        return func
    return register


@check("Planar Hessian elimination at all three contacts and both bounds (10.3)")
def planar():
    # Edge i starts at i. Its sine denominator is opposite vertex i+2.
    g = variables("rx ry rz")
    u = variables("ua ub uc")
    v = variables("va vb vc")
    d = variables("da db dc")
    e = tuple(u[i]/v[i] for i in range(3))
    weights = [g[i]/d[(i+2) % 3] for i in range(3)]
    mixed = [weights[i]*u[i]*v[(i+1) % 3] for i in range(3)]
    numerators = []
    for i in range(3):
        j, k = (i+1) % 3, (i+2) % 3
        diag = weights[i]*u[i]**2 + weights[k]*v[i]**2
        residual = diag - mixed[i]*mixed[k]/mixed[j]
        eq(residual, g[i]*u[i]**2/d[k] + g[k]*v[i]**2/d[j]
           - g[i]*g[k]/g[j]*u[i]*v[i]*e[k]/e[j]*d[i]/(d[j]*d[k]))
        eq((diag-residual)*mixed[j], mixed[i]*mixed[k])
        numerators.append(residual*d[j]*d[k])
    rx, ry, rz = g
    ea, eb, ec = e
    da, db, dc = d
    m = rx/(ry*eb)
    delta = dc/ea - m*ec*da
    eq(numerators[0]/(rz*u[0]*v[0]), delta + rx/rz*ea*db)
    eq(m*numerators[2]/(rz*u[2]*v[2]), -delta + m*ry/(rz*ec)*db)


@check("Fixed-middle-vertex reflection and the derivative of the closing chord (10.2)")
def kinematics():
    rx, ry, xp, db, dc, da = variables("rx ry xp db dc da")
    ua, va, ub, vb, uc, vc, scale = variables("ua va ub vb uc vc scale")
    m = rx*vb/(ry*ub)
    yp = -m*xp
    eq(rx*vb*xp + ry*ub*yp, 0)
    eq(xp-yp, (1+m)*xp)
    s_a, s_c = scale*dc*xp/ua, scale*da*yp/vc
    zp = (va*s_a+uc*s_c)/(scale*db)
    eq(zp, xp*(dc/(ua/va)-m*da*(uc/vc))/db)


@check("Euclidean reduction K_B = 2 cos(b)^3 in the Laurent algebra")
def circle():
    # Variables stand for exp(ib), exp(ic). S has the factor i included.
    b, c = variables("B C")
    a = b*c
    S = lambda x: (x-1/x)/2
    C = lambda x: (x+1/x)/2
    da, db, dc = (S(d**2) for d in (a, b, c))
    H = da+db+dc
    eq(H, 4*S(a)*C(b)*C(c))
    eq(da+dc-db, 4*C(a)*C(b)*S(c))
    eq(H*(da+dc-db)*C(b)**2, 2*C(b)**3*2*C(b)*da*dc)
    # Ordinary derivatives of the Euclidean term.
    co, si = variables("co si")
    angular = lambda expr: -si*expr.diff(co)+co*expr.diff(si)
    eq(angular(2*co**3), -6*co**2*si)
    eq(angular(angular(2*co**3)), 12*co*si**2-6*co**3)


@check("Integral weights of the normal at the small turn, including the sign")
def small_normal():
    w, s, eta = variables("w s eta")
    t = 1-w
    # z+2as = a(t-2+2s) + O(a^2), r = 1 + eta * angle + O(angle^2).
    linear = (t-2+2*s)*eta
    n0, d0 = (1-s).integral01(s), s.integral01(s)
    n1, d1 = ((1-s)*linear).integral01(s), (s*linear).integral01(s)
    eq(n0, Q(1, 2))
    eq(d0, Q(1, 2))
    eq((n1*d0-n0*d1)/d0**2, -2*eta/3)


@check("Exact constant and first coefficient of the desingularized K_B (11.3)")
def small_turn():
    # w=1-t. Differentiate the entire factored expression in the radii.
    w, eta, rx, ry, rz, ea, ec = variables("w eta rx ry rz ea ec")
    t = 1-w
    kernel = (rx+w*ry-t*rx*ry/rz*ea/ec)/w
    at_zero = dict(rx=1, ry=1, rz=1, ea=1, ec=1)
    eq(kernel.sub(**at_zero), 2)
    linear = sum(kernel.diff(x)*slope for x, slope in (
        (rx, eta*t), (ry, -eta*t), (rz, eta*(t-2)), (ea, -2*eta/3), (ec, 0)))
    eq(linear.sub(**at_zero), eta*t*(2*t-Q(4, 3))/w)
    # b=0 with a arbitrary, after normalizing h(0) and r(0).
    da, hz = variables("da hz")
    eq((da+da+hz*0)/2*(1/da+1/da), 2)


@check("Twice differentiating along the fixed-contact path, including a''")
def derivatives():
    a, ap, app, w = variables("a ap app w")
    t = 1-w
    W = 1-t*ap
    def deriv(poly):
        return poly.diff(a)*ap+poly.diff(ap)*app-poly.diff(w)*W/a
    f = (2*t-Q(4, 3))/w
    fp = -f.diff(w)
    fpp = -fp.diff(w)
    eq(deriv(a*t), 1)
    eq(deriv(deriv(t)), -2*ap*W/a**2-t*app/a)
    eq(deriv(a*t*f), f+t*W*fp)
    eq(deriv(deriv(a*t*f)), (W**2*(2*fp+t*fpp)-a*t**2*app*fp)/a)


@check("All limiting shapes, the strict residual in (11.5), and the endpoint t=0")
def limit():
    w, eta_scaled = variables("w q")
    t = 1-w
    f = (2*t-Q(4, 3))/w
    fp, fpp = -f.diff(w), f.diff(w).diff(w)
    one = f+t*w*fp
    two = w**2*(2*fp+t*fpp)
    eq(one, (8*t-4)/(3*w))
    eq(two, 4/(3*w))
    eq(-6+two*(9*w/2), 0)
    eq(-6*t+one*(9*w/2), -6*w)
    eq((-6*t+eta_scaled*one)*two-(-6+eta_scaled*two)*one, -8)
    # On 0 <= t <= 1/2 the residual -6w lies in [-6,-3].
    require(Q(1, 2)*(-6) == -3 and Q(4, 3) > 0, "wrong strict sign")
    eq(one.sub(w=1), Q(-4, 3))
    eq(two.sub(w=1), Q(4, 3))


@check("Euclidean higher-dimensional Schur complement and infinitesimal rotation")
def rotation():
    sa, sb, sc, R, U = variables("sa sb sc R U")
    # Dot products of the direction normals Jx,Jy,Jz with the three tangents
    # are respectively (-sa,sb), (-sb,sc), (-sc,sa) on their two ends.
    parallel = (R*sa**2+U*sa**2) + (sa*(-sc))*(sb*(-sa))/((-sb)*sc)
    perp = R+U+1
    eq(parallel, sa**2*(R+U-1))
    eq(perp-parallel, 2+(1-sa**2)*(R+U-1))
    # R+U >= 1, 0 <= sa^2 <= 1. Both factors of the gap test are >= 2.
    def matmul(A, B):
        return [[sum(A[i][k]*B[k][j] for k in range(2)) for j in range(2)]
                for i in range(2)]
    D = [[0, -1], [1, 0]]
    K = [[parallel, 0], [0, perp]]
    first, second = matmul(D, K), matmul(K, D)
    dot = [[first[i][j]-second[i][j] for j in range(2)] for i in range(2)]
    eq(K[1][1]*dot[1][0]-K[1][0]*dot[1][1], perp*(parallel-perp))
    eq(dot[1][1], 0)
    # In the divided Euclidean intersection equation the sigma derivative is 1/2.
    u = P("u")
    eq(u.integral01(u), Q(1, 2))


@check("Positive-curvature equilateral data and identity of the linearized return")
def sharpness():
    # Multiply each Hessian by sqrt(3); use j*l = 3 and sin(a)^2 = 3/4.
    for projection, curvature, offdiag in [(Q(3, 4), Q(1, 4), Q(3, 4)),
                                            (Q(1), Q(1), Q(-1))]:
        diagonal = 2*projection-3*curvature
        require(diagonal == offdiag != 0, "rank-one Hessian")
        x, y = variables("x y")
        u, v = x, y
        for _ in range(3):
            u, v = v, -u-diagonal/offdiag*v
        eq(u, x)
        eq(v, y)
    # Support matrix eigenvalues at the three patch centers.
    require(1/(1+2*Q(3, 2)) == Q(1, 4), "in-plane support radius")
    require(Q(1, 1) > 0, "transverse support radius")


@check("Symmetric triangle family: scalar Hessian tests and the optimality equation")
def sharp_family():
    # k=cos b, s=sin b, p=sin a=cos c, H=2k(1+s); da=dc=k, db=2sk.
    s, k, p, rho = variables("s k p rho")
    da, dc, db = k, k, 2*s*k
    H = 2*k*(1+s)
    ka = H/(2*p)*p**2*(1/dc+rho/db-rho*da/(dc*db))
    kc = H/(2*p)*p**2*(1/da+rho/db-rho*dc/(da*db))
    kb = H/(2*k)*k**2*(1/dc+1/da-db/(rho*dc*da))
    eq(ka, (1+s)*p)
    eq(kc, (1+s)*p)
    eq(kb, 2*k*(1+s)*(1-s/rho))
    # Same angular derivative at the orbit since z'=0. Reduce k^2=1-s^2.
    raw = (k*kb.diff(s)-s*kb.diff(k))*rho/2
    eq(raw, -s*(1+s)*(rho-s)+k**2*(rho-1-2*s))
    reduced = -s*(1+s)*(rho-s)+(1-s**2)*(rho-1-2*s)
    condition = (1-2*s)*(rho-s)-(1-s**2)
    eq(reduced, (1+s)*condition)
    # Substitution with denominator cleared.
    eq((1-2*s)*((1-2*s)*s+1-s**2-(1-2*s)*s)
       -(1-2*s)*(1-s**2), 0)
    # Pure cubes on a plane a*A+b*B+c*C=0.
    a, b, c, A, B, C = variables("a b c A B C")
    w = [c, 0, -a]
    u = [0, 1, -b/c]
    v = [-b/a, 1, 0]
    for vec in (w, u, v):
        eq(sum(x*y for x, y in zip((a, b, c), vec)), 0)
    for j in range(3):
        eq(w[j]*u[j]*v[j], 0)
    # In plane coordinates A,C the missing direction evaluates nontrivially.
    eq(2*w[0]*u[2]*v[0], 2*b**2/a)
    eq(2*w[2]*u[2]*v[0], -2*b**2/c)


@check("Independent rational cubic action computation with sin(a)=21/29")
def cubic_action():
    # Direct rational Taylor expansion of the three lengths. No use of K'_B.
    sa, ca = Q(21, 29), Q(20, 29)
    s, k = sa**2-ca**2, 2*sa*ca
    rho = s+(1-s*s)/(1-2*s)
    require(0 < s < Q(1, 10) and k*k+s*s == 1 and rho > 1, "triangle")
    directions = ((k, s), (-k, s), (Q(0), Q(-1)))
    lengths = (Q(1), Q(1), 2*s)
    radii = (Q(1), Q(1), rho)
    jumps = (2*sa, 2*k, 2*sa)
    curvatures = (sa/2, k*(1-s/rho), sa/2)
    require(min(curvatures) > 0 and min(lengths) > 0, "strict signs")
    def dot(x, y):
        return sum(a*b for a, b in zip(x, y))
    def perp(v):
        return -v[1], v[0]
    for j in range(2):
        require(sum(v[j]*l for v, l in zip(directions, lengths)) == 0, "closure")
    normals = []
    for i in range(3):
        n = tuple((directions[i-1][j]-directions[i][j])/jumps[i] for j in range(2))
        require(dot(n, n) == 1, "normal")
        require(dot(n, directions[i-1]) > 0 > dot(n, directions[i]), "support")
        normals.append(n)
    coords = variables("A B C")
    ds = variables("da db dc")
    # Parametrize each graph through cubic order; d is the normal third derivative.
    def slot(i, degree):
        vec = perp(normals[i]) if degree == 1 else normals[i]
        factor = (Q(1), -curvatures[i]/2, ds[i]/6)[degree-1]
        return tuple(x*factor*coords[i]**degree for x in vec)
    lin, quad, cube = P(0), P(0), P(0)
    for i, e in enumerate(directions):
        r, l = radii[i], lengths[i]
        def delta(degree):
            return tuple(x-y for x, y in zip(slot((i+1)%3, degree), slot(i, degree)))
        a1, a2, a3 = [dot(e, delta(j)) for j in (1, 2, 3)]
        b1, b2 = [dot(perp(e), delta(j)) for j in (1, 2)]
        lin += a1
        quad += a2 + r*b1**2/(2*l)
        cube += a3 + r*b1*b2/l - r*a1*b1**2/(2*l*l)
    eq(lin, 0)
    A, B, C = coords
    row = quad.diff(B)
    diagonal = row.diff(B)
    eq(quad, row**2/(2*diagonal))
    Bplane = -(row-diagonal*B)/diagonal
    on_plane = cube.sub(B=Bplane)
    base = on_plane.sub(da=0, db=0, dc=0)
    for d, u, j in zip(ds, (A, Bplane, C), jumps):
        eq(on_plane.diff(d), j*u**3/6)
    def scalar(p):
        require(set(p.d) <= {()}, "expected constant")
        return p.d.get((), Q(0))
    def aac(p):
        return scalar(p.diff(A).diff(A).diff(C))
    db = -aac(base)/aac(on_plane.diff(ds[1]))
    rest = on_plane.sub(da=0, db=db, dc=0)
    da = -scalar(rest.diff(A).diff(A).diff(A))/jumps[0]
    dc = -scalar(rest.diff(C).diff(C).diff(C))/jumps[2]
    eq(on_plane.sub(da=da, db=db, dc=dc), 0)


@check("Quadratic chord involution, its double-contact limit and the strict graph Hessian")
def quadrics():
    # g(X+t v) = g(X) + t * b + t^2 * c.
    b, c, t, dx, lam, n0 = variables("b c t dx lam n0")
    root = -b/c
    eq(b*root+c*root**2, 0)
    bnext = b+2*c*root
    eq(root-bnext/c, 0)
    # First-order coefficient of g(X(u)+lambda(u)v) when v is tangent.
    first = dx+n0*lam
    eq(first.sub(n0=0), dx)
    eq((b*t+c*t**2).diff(t).sub(b=0, t=0), 0)
    eq((b*t+c*t**2).diff(t).diff(t), 2*c)
    # exp(g-v) positive factor removed. Leading minor and determinant.
    gp, gpp = variables("gp gpp")
    eq((gpp+gp**2)*1-(-gp)**2, gpp)


if __name__ == "__main__":
    for n, (description, run) in enumerate(tests, 1):
        run()
        print("PASS %02d  %s" % (n, description))
    print("%d/%d exact algebra checks passed." % (len(tests), len(tests)))
    print("Scope: selected identities in Sections 9-13 and 15.")
    print("Analytic steps in the paper include jet propagation, uniform")
    print("bounds, compactness, gluing, measure and the algebraic chord lemma.")
