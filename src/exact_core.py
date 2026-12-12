"""Exact arithmetic core for the zero-float verifier.

Everything here is exact: Python ints, fractions.Fraction, a formal multiquadratic
ring over Q, Gaussian-integer matrices with an explicit common denominator, and a
small sparse polynomial ring with Fraction coefficients.  No float is ever created
(see the AST audit in verify_zero_float.py).  mpmath.iv (outward-rounded interval
arithmetic, 55 digits) is used only to *certify signs* of explicit real algebraic
numbers.
"""
from fractions import Fraction as Fr

from mpmath import iv

iv.dps = 55


def ivq(q):
    """Exact rational -> tight mpmath interval (outward rounded)."""
    q = Fr(q)
    return iv.mpf(q.numerator) / q.denominator


# ---------------------------------------------------------------------------
# Formal multiquadratic ring  Q[s_1..s_k] / (s_i^2 - r_i)
# ---------------------------------------------------------------------------
_SQ_CACHE = {}


def _rational_sqrts(rad):
    """For each radicand that is the square of a rational, its non-negative root, else None.
    Folding such generators keeps the formal ring reduced (e.g. sqrt(1-u) at u = 1)."""
    if rad not in _SQ_CACHE:
        out = []
        for r in rad:
            a, b = isqrt_exact(r.numerator), isqrt_exact(r.denominator)
            out.append(Fr(a, b) if (a is not None and b is not None) else None)
        _SQ_CACHE[rad] = tuple(out)
    return _SQ_CACHE[rad]


class MQ:
    """Element of Q[s_1,...,s_k]/(s_i^2 - r_i), stored as {bitmask: Fraction}.

    An identity proved in this formal ring holds for every real specialisation
    s_i = sqrt(r_i) (r_i >= 0), because evaluation is a ring homomorphism.
    """

    __slots__ = ("rad", "c")
    __hash__ = None

    def __init__(self, rad, c=None):
        self.rad = tuple(Fr(r) for r in rad)
        sq = _rational_sqrts(self.rad)
        out = {}
        for m, v in (c or {}).items():
            v = Fr(v)
            for i, q in enumerate(sq):
                if q is not None and (m >> i) & 1:
                    v *= q
                    m ^= 1 << i
            out[m] = out.get(m, 0) + v
        self.c = {m: v for m, v in out.items() if v != 0}

    @staticmethod
    def const(rad, q):
        return MQ(rad, {0: Fr(q)})

    @staticmethod
    def gen(rad, i):
        return MQ(rad, {1 << i: Fr(1)})

    def _co(self, o):
        return o if isinstance(o, MQ) else MQ(self.rad, {0: Fr(o)})

    def __add__(self, o):
        o = self._co(o)
        c = dict(self.c)
        for m, v in o.c.items():
            c[m] = c.get(m, 0) + v
        return MQ(self.rad, c)

    __radd__ = __add__

    def __neg__(self):
        return MQ(self.rad, {m: -v for m, v in self.c.items()})

    def __sub__(self, o):
        return self + (-self._co(o))

    def __rsub__(self, o):
        return self._co(o) - self

    def __mul__(self, o):
        o = self._co(o)
        c = {}
        for m1, v1 in self.c.items():
            for m2, v2 in o.c.items():
                f = v1 * v2
                both, i = m1 & m2, 0
                while both:
                    if both & 1:
                        f *= self.rad[i]
                    both >>= 1
                    i += 1
                m = m1 ^ m2
                c[m] = c.get(m, 0) + f
        return MQ(self.rad, c)

    __rmul__ = __mul__

    def __truediv__(self, q):
        assert not isinstance(q, MQ), "division only by rationals"
        return self * (Fr(1) / Fr(q))

    def is_zero(self):
        return not self.c

    def __eq__(self, o):
        return (self - self._co(o)).is_zero()

    def is_rational(self):
        return set(self.c) <= {0}

    def rational(self):
        assert self.is_rational(), self.c
        return self.c.get(0, Fr(0))

    def to_iv(self):
        s = [iv.sqrt(ivq(r)) for r in self.rad]
        tot = iv.mpf(0)
        for m, v in self.c.items():
            t = ivq(v)
            for i in range(len(self.rad)):
                if (m >> i) & 1:
                    t = t * s[i]
            tot = tot + t
        return tot

    def __repr__(self):
        return "MQ(%r)" % self.c


# ---------------------------------------------------------------------------
# Quaternions over any commutative ring (tuples (w, x, y, z), Hamilton ij = k)
# ---------------------------------------------------------------------------
def qmul(a, b):
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    return (a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
            a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
            a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1,
            a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0)


def qconj(a):
    return (a[0], -a[1], -a[2], -a[3])


def qadd(a, b):
    return tuple(x + y for x, y in zip(a, b))


def qsub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def qsc(s, a):
    return tuple(s * x for x in a)


def qdot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2] + a[3] * b[3]


def qn2(a):
    return qdot(a, a)


def qprod(*xs):
    out = xs[0]
    for x in xs[1:]:
        out = qmul(out, x)
    return out


def qone(zero=0, one=1):
    return (one, zero, zero, zero)


def stereo_unit_quat(v):
    """Rational point of S^3 from a rational 3-vector (inverse stereographic map)."""
    r = sum(Fr(t) * Fr(t) for t in v)
    den = 1 + r
    return ((1 - r) / den, 2 * Fr(v[0]) / den, 2 * Fr(v[1]) / den, 2 * Fr(v[2]) / den)


# ---------------------------------------------------------------------------
# Gaussian-integer matrices with an explicit common denominator S^k
# An element is (M, k): the unitary M / S^k, with M a tuple of rows of (re, im).
# ---------------------------------------------------------------------------
class MatGroup:
    """U(N) elements represented exactly as Gaussian-integer matrices over S^k."""

    def __init__(self, N, S):
        self.N, self.S = N, S
        self.one = (tuple(tuple((S if i == j else 0, 0) for j in range(N)) for i in range(N)), 1)

    def mm(self, A, B):
        N = self.N
        out = []
        for i in range(N):
            row = []
            Ai = A[i]
            for j in range(N):
                re = im = 0
                for t in range(N):
                    ar, ai = Ai[t]
                    br, bi = B[t][j]
                    re += ar * br - ai * bi
                    im += ar * bi + ai * br
                row.append((re, im))
            out.append(tuple(row))
        return tuple(out)

    def mul(self, x, y):
        return (self.mm(x[0], y[0]), x[1] + y[1])

    def inv(self, x):
        M, k = x
        N = self.N
        return (tuple(tuple((M[j][i][0], -M[j][i][1]) for j in range(N)) for i in range(N)), k)

    def add(self, x, y):
        assert x[1] == y[1]
        return (tuple(tuple((a[0] + b[0], a[1] + b[1]) for a, b in zip(r, s))
                      for r, s in zip(x[0], y[0])), x[1])

    def zero(self, k):
        N = self.N
        return (tuple(tuple((0, 0) for _ in range(N)) for _ in range(N)), k)

    def retr(self, x):
        """(1/N) Re tr, exact."""
        M, k = x
        return Fr(sum(M[i][i][0] for i in range(self.N)), self.N * self.S ** k)

    def hs2(self, x):
        """Normalised Hilbert-Schmidt norm squared (1/N) tr(X X^*), exact."""
        M, k = x
        return Fr(sum(a * a + b * b for r in M for (a, b) in r), self.N * self.S ** (2 * k))

    def cost(self, x):
        return 1 - self.retr(x)

    def is_unitary(self, x):
        p = self.mul(x, self.inv(x))
        M, k = p
        Sk = self.S ** k
        return all(M[i][j] == ((Sk if i == j else 0), 0) for i in range(self.N) for j in range(self.N))

    def parts(self, x):
        """Exact split of X = c I + A + H (scalar, anti-Hermitian, Hermitian-traceless-in-the-
        real-trace-sense parts).  Returns (c, |A|^2, |H|^2) with normalised HS norms."""
        M, k = x
        N = self.N
        den = self.S ** k
        c = Fr(sum(M[i][i][0] for i in range(N)), N * den)
        a2 = Fr(0)
        h2 = Fr(0)
        for i in range(N):
            for j in range(N):
                xr, xi = Fr(M[i][j][0], den), Fr(M[i][j][1], den)
                yr, yi = Fr(M[j][i][0], den), Fr(M[j][i][1], den)
                # A = (X - X^*)/2, H = (X + X^*)/2 - c I ; (X^*)_{ij} = conj(X_{ji})
                ar, ai = (xr - yr) / 2, (xi + yi) / 2
                hr, hi = (xr + yr) / 2, (xi - yi) / 2
                if i == j:
                    hr -= c
                a2 += ar * ar + ai * ai
                h2 += hr * hr + hi * hi
        return c, a2 / N, h2 / N


def quat_to_mat(q, D):
    """Integer quaternion q with |q|^2 = D^2  ->  SU(2) matrix (q/D) as (M, 1) over S = D."""
    a, b, c, d = q
    return (((a, b), (c, d)), ((-c, d), (a, -b))), 1


def integer_quaternions(D):
    """All integer quaternions of norm D^2 (so q/D in SU(2))."""
    out = []
    R = range(-D, D + 1)
    for a in R:
        for b in R:
            rest = D * D - a * a - b * b
            if rest < 0:
                continue
            for c in R:
                r2 = rest - c * c
                if r2 < 0:
                    continue
                s = isqrt_exact(r2)
                if s is None:
                    continue
                out.append((a, b, c, s))
                if s:
                    out.append((a, b, c, -s))
    return out


def isqrt_exact(n):
    if n < 0:
        return None
    lo, hi = 0, n + 1
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid * mid <= n:
            lo = mid
        else:
            hi = mid
    return lo if lo * lo == n else None


GAUSS5 = [(3, 4), (3, -4), (-3, 4), (-3, -4), (4, 3), (4, -3), (-4, 3), (-4, -3),
          (5, 0), (-5, 0), (0, 5), (0, -5)]
ROT5 = [(3, 4), (4, 3), (-3, 4), (4, -3), (0, 5), (5, 0), (-4, 3), (3, -4)]


def random_unitary(G, rng, depth=None):
    """Exact random U(N) element: a word in diagonal Gaussian-unit phases and rational
    plane rotations, every factor with denominator 5.  Returns (M, k) over S = 5."""
    N = G.N
    assert G.S == 5
    depth = depth or (2 * N)
    acc = None
    for _ in range(depth):
        diag = tuple(tuple((GAUSS5[rng.randrange(12)] if i == j else (0, 0)) for j in range(N))
                     for i in range(N))
        p, q = ROT5[rng.randrange(len(ROT5))]
        i0 = rng.randrange(N - 1) if N > 1 else 0
        rot = [[(5 if i == j else 0, 0) for j in range(N)] for i in range(N)]
        if N > 1:
            rot[i0][i0], rot[i0][i0 + 1] = (p, 0), (-q, 0)
            rot[i0 + 1][i0], rot[i0 + 1][i0 + 1] = (q, 0), (p, 0)
        rot = tuple(tuple(r) for r in rot)
        fac = G.mul((diag, 1), (rot, 1))
        acc = fac if acc is None else G.mul(acc, fac)
    return acc


# ---------------------------------------------------------------------------
# Sparse multivariate polynomials over Q (for symbolic polynomial identities)
# ---------------------------------------------------------------------------
class Poly:
    """Sparse polynomial in n variables with Fraction coefficients."""

    __slots__ = ("t", "n")
    __hash__ = None

    def __init__(self, n, t=None):
        self.n = n
        self.t = {m: Fr(c) for m, c in (t or {}).items() if c != 0}

    @staticmethod
    def var(i, n):
        e = [0] * n
        e[i] = 1
        return Poly(n, {tuple(e): 1})

    @staticmethod
    def const(c, n):
        return Poly(n, {(0,) * n: c})

    def _co(self, o):
        return o if isinstance(o, Poly) else Poly(self.n, {(0,) * self.n: o})

    def __add__(self, o):
        o = self._co(o)
        t = dict(self.t)
        for m, c in o.t.items():
            t[m] = t.get(m, 0) + c
        return Poly(self.n, t)

    __radd__ = __add__

    def __neg__(self):
        return Poly(self.n, {m: -c for m, c in self.t.items()})

    def __sub__(self, o):
        return self + (-self._co(o))

    def __rsub__(self, o):
        return self._co(o) - self

    def __mul__(self, o):
        o = self._co(o)
        t = {}
        for m1, c1 in self.t.items():
            for m2, c2 in o.t.items():
                m = tuple(a + b for a, b in zip(m1, m2))
                t[m] = t.get(m, 0) + c1 * c2
        return Poly(self.n, t)

    __rmul__ = __mul__

    def __pow__(self, k):
        out = self._co(1)
        for _ in range(k):
            out = out * self
        return out

    def is_zero(self):
        return not self.t

    def __eq__(self, o):
        return (self - self._co(o)).is_zero()
