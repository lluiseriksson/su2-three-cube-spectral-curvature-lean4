#!/usr/bin/env python3
"""Zero-float exact verification layer for

  "Sharp Non-Abelian SU(2) Three-Cube Spectral-Curvature Inequality, Abelian
   Zero-Monopole Dichotomy, Exact d-Dimensional Yang-Mills Equation-of-Motion
   Deficit, and Critical 4D Non-Perturbative Block-Decimation Monotonicity"
  (L. Eriksson).

Arithmetic: Python int, fractions.Fraction, a formal multiquadratic ring over Q,
Gaussian-integer matrices with explicit denominators, and mpmath.iv (55 digits,
outward rounding) for sign certificates of explicit algebraic numbers.
No float, no numpy, no math module (AST audit: section S0).

What this layer is and is not.
  * Polynomial identities in free variables are checked SYMBOLICALLY (Poly) - these
    checks are proofs of the identities.
  * Identities on the unitary group (constrained variables) are checked EXACTLY on
    many random exact rational/Gaussian-rational group elements; the proofs are in
    the paper and (for SU(2)) in Lean.
  * Inequalities are checked exactly on samples (evidence, not proof); the proofs
    are in the paper / Lean.
  * Integer walk censuses are exhaustive enumerations (proofs for the stated d).

Run:  python3 src/verify_zero_float.py            (full run, ~1-3 min)
      python3 src/verify_zero_float.py --quick    (reduced sample sizes)
"""
import ast
import itertools
import os
import random
import sys
import time
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from exact_core import (MQ, MatGroup, Poly, integer_quaternions, iv, ivq, qadd,  # noqa: E402
                        qconj, qdot, qmul, qn2, qprod, qsc, qsub, quat_to_mat,
                        random_unitary, stereo_unit_quat)

HERE = os.path.dirname(os.path.abspath(__file__))
RESULTS = []


def check(name, cond, detail=""):
    RESULTS.append((name, bool(cond), detail))
    if not cond:
        raise AssertionError("FAILED: %s %s" % (name, detail))
    return True


# ===========================================================================
# S0. AST audit: no float(), no float literals, no numpy / math imports
# ===========================================================================
def ast_audit(paths=None):
    paths = paths or [os.path.join(HERE, "verify_zero_float.py"), os.path.join(HERE, "exact_core.py")]
    n_float_call = n_float_lit = n_bad_import = 0
    for p in paths:
        with open(p, encoding="utf-8") as fh:
            tree = ast.parse(fh.read(), filename=p)
        for node in ast.walk(tree):
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
                n_float_call += 1
            if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
                n_float_lit += 1
            if isinstance(node, ast.Import):
                n_bad_import += sum(a.name.split(".")[0] in ("numpy", "math", "cmath", "scipy")
                                    for a in node.names)
            if isinstance(node, ast.ImportFrom) and node.module and \
                    node.module.split(".")[0] in ("numpy", "math", "cmath", "scipy"):
                n_bad_import += 1
    return (n_float_call, n_float_lit, n_bad_import)


# ===========================================================================
# S1. Walk census on Z^d (Theorem 1, combinatorial part)
# ===========================================================================
def cyclic_reduce(word):
    """Free + cyclic reduction of a word of steps (axis, sign)."""
    st = []
    for s in word:
        if st and st[-1][0] == s[0] and st[-1][1] == -s[1]:
            st.pop()
        else:
            st.append(s)
    while len(st) >= 2 and st[0][0] == st[-1][0] and st[0][1] == -st[-1][1]:
        st = st[1:-1]
    return st


def classify(word):
    r = cyclic_reduce(word)
    if not r:
        return "trivial"
    verts = []
    p = {}
    for ax, sg in r:
        verts.append(tuple(sorted(p.items())))
        p[ax] = p.get(ax, 0) + sg
        if p[ax] == 0:
            del p[ax]
    assert not p, "reduced word not closed"
    simple = len(set(verts)) == len(r)
    axes = sorted({a for a, _ in r})
    if len(r) == 4 and simple and len(axes) == 2:
        return "plaquette"
    if len(r) == 6 and simple and len(axes) == 2:
        return "rectangle"
    if len(r) == 6 and simple and len(axes) == 3:
        # vertices lie in a translate of the unit cube; the two missing cube vertices are
        # antipodal for the twisted hexagon and adjacent for the chair
        coords = [dict(v) for v in verts]
        lo = {a: min(c.get(a, 0) for c in coords) for a in axes}
        cube = {tuple(c.get(a, 0) - lo[a] for a in axes) for c in coords}
        if not all(x in (0, 1) for v in cube for x in v):
            return "other"
        missing = [v for v in itertools.product((0, 1), repeat=3) if v not in cube]
        if len(missing) == 2:
            hd = sum(x != y for x, y in zip(*missing))
            return "hexagon" if hd == 3 else ("chair" if hd == 1 else "other")
    return "other"


def census(d, k):
    """Exhaustive census of closed walks of length k from the origin of Z^d."""
    steps = [(a, s) for a in range(d) for s in (1, -1)]
    out = {}
    word = []

    def rec(rem, pos):
        dist = sum(abs(x) for x in pos)
        if dist > rem:
            return
        if rem == 0:
            c = classify(word)
            out[c] = out.get(c, 0) + 1
            return
        for a, s in steps:
            word.append((a, s))
            pos[a] += s
            rec(rem - 1, pos)
            pos[a] -= s
            word.pop()

    rec(k, [0] * d)
    return out


LEAN_TABLE = {  # M4SpectralShadows.lean: four2..six4 (trivial, plaquette, rectangle, chair, twisted, other)
    (2, 4): (28, 8, 0, 0, 0, 0), (3, 4): (66, 24, 0, 0, 0, 0), (4, 4): (120, 48, 0, 0, 0, 0),
    (2, 6): (232, 144, 24, 0, 0, 0), (3, 6): (876, 720, 72, 144, 48, 0),
    (4, 6): (2192, 2016, 144, 576, 192, 0)}
CLASSES = ("trivial", "plaquette", "rectangle", "chair", "hexagon", "other")


def binom(n, k):
    if k < 0 or k > n:
        return 0
    num = den = 1
    for i in range(k):
        num *= n - i
        den *= i + 1
    return num // den


def section_walks(dmax=5):
    tab = {}
    for d in range(1, dmax + 1):
        for k in (4, 6):
            c = census(d, k)
            tab[(d, k)] = tuple(c.get(x, 0) for x in CLASSES)
    for key, val in LEAN_TABLE.items():
        check("census d=%d k=%d matches Lean four*/six*" % key, tab[key] == val, str(tab[key]))
    for d in range(1, dmax + 1):
        check("census d=%d: no 'other' class" % d, tab[(d, 6)][5] == 0 and tab[(d, 4)][5] == 0)
    # exact-support numbers n_j (walks using exactly a fixed set of j axes), j <= 3
    n = {}
    for k in (4, 6):
        for ci in range(5):
            prev = []
            for j in range(1, 4):
                val = tab[(j, k)][ci] - sum(binom(j, i) * prev[i - 1] for i in range(1, j))
                prev.append(val)
            n[(k, ci)] = prev
    # inclusion-exclusion prediction for all d, compared to enumeration for d <= dmax
    for d in range(1, dmax + 1):
        for k in (4, 6):
            pred = tuple(sum(binom(d, j) * n[(k, ci)][j - 1] for j in range(1, 4)) for ci in range(5))
            check("inclusion-exclusion d=%d k=%d" % (d, k), pred == tab[(d, k)][:5])
    # per-instance multiplicities, all d >= 2 (polynomial identities in d)
    for d in range(2, 40):
        plaq = binom(d, 2)
        pc = sum(binom(d, j) * n[(6, 1)][j - 1] for j in range(1, 4))
        check_d = (pc == 48 * (2 * d - 1) * plaq)
        rect = sum(binom(d, j) * n[(6, 2)][j - 1] for j in range(1, 4))
        chair = sum(binom(d, j) * n[(6, 3)][j - 1] for j in range(1, 4))
        hexa = sum(binom(d, j) * n[(6, 4)][j - 1] for j in range(1, 4))
        p4 = sum(binom(d, j) * n[(4, 1)][j - 1] for j in range(1, 4))
        ok = (check_d and p4 == 8 * plaq and rect == 12 * d * (d - 1)
              and chair == 12 * (2 * d * (d - 1) * (d - 2)) and hexa == 12 * (4 * binom(d, 3)))
        if not ok:
            check("per-instance multiplicities d=%d" % d, False)
    check("per-instance multiplicities 8, 48(2d-1), 12, 12, 12 for 2<=d<40", True)
    # the total closed-walk count is the classical sum_{a} multinomials (independent check)
    for d in range(1, dmax + 1):
        for k in (4, 6):
            h = k // 2
            tot = 0
            for comp in itertools.product(range(h + 1), repeat=d):
                if sum(comp) == h:
                    m = 1
                    rest = k
                    for c in comp:
                        m *= binom(rest, c) * binom(rest - c, c)
                        rest -= 2 * c
                    tot += m
            check("total closed walks d=%d k=%d" % (d, k), tot == sum(tab[(d, k)]))
    return tab, n


# ===========================================================================
# Lattice gauge fields on the periodic torus (Z_L)^d with exact U(N) links
# ===========================================================================
class Lattice:
    def __init__(self, d, L, G, links):
        self.d, self.L, self.G, self.U = d, L, G, links
        self.V = L ** d
        self.sites = list(itertools.product(range(L), repeat=d))
        self.index = {x: i for i, x in enumerate(self.sites)}
        self.nb = [[None] * (2 * d) for _ in range(self.V)]
        for i, x in enumerate(self.sites):
            for mu in range(d):
                for t, s in ((0, 1), (1, -1)):
                    y = list(x)
                    y[mu] = (y[mu] + s) % L
                    self.nb[i][2 * mu + t] = self.index[tuple(y)]

    def step(self, i, mu, s):
        if s == 1:
            return self.U[(i, mu)], self.nb[i][2 * mu]
        j = self.nb[i][2 * mu + 1]
        return self.G.inv(self.U[(j, mu)]), j

    def path(self, i, steps):
        acc = None
        for mu, s in steps:
            u, i = self.step(i, mu, s)
            acc = u if acc is None else self.G.mul(acc, u)
        return acc, i

    def loop(self, i, steps):
        h, j = self.path(i, steps)
        assert j == i
        return h

    def cost(self, i, steps):
        return self.G.cost(self.loop(i, steps))


def plaq_steps(mu, nu):
    return [(mu, 1), (nu, 1), (mu, -1), (nu, -1)]


def rect_steps(mu, nu):  # long direction mu
    return [(mu, 1), (mu, 1), (nu, 1), (mu, -1), (mu, -1), (nu, -1)]


CUBE_FACES = ([0, 2, 6, 4], [1, 5, 7, 3], [0, 4, 5, 1], [2, 3, 7, 6], [0, 1, 3, 2], [4, 6, 7, 5])
CUBE_EQUATORS = ([0, 4, 6, 7, 3, 1], [0, 2, 6, 7, 5, 1], [0, 4, 5, 7, 3, 2], [4, 6, 2, 3, 1, 5])


def vertex_path_steps(verts, axes):
    """Vertex labels 4X+2Y+Z (Lean ThreeCube.Cube) -> list of lattice steps."""
    bit_axis = {4: axes[0], 2: axes[1], 1: axes[2]}
    steps = []
    for u, v in zip(verts, verts[1:] + verts[:1]):
        diff = u ^ v
        steps.append((bit_axis[diff], 1 if v > u else -1))
    return steps


def vertex_offset(v, axes, d):
    off = [0] * d
    for bit, ax in ((4, axes[0]), (2, axes[1]), (1, axes[2])):
        if v & bit:
            off[ax] = 1
    return off


def lattice_observables(lat):
    """Plaquette action, rectangle/chair/hexagon actions and the edge-star data."""
    d, G = lat.d, lat.G
    S = Fr(0)
    plaq_c = []
    for i in range(lat.V):
        for mu in range(d):
            for nu in range(mu + 1, d):
                c = G.retr(lat.loop(i, plaq_steps(mu, nu)))
                plaq_c.append(c)
                S += 1 - c
    Rrect = Fr(0)
    for i in range(lat.V):
        for mu in range(d):
            for nu in range(d):
                if mu != nu:
                    Rrect += lat.cost(i, rect_steps(mu, nu))
    # edge stars
    Rrect_e = Rchair_e = Rchair_geo = Fr(0)
    stars = []
    for i in range(lat.V):
        for mu in range(d):
            ps = []
            for nu in range(d):
                if nu == mu:
                    continue
                for s in (1, -1):
                    ps.append((nu, s, lat.loop(i, [(mu, 1), (nu, s), (mu, -1), (nu, -s)])))
            stars.append((i, mu, ps))
            for (n1, s1, p1), (n2, s2, p2) in itertools.combinations(ps, 2):
                c = 1 - G.retr(G.mul(p1, G.inv(p2)))
                if n1 == n2:
                    Rrect_e += c
                else:
                    Rchair_e += c
                    # explicit six-link chair boundary (shared edge removed)
                    j = lat.nb[i][2 * mu]
                    chair = [(n1, s1), (mu, -1), (n1, -s1), (n2, s2), (mu, 1), (n2, -s2)]
                    Rchair_geo += lat.cost(j, chair)
    Rhex = Sf_cubes = Fr(0)
    for i in range(lat.V):
        x = lat.sites[i]
        for axes in itertools.combinations(range(d), 3):
            for eq in CUBE_EQUATORS:
                off = vertex_offset(eq[0], axes, d)
                j = lat.index[tuple((x[t] + off[t]) % lat.L for t in range(d))]
                Rhex += lat.cost(j, vertex_path_steps(list(eq), axes))
            for fc in CUBE_FACES:
                off = vertex_offset(fc[0], axes, d)
                j = lat.index[tuple((x[t] + off[t]) % lat.L for t in range(d))]
                Sf_cubes += lat.cost(j, vertex_path_steps(list(fc), axes))
    return dict(S=S, plaq_c=plaq_c, Rrect=Rrect, Rrect_e=Rrect_e, Rchair=Rchair_e,
                Rchair_geo=Rchair_geo, Rhex=Rhex, Sf_cubes=Sf_cubes, stars=stars)


def _seed_free_spectral(lat):
    """d_4, d_6 from the covariant adjacency operator A_U on C^V (x) C^N:
       d_{2k} = sum_x sum_y ( n_k(x,y)^2 - |(A_U^k)_{xy}|_HS^2 ),  k = 2, 3,
    i.e. (tr A_1^{2k} - Re tr A_U^{2k})/N, using tr(A^{2k}) = |A^k|_F^2 (A_U is Hermitian)."""
    d, G = lat.d, lat.G
    N = G.N
    I0 = (tuple(tuple((1 if i == j else 0, 0) for j in range(N)) for i in range(N)), 0)
    dk = {4: Fr(0), 6: Fr(0)}
    moves = [(mu, s) for mu in range(d) for s in (1, -1)]
    for x in range(lat.V):
        front = {x: (I0, 1)}
        layers = {}
        for k in range(1, 4):
            new = {}
            for y, (A, cnt) in front.items():
                for mu, s in moves:
                    u, z = lat.step(y, mu, s)
                    B = G.mul(A, u)
                    if z in new:
                        new[z] = (G.add(new[z][0], B), new[z][1] + cnt)
                    else:
                        new[z] = (B, cnt)
            front = new
            layers[k] = new
        for k, key in ((2, 4), (3, 6)):
            for y, (A, cnt) in layers[k].items():
                dk[key] += cnt * cnt - G.hs2(A)
    return dk


def theorem1_check(lat, label):
    obs = lattice_observables(lat)
    dk = _seed_free_spectral(lat)
    d, V = lat.d, lat.V
    S, Rr, Rc, Rh = obs["S"], obs["Rrect"], obs["Rchair"], obs["Rhex"]
    check("[%s] d_4 = 8 S_plaq" % label, dk[4] == 8 * S)
    check("[%s] (d_6 - 6(2d-1) d_4)/12 = R_rect + R_chair + R_hex" % label,
          (dk[6] - 6 * (2 * d - 1) * dk[4]) / 12 == Rr + Rc + Rh)
    check("[%s] rectangles: geometric = edge-star pairs" % label, Rr == obs["Rrect_e"])
    check("[%s] chairs: geometric six-link loops = edge-star pairs" % label, Rc == obs["Rchair_geo"])
    check("[%s] sum_Q S_f(Q) = 2(d-2) S_plaq" % label, obs["Sf_cubes"] == 2 * (d - 2) * S)
    nplaq = d * (d - 1) * V // 2
    m = 1 - S / nplaq
    check("[%s] m = 1 - d_4/(4d(d-1)|Lambda|)" % label, m == 1 - dk[4] / (4 * d * (d - 1) * V))
    defect = Fr(0)
    sum_dev = Fr(0)
    for (i, mu, ps) in obs["stars"]:
        X = ps[0][2]
        for _, _, p in ps[1:]:
            X = lat.G.add(X, p)
        c, a2, h2 = lat.G.parts(X)
        dev = c - 2 * (d - 1) * m
        sum_dev += dev
        defect += dev * dev + a2 + h2
    check("[%s] centering sum_e sum_alpha (c - m) = 0" % label, sum_dev == 0)
    env = 2 * d * (d - 1) ** 2 * V * (1 - m * m)
    check("[%s] EoM identity R_rect + R_chair = env - defect/2" % label, Rr + Rc == env - defect / 2)
    # spectral small-field witness (Corollary 5.6)
    check("[%s] max_p (1 - c_p) <= d_4/8" % label, max(1 - c for c in obs["plaq_c"]) <= dk[4] / 8)
    check("[%s] 3-cube linear bound summed: R_hex <= (16/3)(d-2) S" % label, Rh <= Fr(16, 3) * (d - 2) * S)
    check("[%s] (d_6-6(2d-1)d_4)/12 <= env + (2/3)(d-2) d_4" % label,
          (dk[6] - 6 * (2 * d - 1) * dk[4]) / 12 <= env + Fr(2, 3) * (d - 2) * dk[4])
    check("[%s] R_rect <= 8 S" % label, Rr <= 8 * S)
    return dict(d4=dk[4], d6=dk[6], S=S, Rrect=Rr, Rchair=Rc, Rhex=Rh, m=m, defect=defect, env=env)


def random_lattice(d, L, G, rng, gen, region=None):
    links = {}
    lat0 = Lattice(d, L, G, {})
    for i, x in enumerate(lat0.sites):
        for mu in range(d):
            if region is None or all(t < region for t in x):
                links[(i, mu)] = gen()
            else:
                links[(i, mu)] = _identity(G)
    lat0.U = links
    return lat0


def _identity(G):
    N = G.N
    return (tuple(tuple((G.S if i == j else 0, 0) for j in range(N)) for i in range(N)), 1)


def su2_gen(rng, D=15):
    qs = integer_quaternions(D)
    G = MatGroup(2, D)

    def gen():
        return quat_to_mat(qs[rng.randrange(len(qs))], D)
    return G, gen


def un_gen(N, rng):
    G = MatGroup(N, 5)

    def gen():
        return random_unitary(G, rng)
    return G, gen


def section_theorem1(quick=False):
    rng = random.Random(20261212)
    out = {}
    G, gen = su2_gen(rng)
    out["SU2 d=2 L=7"] = theorem1_check(random_lattice(2, 7, G, rng, gen), "SU(2) d=2 L=7")
    G3, gen3 = un_gen(3, rng)
    out["U3 d=2 L=7"] = theorem1_check(random_lattice(2, 7, G3, rng, gen3), "U(3) d=2 L=7")
    out["SU2 d=3 L=7"] = theorem1_check(random_lattice(3, 7, G, rng, gen), "SU(2) d=3 L=7")
    if not quick:
        G2, gen2 = un_gen(2, rng)
        out["U2 d=3 L=7"] = theorem1_check(random_lattice(3, 7, G2, rng, gen2), "U(2) d=3 L=7")
        out["SU2 d=4 L=7 (random on 3^4 box)"] = theorem1_check(
            random_lattice(4, 7, G, rng, gen, region=3), "SU(2) d=4 L=7 box")
    return out


# ===========================================================================
# S3. SU(2) three-cube (Theorem 2): hexagon reduction, cyclic identities, key lemma
# ===========================================================================
def cost_q(x, y):
    return 1 - qdot(x, y)


def tri(x, y, z):
    return qmul(qmul(x, qconj(y)), z)


def hex_data(h):
    a, b, c, d, e, f = h
    W = qprod(a, qconj(b), c, qconj(d), e, qconj(f))
    z = qsub(qadd(qsub(qadd(qsub(a, b), c), d), e), f)
    Q = qn2(qsub(qadd(a, d), qadd(b, e))) + qn2(qsub(qadd(b, e), qadd(c, f))) + \
        qn2(qsub(qadd(c, f), qadd(a, d)))
    R = 2 - 2 * W[0] - qn2(z)
    Sf = cost_q(a, b) + cost_q(b, c) + cost_q(c, d) + cost_q(d, e) + cost_q(e, f) + cost_q(f, a)
    Sh = cost_q(a, d) + cost_q(b, e) + cost_q(c, f) + (1 - W[0])
    N0s = cost_q(a, b) + cost_q(d, e)
    N1s = cost_q(b, c) + cost_q(e, f)
    N2s = cost_q(c, d) + cost_q(f, a)
    v, m = qsub(c, d), qsub(a, f)
    A, B = qadd(v, m), qsub(v, m)
    D = qsub(qsub(tri(a, b, c), tri(f, e, d)), z)
    Sx = qadd(qsub(tri(c, d, e), e), qsub(tri(b, a, f), b))
    E = qadd(qadd(qsub(qsub(tri(b, a, e), tri(b, a, f)), e), f),
             qadd(qsub(qsub(c, tri(c, d, e)), b), tri(b, d, e)))
    delta = (qn2(Sx) - qn2(B)) / 2
    return dict(W=W, z=z, Q=Q, R=R, Sf=Sf, Sh=Sh, N0s=N0s, N1s=N1s, N2s=N2s, A=A, B=B, D=D,
                S=Sx, E=E, delta=delta)


def rot(h):
    return h[2:] + h[:2]


def key_lemma_holds(R, P2):
    """R <= 4 N0 N1 N2 with P2 = N0^2 N1^2 N2^2 >= 0, decided exactly."""
    return R <= 0 or R * R <= 16 * P2


def cube_vertex_loop(links, verts, mul, inv):
    acc = None
    for u, v in zip(verts, verts[1:] + verts[:1]):
        x = links[(u, v)] if (u, v) in links else inv(links[(v, u)])
        acc = x if acc is None else mul(acc, x)
    return acc


CUBE_EDGES = [(0, 1), (0, 2), (0, 4), (1, 3), (1, 5), (2, 3), (2, 6), (4, 5), (4, 6), (3, 7), (5, 7), (6, 7)]
HEX_PATHS = ([0, 1, 3, 7], [0, 2, 3, 7], [0, 2, 6, 7], [0, 4, 6, 7], [0, 4, 5, 7], [0, 1, 5, 7])


def cube_actions_q(links):
    Sf = sum(1 - cube_vertex_loop(links, list(f), qmul, qconj)[0] for f in CUBE_FACES)
    Sh = sum(1 - cube_vertex_loop(links, list(e), qmul, qconj)[0] for e in CUBE_EQUATORS)
    return Sf, Sh


def cube_hex_q(links):
    out = []
    for p in HEX_PATHS:
        acc = links[(p[0], p[1])]
        for u, v in zip(p[1:], p[2:]):
            acc = qmul(acc, links[(u, v)])
        out.append(acc)
    return tuple(out)


def rand_quat(rng, scale):
    return stereo_unit_quat([Fr(rng.randint(-scale, scale), rng.randint(1, 12)) for _ in range(3)])


def section_theorem2(quick=False):
    rng = random.Random(7)
    nsamp = 60 if quick else 400
    worst = Fr(-10)
    for t in range(nsamp):
        scale = [1, 2, 5, 20, 200][t % 5]
        links = {e: rand_quat(rng, scale) for e in CUBE_EDGES}
        h = cube_hex_q(links)
        Sf_c, Sh_c = cube_actions_q(links)
        H = hex_data(h)
        assert Sf_c == H["Sf"] and Sh_c == H["Sh"]
        assert all(qn2(x) == 1 for x in h)
        # P1: 4 Sf - 2 Sh = Q - R
        assert 4 * H["Sf"] - 2 * H["Sh"] == H["Q"] - H["R"]
        # R = 2<z,D> + |D|^2
        assert H["R"] == 2 * qdot(H["z"], H["D"]) + qn2(H["D"])
        # norm identities
        assert qn2(H["D"]) + qn2(H["E"]) == 4 * H["N0s"] * H["N1s"]
        assert qn2(H["A"]) + qn2(H["B"]) == 4 * H["N2s"]
        # cyclic identities [D,A] = R + J, [E,S] = -J
        J = hex_data(rot(h))["delta"] + hex_data(rot(rot(h)))["delta"]
        assert qdot(H["D"], H["A"]) == H["R"] + J
        assert qdot(H["E"], H["S"]) == -J
        # factorisations D_factor, E_factor
        p, tt, w, l = qsub(h[0], h[1]), qsub(h[2], h[1]), qsub(h[4], h[5]), qsub(h[4], h[3])
        assert H["D"] == qsub(qprod(p, qconj(h[1]), tt), qprod(w, qconj(h[4]), l))
        assert H["E"] == qadd(qprod(h[1], qconj(p), w), qprod(tt, qconj(l), h[4]))
        P2 = H["N0s"] * H["N1s"] * H["N2s"]
        assert key_lemma_holds(H["R"], P2)
        exc = H["Sh"] - 2 * H["Sf"]
        assert exc <= 0 or exc * exc <= Fr(4, 27) * H["Sf"] ** 3
        assert 3 * H["Sh"] <= 8 * H["Sf"] and H["Sh"] <= 2 * H["Sf"] + 2 and H["Sh"] <= 8
        if H["Sf"] > 0:
            worst = max(worst, (exc * exc if exc > 0 else -exc * exc) / H["Sf"] ** 3)
    # adversarial class: (a,b,c,conj a,conj b,conj c), the shape of the extremal family
    worst_adv = Fr(-10)
    for t in range(nsamp):
        x, y, z = (rand_quat(rng, [1, 2, 4][t % 3]) for _ in range(3))
        h = (x, y, z, qconj(x), qconj(y), qconj(z))
        H = hex_data(h)
        assert 4 * H["Sf"] - 2 * H["Sh"] == H["Q"] - H["R"]
        assert key_lemma_holds(H["R"], H["N0s"] * H["N1s"] * H["N2s"])
        exc = H["Sh"] - 2 * H["Sf"]
        assert exc <= 0 or exc * exc <= Fr(4, 27) * H["Sf"] ** 3
        if H["Sf"] > 0 and exc > 0:
            worst_adv = max(worst_adv, exc * exc / H["Sf"] ** 3)
    check("SU(2) adversarial conjugate-pair cubes: key lemma + sharp bound, max (Sh-2Sf)_+^2/Sf^3 = %s"
          % worst_adv, Fr(0) < worst_adv <= Fr(4, 27))
    check("SU(2) cube->hexagon reduction (Cube.faces/equators), P1, R_cubic, DE/AB norms, [D,A]=R+J, [E,S]=-J on %d exact cubes" % nsamp, True)
    check("SU(2) key lemma and sharp bound on %d exact cubes (max (Sh-2Sf)^2_+/Sf^3 = %s <= 4/27)"
          % (nsamp, worst), worst <= Fr(4, 27))
    return worst_adv


def family_frame(u):
    """Frame of ThreeCube.Family over Q[sqrt3, sqrt(1-u), sqrt(2+u)]."""
    u = Fr(u)
    rad = (Fr(3), 1 - u, 2 + u)
    r3, p1, p2 = MQ.gen(rad, 0), MQ.gen(rad, 1), MQ.gen(rad, 2)
    # p = sqrt((1-u)/12) = sqrt(1-u) * sqrt3 / 6, q = sqrt((2+u)/12) = sqrt(2+u) * sqrt3 / 6
    p = p1 * r3 * Fr(1, 6)
    q = p2 * r3 * Fr(1, 6)
    g = (2 + u) * r3 * p
    k = u * q
    l_ = r3 * (u * q)
    t = u * p
    return g, k, l_, t, rad


def family_hex(u):
    g, k, l_, t, rad = family_frame(u)
    z0 = MQ.const(rad, 0)
    x = (g, 2 * k, z0, t)
    y = (g, k, -l_, -t)
    z = (g, -k, -l_, t)
    return (x, y, z, qconj(x), qconj(y), qconj(z)), (g, k, l_, t)


def section_family(us=None):
    us = us or [Fr(0), Fr(1, 9), Fr(1, 7), Fr(1, 5), Fr(1, 4), Fr(1, 3), Fr(1, 2), Fr(3, 5), Fr(2, 3),
                Fr(3, 4), Fr(5, 6), Fr(9, 10), Fr(99, 100), Fr(1)]
    for u in us:
        h, (g, k, l_, t) = family_hex(u)
        assert g * g == 1 - u * u * (3 + u) / 4 and k * k == u * u * (2 + u) / 12
        assert l_ * l_ == 3 * k * k and t * t == u * u * (1 - u) / 12
        assert 6 * k * l_ * t == g * u ** 3 / 2
        assert all(qn2(x) == 1 for x in h)
        H = hex_data(h)
        faces = [cost_q(h[i], h[(i + 1) % 6]) for i in range(6)]
        eqs = [cost_q(h[0], h[3]), cost_q(h[1], h[4]), cost_q(h[2], h[5]), 1 - H["W"][0]]
        assert all(f == u * u / 2 for f in faces) and all(e == u * u * (3 + u) / 2 for e in eqs)
        assert H["Sf"] == 3 * u * u and H["Sh"] == 6 * u * u + 2 * u ** 3
        assert H["Q"] == 0
        # N_i^2 = u^2, so 4 N0 N1 N2 = 4 u^3 (u >= 0): key-lemma equality
        assert H["N0s"] == u * u and H["N1s"] == u * u and H["N2s"] == u * u
        assert H["R"] == 4 * u ** 3
        assert tri(h[0], h[1], h[2])[0] == g
        P = tri(h[0], h[1], h[2])
        assert H["W"] == qmul(P, P)
        # the realised twelve-link cube (Cube.realize): identity links on the two stars
        one = (MQ.const(g.rad, 1), MQ.const(g.rad, 0), MQ.const(g.rad, 0), MQ.const(g.rad, 0))
        a, b, c, d, e, f = h
        links = {(0, 1): one, (0, 2): one, (0, 4): one, (1, 3): a, (1, 5): f, (2, 3): b, (2, 6): c,
                 (4, 5): e, (4, 6): d, (3, 7): one, (5, 7): one, (6, 7): one}
        Sf_c, Sh_c = cube_actions_q(links)
        assert Sf_c == 3 * u * u and Sh_c == 6 * u * u + 2 * u ** 3
        # sharp curve: 2 s + (2/(3 sqrt3)) s^{3/2} at s = 3u^2 equals 6u^2 + 2u^3 (u >= 0)
    check("sphaleron family: units, uniform costs u^2/2 and u^2(3+u)/2, Q=0, R=4N0N1N2, (Sf,Sh)=(3u^2,6u^2+2u^3) "
          "on %d rational u in [0,1] (exact in Q[sqrt3,sqrt(1-u),sqrt(2+u)])" % len(us), True)
    # endpoint u = 1: all four equator holonomies equal the centre element -1
    h, _ = family_hex(Fr(1))
    W = hex_data(h)["W"]
    straight = [qmul(h[i], qconj(h[i + 3])) for i in range(3)]
    m1 = (-1, 0, 0, 0)
    check("endpoint u=1: W = -1 and y_i conj(y_{i+3}) = -1 (Z2 centre on all equators), (Sf,Sh)=(3,8)",
          W == m1 and all(s == m1 for s in straight))
    # u = 0: vacuum
    h0, _ = family_hex(Fr(0))
    check("u=0: all six hexagon links are the identity", all(x == (1, 0, 0, 0) for x in h0))
    # optimality of constants: equality at u=1 forces C >= 2/(3 sqrt 3) and key constant >= 4
    c_star = Fr(2, 3)  # c_* = (2/3) / sqrt3 ; certified via interval below
    lhs = 8 - 2 * 3  # Sh - 2Sf at endpoint
    cs = ivq(c_star) / iv.sqrt(3) * iv.sqrt(27)  # c_* * Sf^{3/2} with Sf = 3
    check("endpoint saturates: Sh - 2Sf = 2 = c_* * 3^{3/2}  (interval)", (cs - lhs).a <= 0 <= (cs - lhs).b)
    return True


def section_sun_embedding():
    """SU(n) lower bound C_n >= sqrt(n/2) c_*: embed the family block-diagonally."""
    for n in (2, 3, 4, 5):
        for u in (Fr(1, 3), Fr(1, 2), Fr(1)):
            h, _ = family_hex(u)
            H = hex_data(h)
            # costs scale by 2/n under SU(2) -> SU(n) block embedding (trace of identity block cancels)
            Sf_n, Sh_n = Fr(2, n) * H["Sf"].rational(), Fr(2, n) * H["Sh"].rational()
            exc = Sh_n - 2 * Sf_n
            # claim: exc = sqrt(n/2) c_* Sf_n^{3/2}, i.e. exc^2 = (n/2) (4/27) Sf_n^3
            assert exc * exc == Fr(n, 2) * Fr(4, 27) * Sf_n ** 3
    check("SU(n) embedding: (Sh-2Sf)^2 = (n/2)(4/27) Sf^3 along the embedded family, n=2..5", True)


# ===========================================================================
# S4. U(N) three-cube: linear bound 3 Sh <= 8 Sf via identity (*) in four pole gauges
# ===========================================================================
POLE_PAIRS = ((0, 7), (1, 6), (2, 5), (4, 3))


def cube_paths(p, q):
    """The six shortest vertex paths from p to its antipode q, in the cyclic order where
    consecutive paths differ by one face."""
    bits = [b for b in (4, 2, 1)]
    paths = []
    for perm in itertools.permutations(bits):
        v, path = p, [p]
        for b in perm:
            v ^= b
            path.append(v)
        paths.append(path)
    # cyclic order: consecutive permutations differ by an adjacent transposition
    order = [paths[0]]
    rest = paths[1:]
    while rest:
        last = order[-1]
        for i, cand in enumerate(rest):
            if sum(1 for x, y in zip(last, cand) if x != y) == 1:
                order.append(rest.pop(i))
                break
        else:
            raise AssertionError
    return order


def section_un_cube(quick=False):
    rng = random.Random(99)
    nsamp = 20 if quick else 80
    for N in (2, 3):
        G = MatGroup(N, 5)
        for _ in range(nsamp):
            links = {e: random_unitary(G, rng, depth=2) for e in CUBE_EDGES}
            Sf = sum(G.cost(cube_vertex_loop(links, list(f), G.mul, G.inv)) for f in CUBE_FACES)
            Sh = sum(G.cost(cube_vertex_loop(links, list(e), G.mul, G.inv)) for e in CUBE_EQUATORS)
            straight_total = Fr(0)
            for p, q in POLE_PAIRS:
                ys = []
                for path in cube_paths(p, q):
                    acc = None
                    for u, v in zip(path, path[1:]):
                        x = links[(u, v)] if (u, v) in links else G.inv(links[(v, u)])
                        acc = x if acc is None else G.mul(acc, x)
                    ys.append(acc)
                fc = sum(1 - G.retr(G.mul(ys[i], G.inv(ys[(i + 1) % 6]))) for i in range(6))
                st = sum(1 - G.retr(G.mul(ys[i], G.inv(ys[i + 3]))) for i in range(3))
                assert fc == Sf  # the six consecutive pairs are the six faces
                assert st <= 2 * Sf  # identity (*): 4 Sf - 2 st = |z|^2 + Q >= 0
                straight_total += st
            assert straight_total == 3 * Sh  # each equator is straight in exactly 3 pole gauges
            assert 3 * Sh <= 8 * Sf and Sh <= 8
    check("U(2), U(3) cubes: face/straight-equator reduction in all 4 pole gauges, "
          "sum of straight = 3 Sh, 3 Sh <= 8 Sf (%d exact cubes each)" % nsamp, True)
    # identity (*) in R^4 coordinates, symbolically (any real inner product space reduces to this
    # computation by bilinearity; Lean: ThreeCube.p1_star)
    n = 24
    X = [Poly.var(i, n) for i in range(n)]
    ys = [X[4 * i:4 * i + 4] for i in range(6)]

    def sub(a, b):
        return [x - y for x, y in zip(a, b)]

    def add(a, b):
        return [x + y for x, y in zip(a, b)]

    def nsq(a):
        out = Poly.const(0, n)
        for x in a:
            out = out + x * x
        return out
    a, b, c, d, e, f = ys
    lhs = 2 * (nsq(sub(a, b)) + nsq(sub(b, c)) + nsq(sub(c, d)) + nsq(sub(d, e)) + nsq(sub(e, f))
               + nsq(sub(f, a))) - (nsq(sub(a, d)) + nsq(sub(b, e)) + nsq(sub(c, f)))
    zz = sub(add(sub(add(sub(a, b), c), d), e), f)
    rhs = nsq(zz) + nsq(sub(add(a, d), add(b, e))) + nsq(sub(add(b, e), add(c, f))) + \
        nsq(sub(add(c, f), add(a, d)))
    check("identity (*) symbolically in 24 variables", lhs == rhs)


# ===========================================================================
# S5. U(1) (Theorem 3): exact counterexample, cube realisation, dichotomy
# ===========================================================================
R23 = (Fr(2), Fr(3))  # Q[sqrt2, sqrt3]


def cs12(k):
    """(cos, sin)(k pi / 12) exactly in Q[sqrt2, sqrt3]."""
    s2, s3 = MQ.gen(R23, 0), MQ.gen(R23, 1)
    s6 = s2 * s3
    base = {0: (MQ.const(R23, 1), MQ.const(R23, 0)),
            1: ((s6 + s2) * Fr(1, 4), (s6 - s2) * Fr(1, 4)),
            2: (s3 * Fr(1, 2), MQ.const(R23, Fr(1, 2))),
            3: (s2 * Fr(1, 2), s2 * Fr(1, 2)),
            4: (MQ.const(R23, Fr(1, 2)), s3 * Fr(1, 2)),
            5: ((s6 - s2) * Fr(1, 4), (s6 + s2) * Fr(1, 4)),
            6: (MQ.const(R23, 0), MQ.const(R23, 1))}
    k %= 24
    sign = 1
    if k >= 12:
        k -= 12
        sign = -1
    if k <= 6:
        c, s = base[k]
    else:
        c0, s0 = base[12 - k]
        c, s = -c0, s0
    return (sign * c, sign * s)


def cmul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def cinv(x):
    return (x[0], -x[1])


def angles_model(th, cos):
    a, b, c, d, e, f = th
    Sf = 6 - sum(cos(x) for x in th)
    Sh = 4 - (cos(a + c + e) + cos(a + c + f) + cos(a + d + e) + cos(a + d + f))
    return Sf, Sh


def u1_cube_from_links(links):
    """Outward face holonomies (x=0, x=1, y=0, y=1, z=0, z=1) and hexagon holonomies of a
    U(1) cube with complex unit links (exact)."""
    def loop(verts):
        return cube_vertex_loop(links, verts, cmul, cinv)
    # outward orientations of the six faces (vertex labels 4X+2Y+Z)
    faces = {"a": [0, 1, 3, 2], "b": [4, 6, 7, 5], "c": [0, 4, 5, 1], "d": [2, 3, 7, 6],
             "e": [0, 2, 6, 4], "f": [1, 5, 7, 3]}
    fh = {k: loop(v) for k, v in faces.items()}
    eqs = [loop(list(e)) for e in CUBE_EQUATORS]
    return fh, eqs


def section_u1():
    # (1) Lean Angles model <-> genuine twelve-link U(1) cube, exactly, on Gaussian-rational links
    rng = random.Random(5)
    units = [(Fr(3, 5), Fr(4, 5)), (Fr(4, 5), Fr(-3, 5)), (Fr(5, 13), Fr(12, 13)), (Fr(-8, 17), Fr(15, 17)),
             (Fr(1), Fr(0)), (Fr(0), Fr(1)), (Fr(-1), Fr(0)), (Fr(7, 25), Fr(-24, 25))]
    for _ in range(200):
        links = {e: units[rng.randrange(len(units))] for e in CUBE_EDGES}
        fh, eqs = u1_cube_from_links(links)
        prod = fh["a"]
        for k in "bcdef":
            prod = cmul(prod, fh[k])
        assert prod == (1, 0)  # Bianchi: total outward flux is 0 mod 2 pi
        # equators = products of the three outward faces at a corner of face a (up to inversion)
        pred = [cmul(cmul(fh["a"], fh[x]), fh[y]) for x, y in (("c", "e"), ("c", "f"), ("d", "e"), ("d", "f"))]
        assert sorted(p[0] for p in pred) == sorted(q[0] for q in eqs)
    check("U(1) cube: Re(hexagons) = Re(products of 3 outward faces at the corners of face a) "
          "(Lean Angles model), Bianchi product = 1, 200 exact cubes", True)

    # (2) the zero-monopole large-angle counterexample, exactly in Q[sqrt2, sqrt3]
    th12 = (11, -7, -1, -1, -1, -1)  # multiples of pi/12, opposite pairs (a,b),(c,d),(e,f)
    check("counterexample: total angle 0 (q = 0) and all |theta_i| < pi", sum(th12) == 0 and all(abs(t) < 12 for t in th12))
    Sf, Sh = angles_model(th12, lambda k: cs12(k)[0])
    s2, s3 = MQ.gen(R23, 0), MQ.gen(R23, 1)
    gap = Sh - 2 * Sf
    target = s2 * s3 + 4 * s2 - 8
    check("counterexample: Sh - 2 Sf = sqrt6 + 4 sqrt2 - 8 exactly", gap == target)
    # positivity: (sqrt6 + 4 sqrt2)^2 = 38 + 16 sqrt3 > 64  <=>  16 sqrt3 > 26  <=>  768 > 676
    check("counterexample: sqrt6 + 4sqrt2 - 8 > 0 (exact: 768 > 676)", 16 * 16 * 3 > 26 * 26 and 38 + 0 < 64)
    ivg = target.to_iv()
    check("counterexample: interval enclosure of sqrt6+4sqrt2-8 has positive lower end (iv, 55 digits)",
          ivg.a > 0, str(ivg))
    # realise the counterexample on a genuine twelve-link U(1) cube: links on the hexagon edges
    # (identity on both stars), found by matching outward face angles
    sol = realise_u1_faces(th12)
    check("counterexample realised by explicit twelve-link U(1) cube (face holonomies e^{i theta})", sol is not None)

    # (3) threshold point: all angles pi/3 (= 4 pi/12): q = 1, Sf = 3, Sh = 8
    Sf3, Sh3 = angles_model((4,) * 6, lambda k: cs12(k)[0])
    check("threshold point theta_i = pi/3: Sf = 3, Sh = 8, total = 2 pi (q = 1)",
          Sf3 == 3 and Sh3 == 8 and 6 * 4 == 24)

    # (4) dichotomy below threshold on the exact grid theta_i in (pi/12) Z, |theta_i| <= 3, q = 0
    worst = None
    cnt = 0
    for th in itertools.product(range(-3, 4), repeat=5):
        last = -sum(th)
        if abs(last) > 3:
            continue
        th6 = th + (last,)
        Sf, Sh = angles_model(th6, lambda k: cs12(k)[0])
        g = (Sh - 2 * Sf).to_iv()
        assert g.b <= 0 or (Sh - 2 * Sf).is_zero()
        cnt += 1
    check("below threshold: Sh <= 2 Sf on all %d zero-charge grid points |theta_i| <= pi/4" % cnt, True)
    # closed-threshold grid |theta_i| <= pi/3 with q = 0
    cnt = 0
    for th in itertools.product(range(-4, 5), repeat=5):
        last = -sum(th)
        if abs(last) > 4:
            continue
        Sf, Sh = angles_model(th + (last,), lambda k: cs12(k)[0])
        assert (Sh - 2 * Sf).is_zero() or (Sh - 2 * Sf).to_iv().b <= 0
        cnt += 1
    check("closed threshold: Sh <= 2 Sf on all %d zero-charge grid points |theta_i| <= pi/3" % cnt, True)

    # (5) product identity Sh = 4 - 4 prod cos(half differences) for q = 0 (interval check)
    rng = random.Random(11)
    for _ in range(100):
        th = [ivq(Fr(rng.randint(-300, 300), 100)) for _ in range(5)]
        th.append(-(th[0] + th[1] + th[2] + th[3] + th[4]))
        a, b, c, d, e, f = th
        Sh = 4 - (iv.cos(a + c + e) + iv.cos(a + c + f) + iv.cos(a + d + e) + iv.cos(a + d + f))
        rhs = 4 - 4 * iv.cos((a - b) / 2) * iv.cos((c - d) / 2) * iv.cos((e - f) / 2)
        diff = Sh - rhs
        assert diff.a <= 0 <= diff.b and diff.delta < ivq(Fr(1, 10 ** 40))
    check("product identity Sh = 4 - 4 cos((a-b)/2) cos((c-d)/2) cos((e-f)/2) for q=0 (100 interval checks)", True)
    # (6) contrast: SU(2) family excess 2u^3 > 0 for every u > 0 (no small-field threshold)
    check("SU(2) contrast: Sh - 2Sf = 2u^3 > 0 along the family for all rational u in (0,1]",
          all(6 * u * u + 2 * u ** 3 - 2 * 3 * u * u == 2 * u ** 3 > 0 for u in (Fr(1, 1000), Fr(1, 7), Fr(1))))
    return gap


def realise_u1_faces(th12):
    """Explicit U(1) twelve-link cube whose outward face angles are th12 (multiples of pi/12).
    Star links at vertices 0 and 7 are 1; the six hexagon links are solved for exactly."""
    one = (MQ.const(R23, 1), MQ.const(R23, 0))
    # unknown angles (multiples of pi/12) on hexagon edges 13, 15, 23, 26, 45, 46
    target = dict(zip("abcdef", th12))
    # Linear solve over Z/24: outward face angle = signed sum of its edge angles.
    edges = [(1, 3), (1, 5), (2, 3), (2, 6), (4, 5), (4, 6)]
    faces = {"a": [0, 1, 3, 2], "b": [4, 6, 7, 5], "c": [0, 4, 5, 1], "d": [2, 3, 7, 6],
             "e": [0, 2, 6, 4], "f": [1, 5, 7, 3]}

    def signed(face):
        coef = {e: 0 for e in edges}
        for u, v in zip(face, face[1:] + face[:1]):
            if (u, v) in coef:
                coef[(u, v)] += 1
            elif (v, u) in coef:
                coef[(v, u)] -= 1
        return coef
    rows = {k: signed(v) for k, v in faces.items()}
    # brute force over the first five faces' constraints (the sixth follows from Bianchi)
    for x in itertools.product(range(24), repeat=3):
        # parametrise: choose angles of 13, 15, 23 freely, solve the rest from faces a, c, e
        ang = {(1, 3): x[0], (1, 5): x[1], (2, 3): x[2]}
        # face a: 0-1-3-2: +13 -23 ; face c: 0-4-5-1: +45 -15 ; face e: 0-2-6-4: +26 -46
        ra = (rows["a"][(1, 3)] * ang[(1, 3)] + rows["a"][(2, 3)] * ang[(2, 3)]) % 24
        if ra != target["a"] % 24:
            continue
        for y in range(24):
            ang[(4, 5)] = y
            if (rows["c"][(4, 5)] * y + rows["c"][(1, 5)] * ang[(1, 5)]) % 24 != target["c"] % 24:
                continue
            for z in range(24):
                ang[(2, 6)] = z
                w = None
                for w0 in range(24):
                    if (rows["e"][(2, 6)] * z + rows["e"][(4, 6)] * w0) % 24 == target["e"] % 24:
                        w = w0
                        break
                ang[(4, 6)] = w
                ok = all(sum(rows[k][e] * ang[e] for e in edges) % 24 == target[k] % 24 for k in "abcdef")
                if ok:
                    links = {e: one for e in CUBE_EDGES}
                    for e in edges:
                        links[e] = cs12(ang[e])
                    fh, eqs = u1_cube_from_links(links)
                    for k in "abcdef":
                        assert fh[k] == cs12(target[k])
                    Sf = sum(1 - fh[k][0] for k in "abcdef")
                    Sh = sum(1 - e[0] for e in eqs)
                    s2, s3 = MQ.gen(R23, 0), MQ.gen(R23, 1)
                    assert Sh - 2 * Sf == s2 * s3 + 4 * s2 - 8
                    return ang
    return None


# ===========================================================================
# S6. Theorem 4: D_3 >= 0 vs D_4 = -448/27 (symbolic + genuine lattice realisations)
# ===========================================================================
def D3(a, b, c):
    m = (a + b + c) * Fr(1, 3)
    return Fr(2, 3) * ((a - b) ** 2 + (b - c) ** 2 + (c - a) ** 2) + 4 * (a * b * c - m ** 3)


def D4(c01, c02, c03, c12, c13, c23):
    m = (c01 + c02 + c03 + c12 + c13 + c23) * Fr(1, 6)
    cv = (2 * (c01 + c02 + c03) - 6 * m) ** 2 + (2 * (c01 + c12 + c13) - 6 * m) ** 2 + \
         (2 * (c02 + c12 + c23) - 6 * m) ** 2 + (2 * (c03 + c13 + c23) - 6 * m) ** 2
    pc = c01 * c02 * c12 + c01 * c03 * c13 + c02 * c03 * c23 + c12 * c13 * c23
    return Fr(1, 2) * cv + 4 * (pc - 4 * m ** 3), cv, m


def constant_flux_lattice(d, L, n):
    """Abelian constant flux: plaquette angle (2 pi / 4) n[(mu,nu)] in plane mu<nu, realised on
    the periodic torus by U_nu(x) = i^{sum_{mu<nu} n_{mu nu} x_mu}  (requires 4 | L)."""
    assert L % 4 == 0
    G = MatGroup(1, 1)
    powers = [((1, 0),), ((0, 1),), ((-1, 0),), ((0, -1),)]
    lat = Lattice(d, L, G, {})
    for i, x in enumerate(lat.sites):
        for nu in range(d):
            e = sum(n.get((mu, nu), 0) * x[mu] for mu in range(nu)) % 4
            lat.U[(i, nu)] = ((powers[e],), 0)
    return lat


def per_site_D(lat):
    obs = lattice_observables(lat)
    d, V = lat.d, lat.V
    nplaq = d * (d - 1) * V // 2
    m = 1 - obs["S"] / nplaq
    env = 2 * d * (d - 1) ** 2 * V * (1 - m * m) + 4 * binom(d, 3) * V * (1 - m ** 3)
    Dd = env - (obs["Rrect"] + obs["Rchair"] + obs["Rhex"])
    defect = Fr(0)
    eom = Fr(0)
    for (i, mu, ps) in obs["stars"]:
        X = ps[0][2]
        for _, _, p in ps[1:]:
            X = lat.G.add(X, p)
        c, a2, h2 = lat.G.parts(X)
        defect += (c - 2 * (d - 1) * m) ** 2
        eom += a2 + h2
    return Dd / V, m, defect / V, eom / V


def section_theorem4(quick=False):
    # symbolic: D3 certificate and self-dual reduction (RealLift.D3_certificate, M4.self_dual)
    n = 3
    a, b, c = (Poly.var(i, n) for i in range(n))
    u, v, w = 1 - a, 1 - b, 1 - c
    check("D3 certificate (symbolic)", D3(a, b, c) == Fr(1, 27) * ((4 * (u + v) + w) * (u + v - 2 * w) ** 2 + 27 * w * (u - v) ** 2))
    m_, al, be = Poly.var(0, 3), Poly.var(1, 3), Poly.var(2, 3)
    ga = -al - be
    val, cv, mm = D4(m_ + al, m_ + be, m_ + ga, m_ + ga, m_ + be, m_ + al)
    check("Hodge-dual subspace: mean = m, c_var4 = 0, D4 = 16(-m/2 (a^2+b^2+g^2) + a b g) (symbolic)",
          mm == m_ and cv == Poly.const(0, 3) and val == 16 * (-m_ * Fr(1, 2) * (al * al + be * be + ga * ga) + al * be * ga))
    val, cv, mm = D4(Fr(-1), 1, 1, 1, 1, Fr(-1))
    check("Z2 dual-plane point (-1,1,1,1,1,-1): m = 1/3, c_var4 = 0, D4 = -448/27 < 0",
          mm == Fr(1, 3) and cv == 0 and val == Fr(-448, 27) and val < 0)
    # genuine lattice realisations (abelian constant flux, exact Gaussian integers)
    cosv = [1, 0, -1, 0]
    planes3 = [(0, 1), (0, 2), (1, 2)]
    for ns in itertools.product(range(4), repeat=3):
        n = dict(zip(planes3, ns))
        lat = constant_flux_lattice(3, 4, n)
        Dsite, m, cvar, eom = per_site_D(lat)
        cs = [cosv[k] for k in ns]
        assert eom == 0
        assert Dsite == D3(Fr(cs[0]), Fr(cs[1]), Fr(cs[2])) and Dsite >= 0
    check("d=3 constant-flux lattices (all 64 Z4 fluxes, L=4): per-site D_3 = polynomial >= 0, D*F = 0", True)
    planes4 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    dual = []
    for x, y, z in itertools.product(range(4), repeat=3):
        dual.append((x, y, z, z, y, x))  # c01=c23, c02=c13, c03=c12
    if quick:
        dual = dual[:12] + [(2, 0, 0, 0, 0, 2)]
    neg = []
    for ns in dual:
        lat = constant_flux_lattice(4, 4, dict(zip(planes4, ns)))
        Dsite, m, cvar, eom = per_site_D(lat)
        cs = [Fr(cosv[k]) for k in ns]
        val, cv, mm = D4(*cs)
        assert eom == 0 and cvar == 0 and Dsite == val
        if Dsite < 0:
            neg.append((ns, Dsite))
    check("d=4 Hodge-dual constant-flux lattices (L=4): c_var = 0, D*F = 0, per-site D_4 = polynomial", True)
    z2 = [x for x in neg if x[0] == (2, 0, 0, 0, 0, 2)]
    check("d=4: Z2 dual-plane lattice (flux pi in planes 01, 23) has per-site D_4 = -448/27",
          len(z2) == 1 and z2[0][1] == Fr(-448, 27))
    # full Theorem-1 spectral check on the Z2 lattice at L = 8 (L >= 7)
    lat8 = constant_flux_lattice(4, 8, {(0, 1): 2, (2, 3): 2})
    dk = _seed_free_spectral(lat8)
    obs = lattice_observables(lat8)
    V = lat8.V
    ok = dk[4] == 8 * obs["S"] and (dk[6] - 42 * dk[4]) / 12 == obs["Rrect"] + obs["Rchair"] + obs["Rhex"]
    m = 1 - dk[4] / (48 * V)
    env = 72 * V * (1 - m * m) + 16 * V * (1 - m ** 3)
    D4spec = env - (dk[6] - 42 * dk[4]) / 12
    check("Z2 lattice L=8, d=4: walk identities hold and D_4 computed from (d_4, d_6) alone is -448/27 per site",
          ok and D4spec / V == Fr(-448, 27))
    return neg


# ===========================================================================
# S7. Theorem 5: block decimation
# ===========================================================================
def section_block_identities(quick=False):
    rng = random.Random(3)
    nsamp = 50 if quick else 300
    # SU(2): RealLift.twoLine_block_identity, quaternion form, plus the S_1 identity
    for _ in range(nsamp):
        a, b, c, d = (rand_quat(rng, [1, 3, 30][rng.randrange(3)]) for _ in range(4))
        one = (Fr(1), Fr(0), Fr(0), Fr(0))
        S2 = (1 - qmul(a, b)[0]) + (1 - qmul(qmul(a, b), qconj(qmul(c, d)))[0]) + (1 - c[0]) + (1 - d[0])
        Sc = 1 - qmul(c, d)[0]
        S1 = (1 - a[0]) + (1 - b[0]) + (1 - qmul(a, qconj(c))[0]) + (1 - qmul(b, qconj(d))[0])

        def res(x, y):
            return qsub(qsub(qsc(2, x), y), one)
        assert 4 * (S2 - Sc) == qn2(res(qmul(a, b), qmul(c, d))) + qn2(res(c, qmul(c, d)))
        assert 4 * S1 - Sc == Fr(1, 2) * qn2(res(c, qmul(c, d))) + qn2(res(a, c)) + qn2(res(b, d))
        # rectangle: 2 cost X + 2 cost Y - cost XY = (1/2) |XY - 2X + 1|^2
        X, Y = a, b
        lhs = 2 * (1 - X[0]) + 2 * (1 - Y[0]) - (1 - qmul(X, Y)[0])
        assert lhs == Fr(1, 2) * qn2(qadd(qsub(qmul(X, Y), qsc(2, X)), one))
    check("SU(2): 4(S2-Sc) = |2ab-cd-1|^2+|2c-cd-1|^2, 4S1-Sc = (1/2)|2c-cd-1|^2+|2a-c-1|^2+|2b-d-1|^2, "
          "rectangle SOS (%d exact samples)" % nsamp, True)
    # U(N), N = 2, 3: same identities with normalised Hilbert-Schmidt norms
    for N in (2, 3):
        G = MatGroup(N, 5)
        for _ in range(nsamp // 5):
            a, b, c, d = (random_unitary(G, rng, depth=2) for _ in range(4))
            one = _identity_k(G, 2 * 2)

            def lift(x, k):  # x with exponent k_x -> exponent k
                M, kx = x
                f = G.S ** (k - kx)
                return (tuple(tuple((p * f, q * f) for p, q in r) for r in M), k)

            def comb(terms, k):  # sum coef * element, all lifted to exponent k
                acc = G.zero(k)
                for coef, x in terms:
                    M, _ = lift(x, k)
                    acc = G.add(acc, (tuple(tuple((coef * p, coef * q) for p, q in r) for r in M), k))
                return acc
            ab, cd = G.mul(a, b), G.mul(c, d)
            S2 = G.cost(ab) + G.cost(G.mul(ab, G.inv(cd))) + G.cost(c) + G.cost(d)
            Sc = G.cost(cd)
            S1 = G.cost(a) + G.cost(b) + G.cost(G.mul(a, G.inv(c))) + G.cost(G.mul(b, G.inv(d)))
            k = max(ab[1], cd[1], one[1])
            r1 = comb([(2, ab), (-1, cd), (-1, one)], k)
            r2 = comb([(2, c), (-1, cd), (-1, one)], k)
            r3 = comb([(2, a), (-1, c), (-1, one)], k)
            r4 = comb([(2, b), (-1, d), (-1, one)], k)
            assert 4 * (S2 - Sc) == G.hs2(r1) + G.hs2(r2)
            assert 4 * S1 - Sc == Fr(1, 2) * G.hs2(r2) + G.hs2(r3) + G.hs2(r4)
    check("U(2), U(3): both block identities with normalised HS norms (%d exact samples each)" % (nsamp // 5), True)


def _identity_k(G, k):
    N = G.N
    return (tuple(tuple((G.S ** k if i == j else 0, 0) for j in range(N)) for i in range(N)), k)


def block_map(lat, sigma):
    """Decimation: (B_sigma U)_mu(x) = U_mu(2x+sigma) U_mu(2x+sigma+e_mu) on (Z_{L/2})^d."""
    d, L, G = lat.d, lat.L, lat.G
    M = L // 2
    coarse = Lattice(d, M, G, {})
    for i, x in enumerate(coarse.sites):
        y = tuple((2 * x[t] + sigma[t]) % L for t in range(d))
        j = lat.index[y]
        for mu in range(d):
            u1, j1 = lat.step(j, mu, 1)
            u2, _ = lat.step(j1, mu, 1)
            coarse.U[(i, mu)] = G.mul(u1, u2)
    return coarse


def translate(lat, a):
    d, L = lat.d, lat.L
    new = Lattice(d, L, lat.G, {})
    for i, x in enumerate(lat.sites):
        y = lat.index[tuple((x[t] + a[t]) % L for t in range(d))]
        for mu in range(d):
            new.U[(i, mu)] = lat.U[(y, mu)]
    return new


def wilson(lat):
    d = lat.d
    return sum(lat.cost(i, plaq_steps(mu, nu)) for i in range(lat.V)
               for mu in range(d) for nu in range(mu + 1, d))


def rect_total(lat):
    d = lat.d
    return sum(lat.cost(i, rect_steps(mu, nu)) for i in range(lat.V)
               for mu in range(d) for nu in range(d) if mu != nu)


def block_tree_check(lat, rng, trials=10):
    """In a 2x2 block (gauge-invariant tree variables): S_1 = 4 fine plaquettes,
    S_2 = 4 fine rectangles, S_coarse = the 2x2 loop."""
    d, G = lat.d, lat.G
    for _ in range(trials):
        i = rng.randrange(lat.V)
        mu, nu = rng.sample(range(d), 2)
        mu, nu = min(mu, nu), max(mu, nu)
        # vertices (p, q) = x + p e_mu + q e_nu ; tree: all nu-edges + bottom mu-edges
        def site(p, q):
            j = i
            for _ in range(p):
                j = lat.nb[j][2 * mu]
            for _ in range(q):
                j = lat.nb[j][2 * nu]
            return j

        def tpath(p, q):  # tree path from (0,0) to (p,q): along bottom then up
            steps = [(mu, 1)] * p + [(nu, 1)] * q
            return steps

        def inv_steps(st):
            return [(a, -s) for a, s in reversed(st)]

        def free(p, q):  # loop: tree to (p,q), mu-edge to (p+1,q), tree back
            st = tpath(p, q) + [(mu, 1)] + inv_steps(tpath(p + 1, q))
            return lat.loop(i, st)
        a, b, c, dd = free(0, 1), free(1, 1), free(0, 2), free(1, 2)
        S1 = G.cost(a) + G.cost(b) + G.cost(G.mul(a, G.inv(c))) + G.cost(G.mul(b, G.inv(dd)))
        S2 = G.cost(G.mul(a, b)) + G.cost(G.mul(G.mul(a, b), G.inv(G.mul(c, dd)))) + G.cost(c) + G.cost(dd)
        Sc = G.cost(G.mul(c, dd))
        fine_p = sum(lat.cost(site(p, q), plaq_steps(mu, nu)) for p in (0, 1) for q in (0, 1))
        fine_r = (lat.cost(site(0, 0), rect_steps(mu, nu)) + lat.cost(site(0, 1), rect_steps(mu, nu))
                  + lat.cost(site(0, 0), rect_steps(nu, mu)) + lat.cost(site(1, 0), rect_steps(nu, mu)))
        coarse = lat.cost(i, [(mu, 1), (mu, 1), (nu, 1), (nu, 1), (mu, -1), (mu, -1), (nu, -1), (nu, -1)])
        assert S1 == fine_p and S2 == fine_r and Sc == coarse and Sc <= S2 and Sc <= 4 * S1
    return True


def section_theorem5(quick=False):
    rng = random.Random(4)
    out = {}
    configs = []
    G, gen = su2_gen(rng, D=15)
    configs.append(("SU(2) d=2 L=4", random_lattice(2, 4, G, rng, gen)))
    configs.append(("SU(2) d=3 L=4", random_lattice(3, 4, G, rng, gen)))
    configs.append(("SU(2) d=4 L=2", random_lattice(4, 2, G, rng, gen)))
    G3, gen3 = un_gen(3, rng)
    configs.append(("U(3) d=4 L=2", random_lattice(4, 2, G3, rng, gen3)))
    if not quick:
        configs.append(("SU(2) d=4 L=4", random_lattice(4, 4, G, rng, gen)))
        configs.append(("SU(2) d=5 L=2", random_lattice(5, 2, G, rng, gen)))
    for label, lat in configs:
        d = lat.d
        block_tree_check(lat, rng, trials=6)
        S = wilson(lat)
        Rr = rect_total(lat)
        sig_sum = Fr(0)
        for sigma in itertools.product((0, 1), repeat=d):
            sig_sum += wilson(block_map(lat, sigma))
        check("[%s] sum_sigma S(B_sigma U) <= 2 R_rect(U)" % label, sig_sum <= 2 * Rr)
        check("[%s] R_rect(U) <= 8 S(U)" % label, Rr <= 8 * S)
        check("[%s] (1/2^d) sum_sigma S(B_sigma U) <= 2^(4-d) S(U)" % label, sig_sum <= 16 * S)
        out[label] = (S, Rr, sig_sum)
    # expectation under the translation-invariant measure mu = uniform on the translation orbit,
    # two decimation steps on a 4D L = 4 torus (k = 1, 2)
    lat = configs[2][1] if quick else configs[4][1]
    L = lat.L
    if L == 4:
        S0 = wilson(lat)
        R0 = rect_total(lat)
        e1 = e2 = Fr(0)
        trans = list(itertools.product(range(L), repeat=4))
        for a in trans:
            t = translate(lat, a)
            b1 = block_map(t, (0,) * 4)
            e1 += wilson(b1)
            e2 += wilson(block_map(b1, (0,) * 4))
        e1 /= len(trans)
        e2 /= len(trans)
        check("4D L=4, mu = translation orbit: E S(B^2 U) <= E S(B U) <= E R_rect/8 <= E S(U)",
              e2 <= e1 <= R0 / 8 <= S0, "E S(B^2U)=%s E S(BU)=%s R/8=%s S=%s" % (e2, e1, R0 / 8, S0))
    else:
        S0 = wilson(lat)
        R0 = rect_total(lat)
        e1 = Fr(0)
        trans = list(itertools.product(range(L), repeat=4))
        for a in trans:
            e1 += wilson(block_map(translate(lat, a), (0,) * 4))
        e1 /= len(trans)
        check("4D L=2, mu = translation orbit: E S(B U) <= E R_rect/8 <= E S(U)", e1 <= R0 / 8 <= S0)
    # optimality of the constant 1 in d=4: constant abelian flux, cos phi = c
    c = Poly.var(0, 1)
    T4 = 8 * c ** 4 - 8 * c ** 2 + 1
    check("constant flux: (1 - T4(c)) = 16 (1 - c) * c^2 (1 + c)/2 (symbolic; ratio -> 1 as c -> 1)",
          1 - T4 == 16 * (1 - c) * (c * c * (1 + c) * Fr(1, 2)))
    # interval evaluation for phi = 2 pi / L at L = 10^4: ratio > 0.9999
    phi = 2 * iv.pi / 10000
    cc = iv.cos(phi)
    ratio = cc * cc * (1 + cc) / 2
    check("constant flux phi = 2pi/L, L=10^4: coarse/fine action ratio in (0.9999, 1)",
          ratio.a > ivq(Fr(9999, 10000)).b and ratio.b < 1)
    return out


# ===========================================================================
def _timed(label, fn, *a):
    t0 = time.perf_counter_ns()
    out = fn(*a)
    print("[time] %-28s %6d ms" % (label, (time.perf_counter_ns() - t0) // 1000000), flush=True)
    return out


def main(argv):
    quick = "--quick" in argv
    print("=== zero-float verifier (quick=%s) ===" % quick, flush=True)
    aud = ast_audit()
    check("AST audit (float calls, float/complex literals, numpy/math/scipy imports) = (0,0,0)",
          aud == (0, 0, 0), str(aud))
    print("AST =", aud)
    tab, n = _timed("S1 walk census", section_walks, 4 if quick else 5)
    for key in sorted(tab):
        print("census d=%d k=%d:" % key, dict(zip(CLASSES, tab[key])))
    print("exact-support numbers n_j (k=6, plaquette/rect/chair/hex):", [n[(6, c)] for c in range(1, 5)])
    t1 = _timed("S2 theorem 1 lattices", section_theorem1, quick)
    for k, v in t1.items():
        print("Thm1", k, {x: v[x] for x in ("d4", "d6", "S", "m")})
    w = _timed("S3 SU(2) cubes", section_theorem2, quick)
    print("max (Sh-2Sf)_+^2 / Sf^3 over adversarial SU(2) cubes:", w, "(sharp value 4/27 =", Fr(4, 27), ")")
    _timed("S3 family", section_family)
    _timed("S3 SU(n) embedding", section_sun_embedding)
    _timed("S4 U(N) cubes", section_un_cube, quick)
    g = _timed("S5 U(1)", section_u1)
    print("U(1) counterexample gap in Q[sqrt2,sqrt3]:", g, "enclosure", g.to_iv())
    neg = _timed("S6 theorem 4", section_theorem4, quick)
    print("d=4 Hodge-dual Z4 constant fluxes with D_4 < 0:", len(neg), [x[0] for x in neg])
    _timed("S7 block identities", section_block_identities, quick)
    t5 = _timed("S7 theorem 5 lattices", section_theorem5, quick)
    for k, v in t5.items():
        print("Thm5", k, "S=%s R_rect=%s sum_sigma S(B_sigma U)=%s" % v)
    for name, ok, det in RESULTS:
        print("PASS" if ok else "FAIL", name, det)
    print("=== %d checks passed, 0 failed ===" % len(RESULTS))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
