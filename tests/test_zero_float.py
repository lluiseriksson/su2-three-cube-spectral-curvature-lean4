"""pytest suite for the zero-float verification layer.  Run:  pytest -W error tests/"""
import itertools
import os
import random
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "src"))

import exact_core as ec  # noqa: E402
import verify_zero_float as v  # noqa: E402


# --------------------------------------------------------------------------- S0
def test_ast_audit_is_zero():
    assert v.ast_audit() == (0, 0, 0)


def test_ast_audit_of_this_test_file_is_zero():
    assert v.ast_audit([os.path.abspath(__file__)]) == (0, 0, 0)


def test_ast_audit_detects_floats(tmp_path):
    p = tmp_path / "bad.py"
    p.write_text("import numpy\nx = float(3)\ny = 0.5\n")
    assert v.ast_audit([str(p)]) == (1, 1, 1)


# --------------------------------------------------------------------------- exact core
def test_mq_folds_rational_square_roots():
    rad = (Fr(3), Fr(0), Fr(9, 4))
    s3, s0, s94 = (ec.MQ.gen(rad, i) for i in range(3))
    assert s0.is_zero() and s94 == Fr(3, 2) and s3 * s3 == 3


def test_random_unitary_is_unitary():
    rng = random.Random(0)
    for N in (1, 2, 3, 4):
        G = ec.MatGroup(N, 5)
        for _ in range(5):
            assert G.is_unitary(ec.random_unitary(G, rng))


def test_integer_quaternions_are_units():
    qs = ec.integer_quaternions(15)
    assert len(qs) > 1000 and all(sum(t * t for t in q) == 225 for q in qs)


# --------------------------------------------------------------------------- Theorem 1
def test_census_matches_lean_table():
    for (d, k), val in v.LEAN_TABLE.items():
        c = v.census(d, k)
        assert tuple(c.get(x, 0) for x in v.CLASSES) == val


def test_census_inclusion_exclusion_and_multiplicities():
    tab, n = v.section_walks(dmax=4)
    assert n[(6, 1)] == [0, 144, 288] and n[(6, 2)] == [0, 24, 0]
    assert n[(6, 3)] == [0, 0, 144] and n[(6, 4)] == [0, 0, 48] and n[(4, 1)] == [0, 8, 0]


def test_census_d5_beyond_lean():
    c = v.census(5, 6)
    assert c.get("other", 0) == 0
    assert c["plaquette"] == 24 * 5 * 4 * 9 and c["rectangle"] == 12 * 5 * 4
    assert c["chair"] == 12 * 2 * 5 * 4 * 3 and c["hexagon"] == 12 * 4 * v.binom(5, 3)


def _t1(d, L, kind, seed, region=None):
    rng = random.Random(seed)
    if kind == "su2":
        G, gen = v.su2_gen(rng)
    else:
        G, gen = v.un_gen(kind, rng)
    return v.theorem1_check(v.random_lattice(d, L, G, rng, gen, region=region), "%s d=%d" % (kind, d))


def test_theorem1_su2_d2_L7():
    r = _t1(2, 7, "su2", 1)
    assert r["d4"] > 0 and r["Rchair"] == 0 and r["Rhex"] == 0


def test_theorem1_u3_d2_L7():
    assert _t1(2, 7, 3, 2)["defect"] > 0


def test_theorem1_su2_d3_L7():
    r = _t1(3, 7, "su2", 3)
    assert r["Rchair"] > 0 and r["Rhex"] > 0


def test_theorem1_u2_d3_L7():
    _t1(3, 7, 2, 4)


def test_theorem1_identity_is_not_vacuous():
    """Changing any coefficient breaks the identity on a generic field."""
    rng = random.Random(5)
    G, gen = v.su2_gen(rng)
    lat = v.random_lattice(3, 7, G, rng, gen)
    obs = v.lattice_observables(lat)
    dk = v._seed_free_spectral(lat)
    rhs = obs["Rrect"] + obs["Rchair"] + obs["Rhex"]
    assert (dk[6] - 30 * dk[4]) / 12 == rhs
    assert (dk[6] - 29 * dk[4]) / 12 != rhs
    assert (dk[6] - 30 * dk[4]) / 12 != obs["Rrect"] + obs["Rchair"]


def test_theorem1_needs_L_at_least_7():
    """On L = 6 winding walks (Polyakov loops) enter d_6 and the identity fails generically."""
    rng = random.Random(6)
    G, gen = v.su2_gen(rng)
    lat = v.random_lattice(2, 6, G, rng, gen)
    obs = v.lattice_observables(lat)
    dk = v._seed_free_spectral(lat)
    assert dk[4] == 8 * obs["S"]
    assert (dk[6] - 18 * dk[4]) / 12 != obs["Rrect"] + obs["Rchair"] + obs["Rhex"]


# --------------------------------------------------------------------------- Theorem 2
def test_cube_identities_and_key_lemma():
    v.section_theorem2(quick=True)


def test_family_exact():
    v.section_family([Fr(0), Fr(1, 3), Fr(1, 2), Fr(4, 5), Fr(1)])


def test_family_key_constant_4_is_needed():
    h, _ = v.family_hex(Fr(1, 2))
    H = v.hex_data(h)
    P2 = (H["N0s"] * H["N1s"] * H["N2s"]).rational()
    R = H["R"].rational()
    assert R > 0 and R * R == 16 * P2 and not (R * R <= 15 * P2)


def test_sun_embedding_lower_bound():
    v.section_sun_embedding()


def test_un_cube_linear_bound_and_star():
    v.section_un_cube(quick=True)


def test_hex_rotation_invariance():
    rng = random.Random(8)
    for _ in range(20):
        h = tuple(v.rand_quat(rng, 3) for _ in range(6))
        a, b = v.hex_data(h), v.hex_data(v.rot(h))
        P = a["N0s"] * a["N1s"] * a["N2s"]
        Pr = b["N0s"] * b["N1s"] * b["N2s"]
        assert a["R"] == b["R"] and P == Pr and a["Sf"] == b["Sf"] and a["Sh"] == b["Sh"]


# --------------------------------------------------------------------------- Theorem 3
def test_u1_counterexample_exact():
    Sf, Sh = v.angles_model((11, -7, -1, -1, -1, -1), lambda k: v.cs12(k)[0])
    s2, s3 = ec.MQ.gen(v.R23, 0), ec.MQ.gen(v.R23, 1)
    gap = Sh - 2 * Sf
    assert gap == s2 * s3 + 4 * s2 - 8
    assert gap.to_iv().a > 0


def test_u1_counterexample_realised_on_cube():
    assert v.realise_u1_faces((11, -7, -1, -1, -1, -1)) is not None


def test_u1_threshold_point():
    Sf, Sh = v.angles_model((4,) * 6, lambda k: v.cs12(k)[0])
    assert Sf == 3 and Sh == 8


def test_u1_trig_table():
    for k in range(-24, 25):
        c, s = v.cs12(k)
        assert c * c + s * s == 1
        c2, s2 = v.cs12(k + 1)
        c1, s1 = v.cs12(1)
        assert c2 == c * c1 - s * s1 and s2 == s * c1 + c * s1


def test_u1_dichotomy_small_grid():
    for th in itertools.product(range(-3, 4), repeat=5):
        last = -sum(th)
        if abs(last) > 3:
            continue
        Sf, Sh = v.angles_model(th + (last,), lambda k: v.cs12(k)[0])
        g = Sh - 2 * Sf
        assert g.is_zero() or g.to_iv().b <= 0


def test_u1_charge_one_above_threshold_violates():
    # q = 1 with all angles pi/3 + small perturbation keeping |theta| < pi: excess positive
    th = (5, 5, 4, 4, 3, 3)  # sum = 24 -> q = 1
    Sf, Sh = v.angles_model(th, lambda k: v.cs12(k)[0])
    assert (Sh - 2 * Sf).to_iv().a > 0


# --------------------------------------------------------------------------- Theorem 4
def test_D3_D4_symbolic_and_point():
    a, b, c = (ec.Poly.var(i, 3) for i in range(3))
    u, w, x = 1 - a, 1 - b, 1 - c
    assert v.D3(a, b, c) == Fr(1, 27) * ((4 * (u + w) + x) * (u + w - 2 * x) ** 2 + 27 * x * (u - w) ** 2)
    val, cv, m = v.D4(Fr(-1), 1, 1, 1, 1, Fr(-1))
    assert val == Fr(-448, 27) and cv == 0 and m == Fr(1, 3)


def test_constant_flux_3d_lattices():
    cosv = [1, 0, -1, 0]
    for ns in [(0, 0, 0), (1, 2, 3), (2, 2, 2), (2, 0, 0), (1, 1, 0), (3, 1, 2)]:
        lat = v.constant_flux_lattice(3, 4, dict(zip([(0, 1), (0, 2), (1, 2)], ns)))
        D, m, cvar, eom = v.per_site_D(lat)
        assert eom == 0 and D == v.D3(*(Fr(cosv[k]) for k in ns)) and D >= 0


def test_z2_dual_plane_lattice_4d():
    lat = v.constant_flux_lattice(4, 4, {(0, 1): 2, (2, 3): 2})
    D, m, cvar, eom = v.per_site_D(lat)
    assert D == Fr(-448, 27) and m == Fr(1, 3) and cvar == 0 and eom == 0


# --------------------------------------------------------------------------- Theorem 5
def test_block_identities_exact():
    v.section_block_identities(quick=True)


def test_block_geometry_and_shift_average_d4():
    rng = random.Random(12)
    G, gen = v.su2_gen(rng)
    lat = v.random_lattice(4, 2, G, rng, gen)
    v.block_tree_check(lat, rng, trials=8)
    S, R = v.wilson(lat), v.rect_total(lat)
    tot = sum(v.wilson(v.block_map(lat, s)) for s in itertools.product((0, 1), repeat=4))
    assert tot <= 2 * R <= 16 * S


def test_shift_average_u3_d3():
    rng = random.Random(13)
    G, gen = v.un_gen(3, rng)
    lat = v.random_lattice(3, 2, G, rng, gen)
    S, R = v.wilson(lat), v.rect_total(lat)
    tot = sum(v.wilson(v.block_map(lat, s)) for s in itertools.product((0, 1), repeat=3))
    assert tot <= 2 * R <= 16 * S


def test_translation_orbit_expectation_d4():
    rng = random.Random(14)
    G, gen = v.su2_gen(rng)
    lat = v.random_lattice(4, 2, G, rng, gen)
    trans = list(itertools.product(range(2), repeat=4))
    e1 = sum(v.wilson(v.block_map(v.translate(lat, a), (0,) * 4)) for a in trans) / len(trans)
    assert e1 <= v.rect_total(lat) / 8 <= v.wilson(lat)


def test_decimation_is_not_monotone_in_d3():
    """d = 3: constant flux gives coarse/fine ratio 2 c^2 (1+c)/2 -> 2 > 1 (factor 2^{4-d})."""
    c = Fr(99, 100)
    T4 = 8 * c ** 4 - 8 * c ** 2 + 1
    ratio_d3 = (1 - T4) / (8 * (1 - c))  # 2^{-3} coarse plaquettes per fine one
    assert ratio_d3 > 1


def test_block_map_is_translation_covariant():
    rng = random.Random(15)
    G, gen = v.su2_gen(rng)
    lat = v.random_lattice(2, 4, G, rng, gen)
    a = (2, 0)
    left = v.block_map(v.translate(lat, a), (0, 0))
    right = v.translate(v.block_map(lat, (0, 0)), (1, 0))
    assert all(left.U[k] == right.U[k] for k in left.U)
