import random

import pytest
from sage.all import ZZ, QQ

from bgg_sage import FlagManifold


@pytest.mark.parametrize('t,J', [('A2', ()), ('A3', ()), ('C2', ()), ('C3', ()),      # closed formulas
                                 ('B2', ()), ('B3', ()), ('G2', ()), ('D4', (1, 3, 4)),  # Steinberg basis
                                 ('B3', (1, 2)), ('G2', (2,)), ('A3', (1, 3))])
def test_grothendieck_three_presentations(t, J):
    K = FlagManifold(t, J).k_theory()
    for w, G in K.grothendieck_polynomials().items():
        O = K.schubert_class(w)
        assert K.to_schubert(G) == O
        assert K.to_gkm(G) == O.to_gkm()
        assert K.is_gkm(O.to_gkm())
        assert K.euler_characteristic(O) == 1
        assert K.euler_characteristic(G) == 1


def test_type_A_lascoux_schuetzenberger():
    K = FlagManifold('A2').k_theory()
    x1, x2, x3, y1, y2, y3 = K.to_xy(K.grothendieck_polynomial(())).parent().gens()
    assert K.to_xy(K.grothendieck_polynomial((1,))) == x1 + y1 - x1 * y1
    top = K.to_xy(K.grothendieck_polynomial((1, 2, 1)))
    oplus = lambda a, b: a + b - a * b
    assert top == oplus(x1, y1) * oplus(x1, y2) * oplus(x2, y1)


@pytest.mark.parametrize('t,J', [('A3', (1, 3)), ('C3', (1,)), ('A4', (2, 3))])
def test_parabolic_k_is_pullback(t, J):
    random.seed(0)
    X = FlagManifold(t, J)
    KP = X.k_theory()
    KB = X.full_flag().k_theory()
    words = X.elements()
    for _ in range(30):
        w, v = random.choice(words), random.choice(words)
        assert KP.psi(w, v) == KB.psi(w, v)


@pytest.mark.parametrize('t', ['A2', 'A3', 'B2', 'C2'])
def test_brion_positivity(t):
    random.seed(1)
    K = FlagManifold(t).k_theory()
    W = K.W
    words = [w for w in W.words if w]
    for _ in range(20):
        u, v = random.choice(words), random.choice(words)
        c = K.forget(K.schubert_class(u) * K.schubert_class(v))
        for w, a in c.items():
            assert a in ZZ and (-1) ** (len(w) - len(u) - len(v)) * a >= 0


def test_k_products_and_chi():
    K = FlagManifold('A2').k_theory()
    O = K.schubert_class
    assert O(1) * O(2) == O((1, 2)) + O((2, 1)) - O((1, 2, 1))
    # chi(O_u * I_v) with the ideal sheaf basis: dual bases
    W = K.W
    for u in W.words:
        for v in W.words:
            d = K.left_action(W.words[W.longest], K.ideal_sheaf_class(K.flag.multiply(W.words[W.longest], v)))
            assert K.euler_characteristic(O(u).to_gkm() * d) == (1 if u == v else 0)


@pytest.mark.parametrize('t,J', [('A2', ()), ('B3', ()), ('G2', ()), ('A3', (1, 3)), ('B3', (1,))])
def test_borel_to_schubert_p2xk_equals_gkm(t, J):
    # f = sum_w ((pi-1)_w f)|_{X=Y} O_w  agrees with GKM localisation + triangular solve
    random.seed(4)
    X = FlagManifold(t, J)
    K = X.k_theory()
    L = K.borel_ring
    m = K.m
    for _ in range(5):
        if J:
            i = random.choice([i for i in X.root_data.index_set if i not in J])
            p = X.root_data.position[i]
            sgn = random.choice([-1, 1])     # +-omega_i is W_P-invariant
            r = X.root_data.rank
            lam = tuple(int(sgn * c) for c in K.coords.from_weight([1 if q == p else 0 for q in range(r)]))
        else:
            lam = tuple(random.randint(-2, 2) for _ in range(m))
        mu = tuple(random.randint(-1, 1) for _ in range(m))
        f = L({lam + mu: 1}) * (1 + L({(0,) * m + mu: 2}))
        assert K.to_schubert(f) == K.gkm_to_schubert(K.borel_to_gkm(f))


def test_k_lattice_choice_and_steinberg_top():
    # types B, D, G, F, E use the weight lattice; the top class is the point class at w0
    X = FlagManifold('B3')
    K = X.k_theory()
    assert K.coordinates == 'w' and FlagManifold('C3').k_theory().coordinates == 'e'
    top = K.grothendieck_polynomial(X.elements()[-1])
    g = K.to_gkm(top).monomial_coefficients()
    assert list(g) == [X.elements()[-1]]
    # the Steinberg weights give a basis: lambda_e = 0, lambda_{w0} = -rho
    lam = K.steinberg_weights()
    assert lam[0] == (0, 0, 0) and lam[X.weyl.longest] == (-1, -1, -1)


@pytest.mark.parametrize('t,J', [('A2', (1,)), ('A3', (1, 3)), ('B2', (1,)), ('G2', (2,))])
def test_parabolic_boundary_sheaf_and_euler_duality(t, J):
    X = FlagManifold(t, J)
    K = X.k_theory()
    longest = X.root_data.dominant_word((-1,) * X.root_data.rank)
    for w in X.elements():
        ideal = K.ideal_sheaf_class(w)
        coeffs = ideal.schubert_coefficients()
        # Möbius inversion: summing over an interval gives the Kronecker delta.
        for v in X.elements():
            assert sum(c for u, c in coeffs.items() if X.bruhat_le(u, v)) == (w == v)
        v = X.left_word_action(longest, w)
        dual = K.left_action(longest, ideal)
        for u in X.elements():
            assert K.euler_characteristic(K.O(u).to_gkm() * dual) == (u == v)
    if t == 'A2':
        assert K.ideal_sheaf_class(()) == K.O(()) - K.O(2)


@pytest.mark.parametrize('t,J', [('A1', ()), ('A2', (1,)), ('B2', ()), ('G2', (1,))])
def test_cotangent_euler_localization(t, J):
    K = FlagManifold(t, J).k_theory()
    field = K.base_ring.fraction_field()
    euler = K.tangent_class()
    e = {v: field(K.localize(euler, v)) for v in K.W.words}
    longest = K.W.words[K.W.longest]
    assert e[longest] == K.psi(longest, longest)
    for w in K.W.words:
        assert sum(field(K.psi(w, v)) / e[v] for v in K.W.words) == 1


def test_parabolic_borel_checks_descent_modulo_relations():
    K = FlagManifold('A2', (1,)).k_theory()
    x1, x2, x3, y1, y2, y3 = K.gens()
    good = x1 * x2 / x3 + y1
    disguised = good + x1 * (x1 + x2 + x3 - y1 - y2 - y3)
    for convert in (K.to_schubert, K.to_gkm, K.to_borel):
        assert K.to_schubert(convert(disguised)) == K.to_schubert(good)
        with pytest.raises(ValueError, match='does not descend'):
            convert(x1)
    with pytest.raises(ValueError, match='does not descend'):
        K.localize(x1, ())
    for i in K.W.parabolic:
        assert K.reflect_x(i, K.to_borel(disguised)) == K.to_borel(disguised)


def test_duality_in_all_presentations():
    K = FlagManifold('A2', (1,)).k_theory()
    x1, x2, _, _, _, _ = K.gens()
    line = x1 * x2
    assert K.dual(line) == 1 / line
    for f in (line, K.to_schubert(line), K.to_gkm(line)):
        assert K.dual(f).parent() is f.parent()
        assert K.dual(K.dual(f)) == f
        assert K.to_schubert(K.dual(f)) == K.to_schubert(1 / line)


def test_character_lattices_and_parabolic_line_bundles():
    for t, coordinates in [('A1', 'a'), ('B2', 'e')]:
        with pytest.raises(ValueError, match='fundamental weights'):
            FlagManifold(t).k_theory(coordinates)
    K = FlagManifold('B2', (1,)).k_theory()
    x1, x2, y1, y2 = K.gens()
    assert K.first_chern_class(2) == 1 - 1 / x2
    assert K.first_chern_class((1, 0), side='y') == 1 - 1 / y1
    with pytest.raises(ValueError, match='line bundle'):
        K.first_chern_class(1)
    for lam in [(0, QQ(1) / 2), (1,), QQ(1) / 2, 9]:
        with pytest.raises(ValueError):
            K.first_chern_class(lam)
    with pytest.raises(ValueError, match='side'):
        K.first_chern_class(2, side='z')
    # Here the root lattice equals the weight lattice.
    KG = FlagManifold('G2').k_theory('a')
    assert KG.to_schubert(KG.grothendieck_polynomial((1, 2))) == KG.O((1, 2))


def test_large_parabolic_grothendieck_preflight(monkeypatch):
    X = FlagManifold('E8', range(1, 8))
    def unexpected():
        pytest.fail("attempted to enumerate the E8 Weyl group")
    monkeypatch.setattr(X, 'full_flag', unexpected)
    K = X.k_theory()
    assert K.O(()).to_borel() == 1
    assert K.to_schubert(K.grothendieck_polynomial(8)) == K.O(8)
    with pytest.raises(ValueError, match='696729600'):
        K.grothendieck_polynomial((7, 8))


def test_custom_top_and_sparse_representatives(monkeypatch):
    X = FlagManifold('A3', (1, 3))
    K = X.k_theory()
    x1, x2, x3, x4, y1, y2, y3, y4 = K.gens()
    top = K._closed_top()
    relation = x1 + x2 + x3 + x4 - y1 - y2 - y3 - y4
    def unexpected():
        pytest.fail("a single representative should not enumerate G/B")
    monkeypatch.setattr(X, 'full_flag', unexpected)
    K.set_top_class(top + x1 * relation)
    for wrong in (top + 1, 2 * top, 0):
        with pytest.raises(ValueError, match='point class'):
            K.set_top_class(wrong)
    assert K.to_gkm(K.grothendieck_polynomial(2)) == K.O(2).to_gkm()
    assert len(K._grothendieck) == 2
    K.clear_cache()
    assert not K._grothendieck
    assert K._top_double() == top + x1 * relation
