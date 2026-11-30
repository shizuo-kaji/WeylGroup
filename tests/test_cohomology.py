import random

import pytest
from sage.all import ZZ, QQ, SchubertPolynomialRing, Permutation, prod, PolynomialRing

from bgg_sage import FlagManifold

SMALL = ['A1', 'A2', 'A3', 'B2', 'C2', 'G2', 'B3', 'C3']


def one_line(word, n):
    """Permutation s_{b1} o ... o s_{bk} in one-line notation."""
    p = list(range(1, n + 1))
    for i in reversed(word):
        p = [j + 1 if j == i else (j - 1 if j == i + 1 else j) for j in p]
    return p


@pytest.mark.parametrize('n', [3, 4])
def test_type_A_matches_lascoux_schuetzenberger(n):
    X = FlagManifold('A%d' % (n - 1))
    H = X.cohomology()
    Sp = SchubertPolynomialRing(ZZ)
    R = H.borel_ring
    for w, f in H.schubert_polynomials().items():
        g = Sp(one_line(w, n)).expand()
        if g in QQ:
            g = R(g)
        else:
            imgs = [R.gen(int(str(v)[1:])) for v in g.parent().gens()]
            g = R(g(*imgs))
        assert f == g
    # structure constants against Sage
    words = X.elements()
    for u in words[1:8]:
        for v in words[1:8]:
            if len(u) + len(v) > X.dimension():
                continue
            c = H.schubert_class(u) * H.schubert_class(v)
            s = Sp(one_line(u, n)) * Sp(one_line(v, n))
            exp = {}
            for perm, a in s.monomial_coefficients().items():
                perm = list(perm) + list(range(len(perm) + 1, n + 1))
                if any(perm[i] != i + 1 for i in range(n, len(perm))):
                    continue      # vanishes in H^*(Fl_n)
                exp[tuple(perm[:n])] = a
            got = {tuple(one_line(w, n)): a for w, a in c.monomial_coefficients().items()}
            assert got == exp


def test_double_schubert_type_A():
    HT = FlagManifold('A3').equivariant_cohomology()
    x = HT.borel_ring.gens()[:4]
    y = HT.borel_ring.gens()[4:]
    top = prod(x[i] - y[j] for i in range(3) for j in range(3 - i))
    assert HT.top_double_schubert_polynomial() == top
    assert HT.double_schubert_polynomial((1,)) == x[0] - y[0]
    assert HT.double_schubert_polynomial((2, 1)) == (x[0] - y[0]) * (x[0] - y[1])


@pytest.mark.parametrize('t', SMALL)
def test_three_presentations(t):
    X = FlagManifold(t)
    H = X.cohomology()
    HT = X.equivariant_cohomology()
    W = X.weyl
    for w, f in H.schubert_polynomials().items():
        assert H.to_schubert(f) == H.schubert_class(w)
    for w, F in HT.double_schubert_polynomials().items():
        xw = HT.schubert_class(w)
        assert HT.to_schubert(F) == xw
        g = HT.to_gkm(F)
        assert g == xw.to_gkm() == HT.gkm_class(w)
        assert g.is_gkm()
        assert HT.to_schubert(g) == xw
        assert HT.to_schubert(HT.to_borel(g)) == xw
    # diagonal values: X_w|_w = prod over inversions of (-beta)
    rd = X.root_data
    for k in range(W.size):
        inv = [b for b in rd.positive_roots if rd.is_negative(W.apply_to_root(W.inverse(k), b.root))]
        assert HT._xi_entry(k, k) == prod((-HT.poly.lin_root(b.root) for b in inv), HT.base_ring.one())


@pytest.mark.parametrize('t,J', [('A3', (1, 3)), ('B3', (1, 2)), ('C3', (2, 3)), ('G2', (1,)), ('D4', (1, 3, 4))])
def test_parabolic_is_pullback(t, J):
    random.seed(0)
    X = FlagManifold(t, J)
    HP = X.equivariant_cohomology()
    HB = X.full_flag().equivariant_cohomology()
    words = X.elements()
    for _ in range(30):
        w, v = random.choice(words), random.choice(words)
        assert HP.xi(w, v) == HB.xi(w, v)
    H = X.cohomology()
    for w, f in H.schubert_polynomials().items():
        assert H.is_invariant(f)
        assert H.to_schubert(f) == H.schubert_class(w)
    assert HP.integral(HP.schubert_class(words[-1])) == 1


@pytest.mark.parametrize('t,J', [('A3', ()), ('B3', ()), ('G2', ()), ('D4', (1, 3, 4)), ('E6', (1, 3, 4, 5, 6))])
def test_positivity_and_chevalley(t, J):
    random.seed(1)
    X = FlagManifold(t, J)
    H = X.cohomology()
    W = X.weyl
    words = [w for w in W.words if w]
    for _ in range(25):
        u, v = random.choice(words), random.choice(words)
        c = H.structure_constants(u, v)
        assert all(a in ZZ and a >= 0 for a in c.values())
    simple = [w for w in words if len(w) == 1]
    for s in simple:
        for w in random.sample(W.words, min(10, W.size)):
            assert H.chevalley(s[0], w) == H.schubert_class(s) * H.schubert_class(w)
    # Poincare duality
    top = W.words[W.longest]
    for u in random.sample(W.words, min(6, W.size)):
        partners = [v for v in W.words if len(v) == len(top) - len(u) and H.poincare_pairing(u, v) != 0]
        assert len(partners) == 1 and H.poincare_pairing(u, partners[0]) == 1


def test_products_gkm_equals_borel():
    random.seed(2)
    for t in ['A3', 'B3', 'C3', 'G2']:
        X = FlagManifold(t)
        H = X.cohomology()
        W = X.weyl
        for _ in range(20):
            u, v = random.randrange(W.size), random.randrange(W.size)
            if W.lengths[u] + W.lengths[v] > W.max_length:
                continue
            a = H._structure_constants(u, v, 'gkm')
            assert a == H._structure_constants(u, v, 'borel')
            assert a == H._structure_constants(u, v, 'equivariant')


def test_equivariant_positivity_graham():
    # in root coordinates y_i = alpha_i; Graham: c_{uv}^w is a polynomial in the
    # negative simple roots with non-negative coefficients (our sign conventions)
    X = FlagManifold('A3', coordinates='a')
    HT = X.equivariant_cohomology()
    S = HT.base_ring
    neg = S.hom([-g for g in S.gens()])
    words = X.elements()
    for u in words[1:10]:
        for v in words[1:10]:
            for w, c in (HT.schubert_class(u) * HT.schubert_class(v)).monomial_coefficients().items():
                assert all(a > 0 for a in neg(c).coefficients())


def test_equivariant_monk():
    HT = FlagManifold('A2').equivariant_cohomology()
    X = HT.schubert_class
    y1, y2, y3 = HT.base_ring.gens()
    assert X(1) * X(2) == X((1, 2)) + X((2, 1))
    assert X(1) * X(1) == (y2 - y1) * X(1) + X((2, 1))
    for w in HT.W.words:
        assert HT.chevalley(1, w) == X(1) * X(w)


@pytest.mark.parametrize('t', ['A2', 'B2', 'G2', 'A3'])
def test_operators_commute_with_conversions(t):
    X = FlagManifold(t)
    HT = X.equivariant_cohomology()
    random.seed(3)
    for w in random.sample(X.elements(), min(6, len(X.elements()))):
        c = HT.schubert_class(w) * HT.schubert_class(X.elements()[1]) + HT.base_ring.gen(0) * HT.schubert_class(w)
        g = c.to_gkm()
        F = c.to_borel()
        for i in X.root_data.index_set:
            # right operators
            a = HT.right_divided_difference(i, c)
            assert HT.right_divided_difference(i, g) == a.to_gkm()
            assert HT.to_schubert(HT.right_divided_difference(i, F)) == a
            # left operators
            b = HT.left_divided_difference(i, c)
            assert HT.left_divided_difference(i, g) == b.to_gkm()
            assert HT.to_schubert(HT.left_divided_difference(i, F)) == b
            # actions
            assert HT.left_action(i, g) == HT.left_action(i, c).to_gkm()
            assert HT.to_gkm(HT.left_action(i, F)) == HT.left_action(i, g)
            assert HT.right_action(i, g) == HT.right_action(i, c).to_gkm()
            assert HT.to_gkm(HT.right_action(i, F)) == HT.right_action(i, g)
    # Kostant-Kumar: delta_i X_w = X_{s_i w} if s_i w < w
    W = X.weyl
    for k in range(W.size):
        for p in range(X.root_data.rank):
            d = HT.left_divided_difference(X.root_data.index_set[p], HT.schubert_class(W.words[k]))
            exp = HT.schubert_class(W.words[W.left[p][k]]) if W.vectors[k][p] < 0 else 0
            assert d == exp


def test_integrals():
    X = FlagManifold('B2')
    HT = X.equivariant_cohomology()
    top = X.elements()[-1]
    xt = HT.schubert_class(top)
    assert HT.integral(xt) == 1
    assert HT.integral(xt.to_gkm()) == 1
    assert HT.integral(xt.to_borel()) == 1
    f = HT.borel_ring.gens()[0] ** 5
    assert HT.integral(f) == HT.integral(HT.to_gkm(f)) == HT.integral(HT.to_schubert(f))


def test_ordinary_from_equivariant_and_generators():
    X = FlagManifold('A2')
    H = X.cohomology()
    HT = X.equivariant_cohomology()
    x1, x2, x3 = H.gens()
    assert H.to_schubert(x1) == H.schubert_class(1)
    assert H.to_schubert(x1 * x2) == H.schubert_class((1, 2))
    assert H.to_schubert(x1 + x2 + x3) == 0
    c = HT.schubert_class(1) ** 2
    assert c.forget() == H.schubert_class((2, 1))
    rel = H.integral_representatives([x1, x1 + x2], 2, names=['a', 'b'])
    assert len(rel) >= 2


def test_gradient_hessian():
    H = FlagManifold('A2').cohomology()
    x1, x2, x3 = H.gens()
    f = x1 ** 2 * x2
    assert H.gradient(f, x1) == 2 * x1 * x2
    assert H.gradient(f, x1 * x2) == 2 * x1
    assert H.hessian(f, [x1, x2])[0, 1] == 2 * x1


def test_custom_top_class():
    X = FlagManifold('G2')
    H = X.cohomology()
    x1, x2 = H.gens()
    T = (-3*x1**6 + 2*x1**5*x2) / 4
    X.set_top_class(T)
    assert H.to_schubert(H.top_class()) == H.schubert_class(X.elements()[-1])

    with pytest.raises(ValueError):
        X.set_top_class(T + 1)


def test_integral_representation_lattice():
    H = FlagManifold('A1').cohomology()
    x = H.gens()[0]
    [(lhs, rhs)] = H.integral_representatives([2*x/3], 1)
    assert lhs == 2*H.X(1)
    assert rhs.parent().base_ring() is ZZ and rhs == 3*rhs.parent().gen()
    # Multiple generators can cancel denominators before any one does.
    rows = H.integral_representatives([x/2, x/2], 1)
    assert len(rows) == 2
    assert all(lhs == H.to_schubert(rhs(x/2, x/2)) for lhs, rhs in rows)
    g1, g2 = rows[0][1].parent().gens()
    assert (H.X(1), 2*g2) in rows and (0, g1-g2) in rows
    assert H.integral_representatives([x*x], 1) == []
    with pytest.raises(ValueError):
        H.integral_representatives([1+x], 1)


def test_parabolic_representative_domain():
    F = FlagManifold('A2', [1])
    H, HT = F.cohomology(), F.equivariant_cohomology()
    for ring in (H, HT):
        x = ring.gens()[0]
        for convert in (ring.to_schubert, ring.to_borel, ring.integral):
            with pytest.raises(ValueError, match='W_P-invariant'):
                convert(x)
    x = HT.gens()[0]
    for operation in (HT.to_gkm, lambda f: HT.localize(f, ())):
        with pytest.raises(ValueError, match='W_P-invariant'):
            operation(x)
    for operation in (H.weight, H.root):
        with pytest.raises(ValueError, match='side'):
            operation(1, side='y')
    with pytest.raises(ValueError, match='side'):
        HT.weight(1, side='z')


def test_gkm_values_as_python_or_sage_integers():
    HT = FlagManifold('A1').equivariant_cohomology()
    space = HT.gkm_space
    assert space([1, 1]) == space([ZZ.one(), ZZ.one()]) == HT.X(()).to_gkm()
    assert HT.schubert_basis[1] == HT.schubert_basis[ZZ.one()] == HT.X(1)
    with pytest.raises(ValueError, match='one value'):
        space([1])
    with pytest.raises(ValueError, match='GKM'):
        space([1, 0]).integral()

    # The localization sum is zero, even though the values violate a second edge.
    HT = FlagManifold('A2').equivariant_cohomology()
    invalid = HT.gkm_space({(): 1, (1,): 1})
    assert not invalid.is_gkm()
    assert HT.euler_class(()) == -HT.euler_class(1)
    with pytest.raises(ValueError, match='GKM'):
        invalid.integral()


def test_exceptional_bgg_recursion_with_two_descents():
    F = FlagManifold('F4')
    H, HT = F.cohomology(), F.equivariant_cohomology()
    w = (1, 2, 1)
    for ring in (H, HT):
        f = ring.X(w).to_borel()
        assert ring.divided_difference(1, f) == ring.X((1, 2)).to_borel()
        assert ring.divided_difference(2, f) == ring.X((2, 1)).to_borel()
        assert ring.divided_difference(3, f) == 0
        assert ring.divided_difference(4, f) == 0
        assert ring.to_schubert(f) == ring.X(w)


def test_e8_borel_without_enumerating_full_flag(monkeypatch):
    F = FlagManifold('E8', range(1, 8))
    def no_full_flag(*args):
        pytest.fail("a single Schubert class should not enumerate the full Weyl group")
    monkeypatch.setattr(F, 'full_flag', no_full_flag)
    H, HT = F.cohomology(), F.equivariant_cohomology()
    for w in ((), (8,), (7, 8), (6, 7, 8)):
        f, double = H.X(w).to_borel(), HT.X(w).to_borel()
        assert H.is_invariant(f) and H.to_schubert(f) == H.X(w)
        assert HT.is_invariant(double) and HT.to_schubert(double) == HT.X(w)
        assert HT.to_gkm(double) == HT.X(w).to_gkm()


def test_exceptional_auxiliary_generators():
    F = FlagManifold('E8', range(1, 8))
    tw = F.toda_watanabe_generators()
    assert tw['u1'] == tw('u[1]') == tw['t8'] == -F.cohomology().gens()[7]
    # At t8 = -t7 = 1, all gamma_i and t0 vanish.
    point = [0]*7 + [-1]
    for d, value in ((6, 0), (10, 0), (15, -58)):
        u = tw['u%d' % d]
        assert u.is_homogeneous() and u.degree() == d
        assert u(*point) == value
    g2 = FlagManifold('G2').toda_watanabe_generators()
    assert g2['c3'] == g2['t1'] * g2['t2'] * g2['t3']
    assert 'u1' not in g2.ring.variable_names()


@pytest.mark.parametrize('t,J,coords', [
    ('A2', (), 'a'), ('B2', (), 'e'), ('G2', (1,), 'w'),
    ('D4', (1, 3, 4), 'e'), ('A2', (1, 2), 'e'),
])
def test_ordinary_borel_integral(t, J, coords):
    F = FlagManifold(t, J, coordinates=coords)
    H, HT = F.cohomology(), F.equivariant_cohomology()
    top = H.relative_top_class()
    lam = sum((H.weight(i) for i in F.root_data.index_set if i not in J), H.borel_ring.zero())
    d = F.dimension()
    for f in (top, 1 + top + lam**(d+1), lam**d, H.borel_ring.zero()):
        assert H.integral(f) == H.to_schubert(f).integral()
    assert H.integral(HT.X(F.elements()[-1]).to_gkm()) == 1


def test_e8_adjoint_projective_degree():
    H = FlagManifold('E8', range(1, 8)).cohomology()
    # Weyl dimension formula for the adjoint embedding E8/P8 -> P(V_omega8).
    assert H.integral(H.weight(8)**57) == 126937516885200
