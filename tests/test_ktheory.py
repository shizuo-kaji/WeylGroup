import random

import pytest
from sage.all import ZZ, QQ

from bgg_sage import FlagManifold


@pytest.mark.parametrize('t', ['A2', 'A3', 'C2', 'C3'])
def test_grothendieck_three_presentations(t):
    K = FlagManifold(t).k_theory()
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
