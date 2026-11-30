import gc
import pickle
import weakref

import pytest
from sage.all import QQ, ZZ, WeylGroup

from bgg_sage import FlagManifold, RootData, WeylQuotient


def test_sizes():
    assert len(WeylQuotient(RootData('A3'))) == 24
    assert len(WeylQuotient(RootData('F4'))) == 1152
    assert len(WeylQuotient(RootData('E7'), (1, 3, 4, 5, 6, 7))) == 576
    assert len(WeylQuotient(RootData('E7'), (1, 2, 3, 4, 5, 6))) == 56
    W = WeylQuotient(RootData('E8'), (1, 3, 4, 5, 6, 7, 8))
    assert len(W) == 17280 and W.max_length == 92


def _sage_elements(t, W):
    G = WeylGroup(t, prefix='s')
    return G, [G.from_reduced_word(list(w)) for w in W.words]


def test_words_bruhat_descents_against_sage():
    for t in ['A3', 'B3', 'G2']:
        W = WeylQuotient(RootData(t))
        G, els = _sage_elements(t, W)
        for k, w in enumerate(W.words):
            g = els[k]
            assert g.length() == len(w)
            assert min(tuple(x) for x in g.reduced_words()) == w   # lexicographically least
            for j in range(W.rank):
                assert (j in W.right_descents(k)) == g.has_descent(j + 1, side='right')
                assert (j in W.left_descents(k)) == g.has_descent(j + 1, side='left')
                u = W.right_multiply(k, j)
                assert els[u] == g * G.simple_reflection(j + 1)
        for a in range(W.size):
            for b in range(W.size):
                assert W.bruhat_le(a, b) == els[a].bruhat_le(els[b])


def test_parabolic_quotient():
    X = FlagManifold('A3', parabolic=[1, 3])
    assert X.elements() == [(), (2,), (1, 2), (3, 2), (1, 3, 2), (2, 1, 3, 2)]
    assert X.minimal_representative((1, 3, 2, 1)) == (1, 3, 2)
    assert X.relative_positive_roots() == [(0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1)]


def test_utilities():
    X = FlagManifold('A2')
    assert X.multiply((1,), (2, 1)) == (1, 2, 1)
    assert X.inverse((1, 2)) == (2, 1)
    assert X.right_descents((1, 2)) == [2]
    assert X.reflection_word((1, 1)) == (1, 2, 1)
    assert X.one_line((1, 2)) == [2, 3, 1]
    B = FlagManifold('B2')
    assert sorted(abs(i) for i in B.one_line((1, 2, 1, 2))) == [1, 2]
    assert B.one_line((1, 2, 1, 2)) == [-1, -2]

def test_quotient_action_and_completeness():
    X = FlagManifold('A2', [1, 1])
    W = X.weyl
    assert X.parabolic == (1,)
    assert (X.dimension(), X.euler_characteristic()) == (2, 3)
    assert W.index(ZZ(1)) == 1
    assert W.element(ZZ(1)) == 0
    with pytest.raises(IndexError):
        W.index(-1)
    with pytest.raises(TypeError):
        FlagManifold('A2', max_length=1)
    with pytest.raises(ValueError, match='cosets'):
        X.multiply(1, 2)
    assert X.left_word_action(1, 2) == (1, 2)
    assert W.bruhat_upper_set(W.longest, 1) == []
    with pytest.raises(ValueError, match='full Weyl group'):
        X.weak_order_graph('right')
    assert pickle.loads(pickle.dumps(W)).words == W.words
    # A Levi reflection fixes the identity coset but acts nontrivially on weights.
    assert X.reflection_word((1, 0)) == (1,)
    assert X.weyl_action_on_weight(1, (1, 0)) == (-1, 1)
    assert X.one_line(1) == [2, 1, 3]
    assert 'full' not in X._cache
    with pytest.raises(ValueError):
        X.reflection_word((QQ(3)/2, 0))


def test_root_coordinate_conversions_intertwine_weyl_action():
    for typ in ['A1', 'A2', 'B2', 'E6']:
        rd = RootData(typ)
        for name in ['a', 'w', 'e']:
            src = rd.coordinates(name)
            for other in ['a', 'w', 'e']:
                dst = rd.coordinates(other)
                T = src.conversion_matrix(dst)
                for p in range(rd.rank):
                    assert T * src.reflection[p] == dst.reflection[p] * T
                for b in rd.positive_roots:
                    assert T * src.from_root(b.root) == dst.from_root(b.root)
    rd = RootData('A1')
    ambient = rd.coordinates('e')
    assert tuple(ambient.from_weight([1])) == (1, 0)
    assert tuple(rd.coordinates('w').conversion_matrix(ambient).column(0)) == (QQ(1)/2, -QQ(1)/2)
    with pytest.raises(ValueError, match='Cartan'):
        ambient.conversion_matrix(RootData('B2').coordinates('e'))


def test_bruhat_cache_releases_quotient():
    W = WeylQuotient(RootData('B2'))
    assert W.bruhat_le(1, W.longest)
    ref = weakref.ref(W)
    del W
    gc.collect()
    assert ref() is None


@pytest.mark.parametrize(('typ', 'parabolic'), [('B3', [2]), ('G2', []), ('F4', [1, 2, 3])])
def test_graph_reflection_tables(typ, parabolic):
    X = FlagManifold(typ, parabolic)
    W = X.weyl
    for G, covers in [(X.gkm_graph('index'), False), (X.bruhat_graph('index'), True)]:
        assert set(G.edge_iterator(labels=True)) == {
            (k, u, b.root) for k in W for u, b in W.gkm_neighbours(k)
            if (W.lengths[u] == W.lengths[k] + 1 if covers else W.lengths[u] > W.lengths[k])}


def test_composed_signed_actions():
    X = FlagManifold('B3')
    P = X._framework(True)
    for k, word in enumerate(X.weyl.words):
        signed = X.one_line(word)
        assert P.signed_permutation(X.weyl, k) == tuple(
            (abs(i) - 1, 1 if i > 0 else -1) for i in signed)
    assert not P._elt_matrix


def test_custom_top_is_a_homogeneous_point_class():
    X = FlagManifold('A2', [1])
    F = X.full_flag()
    H = F.cohomology()
    x, y, z = H.gens()
    top = F._schubert_internal(F.weyl.longest, False)
    with pytest.raises(ValueError, match='homogeneous'):
        X.set_top_class(H.poly.to_user(top) + 1)
    with pytest.raises(ValueError, match='divided difference'):
        X.set_top_class(x**3)
    # Adjust the representative by a multiple of a positive-degree invariant.
    top = H.poly.to_user(top) + (x + y + z) * x**2
    X.set_top_class(top)
    eq = F.equivariant_cohomology()
    for k, w in enumerate(F.weyl.words):
        double = eq.poly.to_user(F._schubert_internal(k, True))
        assert eq.borel_to_gkm(double) == eq.gkm_class(w)
        single = H.poly.to_user(F._schubert_internal(k, False))
        assert H.borel_to_schubert(single) == H.X(w)
        if w in X.weyl.words:
            assert X._schubert_internal(X.weyl.index(w), False) == F._schubert_internal(k, False)

def test_e8_full_flag_geometry_without_enumerating(monkeypatch):
    from bgg_sage import flag

    def unexpected_enumeration(*args):
        raise AssertionError("enumerated the Weyl group")

    monkeypatch.setattr(flag, 'WeylQuotient', unexpected_enumeration)
    X = FlagManifold('E8')
    assert (X.dimension(), X.euler_characteristic()) == (120, 696729600)
    assert X.multiply((7, 8), (8, 6)) == (7, 6)
    assert X.inverse((6, 7)) == (7, 6)
    assert X.left_descents((6, 7)) == [6]
    assert X.right_descents((6, 7)) == [7]
    assert X.bruhat_le(7, (6, 7))
    Y = FlagManifold('E8', [1, 3, 4, 5, 6, 7, 8])
    assert (Y.dimension(), Y.euler_characteristic()) == (92, 17280)
    assert Y.left_word_action(4, 2) == (4, 2)
    assert Y.full_flag().reflection_word((1, 0, 0, 0, 0, 0, 0, 0)) == (1,)


@pytest.mark.parametrize(('typ', 'parabolic', 'word'), [
    ('E8', range(1, 8), (7, 8)), ('A1xA2', [1], (2, 3, 2))])
def test_exceptional_and_reducible_parabolic_representatives(monkeypatch, typ, parabolic, word):
    X = FlagManifold(typ, parabolic)

    def unexpected_full_flag():
        raise AssertionError("computed polynomials on the full flag")

    monkeypatch.setattr(X, 'full_flag', unexpected_full_flag)
    H = X.cohomology()
    T = X.equivariant_cohomology()
    assert X.euler_characteristic() == X.weyl.size
    assert X.dimension() == X.weyl.max_length
    assert H.to_schubert(H.schubert_polynomial(word)) == H.X(word)
    assert T.borel_to_gkm(T.double_schubert_polynomial(word)) == T.gkm_class(word)


def test_reflections_in_roots_of_either_sign():
    X = FlagManifold('B2')
    W = X.weyl
    for b in X.root_data.positive_roots:
        neg = tuple(-x for x in b.root)
        assert X.reflection_word(b.root) == X.reflection_word(neg)
        for k in W:
            assert W.right_multiply_reflection(k, neg) == W.multiply(k, X.reflection_word(b.root))
    with pytest.raises(IndexError):
        W.inverse(-1)
    with pytest.raises(ValueError):
        W.weight_action(0, [1, 2, 3])
