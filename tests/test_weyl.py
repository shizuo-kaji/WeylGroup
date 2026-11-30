from sage.all import WeylGroup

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
    assert X.one_line((1, 2)) == [3, 1, 2] or X.one_line((1, 2)) == [2, 3, 1]
    B = FlagManifold('B2')
    assert sorted(abs(i) for i in B.one_line((1, 2, 1, 2))) == [1, 2]
    assert B.one_line((1, 2, 1, 2)) == [-1, -2]
