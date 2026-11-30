from sage.all import WeylGroup, DiGraph

from bgg_sage import FlagManifold


def test_f4_relations_vanish():
    X = FlagManifold('F4')
    H = X.cohomology()
    TW = X.toda_watanabe_generators()
    for d in (2, 6, 8):
        assert H.to_schubert(TW.relation(d)) == 0


def test_e8_p2_generators_match_maple():
    X = FlagManifold('E8', parabolic=[1, 3, 4, 5, 6, 7, 8])
    H = X.cohomology()
    TW = X.toda_watanabe_generators()
    # E8gen.mpl: x[3] <-> X[[5,4,2]], x[4] <-> X[[6,5,4,2]], ... (Maple's Char_w gives (-1)^d X)
    assert H.to_schubert(TW.schubert_generator(3)) == -H.schubert_class((5, 4, 2))
    assert H.to_schubert(TW.schubert_generator(4)) == H.schubert_class((6, 5, 4, 2))
    assert H.to_schubert(TW.schubert_generator(5)) == -H.schubert_class((7, 6, 5, 4, 2))
    assert H.to_schubert(TW.schubert_generator(6)) == H.schubert_class((1, 3, 6, 5, 4, 2))
    # BGG_example.mw: Char_w((-G[3]+T[0]^3)*(-T[0]))
    f = TW('(-G[3]+t[0]^3)*(-t[0])')
    assert H.to_schubert(f) == H.schubert_class((3, 5, 4, 2)) + H.schubert_class((6, 5, 4, 2))
    assert H.schubert_class((5, 4, 2)) * H.schubert_class(2) == H.to_schubert(f)
    for d in (2, 8):
        assert H.to_schubert(TW.relation(d)) == 0


def test_g2_matches_maple_worksheet():
    H = FlagManifold('G2').cohomology()
    x1, x2 = H.gens()
    assert H.schubert_polynomial((1, 2)) == 5 * x1 ** 2 - 5 * x1 * x2 + 2 * x2 ** 2


def test_e7_p7_products():
    X = FlagManifold('E7', parabolic=[1, 2, 3, 4, 5, 6])      # the Freudenthal variety
    assert len(X.elements()) == 56 and X.dimension() == 27
    H = X.cohomology()
    s = H.schubert_class(7)
    p = s
    for _ in range(26):
        p = p * s
    # degree of E7/P7 in the minimal embedding
    assert H.integral(p) == 13110


def test_graphs():
    X = FlagManifold('A3')
    G = X.bruhat_graph()
    S = WeylGroup('A3', prefix='s')
    H = DiGraph([(a, b) for a in S for b in a.bruhat_upper_covers()])
    G2 = DiGraph([(a, b) for a, b, l in G.edges(sort=False)])
    assert G.num_verts() == 24 and G2.num_edges() == H.num_edges()
    assert G2.is_isomorphic(H)
    gk = X.gkm_graph()
    assert gk.num_edges() == 24 * 6 // 2
    for flag in (X, FlagManifold('A3', parabolic=[1, 3])):
        graph = flag.gkm_graph()
        expected = set()
        for word in flag.elements():
            for beta in flag.root_data.positive_roots:
                reflected = flag.minimal_representative(flag.reflection_word(beta.root) + word)
                if len(reflected) > len(word):
                    expected.add((word, reflected, beta.root))
        assert graph.num_edges() == len(expected)
        assert set(graph.edge_iterator()) == expected
    P = FlagManifold('A3', parabolic=[1, 3])
    assert P.gkm_graph().num_edges() == 6 * 4 // 2
    assert FlagManifold('A2').weak_order_graph('left').num_edges() == 6
    assert FlagManifold('A2').weak_order_graph('right').num_edges() == 6
    R = FlagManifold('G2').reflection_bruhat_graph([(1, 0)])
    assert R.num_verts() == 6
