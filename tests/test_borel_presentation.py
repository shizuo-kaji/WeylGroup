import pytest
from sage.all import GF, QQ, RR, ZZ, Integers, PolynomialRing, WeightedIntegerVectors, matrix, prod

from bgg_sage import FlagManifold, WeylQuotient


def _check_rank_and_lattice(A, rank):
    if A.base_ring() == ZZ:
        # A rational rank check misses both extra torsion in the quotient and
        # a presentation whose images span a proper finite-index subgroup.
        assert [v for v in A.elementary_divisors() if v] == [1] * rank
    else:
        assert A.rank() == rank


def _check_graded_presentation(X, base):
    P = X.borel_presentation(base)
    assert P.ring.base_ring() == base
    assert tuple(P.gens()) == P.ring.gens()
    _check_fibre(X, P.ring, P.degrees, P.schubert_lifts(), P.relations)
    return P


def _check_fibre(X, ring, weights, classes, defining_relations):
    H = X.cohomology()
    base = ring.base_ring()
    assert len(classes) == len(weights) == ring.ngens()
    for cl, d in zip(classes, weights):
        assert cl and all(len(w) == d for w in cl.support())

    rels = []
    for r in defining_relations:
        assert r.parent() is ring and r
        degrees = {sum(a * b for a, b in zip(e, weights)) for e in r.dict()}
        assert len(degrees) == 1
        rels.append((r, degrees.pop()))

    # Beyond this degree every monomial contains a factor of degree between
    # top+1 and top+max(weights). Checking the entire border proves vanishing
    # in every higher degree as well.
    bound = X.dimension() + max(weights, default=0)
    exponents = [list(map(tuple, WeightedIntegerVectors(d, weights))) for d in range(bound + 1)]
    for d, powers in enumerate(exponents):
        words = [X.weyl.words[k] for k in X.weyl.level(d)]
        evaluation = matrix(base, len(powers), len(words))
        for i, exps in enumerate(powers):
            cl = prod((g**e for g, e in zip(classes, exps) if e), H.X(()))
            for j, w in enumerate(words):
                evaluation[i, j] = base(cl.coefficient(w))
        _check_rank_and_lattice(evaluation, len(words))

        multiples = [ring.monomial(*e) * r for r, rd in rels if rd <= d
                     for e in exponents[d - rd]]
        relations = matrix(base, len(multiples), len(powers))
        for i, f in enumerate(multiples):
            terms = {tuple(e): c for e, c in f.dict().items()}
            for j, e in enumerate(powers):
                relations[i, j] = terms.get(e, 0)
        assert (relations * evaluation).is_zero()
        _check_rank_and_lattice(relations, len(powers) - len(words))


@pytest.mark.parametrize('base', [ZZ, QQ, GF(2), GF(3)])
def test_g2_complete_presentation(base):
    P = _check_graded_presentation(FlagManifold('G2'), base)
    # Degree-six indecomposables are cyclic of order two before base change.
    assert (3 in P.degrees) == (base == ZZ or base == GF(2))


def test_degree_eight_generator_at_three():
    X = FlagManifold('F4', parabolic=[1, 2, 4])
    for k in (ZZ, GF(3), GF(2), QQ):
        P = X.borel_presentation(k)
        assert (4 in P.degrees) == (k == ZZ or k == GF(3))
        assert all(P.schubert_coordinates(f) == {} for f in P.relations)


@pytest.mark.parametrize('base', [ZZ, QQ, GF(2)])
def test_grassmannian_presentation(base):
    _check_graded_presentation(FlagManifold('A3', [1, 3]), base)


@pytest.mark.parametrize('typ,levi,coordinates,base', [
    ('C3', [1, 2], 'a', ZZ),
    ('C2', [], 'w', GF(2)),
    ('A2', [], 'a', GF(3)),
    ('B2', [1], 'e', ZZ),
    ('B3', [2, 3], 'w', GF(2)),
    ('D4', [2, 3, 4], 'a', ZZ),
    ('A1xB2', [2], 'w', GF(2)),
])
def test_parabolic_and_coordinate_choices(typ, levi, coordinates, base):
    _check_graded_presentation(FlagManifold(typ, levi, coordinates=coordinates), base)


@pytest.mark.parametrize('base', [ZZ, QQ, GF(7)])
def test_point_presentation(base):
    X = FlagManifold('G2', [1, 2])
    P = _check_graded_presentation(X, base)
    assert tuple(P.gens()) == tuple(P.relations) == ()
    assert P.quotient_ring()(1) != 0


def test_default_ring_and_sage_quotient():
    X = FlagManifold('A1')
    P = X.cohomology().borel_presentation()
    assert P.ring.base_ring() == QQ
    t, = P.gens()
    assert P.ideal() == P.ring.ideal(t**2)
    Q = P.quotient_ring()
    assert Q(t) != 0 and Q(t)**2 == 0


def test_mod_two_schubert_coordinates():
    F = GF(2)
    X = FlagManifold('G2')
    H = X.cohomology()
    P = X.borel_presentation(F)
    Q = P.quotient_ring()
    assert P.schubert_coordinates(Q.one()) == {(): F.one()}
    for r in P.relations:
        assert P.schubert_coordinates(r) == {}
    assert tuple(H.to_schubert(f) for f in P.borel_lifts()) == tuple(P.schubert_lifts())
    u, v = P.gens()[:2]
    a, b = P.schubert_lifts()[:2]
    for f, c in [(u+v, a+b), (u*v, a*b), (u**2+v**2, (a+b)**2)]:
        expected = {w: F(coeff) for w, coeff in c.monomial_coefficients().items() if F(coeff)}
        assert P.schubert_coordinates(f) == P.schubert_coordinates(Q(f)) == expected
        assert all(coefficient.parent() is F for coefficient in P.schubert_coordinates(f).values())


def test_type_a_presentation_without_enumerating_weyl_groups(monkeypatch):
    def unexpected_enumeration(*args, **kwargs):
        pytest.fail('constructing the type A presentation enumerated Weyl elements')

    monkeypatch.setattr(WeylQuotient, '__init__', unexpected_enumeration)
    X = FlagManifold('A9', [2, 3, 4, 5, 6, 7, 8, 9])
    P = X.borel_presentation(GF(5))
    t, = P.gens()
    assert P.ideal() == P.ring.ideal(t**10)


@pytest.mark.parametrize('base', [RR, GF(4, 'a'), Integers(4)])
def test_unsupported_coefficients(base):
    with pytest.raises((ValueError, TypeError)):
        FlagManifold('A1').borel_presentation(base)


def test_equivariant_option_requires_a_boolean():
    with pytest.raises((ValueError, TypeError)):
        FlagManifold('A1').borel_presentation(ZZ, equivariant='False')


@pytest.mark.parametrize('typ,levi,coords,base', [
    ('G2', [], 'w', ZZ),
    ('G2', [1], 'w', GF(2)),
    ('G2', [], 'w', GF(3)),
    ('A3', [1, 3], 'e', ZZ),
    ('A1', [], 'w', GF(2)),
    ('A2', [], 'a', GF(3)),
    ('C2', [1], 'w', GF(2)),
    ('C3', [1, 2], 'a', GF(2)),
    ('D4', [2, 3, 4], 'w', QQ),
    ('D4', [1, 2, 4], 'e', GF(3)),
    ('A1xB2', [2], 'a', ZZ),
])
def test_equivariant_relations_and_specialization(typ, levi, coords, base):
    X = FlagManifold(typ, levi, coordinates=coords)
    HT = X.equivariant_cohomology()
    P = HT.borel_presentation(base)
    g, y = tuple(P.gens()), tuple(P.parameters())
    assert g + y == P.ring.gens()
    assert len(y) == P.coefficient_ring.ngens()
    classes = tuple(P.schubert_lifts())

    # Check at nonzero formal parameters. Evaluate in the characteristic-zero
    # Schubert algebra first, so a root becoming zero modulo p does not hide
    # an error in the relations.
    rank = len(g)
    for f in (*P.relations, g[0]**2 + y[0]*g[0] + y[0]**2):
        value = HT.X(()) * 0
        for e, c in f.dict().items():
            coeff = ZZ(c) if base.characteristic() else QQ(c)
            coeff *= prod(t**i for t, i in zip(HT.base_ring.gens(), e[rank:]))
            value += coeff * prod((cl**i for cl, i in zip(classes, e[:rank]) if i), HT.X(()))
        out = {w: P.coefficient_ring(dict(a.dict())) for w, a in value.monomial_coefficients().items()}
        out = {w: a for w, a in out.items() if a}
        if f in P.relations:
            assert not out
        assert P.schubert_coordinates(f) == out

    # Checking the fibre proves that the homogeneous ideal contains all
    # relations by graded Nakayama and equivariant Schubert freeness.
    fibre = PolynomialRing(base, rank, names=tuple(str(v) for v in g))
    specialize = P.ring.hom(list(fibre.gens()) + [fibre.zero()] * len(y), fibre)
    relations = [specialize(f) for f in P.relations]
    _check_fibre(X, fibre, P.degrees, [HT.forget(cl) for cl in classes],
                 [f for f in relations if f])


def test_equivariant_point_is_the_coefficient_ring():
    X = FlagManifold('A2', [1, 2])
    P = X.borel_presentation(ZZ, equivariant=True)
    assert not P.gens() and not P.relations
    assert P.ring.gens() == tuple(P.parameters())
    y = P.parameters()
    z = P.coefficient_ring.gens()
    assert P.schubert_coordinates(y[0]**2+y[-1]) == {(): z[0]**2+z[-1]}


@pytest.mark.parametrize('coordinates', ['w', 'a'])
def test_rank_one_schubert_divisor_in_characteristic_two(coordinates):
    X = FlagManifold('A1', coordinates=coordinates)
    F = GF(2)
    P = X.borel_presentation(F, equivariant=True)
    assert P is X.equivariant_cohomology().borel_presentation(F)
    u, = P.gens()
    y, = P.parameters()
    z, = P.coefficient_ring.gens()
    constant = P.schubert_coordinates(u).get((), P.coefficient_ring.zero())
    divisor = u - P.coefficient_ring.hom([y], P.ring)(constant)
    Q = P.quotient_ring()
    assert P.schubert_coordinates(Q(divisor)) == {(1,): P.coefficient_ring.one()}
    # The tangent character is twice a fundamental weight, or one simple root.
    expected = {} if coordinates == 'w' else {(1,): z}
    assert P.schubert_coordinates(Q(divisor)**2) == expected


@pytest.mark.parametrize('base', [ZZ, GF(2)])
def test_nonintegral_ambient_equivariant_parameters(base):
    # The E8 ambient basis writes some simple roots with denominator two.
    X = FlagManifold('E8', list(range(1, 8)), coordinates='e')
    with pytest.raises(ValueError):
        X.borel_presentation(base, equivariant=True)


@pytest.mark.parametrize('base', [ZZ, GF(2)])
def test_ambient_parameters_for_a_trivially_acting_factor(base):
    # This is P¹ with all eight E8 torus parameters acting trivially.
    X = FlagManifold('A1xE8', list(range(2, 10)), coordinates='e')
    P = X.borel_presentation(base, equivariant=True)
    u, = P.gens()
    z = P.coefficient_ring.gens()
    assert len(z) == 10
    linear = P.schubert_coordinates(u)
    include = P.coefficient_ring.hom(P.parameters(), P.ring)
    divisor = (u - include(linear.get((), 0))) * include(linear[(1,)].inverse_of_unit())
    assert P.schubert_coordinates(divisor**2) == {(1,): z[1] - z[0]}
    assert all(not P.schubert_coordinates(r) for r in P.relations)
