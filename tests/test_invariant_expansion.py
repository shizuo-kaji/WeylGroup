import pytest
from sage.all import QQ, RR, ZZ, PolynomialRing

from bgg_sage.invariants import icosahedral_invariants, invariant_expansion, steenrod_P1


def test_h4_reduced_powers_in_generators():
    invariants = icosahedral_invariants('H4')
    generators = tuple(invariants.values())
    names = ('f2', 'f12', 'f20', 'f30')
    expansions = []
    for degree in (2, 12):
        target = steenrod_P1(invariants[degree])
        expansion = invariant_expansion(target, generators, names)
        assert expansion(*generators) == target
        expansions.append(expansion)

    ring = expansions[0].parent()
    f2, f12, f20, f30 = ring.gens()
    squares = ring.ideal([g**2 for g in ring.gens()])
    assert squares.reduce(expansions[0]) == -5*f12*f20 + 15*f2*f30
    assert squares.reduce(expansions[1]) == 10*f12*f30

    x = generators[0].parent().gen()
    with pytest.raises(ValueError, match='outside'):
        invariant_expansion(x**2, generators)


def test_symmetric_expansion():
    x, y = PolynomialRing(QQ, 'x,y').gens()
    generators = [x + y, x*y]
    target = x**4 + y**4 + 3*x*y + x + y - 1
    expansion = invariant_expansion(target, generators, names=('s', 't'))
    s, t = expansion.parent().gens()
    assert expansion == s**4 - 4*s**2*t + 2*t**2 + 3*t + s - 1
    with pytest.raises(ValueError, match='degree 1 is outside'):
        invariant_expansion(target + x, generators)


def test_univariate_and_constant_targets():
    ring = PolynomialRing(QQ, 'x')
    x = ring.gen()
    generators = [3*x**2]
    expansion = invariant_expansion(2*x**6 - x**2 + 4, generators)
    variable = expansion.parent().gen()
    assert expansion == QQ(2)/27 * variable**3 - QQ(1)/3 * variable + 4
    for scalar in (0, 1, QQ(3)/2):
        result = invariant_expansion(scalar, generators)
        assert result.parent() is expansion.parent()
        assert result == scalar
    assert invariant_expansion(ring.one(), []).parent().ngens() == 0
    with pytest.raises(ValueError, match='outside'):
        invariant_expansion(x**4 + x, generators)
    with pytest.raises(ValueError, match='outside'):
        invariant_expansion(x + 1, [])


def test_checks_homogeneity_and_uniqueness_at_requested_degree():
    x, y = PolynomialRing(QQ, 'x,y').gens()
    expansion = invariant_expansion(2*x + 1, [x, x**2])
    assert expansion == 2*expansion.parent().gen(0) + 1
    with pytest.raises(ValueError, match='linearly dependent in degree 2'):
        invariant_expansion(x**2 + x + 1, [x, x**2])
    for invalid in (x + y**2, x.parent().one(), x.parent().zero()):
        with pytest.raises(ValueError, match='positive degree'):
            invariant_expansion(x, [invalid])
    for base in (ZZ, RR):
        t = PolynomialRing(base, 't').gen()
        with pytest.raises(ValueError, match='exact field'):
            invariant_expansion(t, [t])
