r"""
Orbit sums for H3 and H4, Steenrod reduced powers, and polynomial
expansions in homogeneous generators.
"""

from sage.all import (
    CartanType, Fields, GF, Permutations, PolynomialRing, Sequence, WeightedIntegerVectors, parent,
)
from sage.rings.polynomial.multi_polynomial import MPolynomial
from sage.rings.polynomial.polynomial_element import Polynomial


def _h4_sums(ring, t):
    """Sum each sign orbit before permuting its even-exponent monomials."""
    x, y, z, w = ring.gens()
    rotations = [tuple(i - 1 for i in p) for p in Permutations(4) if p.signature() == 1]
    result = {}
    for d in (2, 12, 20, 30):
        axes = sum((2*v)**d for v in ring.gens())
        # The eight antipodal sign choices annihilate every monomial with
        # an odd exponent, since the total degree is even.
        cube = ring({e: 8*c for e, c in ((x+y+z+w)**d).dict().items()
                     if all(k % 2 == 0 for k in e)})
        triad = (t*x + y + (t-1)*z)**d
        even = [(e, 4*c) for e, c in triad.dict().items() if all(k % 2 == 0 for k in e)]
        # The inverses of the twelve even permutations form the same group.
        orbit = sum((ring({tuple(e[i] for i in p): c for e, c in even}) for p in rotations),
                    ring.zero())
        result[d] = axes + cube + orbit
    return result


def icosahedral_invariants(cartan_type, golden_ratio=None):
    r"""Return homogeneous invariants indexed by polynomial degree.

    Type H3 uses the six antipodal vertex pairs of the icosahedron. Type H4
    uses the sixty pairs of the 600-cell. For each degree `d` the invariant
    is the sum of `L^d` for one form `L` per pair.

    By default the golden ratio is 8 in `\mathbf F_{11}` for H3 and 19 in
    `\mathbf F_{31}` for H4. To choose the coefficient field and embedding,
    pass a root of `t^2=t+1` in an exact Sage field. The forms are then
    specialized from characteristic zero. Orbit sums may vanish or become
    algebraically dependent after specialization.

    EXAMPLES::

        sage: from bgg_sage import icosahedral_invariants
        sage: I = icosahedral_invariants('H3')
        sage: tuple(I)
        (2, 6, 10)
        sage: x, y, z = I[2].parent().gens()
        sage: I[2] == 9*(x^2 + y^2 + z^2)
        True
    """
    ct = CartanType(cartan_type)
    h3 = ct == CartanType('H3')
    if not h3 and ct != CartanType('H4'):
        raise ValueError("expected Cartan type H3 or H4")
    if golden_ratio is None:
        golden_ratio = GF(11)(8) if h3 else GF(31)(19)
    field = parent(golden_ratio)
    if field not in Fields() or not field.is_exact():
        raise ValueError("golden_ratio must belong to an exact field")
    if golden_ratio**2 != golden_ratio + 1:
        raise ValueError("golden_ratio must satisfy t^2 = t + 1 in its coefficient field")
    if not h3:
        return _h4_sums(PolynomialRing(field, 'x,y,z,w'), golden_ratio)
    ring = PolynomialRing(field, 'x,y,z')
    x, y, z = ring.gens()
    forms = [golden_ratio * u + sign * v for u, v in ((x, y), (y, z), (z, x))
             for sign in (1, -1)]
    return {d: sum((form**d for form in forms), ring.zero()) for d in (2, 6, 10)}


def steenrod_P1(f):
    r"""Apply the first Steenrod reduced power to a polynomial over an odd prime field.

    Each variable represents a class of cohomological degree two. The Cartan
    formula then gives `P^1(f)=\sum_i x_i^p\,\partial f/\partial x_i`.

    EXAMPLES::

        sage: from bgg_sage import icosahedral_invariants, steenrod_P1
        sage: q = icosahedral_invariants('H3')[2]
        sage: x, y, z = q.parent().gens()
        sage: steenrod_P1(q) == 7*(x^12 + y^12 + z^12)
        True
    """
    if not isinstance(f, (Polynomial, MPolynomial)):
        raise TypeError("expected a polynomial over an odd prime field")
    ring = f.parent()
    field = ring.base_ring()
    p = field.characteristic()
    if p <= 2 or not field.is_field() or field.cardinality() != p:
        raise ValueError("the coefficient ring must be an odd prime field")
    return sum((x**p * f.derivative(x) for x in ring.gens()), ring.zero())


def invariant_expansion(f, generators, names=None):
    r"""Express a polynomial in homogeneous generators of positive degree.

    The inputs must belong to a common polynomial ring over an exact field.
    Return a polynomial over that field in formal variables corresponding to
    the given generator order, named ``g1, g2, ...`` by default. Constants,
    including zero, are returned in the same formal polynomial ring.

    Each homogeneous component of ``f`` uses the generator monomials of
    its degree. Raise ``ValueError`` if a component lies outside their span
    or if those monomials are linearly dependent. The test for uniqueness
    applies to degrees present in ``f``.

    EXAMPLES::

        sage: from bgg_sage.invariants import invariant_expansion
        sage: R.<x,y> = QQ[]
        sage: invariant_expansion(1 + x^2 + y^2, [x+y, x*y], names=('s', 't'))
        s^2 - 2*t + 1
    """
    inputs = Sequence([*generators, f])
    target = inputs[-1]
    if not isinstance(target, (Polynomial, MPolynomial)):
        raise TypeError("inputs must belong to a common polynomial ring")
    field = target.base_ring()
    if not (field.is_field() and field.is_exact()):
        raise ValueError("the coefficient ring must be an exact field")
    generators = list(inputs[:-1])
    if any(not g or not g.is_homogeneous() or g.degree() <= 0 for g in generators):
        raise ValueError("generators must be homogeneous of positive degree")
    if names is None:
        names = tuple('g%d' % i for i in range(1, len(generators) + 1))
    formal = PolynomialRing(field, len(generators), names=names)
    weights = [g.degree() for g in generators]
    if target.is_homogeneous():
        return _expand_component(target, generators, weights, formal)
    if isinstance(target, Polynomial):
        components = target.terms()
    else:
        components = target.homogeneous_components().values()
    return sum((_expand_component(c, generators, weights, formal) for c in components),
               formal.zero())


def _expand_component(target, generators, weights, formal):
    if target.is_constant():
        return formal(target.constant_coefficient())

    # Row reduction uses the ambient ring's monomial order. For each pivot,
    # keep the normalized polynomial and its expression in the generators.
    pivots = {}

    def reduce_row(row, expression):
        while row:
            pivot = pivots.get(row.lm())
            if pivot is None:
                break
            factor = row.lc()
            row -= factor * pivot[0]
            expression -= factor * pivot[1]
        return row, expression

    for powers in WeightedIntegerVectors(target.degree(), weights):
        monomial = formal({tuple(powers): 1})
        row, expression = reduce_row(monomial(*generators), monomial)
        if not row:
            raise ValueError("generator monomials are linearly dependent in degree %s" % target.degree())
        inverse = row.lc().inverse_of_unit()
        pivots[row.lm()] = (inverse * row, inverse * expression)

    remainder, expression = reduce_row(target, formal.zero())
    if remainder:
        raise ValueError("component of degree %s is outside the generated algebra" % target.degree())
    return -expression
