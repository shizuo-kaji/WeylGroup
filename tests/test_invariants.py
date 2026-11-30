import pytest
from itertools import permutations, product
from sage.all import GF, QQ, NumberField, PolynomialRing, matrix, polygen

from bgg_sage import icosahedral_invariants, steenrod_P1


def test_h3_invariants_and_first_reduced_power():
    invariants = icosahedral_invariants('H3')
    assert set(invariants) == {2, 6, 10}
    q, s, t = (invariants[d] for d in (2, 6, 10))
    x, y, z = q.parent().gens()
    assert q.parent().base_ring() == GF(11)
    assert q == 9 * (x**2 + y**2 + z**2)
    # Cyclic coefficient sums in H3.rr.
    assert s == sum(8*a**6 + 10*a**4*b**2 + 6*a**2*b**4
                    for a, b in ((x, y), (y, z), (z, x)))
    assert t == sum(4*a**10 + 10*a**8*b**2 + 6*a**6*b**4 + 8*a**4*b**6 + 7*a**2*b**8
                    for a, b in ((x, y), (y, z), (z, x)))
    assert steenrod_P1(q) == 7 * (x**12 + y**12 + z**12)
    assert steenrod_P1(q) == 3*q**6 + 9*q**3*s + 5*s**2 + 9*q*t


def test_h4_complete_orbit():
    invariants = icosahedral_invariants(['H', 4])
    degrees = (2, 12, 20, 30)
    assert set(invariants) == set(degrees)
    polys = [invariants[d] for d in degrees]
    ring = polys[0].parent()
    assert ring.base_ring() == GF(31)
    assert polys[0] == 29 * sum(x**2 for x in ring.gens())
    assert all(f.is_homogeneous() and f.degree() == d for f, d in zip(polys, degrees))
    # Values obtained by summing all sixty antipodal representatives in H4.mw.
    assert [f(1, 2, 3, 4) for f in polys] == [2, 27, 13, 28]
    jacobian = matrix([[f.derivative(x)(1, 2, 7, 15) for x in ring.gens()] for f in polys])
    assert jacobian.det() == 6


def test_h4_sign_projection_matches_the_full_vertex_orbit():
    z = polygen(QQ)
    t = NumberField(z**2-z-1, 'phi').gen()
    sums = icosahedral_invariants('H4', t)
    ring = sums[2].parent()
    x = ring.gens()
    forms = set()
    for i in range(4):
        forms.update((2*x[i], -2*x[i]))
    for signs in product((1, -1), repeat=4):
        forms.add(sum(a*v for a, v in zip(signs, x)))
    for p in permutations(range(4)):
        if sum(p[i] > p[j] for i in range(4) for j in range(i+1, 4)) % 2:
            continue
        for a, b, c in product((1, -1), repeat=3):
            forms.add(a*t*x[p[0]] + b*x[p[1]] + c/t*x[p[2]])
    assert len(forms) == 120
    for degree, f in sums.items():
        assert 2*f == sum(L**degree for L in forms)


@pytest.mark.parametrize('cartan_type, p, value', [('H3', 11, 8), ('H4', 31, 19)])
def test_orbit_sums_specialize_from_the_golden_field(cartan_type, p, value):
    x = polygen(QQ)
    phi = NumberField(x**2 - x - 1, 'phi').gen()
    exact = icosahedral_invariants(cartan_type, phi)
    default = icosahedral_invariants(cartan_type)
    field = GF(p)
    for root in (field(value), field(1 - value)):
        specialized = icosahedral_invariants(cartan_type, root)
        for d, f in exact.items():
            coeffs = {m: a.polynomial().change_ring(field)(root) for m, a in f.dict().items()}
            assert specialized[d] == specialized[d].parent()(coeffs)
        if root == value:
            assert specialized == default
    with pytest.raises(ValueError, match='must satisfy'):
        icosahedral_invariants(cartan_type, field.zero())


def test_first_reduced_power_on_polynomials():
    ring = PolynomialRing(GF(5), 'u,v')
    u, v = ring.gens()
    assert steenrod_P1(u**2 * v**3) == 2*u**6*v**3 + 3*u**2*v**7
    assert steenrod_P1(ring.one()).parent() is ring
    assert steenrod_P1(ring.one()) == 0
    x = PolynomialRing(GF(7), 'x').gen()
    assert steenrod_P1(x**3) == 3*x**9
    for field in (QQ, GF(2), GF(9, 'a')):
        with pytest.raises(ValueError):
            steenrod_P1(PolynomialRing(field, 'x').gen())
