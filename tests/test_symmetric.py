import pytest
from sage.all import GF, ZZ, PolynomialRing

from bgg_sage.symmetric import newton_power_sum


def test_newton_power_sum_specializes_to_roots():
    ring = PolynomialRing(ZZ, 'x,y,z')
    x, y, z = ring.gens()
    elementary = [x + y + z, x*y + y*z + z*x, x*y*z]
    for d in range(10):
        assert newton_power_sum(d, elementary) == x**d + y**d + z**d


def test_newton_power_sum_zero_entries_and_degree():
    field = GF(3)
    assert newton_power_sum(0, [0, field.zero(), 0]).parent() is field
    assert newton_power_sum(0, [0, field.zero(), 0]) == 0
    assert newton_power_sum(0, [0, field.zero()]) == 2
    assert newton_power_sum(8, [0, field.zero()]).parent() is field
    assert newton_power_sum(8, [0, field.zero()]) == 0
    assert newton_power_sum(10, []) == newton_power_sum(0, []) == 0
    with pytest.raises(ValueError):
        newton_power_sum(-1, [1])
    with pytest.raises(TypeError):
        newton_power_sum(1.5, [1])


@pytest.mark.parametrize("field", [GF(37), GF(9, 'a')])
def test_large_power_sums_with_repeated_and_zero_roots(field):
    a, b = field.gen(), field(2)
    elementary = [2*a+b, a*a+2*a*b, a*a*b, 0]
    degree = 10**14 + 7
    assert newton_power_sum(degree, elementary) == 2*a**degree + b**degree


def test_e7_power_sums_mod_23():
    ring = PolynomialRing(GF(23), 'p2,p3,p4,p5')
    p2, p3, p4, p5 = ring.gens()
    e = [0, p2, p3, p4, p5]
    ideal = ring.ideal(p2**3, p3**2, p4**2, p5**2, p2**2 + 12*p4)
    assert ideal.reduce(2 * newton_power_sum(12, e)) == 8*p3*p4*p5

    # The second quotient in the E7 computation retains p5^2.
    quotient = ring.quotient(ring.ideal(p2**3, p3, p4**2, p5**3, p2**2 + 12*p4))
    e = [0, *quotient.gens()]
    assert 2 * newton_power_sum(12, e) == quotient(22*p2*p5**2)
    assert 6 * newton_power_sum(14, e) == quotient(14*p4*p5**2)


def test_e8_power_sums_mod_37():
    ring = PolynomialRing(GF(37), 'p2,p3,p4,p5,p6,p7,c8')
    p2, p3, p4, p5, p6, p7, c8 = ring.gens()
    quotient = ring.quotient(ring.ideal(p2**2, p3, p4**6, p5, p6, p7, c8**6, p4 + 14*c8))
    e = [quotient(f) for f in (0, p2, p3, p4, p5, p6, p7, c8**2)]
    assert 4 * newton_power_sum(20, e) == quotient(31*c8**5)
    assert 8 * newton_power_sum(22, e) == quotient(16*p2*c8**5)
    assert quotient(c8) * newton_power_sum(18, e) == quotient(26*p2*c8**5)
