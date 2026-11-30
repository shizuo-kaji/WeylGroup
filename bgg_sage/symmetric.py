"""Power sums specialized to elementary symmetric functions."""

from operator import index

from sage.all import FiniteFields, PolynomialRing, ZZ
from sage.structure.element import get_coercion_model


def newton_power_sum(degree, elementary):
    r"""Evaluate the power sum of ``degree`` from the values of `e_1,\ldots,e_n`.

    For `e_j` the elementary symmetric functions of `u_1,\ldots,u_n`,
    the result is `\sum_i u_i^{\mathrm{degree}}`. The length of ``elementary``
    determines `n`, including trailing zeros. Degree zero gives `n` in the
    common coefficient ring. An empty list gives zero in `\ZZ`.

    Newton's identities use additions and multiplications in the supplied
    ring, so finite fields and polynomial quotient rings work directly.

    EXAMPLES::

        sage: from bgg_sage import newton_power_sum
        sage: R.<a,b> = PolynomialRing(ZZ)
        sage: newton_power_sum(4, [a, b])
        a^4 - 4*a^2*b + 2*b^2
    """
    degree = index(degree)
    if degree < 0:
        raise ValueError("degree must be nonnegative")
    elementary = tuple(elementary)
    ring = get_coercion_model().common_parent(ZZ, *elementary)
    if degree == 0:
        return ring(len(elementary))

    terms = []
    for j, value in enumerate(elementary[:degree], start=1):
        e = ring(value)
        if e:
            terms.append((j, e if j % 2 else -e))
    if not terms:
        return ring.zero()

    # Only the preceding power sums through the highest nonzero e_j are needed.
    width = terms[-1][0]
    if width == 1:
        return terms[0][1]**degree

    # For large d over finite fields, reduce T^d modulo the monic root
    # polynomial. Summing the remainder at the roots needs only p_0,...,p_{n-1}.
    # Trailing zero elementary functions correspond to roots at zero.
    use_remainder = degree > 4 * width * degree.bit_length() and ring in FiniteFields()
    last = width - 1 if use_remainder else degree
    powers = [ring.zero()] * width
    powers[0] = ring(width)
    for k in range(1, last + 1):
        total = ring.zero()
        for j, signed_e in terms:
            if j > k:
                break
            # The last Newton term is (-1)^(k-1) k e_k.
            total += signed_e * (k if j == k else powers[(k - j) % width])
        powers[k % width] = total
    if use_remainder:
        polynomial = PolynomialRing(ring, 'T')
        modulus = polynomial({width: 1, **{width-j: -e for j, e in terms}})
        remainder = pow(polynomial.gen(), degree, modulus)
        return sum((c * powers[j] for j, c in remainder.dict().items()), ring.zero())
    return powers[degree % width]
