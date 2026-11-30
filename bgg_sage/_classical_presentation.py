r"""Chern class presentations for classical partial flags.

The total Chern classes of the successive quotients multiply to the
total Chern class of the defining representation. In ordinary cohomology
this is one. In type C each isotropic quotient occurs together with its
dual, and the remaining symplectic quotient has only even Chern classes.
Refining the tautological blocks to complete flags gives the integral
splitting principle in types A and C. After inverting two, type B uses
the same signed-permutation invariants as type C. Type D has the Euler
class in place of the last invariant in the squares of the roots.
"""

from sage.all import CartanType, PolynomialRing, prod


def _elementary(variables, ring):
    """Coefficients of the total Chern class, in increasing degree."""
    coeffs = [ring.one()]
    for x in variables:
        coeffs.append(ring.zero())
        for j in range(len(coeffs) - 1, 0, -1):
            coeffs[j] += x * coeffs[j - 1]
    return coeffs[1:]


def _paired_chern(total, shift):
    r"""Return the coefficients of the product of 1 - u_i (u_i + shift) t.

    The input is the total Chern class of the roots u_i. For a nonzero
    shift, pair the characteristic polynomial f(z) with f(-z - shift).
    Their signed product is monic in q = z(z + shift), with roots
    u_i(u_i + shift). Successively read its coefficients in q.
    """
    formal = total.parent()
    z = formal.gen()
    n = total.degree()
    if not shift:
        paired = total * total(-z)
        return formal([paired[2 * j] for j in range(n + 1)])
    f = formal([(-1) ** j * total[j] for j in range(n, -1, -1)])
    paired = (-1) ** n * f * f(-z - shift)
    q = z * (z + shift)
    coefficients = []
    for j in range(n, -1, -1):
        coefficient = paired[2 * j]
        coefficients.append(coefficient)
        paired -= coefficient * q**j
    return formal(coefficients)


def _eliminate_linear(lifts, degrees, ring, relations, relation_degrees):
    """Solve homogeneous relations that have a unit coefficient on a generator."""
    active = list(range(len(degrees)))
    # At equal degrees process the Pfaffian first, since it may directly give
    # the top Chern class. The order is independent of the torus parameters.
    for j in sorted(range(len(relations)), key=lambda j: (relation_degrees[j], -j)):
        f = relations[j]
        for i in reversed(active):
            if degrees[i] != relation_degrees[j]:
                continue
            x = ring.gen(i)
            a = f.monomial_coefficient(x)
            if a.is_unit():
                # Positive grading implies x occurs only in the term a*x.
                replacement = x - a.inverse_of_unit() * f
                relations[j] = None
                relations = [g.subs({x: replacement}) if g is not None else None
                             for g in relations]
                active.remove(i)
                break
    if len(active) == len(degrees):
        return tuple(lifts), tuple(degrees), ring, tuple(relations)
    keep = active + list(range(len(degrees), ring.ngens()))
    names = [ring.variable_names()[i] for i in keep]
    reduced = PolynomialRing(ring.base_ring(), len(names), names=names)
    images = dict(zip(keep, reduced.gens()))
    project = ring.hom([images.get(i, reduced.zero()) for i in range(ring.ngens())], reduced)
    return (tuple(lifts[i] for i in active), tuple(degrees[i] for i in active), reduced,
            tuple(project(f) for f in relations if f is not None))


def classical_presentation_data(flag, base_ring, equivariant=False):
    """Return generator lifts, half-degrees, polynomial ring and relations."""
    family, rank = flag._type()
    if family not in ('A', 'B', 'C', 'D'):
        return None
    if flag.cartan_type != CartanType([family, rank]):
        # Block boundaries below use the standard Bourbaki labelling.
        return None
    if family in ('B', 'D') and not base_ring(2).is_unit():
        return None

    n = rank + 1 if family == 'A' else rank
    levi = set(flag.parabolic)
    # The last D node interchanges epsilon_{n-1} and -epsilon_n.
    # With only that fork node present, reversing the final axis
    # identifies its Levi block with an ordinary permutation block.
    reverse_last = family == 'D' and n in levi and n - 1 not in levi
    if reverse_last:
        levi.remove(n)
        levi.add(n - 1)
    cuts = [i for i in range(1, n) if i not in levi]
    blocks = [range(start, end) for start, end in zip([0] + cuts, cuts + [n])]
    if family == 'A':
        # Discard a largest block, resolving ties in favour of the last one.
        omitted = max(range(len(blocks)), key=lambda i: (len(blocks[i]), i))
    elif rank in levi:
        omitted = len(blocks) - 1
    else:
        omitted = None
    keep = [(i, block) for i, block in enumerate(blocks) if i != omitted]
    names = [f'c{i + 1}_{j}' for i, block in keep for j in range(1, len(block) + 1)]
    signed_D = family == 'D' and omitted is not None
    if signed_D and keep:
        names.append('euler')
    m = len(blocks[omitted]) if omitted is not None else 0
    P = flag._framework(equivariant)
    fibre_count = len(names)
    if equivariant:
        names += list(P.S.variable_names())
    ring = PolynomialRing(base_ring, len(names), names=names)
    if not fibre_count:
        return (), (), ring, ()

    parameters = ring.gens()[fibre_count:]
    shift = ring.zero()
    if P.user.name == 'e':
        axes = list(P.x)
        y_axes = list(parameters)
    else:
        columns = flag.root_data.coordinates('e').conversion_matrix(P.user).columns()
        axes = [sum(a * x for a, x in zip(col, P.x)) for col in columns]
        if equivariant:
            if family in ('A', 'C') and P.user.name == 'a':
                # In simple-root coordinates the individual defining weights
                # may be fractional. Lift the adjoint torus action on flags
                # to GL or GSp by twisting the defining representation by
                # -epsilon_n(y). All fixed-point weights are then integral.
                # In type C, the two weights in a pair become u and -u-shift.
                last_axis = columns[-1]
                twist = sum(a * y for a, y in zip(last_axis, P.R.gens()[P.m:]))
                axes = [x - twist for x in axes]
                columns = [col - last_axis for col in columns]
                if family == 'C':
                    shift = sum(base_ring(2 * a) * y for a, y in zip(last_axis, parameters))
            elif any(not base_ring(a.denominator()).is_unit() for col in columns for a in col):
                return None
            y_axes = [sum(base_ring(a) * y for a, y in zip(col, parameters)) for col in columns]
    if reverse_last:
        axes[-1] = -axes[-1]
        if equivariant:
            y_axes[-1] = -y_axes[-1]

    lifts, degrees = [], []
    formal = PolynomialRing(ring, 't')
    product = formal.one()
    variables = iter(ring.gens())
    block_tops = []
    for _, block in keep:
        lifts.extend(_elementary([axes[k] for k in block], P.R))
        degrees.extend(range(1, len(block) + 1))
        total = formal([ring.one()] + [next(variables) for _ in block])
        block_tops.append(total.leading_coefficient())
        if family != 'A':
            total = _paired_chern(total, shift)
        product *= total

    # The omitted Chern polynomial has known degree m. Its first m
    # coefficients are determined successively by product * complement = target.
    # The remaining coefficients of this equation generate the entire ideal.
    target = formal.one()
    if equivariant:
        for y in y_axes:
            target *= formal([ring.one(), y if family == 'A' else -y * (y + shift)])
    cutoff = m - 1 if signed_D else m
    complement = [ring.one()]
    for k in range(1, cutoff + 1):
        complement.append(target[k] - sum(product[j] * complement[k - j]
                                          for j in range(1, min(product.degree(), k) + 1)))
    if signed_D:
        euler = next(variables)
        lifts.append(prod(axes[k] for k in blocks[omitted]))
        degrees.append(m)
        block_tops.append(euler)
        complement.append((-1) ** m * euler**2)
    full = product * formal(complement) - target
    last = n - 1 if family == 'D' else n
    relations = [full[k] for k in range(cutoff + 1, last + 1)]
    if family == 'D':
        pfaffian = prod(block_tops)
        if equivariant:
            pfaffian -= prod(y_axes)
        relations.append(pfaffian)
    if family != 'A' and base_ring(2).is_unit():
        relation_degrees = [2 * k for k in range(cutoff + 1, last + 1)]
        if family == 'D':
            relation_degrees.append(n)
        return _eliminate_linear(lifts, degrees, ring, relations, relation_degrees)
    return tuple(lifts), tuple(degrees), ring, tuple(relations)
