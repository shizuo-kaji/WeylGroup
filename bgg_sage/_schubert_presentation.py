"""Generators and relations from integral Schubert multiplication on G/P."""

from sage.all import PolynomialRing, ZZ, identity_matrix, matrix


def _remove_unit_pivots(products):
    """Remove split coordinates before dense integral normal form computation."""
    rows = [row.dict() for row in products.rows()]
    remaining = []
    for j in range(products.ncols()):
        active = [row for row in rows if j in row]
        pivot = min((r for r in active if abs(r[j]) == 1), key=len, default=None)
        if pivot is None:
            remaining.append(j)
            continue
        sign = pivot.pop(j)
        tail = [(col, sign * a) for col, a in pivot.items()]
        pivot.clear()
        for row in active:
            if row is pivot:
                continue
            multiple = row.pop(j)
            for col, a in tail:
                coeff = row.get(col, 0) - multiple * a
                if coeff:
                    row[col] = coeff
                else:
                    row.pop(col, None)
    rows = [r for r in rows if r]
    columns = {j: i for i, j in enumerate(remaining)}
    entries = {(r, columns[j]): a for r, row in enumerate(rows) for j, a in row.items()}
    return remaining, matrix(ZZ, len(rows), len(remaining), entries, sparse=False)


def _new_generators(products):
    """Rows lifting generators of the cokernel of the product matrix."""
    k = products.base_ring()
    width = products.ncols()
    units = identity_matrix(k, width)
    if not products.nrows():
        return units
    if k != ZZ:
        used = products.pivots()
        return units.matrix_from_rows([j for j in range(width) if j not in used])

    # Integral row operations retain the index of the decomposable sublattice.
    remaining, products = _remove_unit_pivots(products)
    units = units.matrix_from_rows(remaining)
    if not products.nrows():
        return units
    echelon = products.hermite_form(include_zero_rows=False)
    pivots = echelon.pivots()
    unit_pivots = {col for row, col in enumerate(pivots) if echelon[row, col] == 1}
    missing = [j for j in range(products.ncols()) if j not in unit_pivots]
    coordinate_rows = units.matrix_from_rows(missing)
    nonunits = [r for r, col in enumerate(pivots) if col not in unit_pivots]
    if not nonunits or len(missing) == 1:
        return coordinate_rows

    # Discard the trivial Smith factors first. If the remaining coordinate
    # classes already have minimal cardinality, retain their Schubert names.
    block = echelon.matrix_from_rows_and_columns(nonunits, missing)
    diagonal, _, right = block.smith_form()
    needed = [j for j in range(len(missing))
              if j >= block.nrows() or diagonal[j, j] != 1]
    if len(needed) == len(missing):
        return coordinate_rows
    return right.inverse_of_unit().matrix_from_rows(needed) * coordinate_rows


def _section(rows):
    """A left inverse on coordinates of a surjective list of row generators."""
    if rows.base_ring() == ZZ:
        # PARI's LLL-assisted Hermite form gives A^t U = [0 | Id].
        # Short lifts matter because these coefficients are multiplied in
        # every subsequent degree when constructing Schubert polynomials.
        _, transform = rows.transpose().__pari__().mathnf(4)
        section = matrix(ZZ, transform).transpose()[-rows.ncols():]
        return list(range(rows.nrows())), section
    selected = rows.transpose().pivots()
    return selected, rows.matrix_from_rows(selected).inverse()


def _combine(coefficients, entries, zero):
    return sum((c * entries[i] for i, c in coefficients.dict().items()), zero)


def _decompose(H, k):
    """Choose generators and record how their products span each graded piece."""
    W = H.W
    generators, degrees, layers = [], [], []
    basis = [H.X(w) for w in W.words]
    for d in range(1, W.max_length + 1):
        # Nonpivot coordinates are preferred as additional generators. Put
        # the lexicographically first Schubert words last in positive degrees
        # above one, to keep the selected lifts deterministic and small.
        target = sorted(W.level(d), key=W.words.__getitem__, reverse=(d > 1))
        columns = {W.words[u]: j for j, u in enumerate(target)}
        parents, entries = [], {}
        for j, degree in enumerate(degrees):
            for w in W.level(d - degree):
                if degree == 1:
                    # Degree-one generators are individual Schubert divisors.
                    (node,), = generators[j].support()
                    product = H.chevalley(node, W.words[w])
                else:
                    product = generators[j] * basis[w]
                row = len(parents)
                parents.append((j, w))
                for word, c in product.monomial_coefficients().items():
                    entries[row, columns[word]] = k(ZZ(c))
        products = matrix(k, len(parents), len(target), entries, sparse=False)
        new = _new_generators(products)
        for row in new.rows():
            # The new field generators are coordinate unit vectors. The
            # integer case can also require a unimodular change of basis.
            generator = sum((ZZ(c) * basis[target[i]] for i, c in row.dict().items()),
                            H.schubert_basis.zero())
            j = len(generators)
            generators.append(generator)
            degrees.append(d)
            parents.append((j, 0))
        rows = products.stack(new)
        selected, section = _section(rows)
        layers.append((target, parents, rows, selected, section))
    return generators, degrees, layers


def _relation_generators(W, degrees, degree, parents, selected, section, products):
    """Lift generators of the middle Koszul homology in this degree.

    The first differential sends the label (i,w) to g_i X_w. Its image is
    the whole Schubert layer and ``section`` splits it. Thus its kernel
    modulo the second differential is the quotient of all labels by both
    the section and g_i (g_j X_w) - g_j (g_i X_w).
    """
    k = section.base_ring()
    columns = {pair: i for i, pair in enumerate(parents)}
    entries = {(r, selected[c]): a for (r, c), a in section.dict().items()}
    row = section.nrows()
    for i, ei in enumerate(degrees):
        for j in range(i):
            for w in W.level(degree - ei - degrees[j]):
                for v, a in products.get((j, w), {}).items():
                    entries[row, columns[i, v]] = a
                for v, a in products.get((i, w), {}).items():
                    entries[row, columns[j, v]] = -a
                row += 1
    boundaries = matrix(k, row, len(parents), entries, sparse=False)
    return _new_generators(boundaries)


def schubert_presentation_data(H, base_ring):
    r"""Present ordinary cohomology by its graded Schubert multiplication.

    Products of existing generators with complementary Schubert classes span
    the decomposables. Complete their rows to a spanning set in each degree.
    The sections give a polynomial representative of every Schubert class.

    For A = S/I with S a polynomial ring and m its positive-degree ideal,
    the first Koszul homology on the variables with coefficients in A is I/mI.
    Explicitly a cycle (a_i) lifts to the relation sum_i g_i lift(a_i).
    Changing lifts adds multiples of lower relations, and the syzygies of the
    variables in S are the Koszul boundaries. Lifting generators of these
    homology groups therefore gives a complete ideal by degree induction.
    """
    k = base_ring
    generators, degrees, layers = _decompose(H, k)
    names = tuple('g%s' % (i + 1) for i in range(len(generators)))
    ring = PolynomialRing(k, len(names), names=names, order='degrevlex')
    variables = ring.gens()
    W = H.W
    lifts = {0: ring.one()}
    products = {}
    relations = []

    # Beyond the top class the first Koszul differential has zero target.
    # Stop when the last possible generator times the top class is covered.
    for d in range(W.max_length + 1, W.max_length + max(degrees, default=0) + 1):
        parents = [(j, w) for j, e in enumerate(degrees) for w in W.level(d - e)]
        layers.append(([], parents, matrix(k, len(parents), 0), [], matrix(k, 0, 0)))

    for d, (target, parents, rows, selected, section) in enumerate(layers, 1):
        polynomials = [variables[j] * lifts[w] for j, w in parents]
        spanning = [polynomials[i] for i in selected]
        values = [_combine(row, spanning, ring.zero()) for row in section.rows()]
        if relations:
            # Divide by the known identities to keep representatives short.
            # A canonical normal form is unnecessary for these lifts.
            values = [f.reduce(relations) for f in values]
        lifts.update(zip(target, values))
        for parent, row in zip(parents, rows.rows()):
            products[parent] = {target[i]: a for i, a in row.dict().items()}

        cycles = _relation_generators(W, degrees, d, parents, selected, section, products)
        for cycle in cycles.rows():
            # Project off the section so that the representative is a cycle.
            f = _combine(cycle, polynomials, ring.zero())
            f -= _combine(cycle * rows, values, ring.zero())
            if relations:
                f = f.reduce(relations)
            if not f:
                continue
            if k == ZZ:
                # The integral cohomology is torsion free, so the primitive
                # part is also an identity, and generates the original one.
                content = f.content() * f.lc().sign()
                f = ring({m: c // content for m, c in f.dict().items()})
            else:
                f *= f.lc().inverse_of_unit()
            relations.append(f)

    expressions = {W.words[w]: f for w, f in lifts.items()}
    return tuple(generators), tuple(degrees), ring, tuple(relations), expressions
