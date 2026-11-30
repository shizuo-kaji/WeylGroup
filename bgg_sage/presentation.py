r"""Polynomial presentations of ordinary and equivariant flag cohomology."""

from functools import cache, cached_property

from sage.all import PolynomialRing, QQ, SageObject, ZZ, parent, prod
from sage.misc.cachefunc import cached_method
from sage.rings.finite_rings.finite_field_base import FiniteField
from sage.rings.quotient_ring import QuotientRing_generic

from ._classical_presentation import classical_presentation_data
from ._schubert_presentation import schubert_presentation_data


class BorelPresentation(SageObject):
    r"""Generators and defining relations of flag cohomology over a coefficient ring.

    Use ``X.borel_presentation(ZZ)`` or ``X.borel_presentation(GF(p), equivariant=True)``.
    The ambient polynomial ring ``ring`` lists the fibre generators first and
    the torus parameters last. The tuple ``degrees`` gives the fibre generators'
    half-cohomological degrees. All torus parameters have half-degree one.

    EXAMPLES::

        sage: from bgg_sage import FlagManifold
        sage: P = FlagManifold('G2').borel_presentation(ZZ)
        sage: P.degrees
        (1, 1, 3)
        sage: a, b, c = P.gens()
        sage: P.schubert_coordinates(a^3) == P.schubert_coordinates(2*c)
        True
        sage: P = FlagManifold('A1', coordinates='a').borel_presentation(GF(2), equivariant=True)
        sage: t, = P.gens()
        sage: y, = P.parameters()
        sage: P.schubert_coordinates(t*(t-y))
        {}
    """

    def __init__(self, flag, base_ring=QQ, equivariant=False):
        if not isinstance(equivariant, bool):
            raise TypeError("equivariant must be True or False")
        if not (base_ring is ZZ or base_ring is QQ or
                isinstance(base_ring, FiniteField) and base_ring.degree() == 1):
            raise ValueError("base_ring must be QQ, ZZ or a prime field GF(p)")
        self.flag = flag
        self.equivariant = equivariant
        coords = flag.root_data.coordinates(flag.coordinates)
        parameters = tuple('y%d' % i for i in range(1, coords.dimension + 1)) if equivariant else ()
        self.coefficient_ring = (PolynomialRing(base_ring, len(parameters), names=parameters)
                                 if equivariant else base_ring)
        # G/G is a point, including for exceptional and reducible types.
        if len(flag.parabolic) == flag.root_data.rank:
            self.degrees = self.relations = self._borel = ()
            self.ring = (self.coefficient_ring if equivariant
                         else PolynomialRing(base_ring, 0, names=()))
            return
        if equivariant and coords.name == 'e' and base_ring is not QQ:
            # A simple factor contained in the Levi acts trivially on G/P.
            diagram = flag.cartan_type.dynkin_diagram()
            for component in diagram.connected_components(sort=False):
                if set(component).issubset(flag.parabolic):
                    continue
                for node in component:
                    root = flag.root_data.simple_roots_ambient[flag.root_data.position[node]]
                    if any(not base_ring(a.denominator()).is_unit() for a in root):
                        raise ValueError("a simple root has a noninvertible denominator in "
                                         "these torus parameters; choose coordinates='w' or 'a'")

        classical = classical_presentation_data(flag, base_ring, equivariant)
        if classical is not None:
            self._borel, self.degrees, self.ring, self.relations = classical
            return

        key = ('schubert_presentation_data', base_ring)
        if key not in flag._cache:
            flag._cache[key] = schubert_presentation_data(flag.cohomology(), base_ring)
        lifts, self.degrees, fibre, relations, expressions = flag._cache[key]
        if not equivariant:
            self._schubert, self.ring, self.relations = lifts, fibre, relations
            return

        H = self._cohomology
        self._schubert = tuple(H.schubert_basis.sum_of_terms(
            (w, H.base_ring(c)) for w, c in g.monomial_coefficients().items()) for g in lifts)
        names = fibre.variable_names() + parameters
        self.ring = PolynomialRing(base_ring, len(names), names=names)
        self.relations = self._lift_relations(fibre, relations, expressions)

    def _repr_(self):
        theory = "Equivariant cohomology" if self.equivariant else "Cohomology"
        return "%s presentation of %s over %s" % (theory, self.flag, self.coefficient_ring)

    def gens(self):
        """Fibre generators in the ambient polynomial ring."""
        return self.ring.gens()[:len(self.degrees)]

    def parameters(self):
        """Torus parameters in the ambient polynomial ring."""
        return self.ring.gens()[len(self.degrees):]

    @cached_method
    def ideal(self):
        """The defining ideal in the ambient polynomial ring."""
        return self.ring.ideal(self.relations)

    @cached_method
    def quotient_ring(self):
        """The presented cohomology ring as a Sage quotient."""
        return self.ring.quotient(self.ideal()) if self.relations else self.ring

    @cached_property
    def _cohomology(self):
        return (self.flag.equivariant_cohomology() if self.equivariant
                else self.flag.cohomology())

    def schubert_lifts(self):
        """Characteristic-zero Schubert representatives of the fibre generators."""
        if not hasattr(self, '_schubert'):
            self._schubert = tuple(self._cohomology.to_schubert(f) for f in self._borel)
        return self._schubert

    def borel_lifts(self):
        """Borel polynomials representing the generators in the rational model."""
        if hasattr(self, '_borel'):
            return self._borel
        return tuple(g.to_borel() for g in self._schubert)

    def _monomial_coordinates(self, powers):
        S = self.coefficient_ring
        if not any(powers):
            return {(): S.one()}
        factors = (g**e for g, e in zip(self.schubert_lifts(), powers) if e)
        value = prod(factors)
        # Convert integral Schubert structure coefficients only after the
        # characteristic-zero multiplication, even when a root vanishes mod p.
        return {w: a for w, c in value.monomial_coefficients().items()
                if (a := S(c.dict() if self.equivariant else c))}

    def _evaluate(self, f, monomial_coordinates):
        k = self.ring.base_ring()
        n = len(self.degrees)
        grouped = {}
        for e, c in f.dict().items():
            e = tuple(e)
            grouped.setdefault(e[:n], {})[e[n:]] = c
        result = {}
        for powers, terms in grouped.items():
            coeff = self.coefficient_ring(terms) if self.equivariant else terms[()]
            for word, a in monomial_coordinates(powers).items():
                result[word] = result.get(word, k.zero()) + coeff * a
        return {w: a for w, a in result.items() if a}

    def schubert_coordinates(self, f):
        r"""Expand a polynomial or an element of this quotient in the Schubert basis.

        Keys are canonical reduced words. Values belong to ``coefficient_ring``;
        the zero class gives an empty dictionary.
        """
        if isinstance(parent(f), QuotientRing_generic) and parent(f) is self.quotient_ring():
            f = f.lift()
        return self._evaluate(self.ring(f), self._monomial_coordinates)

    def _equivariant_monomials(self):
        """Evaluate the generic fibre monomials by shared Schubert products."""
        H = self._cohomology
        S = self.coefficient_ring
        generators = self.schubert_lifts()
        known = {(0,) * len(generators): {(): S.one()}}

        @cache
        def multiply_basis(i, w):
            g = generators[i]
            if self.degrees[i] == 1:
                (node,), = g.support()
                value = H.chevalley(node, w)
            else:
                value = g * H.X(w)
            return {u: a for u, c in value.monomial_coefficients().items()
                    if (a := S(H.base_ring(c).dict()))}

        def evaluate(powers):
            chain = []
            while powers not in known:
                # Apply the low-degree generators last to use Chevalley's rule.
                i = next(j for j, e in enumerate(powers) if e)
                chain.append((powers, i))
                powers = powers[:i] + (powers[i] - 1,) + powers[i + 1:]
            expansion = known[powers]
            for powers, i in reversed(chain):
                product = {}
                for w, a in expansion.items():
                    for u, c in multiply_basis(i, w).items():
                        product[u] = product.get(u, 0) + a * c
                expansion = {u: a for u, a in product.items() if a}
                known[powers] = expansion
            return expansion

        return evaluate

    def _lift_relations(self, fibre, relations, expressions):
        r"""Lift defining relations through the filtration by parameter degree.

        A homogeneous lift of an ordinary Schubert representative expands as
        X_w plus shorter Schubert classes with positive parameter degree. Invert
        this triangular system to correct each lifted relation. The resulting
        relations generate the kernel: the Schubert module is free over k[y],
        so specialization at y=0 is exact on the kernel, and graded induction
        on total degree gives generation over k[y].
        """
        include_fibre = fibre.hom(self.gens(), self.ring)
        include_base = self.coefficient_ring.hom(self.parameters(), self.ring)
        monomial_coordinates = self._equivariant_monomials()

        @cache
        def column(w):
            polynomial = include_fibre(expressions[w])
            expansion = self._evaluate(polynomial, monomial_coordinates)
            if expansion.pop(w, None) != 1 or any(len(u) >= len(w) for u in expansion):
                raise ArithmeticError("Schubert lift has an incorrect ordinary specialization")
            return polynomial, expansion

        # Eliminate in the smaller coefficient ring. The flat polynomial ring
        # only multiplies a pure parameter coefficient by a pure fibre lift.
        words = sorted(expressions, key=len, reverse=True)
        lifted = []
        for relation in relations:
            f = include_fibre(relation)
            remainder = self._evaluate(f, monomial_coordinates)
            for w in words:
                coeff = remainder.pop(w, None)
                if coeff:
                    polynomial, lower = column(w)
                    f -= include_base(coeff) * polynomial
                    for u, a in lower.items():
                        remainder[u] = remainder.get(u, 0) - coeff * a
            lifted.append(f)
        return tuple(lifted)
