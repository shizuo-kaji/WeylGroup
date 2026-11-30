r"""
The front-end class :class:`FlagManifold`.
"""

from functools import cached_property

from sage.all import QQ, SageObject, identity_matrix, prod

from .roots import RootData
from .weyl import WeylQuotient
from ._poly import PolynomialFramework


class FlagManifold(SageObject):
    r"""The (generalised) flag manifold `G/P`.

    INPUT:

    - ``cartan_type`` -- e.g. ``'A3'``, ``['B', 3]``, ``'E8'`` (Bourbaki labelling)
    - ``parabolic`` -- node labels of the Levi of `P` (``()`` for `G/B`);
      e.g. ``FlagManifold('E8', parabolic=[1,3,4,5,6,7,8])`` is `E_8/P_2`
    - ``coordinates`` -- ``'e'`` (ambient `\varepsilon_k`), ``'w'`` (fundamental
      weights) or ``'a'`` (simple roots).  Default: ``'e'`` for types A--D, ``'w'`` otherwise.
    - ``product_method`` -- how ordinary cohomology multiplies Schubert classes:
      ``'gkm'`` (default; exact localisation at a regular point, works for every `G/P`),
      ``'equivariant'`` (symbolic equivariant structure constants, then ``y = 0``) or
      ``'borel'`` (multiply Schubert polynomials and expand; needs `G/B` polynomials).

    EXAMPLES::

        sage: from bgg_sage import FlagManifold
        sage: X = FlagManifold('A3')
        sage: X
        Flag manifold A3/B
        sage: X.dimension(), len(X.weyl)
        (6, 24)
        sage: FlagManifold('A3', parabolic=[1, 3])      # the Grassmannian Gr(2,4)
        Flag manifold A3/P{1,3}
    """

    def __init__(self, cartan_type, parabolic=(), coordinates=None, product_method='gkm'):
        self.root_data = RootData(cartan_type)
        self.cartan_type = self.root_data.cartan_type
        if product_method not in ('gkm', 'equivariant', 'borel'):
            raise ValueError("product_method must be 'gkm', 'equivariant' or 'borel'")
        if coordinates is None:
            coordinates = self.root_data.default_coordinates()
        self.coordinates = self.root_data.coordinates(coordinates).name
        self.parabolic = self.root_data.parabolic_nodes(parabolic)
        self._rho = (1,) * self.root_data.rank
        self._parabolic_weight = tuple(int(i not in self.parabolic) for i in self.root_data.index_set)
        self.product_method = product_method
        self._cache = {}
        self._frameworks = {}
        self._schubert_cache = {}

    def _repr_(self):
        t = self.cartan_type
        name = '%s%s' % (t.type(), t.rank()) if t.is_irreducible() else str(t)
        if self.parabolic:
            return "Flag manifold %s/P{%s}" % (name, ','.join(map(str, self.parabolic)))
        return "Flag manifold %s/B" % name

    def dimension(self):
        """Complex dimension (= length of the longest element of `W^P`)."""
        return len(self.root_data.relative_roots(self.parabolic))

    def euler_characteristic(self):
        return self.root_data.weyl_group_index(self.parabolic)

    @cached_property
    def weyl(self):
        """The complete set of minimal representatives; enumerated on first access."""
        return WeylQuotient(self.root_data, self.parabolic)

    def elements(self):
        """Canonical (lexicographically minimal) reduced words of `W^P`, by length."""
        return list(self.weyl.words)

    def _framework(self, equivariant):
        F = self._frameworks.get(equivariant)
        if F is None:
            F = PolynomialFramework(self.root_data, self.coordinates, equivariant)
            self._frameworks[equivariant] = F
        return F

    def full_flag(self):
        """The full flag manifold `G/B` with the same coordinates."""
        if not self.parabolic:
            return self
        F = self._cache.get('full')
        if F is None:
            F = FlagManifold(self.cartan_type, (), self.coordinates, self.product_method)
            F._schubert_cache = self._schubert_cache
            self._cache['full'] = F
        return F

    # ------------------------------------------------------------------
    #  cohomology theories
    # ------------------------------------------------------------------
    def cohomology(self):
        """Ordinary rational cohomology `H^*(G/P)`."""
        H = self._cache.get('H')
        if H is None:
            from .cohomology import Cohomology
            H = Cohomology(self)
            self._cache['H'] = H
        return H

    def borel_presentation(self, base_ring=QQ, equivariant=False):
        r"""Present ordinary or torus-equivariant cohomology by generators and relations.

        Use ``QQ``, ``ZZ``, or a prime field ``GF(p)``. In the equivariant case
        the flag's coordinates specify the torus parameters. See
        :class:`~bgg_sage.presentation.BorelPresentation` for the result.
        """
        from .presentation import BorelPresentation
        if not isinstance(equivariant, bool):
            raise TypeError("equivariant must be True or False")
        key = ('borel_presentation', base_ring, equivariant)
        if key not in self._cache:
            self._cache[key] = BorelPresentation(self, base_ring, equivariant)
        return self._cache[key]

    def equivariant_cohomology(self):
        """`T`-equivariant rational cohomology `H_T^*(G/P)`."""
        H = self._cache.get('HT')
        if H is None:
            from .cohomology import EquivariantCohomology
            H = EquivariantCohomology(self)
            self._cache['HT'] = H
        return H

    def k_theory(self, coordinates=None):
        """`T`-equivariant `K`-theory `K_T(G/P)\\otimes\\QQ`.

        The exponent lattice must contain the weight lattice of the simply connected group:
        by default ``'e'`` is used for types A, C (when the flag uses ``'e'``) and the
        fundamental weights ``'w'`` otherwise (see :mod:`bgg_sage.ktheory`)."""
        from .ktheory import EquivariantKTheory
        if coordinates is None:
            coordinates = EquivariantKTheory.default_coordinates(self)
        key = ('KT', coordinates)
        K = self._cache.get(key)
        if K is None:
            K = EquivariantKTheory(self, coordinates)
            self._cache[key] = K
        return K

    # ------------------------------------------------------------------
    #  top classes and Schubert polynomials on G/B (internal coordinates)
    # ------------------------------------------------------------------
    def _type(self):
        t = self.cartan_type
        if not t.is_irreducible():
            return None, t.rank()
        return t.type(), t.rank()

    def _single_top_internal(self):
        r"""A Borel representative `T` of the point class of `G/B` with `\partial_{w_0}T=1`."""
        T = self._schubert_cache.get('single_top')
        if T is not None:
            return T
        P = self._framework(False)
        rd = self.root_data
        typ, n = self._type()
        d = rd.ambient_dimension
        eps = [P.ambient_x([1 if j == k else 0 for j in range(d)]) for k in range(d)]
        T = None
        if typ == 'A':
            T = prod((eps[i] ** (n - i) for i in range(n)), P.Ri.one())
        elif typ in ('B', 'C'):
            T = prod((eps[i] ** (2 * (n - i) - 1) for i in range(n)), P.Ri.one())
            if typ == 'B':
                T = T / 2 ** n
        elif typ == 'D':
            T = prod((eps[i] ** (2 * (n - i - 1)) for i in range(n - 1)), P.Ri.one()) / 2 ** (n - 1)
        elif typ == 'G':
            w1 = P.weight_x((1, 0))
            w2 = P.weight_x((0, 1))
            T = (-3 * w1 ** 6 + 2 * w1 ** 5 * w2) / 4
        if T is not None and typ in ('D', 'G') and not self._check_top(T, P):
            T = None
        if T is None:
            T = prod((P.root_x(b.root) for b in rd.positive_roots), P.Ri.one())
            T = T / rd.weyl_group_order()
        self._schubert_cache['single_top'] = T
        return T

    def _check_top(self, T, P):
        rd = self.root_data
        if not T.is_homogeneous() or T.degree() != rd.number_of_positive_roots():
            return False
        word = rd.dominant_word((-1,) * rd.rank)
        for p in reversed(rd.word_positions(word)):
            T = P.ddx(p, T)
        return T == 1

    def set_top_class(self, f):
        r"""Choose a homogeneous ordinary point representative of the full flag.

        Its degree must be the number of positive roots and its longest divided
        difference must equal one. It determines the single and double Schubert
        representatives, including on parabolic quotients.
        """
        P = self._framework(False)
        T = P.to_internal(f)
        if not self._check_top(T, P):
            raise ValueError("the top class must be homogeneous of top degree with longest divided difference one")
        self._schubert_cache.clear()
        self._schubert_cache.update(single_top=T, custom_top=True)

    def _double_top_internal(self):
        r"""Borel representative `\mathfrak S_{w_0}(x,y)` of the point class at `w_0`."""
        T = self._schubert_cache.get('double_top')
        if T is not None:
            return T
        P = self._framework(True)
        rd = self.root_data
        typ, n = self._type()
        d = rd.ambient_dimension
        unit = lambda k: [1 if j == k else 0 for j in range(d)]
        xs = [P.ambient_x(unit(k)) for k in range(d)]
        ys = [P.ambient_y_internal(unit(k)) for k in range(d)]
        one = P.Ri.one()
        T = None
        if typ == 'A':
            T = prod((xs[i] - ys[j] for i in range(n) for j in range(n - i)), one)
        elif typ in ('B', 'C'):
            T = prod((xs[i] - ys[j] for i in range(n) for j in range(i, n)), one)
            T *= prod((xs[i] + ys[j] for i in range(n) for j in range(i + 1, n)), one)
            if typ == 'B':
                T = T / 2 ** n
        self._schubert_cache['double_top'] = T
        return T

    def _schubert_internal(self, k, equivariant):
        """Borel representative at one minimal coset representative."""
        return self._schubert_word(self.weyl.words[k], equivariant)

    def _schubert_word(self, word, equivariant):
        P = self._framework(equivariant)
        if not word:
            return P.Ri.one()
        rd = self.root_data
        typ, _ = self._type()
        custom = self._schubert_cache.get('custom_top', False)
        # A chamber is determined by w^{-1}(rho). Right multiplication by
        # s_i acts on this weight by a single reflection, even on G/P.
        chamber = rd.act_on_weight(word, self._rho, inverse=True)
        cache = self._schubert_cache.setdefault('double' if equivariant else 'single', {})
        if chamber in cache:
            return cache[chamber]
        if equivariant and (custom or typ not in ('A', 'B', 'C')):
            result = self._double_from_single(word)
        elif not equivariant and not custom and typ not in ('A', 'B', 'C', 'D', 'F', 'G'):
            result = self.cohomology()._averaged_schubert(word)
        else:
            # Walk from w to the longest element along right ascents. A
            # representative already computed on this path supplies the seed.
            path = []
            while chamber not in cache:
                p = next((i for i, c in enumerate(chamber) if c > 0), None)
                if p is None:
                    cache[chamber] = (self._double_top_internal() if equivariant
                                      else self._single_top_internal())
                    break
                path.append((chamber, p))
                chamber = rd.reflect_weight(p, chamber)
            result = cache[chamber]
            for chamber, p in reversed(path):
                result = P.ddx(p, result)
                cache[chamber] = result
            return result
        cache[chamber] = result
        return result

    def _double_from_single(self, word):
        r"""Invert S_w(x) = sum S_v(y) X_z over the length-additive factorizations w=vz.

        A left descent of z moves its first reflection to the end of v. Each
        suffix represents one factorization, even if z has several reduced words.
        """
        rd = self.root_data
        P = self._framework(True)
        result = P.embed_x(self._schubert_word(word, False), P.Ri)
        chamber = rd.act_on_weight(word, self._rho)
        seen = {chamber}
        frontier = [(chamber, ())]
        while frontier:
            suffix, prefix = frontier.pop()
            for p, c in enumerate(suffix):
                if c >= 0:
                    continue
                shorter = rd.reflect_weight(p, suffix)
                if shorter in seen:
                    continue
                seen.add(shorter)
                longer = prefix + (rd.index_set[p],)
                coefficient = P.x_to_y(self._schubert_word(longer, False))
                result -= P.embed_y(coefficient) * self._schubert_word(rd.dominant_word(shorter), True)
                frontier.append((shorter, longer))
        return result

    # ------------------------------------------------------------------
    #  Weyl group utilities (Maple WeylOps)
    # ------------------------------------------------------------------
    def minimal_representative(self, w):
        """Canonical reduced word of the minimal representative of the coset `wW_P`
        (Maple ``minrep`` / ``reduce``)."""
        rd = self.root_data
        return rd.dominant_word(rd.act_on_weight(w, self._parabolic_weight))

    reduce = minimal_representative

    def length(self, w):
        return len(self.minimal_representative(w))

    def multiply(self, u, v):
        """Canonical word of `u\\cdot v` in the full Weyl group."""
        if self.parabolic:
            raise ValueError("cosets do not have a group product; use left_word_action")
        return self.left_word_action(u, v)

    def left_word_action(self, word, v):
        """Minimal representative of the left action of a Weyl word on a coset."""
        rd = self.root_data
        point = rd.act_on_weight(v, self._parabolic_weight)
        return rd.dominant_word(rd.act_on_weight(word, point))

    def inverse(self, w):
        if self.parabolic:
            raise ValueError("inverse is only defined for the full Weyl group")
        rd = self.root_data
        return rd.dominant_word(rd.act_on_weight(w, self._rho, inverse=True))

    def left_descents(self, w):
        rd = self.root_data
        v = rd.act_on_weight(w, self._parabolic_weight)
        return [i for i, c in zip(rd.index_set, v) if c < 0]

    def right_descents(self, w):
        """Right descent set (Maple ``descent``)."""
        rd = self.root_data
        word = self.minimal_representative(w) if self.parabolic else w
        v = rd.act_on_weight(word, self._rho, inverse=True)
        return [i for i, c in zip(rd.index_set, v) if c < 0]

    def bruhat_le(self, u, v):
        rd = self.root_data
        # Greedily strip left descents of u along a reduced word for v
        # (the subword criterion for the minimal representatives).
        point = rd.act_on_weight(u, self._parabolic_weight)
        for p in rd.word_positions(self.minimal_representative(v)):
            if point[p] < 0:
                point = rd.reflect_weight(p, point)
        return point == self._parabolic_weight

    def positive_roots(self):
        """Positive roots in root coordinates."""
        return [b.root for b in self.root_data.positive_roots]

    def relative_positive_roots(self):
        r"""`\Phi^+\setminus\Phi_P^+` (Maple ``relative_roots``): the weights of
        `T_{eP}(G/P)`."""
        return [b.root for b in self.root_data.relative_roots(self.parabolic)]

    def reflection_word(self, root):
        """Canonical word of the reflection in the given root of the Weyl group."""
        rd = self.root_data
        b = rd.positive_root(root)
        pairing = sum(b.coroot)
        return rd.dominant_word(tuple(1 - pairing * x for x in b.weight))

    def one_line(self, w):
        r"""Signed one-line notation in the ambient basis, with w(e_i) = sign * e_j."""
        coords = self.root_data.coordinates('e')
        positions = self.root_data.word_positions(w)
        if any(coords.signed_reflections[p] is None for p in positions):
            matrix = identity_matrix(QQ, coords.dimension)
            for p in positions:
                matrix = matrix * coords.reflection[p]
            perm = coords.signed_permutation(matrix)
            if perm is None:
                raise ValueError("this Weyl element is not a signed permutation in the ambient basis")
            return [sign * (j + 1) for j, sign in perm]
        images = list(range(1, coords.dimension + 1))
        for p in positions:
            perm = coords.signed_reflections[p]
            images = [sign * images[j] for j, sign in perm]
        return images

    def weyl_action_on_weight(self, w, lam):
        """Apply the Weyl word to a weight in fundamental-weight coordinates."""
        return self.root_data.act_on_weight(w, lam)

    # ------------------------------------------------------------------
    #  graphs and generators
    # ------------------------------------------------------------------
    def bruhat_graph(self, labels='word'):
        """Hasse diagram of the Bruhat order on `W^P` (see :mod:`bgg_sage.graphs`)."""
        from .graphs import bruhat_graph
        return bruhat_graph(self, labels=labels)

    def gkm_graph(self, labels='word'):
        """The GKM graph (all `T`-curves, edge labels = roots)."""
        from .graphs import gkm_graph
        return gkm_graph(self, labels=labels)

    def weak_order_graph(self, side='left', labels='word'):
        from .graphs import weak_order_graph
        return weak_order_graph(self, side=side, labels=labels)

    def reflection_bruhat_graph(self, roots, labels='word'):
        """Bruhat graph modulo the reflection subgroup generated by ``roots``."""
        from .graphs import reflection_bruhat_graph
        return reflection_bruhat_graph(self, roots, labels=labels)

    def toda_watanabe_generators(self):
        """Special generators for exceptional types (see :mod:`bgg_sage.exceptional`)."""
        from .exceptional import toda_watanabe
        return toda_watanabe(self)
