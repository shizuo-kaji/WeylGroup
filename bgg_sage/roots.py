r"""
Root data and coordinate systems.

Everything is in Sage's (Bourbaki) conventions:

* ``cartan[p][q] = <alpha_p^vee, alpha_q>`` (Sage's ``CartanType.cartan_matrix()``);
* weights are written in *weight coordinates* ``lambda = sum_p lambda_p omega_p``,
  so ``lambda_p = <lambda, alpha_p^vee>``;
* roots are also written in *root coordinates* ``beta = sum_q c_q alpha_q``.

A *coordinate system* is a basis ``b_1, ..., b_m`` of `\mathfrak{t}^*_{\QQ}` used
for the polynomial variables (``x_k`` and ``y_k`` both stand for ``b_k``):

==========  ====================================  =====================
name        basis                                  ``m``
==========  ====================================  =====================
``'e'``     ambient vectors ``epsilon_k``          ``ambient_dimension``
``'w'``     fundamental weights ``omega_k``        ``rank``
``'a'``     simple roots ``alpha_k``               ``rank``
==========  ====================================  =====================
"""

from functools import cached_property
from math import prod
from operator import index as integer_index

from sage.all import CartanType, RootSystem, QQ, ZZ, matrix, vector, identity_matrix

COORDINATE_SYSTEMS = ('e', 'w', 'a')


class PositiveRoot:
    """A positive root, stored in root, weight and coroot coordinates."""

    __slots__ = ('index', 'root', 'weight', 'coroot', 'height', 'ambient')

    def __init__(self, index, root, weight, coroot, ambient):
        self.index = index
        self.root = root          # tuple: coefficients in simple roots
        self.weight = weight      # tuple: <beta, alpha_p^vee>
        self.coroot = coroot      # tuple: coefficients of beta^vee in simple coroots
        self.height = sum(root)
        self.ambient = ambient    # Sage vector in the ambient space

    def __repr__(self):
        return 'PositiveRoot%s' % (self.root,)


class Coordinates:
    r"""A basis of `\mathfrak{t}^*_\QQ` together with the Weyl group action on it.

    Attributes
    ----------
    name : 'e', 'w' or 'a'
    dimension : number of variables ``m``
    reflection[p] : ``m x m`` matrix of `s_p` acting on coordinate column vectors
    pairing : ``r x m`` matrix, ``pairing * v = (<v, alpha_p^vee>)_p``
    """

    def __init__(self, root_data, name):
        if name not in COORDINATE_SYSTEMS:
            raise ValueError("coordinates must be one of %s" % (COORDINATE_SYSTEMS,))
        rd = root_data
        r = rd.rank
        A = matrix(QQ, rd.cartan)            # A[p, q] = <alpha_p^vee, alpha_q>
        self.name = name
        self.root_data = rd
        if name == 'e':
            m = rd.ambient_dimension
            self._from_root = matrix(QQ, [list(v) for v in rd.simple_roots_ambient]).transpose()
            self._from_weight = matrix(QQ, [list(v) for v in rd.fundamental_weights_ambient]).transpose()
            self.pairing = matrix(QQ, [list(v) for v in rd.simple_coroots_ambient])
        elif name == 'w':
            m = r
            self._from_root = A
            self._from_weight = identity_matrix(QQ, r)
            self.pairing = identity_matrix(QQ, r)
        else:  # 'a'
            m = r
            self._from_root = identity_matrix(QQ, r)
            self._from_weight = A.inverse()
            self.pairing = A
        self.dimension = m
        self.reflection = []
        for p in range(r):
            a = self._from_root.column(p)
            self.reflection.append(identity_matrix(QQ, m) - a.column() * self.pairing[p:p + 1, :])
        for S in self.reflection:
            S.set_immutable()
        for M in (self._from_root, self._from_weight, self.pairing):
            M.set_immutable()

    # -- vectors -----------------------------------------------------------
    def from_root(self, c):
        """Coordinate vector of ``sum_q c_q alpha_q``."""
        return self._from_root * vector(QQ, c)

    def from_weight(self, lam):
        """Coordinate vector of ``sum_p lam_p omega_p``.

        For ``'e'`` coordinates this uses Sage's ambient fundamental weights.
        """
        return self._from_weight * vector(QQ, lam)

    def to_weight(self, v):
        """Weight coordinates ``(<v, alpha_p^vee>)_p`` of a coordinate vector."""
        return self.pairing * vector(QQ, v)

    def basis_vector(self, k):
        v = [QQ(0)] * self.dimension
        v[k] = QQ(1)
        return vector(QQ, v)

    @staticmethod
    def signed_permutation(M):
        """Images (axis, sign) of the basis when the matrix is a signed permutation."""
        if not M.is_square():
            return None
        out = []
        for col in M.columns():
            nz = col.nonzero_positions()
            if len(nz) != 1 or abs(col[nz[0]]) != 1:
                return None
            out.append((nz[0], int(col[nz[0]])))
        return tuple(out) if len({j for j, sign in out}) == M.nrows() else None

    @cached_property
    def signed_reflections(self):
        return tuple(self.signed_permutation(S) for S in self.reflection)

    def conversion_matrix(self, other):
        """Matrix ``M`` with ``M * v`` = coordinates in ``other`` of the element whose
        coordinates in ``self`` are ``v``.

        Conversions out of ambient coordinates kill the central subspace.
        Conversions into ambient coordinates take values in the span of the
        roots, so every conversion intertwines the Weyl actions. For the
        conventional integral lifts of weights in type A use :meth:`from_weight`.
        """
        if not isinstance(other, Coordinates):
            other = self.root_data.coordinates(other)
        if other.root_data.cartan_type != self.root_data.cartan_type:
            raise ValueError("coordinate systems must have the same Cartan type")
        if other.name == self.name:
            return identity_matrix(QQ, self.dimension)
        if self.name == 'a':
            return other._from_root
        if self.name == 'w':
            return other._from_root * self._from_root.inverse()
        return other._from_weight * self.pairing

    def __repr__(self):
        return "Coordinates('%s') of %s" % (self.name, self.root_data.cartan_type)


class RootData:
    r"""Root datum of a finite crystallographic Cartan type (Bourbaki labelling).

    EXAMPLES::

        sage: from bgg_sage.roots import RootData
        sage: R = RootData('B2')
        sage: R.cartan
        ((2, -1), (-2, 2))
        sage: [b.root for b in R.positive_roots]
        [(0, 1), (1, 0), (1, 1), (1, 2)]
    """

    def __init__(self, cartan_type):
        ct = CartanType(cartan_type)
        if not (ct.is_finite() and ct.is_crystallographic()):
            raise ValueError("only finite crystallographic Cartan types are supported")
        self.cartan_type = ct
        self.index_set = tuple(ct.index_set())
        if any(not isinstance(i, (int,)) and i not in ZZ for i in self.index_set):
            raise ValueError("index set must consist of integers")
        self.index_set = tuple(int(i) for i in self.index_set)
        self.rank = r = len(self.index_set)
        self.position = {i: p for p, i in enumerate(self.index_set)}
        RS = RootSystem(ct)
        self._root_system = RS
        amb = RS.ambient_space()
        self.ambient_dimension = amb.dimension()
        al = amb.simple_roots()
        ac = amb.simple_coroots()
        I = self.index_set
        self.simple_roots_ambient = [vector(QQ, al[i].to_vector()) for i in I]
        self.simple_coroots_ambient = [vector(QQ, ac[i].to_vector()) for i in I]
        self.fundamental_weights_ambient = [vector(QQ, amb.fundamental_weight(i).to_vector()) for i in I]
        self.cartan = tuple(tuple(int(ac[i].scalar(al[j])) for j in I) for i in I)
        # weight coordinates of alpha_q : column q of the Cartan matrix
        self.simple_root_weight = tuple(tuple(self.cartan[p][q] for p in range(r)) for q in range(r))

        roots = []
        for b in RS.root_lattice().positive_roots():
            mc = b.monomial_coefficients()
            c = tuple(int(mc.get(i, 0)) for i in I)
            cc = b.associated_coroot().monomial_coefficients()
            cv = tuple(int(cc.get(i, 0)) for i in I)
            w = tuple(sum(c[q] * self.cartan[p][q] for q in range(r)) for p in range(r))
            amb_v = sum((c[q] * self.simple_roots_ambient[q] for q in range(r)),
                        vector(QQ, [0] * self.ambient_dimension))
            roots.append((sum(c), c, w, cv, amb_v))
        roots.sort(key=lambda t: (t[0], t[1]))
        self.positive_roots = tuple(PositiveRoot(k, c, w, cv, a) for k, (h, c, w, cv, a) in enumerate(roots))
        self._root_index = {b.root: b.index for b in self.positive_roots}
        self._coords = {}

    # ------------------------------------------------------------------
    def coordinates(self, name):
        """The :class:`Coordinates` object ``'e'``, ``'w'`` or ``'a'`` (cached)."""
        if isinstance(name, Coordinates):
            if name.root_data.cartan_type != self.cartan_type:
                raise ValueError("coordinate system belongs to a different Cartan type")
            name = name.name
        if name not in self._coords:
            self._coords[name] = Coordinates(self, name)
        return self._coords[name]

    def parabolic_nodes(self, labels):
        nodes = frozenset(integer_index(i) for i in labels)
        if not nodes.issubset(self.index_set):
            raise ValueError("parabolic must be a subset of the index set %s" % (self.index_set,))
        return tuple(sorted(nodes))

    def relative_roots(self, parabolic):
        parabolic = self.parabolic_nodes(parabolic)
        outside = [p for p, i in enumerate(self.index_set) if i not in parabolic]
        return [b for b in self.positive_roots if any(b.root[p] for p in outside)]

    def weyl_group_index(self, parabolic):
        """Index of a standard parabolic Weyl subgroup, from positive-root heights.

        The height product for the Weyl group Poincaré polynomial evaluated
        at 1 is the product of (h+1)/h. The heights of the Levi roots agree
        in both systems, so those factors cancel in the index.
        """
        relative = self.relative_roots(parabolic)
        return ZZ(prod(b.height + 1 for b in relative) // prod(b.height for b in relative))

    def default_coordinates(self):
        """``'e'`` for the classical types A-D, ``'w'`` otherwise."""
        t = self.cartan_type
        if t.is_irreducible() and t.type() in ('A', 'B', 'C', 'D'):
            return 'e'
        return 'w'

    def root_index(self, root):
        """Index of a positive root given in root coordinates (or ``None``)."""
        return self._root_index.get(tuple(root))

    def positive_root(self, c):
        """The positive root in the pair {c, -c}; reject non-roots."""
        c = tuple(c)
        k = self.root_index(c)
        if k is None:
            k = self.root_index(tuple(-x for x in c))
        if k is None:
            raise ValueError("%s is not a root" % (c,))
        return self.positive_roots[k]

    def word_positions(self, word):
        """Positions of the simple reflections in a word (a single label is allowed)."""
        labels = (word,) if hasattr(word, '__index__') else word
        return tuple(self.position[i] for i in labels)

    def act_on_weight(self, word, weight, inverse=False):
        """Apply a Weyl word, or its inverse, directly in weight coordinates."""
        v = tuple(weight)
        if len(v) != self.rank:
            raise ValueError("weight coordinate vector has the wrong dimension")
        positions = self.word_positions(word)
        for p in (positions if inverse else reversed(positions)):
            v = self.reflect_weight(p, v)
        return v

    def dominant_word(self, v):
        """Lexicographically first reduced word carrying the dominant orbit point to ``v``."""
        if len(v) != self.rank:
            raise ValueError("weight coordinate vector has the wrong dimension")
        word = []
        while True:
            for p, c in enumerate(v):
                if c < 0:
                    word.append(self.index_set[p])
                    v = self.reflect_weight(p, v)
                    break
            else:
                return tuple(word)

    def is_positive_root(self, c):
        return tuple(c) in self._root_index

    @staticmethod
    def is_negative(c):
        """For a root in root coordinates: True iff it is negative."""
        for x in c:
            if x:
                return x < 0
        raise ValueError("zero vector is not a root")

    def reflect_root(self, p, c):
        """``s_p`` applied to a vector in root coordinates."""
        if len(c) != self.rank:
            raise ValueError("root coordinate vector has the wrong dimension")
        k = sum(c[q] * self.cartan[p][q] for q in range(self.rank))
        if not k:
            return c
        c = list(c)
        c[p] -= k
        return tuple(c)

    def reflect_weight(self, p, v):
        """``s_p`` applied to a vector in weight coordinates."""
        if len(v) != self.rank:
            raise ValueError("weight coordinate vector has the wrong dimension")
        k = v[p]
        if not k:
            return v
        a = self.simple_root_weight[p]
        return tuple(x - k * y for x, y in zip(v, a))

    def root_to_weight(self, c):
        r = self.rank
        if len(c) != r:
            raise ValueError("root coordinate vector has the wrong dimension")
        return tuple(sum(c[q] * self.cartan[p][q] for q in range(r)) for p in range(r))

    def weyl_group_order(self):
        return self.weyl_group_index(())

    def degrees(self):
        """Degrees of the basic invariants of the Weyl group."""
        W = self._root_system.root_lattice().weyl_group()
        return tuple(int(d) for d in W.degrees())

    def number_of_positive_roots(self):
        return len(self.positive_roots)

    def __repr__(self):
        return "Root data of type %s" % (self.cartan_type,)
