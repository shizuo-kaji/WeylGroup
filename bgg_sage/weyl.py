r"""
Fast combinatorics of minimal coset representatives `W^J \subset W`.

An element `w \in W^J` (minimal length representative of `wW_J`) is encoded by the
integer vector ``w(rho_J)`` in weight coordinates, where
`\rho_J=\sum_{i\notin J}\omega_i`; the map `wW_J \mapsto w(\rho_J)` is injective.
Elements are numbered ``0, 1, 2, ...`` in order of length (``0`` is the identity).

Words are tuples of node labels.  ``w = (b_1,...,b_k)`` means `s_{b_1}\cdots s_{b_k}`.
The *canonical* reduced word of an element is the lexicographically smallest one
(the same normal form as ``reduce`` in Stembridge's Maple package).
"""

from functools import lru_cache


class WeylQuotient:
    r"""The set `W^J` of minimal length coset representatives.

    INPUT:

    - ``root_data`` -- a :class:`~bgg_sage.roots.RootData`
    - ``parabolic`` -- node labels generating `W_J` (empty for `G/B`)
    - ``max_length`` -- optionally stop the enumeration at this length

    EXAMPLES::

        sage: from bgg_sage.roots import RootData
        sage: from bgg_sage.weyl import WeylQuotient
        sage: W = WeylQuotient(RootData('A2'))
        sage: W.words
        [(), (1,), (2,), (1, 2), (2, 1), (1, 2, 1)]
    """

    def __init__(self, root_data, parabolic=(), max_length=None):
        rd = root_data
        self.root_data = rd
        r = rd.rank
        self.rank = r
        J = frozenset(int(j) for j in parabolic)
        if not J <= set(rd.index_set):
            raise ValueError("parabolic must be a subset of the index set %s" % (rd.index_set,))
        self.parabolic = tuple(sorted(J))
        self._Jpos = frozenset(rd.position[j] for j in J)
        rho = tuple(0 if rd.index_set[p] in J else 1 for p in range(r))
        self.rho = rho
        alpha_w = rd.simple_root_weight

        vecs = [rho]
        index = {rho: 0}
        lengths = [0]
        frontier = [0]
        L = 0
        while frontier and (max_length is None or L < max_length):
            new = []
            for k in frontier:
                v = vecs[k]
                for p in range(r):
                    c = v[p]
                    if c > 0:
                        a = alpha_w[p]
                        nv = tuple(x - c * y for x, y in zip(v, a))
                        if nv not in index:
                            index[nv] = len(vecs)
                            vecs.append(nv)
                            lengths.append(L + 1)
                            new.append(index[nv])
            frontier = new
            L += 1
        self.complete = not frontier
        self.vectors = vecs
        self._index = index
        self.lengths = lengths
        self.size = len(vecs)
        # levels
        levels = {}
        for k, l in enumerate(lengths):
            levels.setdefault(l, []).append(k)
        self.max_length = max(levels)
        self._levels = [levels.get(l, []) for l in range(self.max_length + 1)]

        # left action table and canonical words
        labels = rd.index_set
        left = [[None] * self.size for _ in range(r)]
        for k, v in enumerate(vecs):
            for p in range(r):
                c = v[p]
                if c == 0:
                    left[p][k] = k
                else:
                    a = alpha_w[p]
                    left[p][k] = index.get(tuple(x - c * y for x, y in zip(v, a)))
        self.left = left
        words = [None] * self.size
        parent = [None] * self.size
        words[0] = ()
        for l in range(1, self.max_length + 1):
            for k in self._levels[l]:
                v = vecs[k]
                p = next(q for q in range(r) if v[q] < 0)  # minimal left descent
                kp = left[p][k]
                parent[k] = (p, kp)
                words[k] = (labels[p],) + words[kp]
        self.words = words
        self.parent = parent              # (p, k') with w_k = s_p w_k'
        self._word_index = {w: k for k, w in enumerate(words)}
        self._rootimg = None
        self._inverse = None

    # ------------------------------------------------------------------
    #  basic access
    # ------------------------------------------------------------------
    def __len__(self):
        return self.size

    def __iter__(self):
        return iter(range(self.size))

    def __repr__(self):
        J = self.parabolic
        return "W^J for J=%s in type %s (%d elements)" % (list(J), self.root_data.cartan_type, self.size)

    def length(self, k):
        return self.lengths[k]

    def word(self, k):
        return self.words[k]

    def level(self, l):
        """Indices of the elements of length ``l``."""
        if 0 <= l < len(self._levels):
            return self._levels[l]
        return []

    @property
    def longest(self):
        """Index of the longest element of `W^J` (requires a complete enumeration)."""
        if not self.complete:
            raise ValueError("the enumeration was truncated")
        lev = self._levels[-1]
        assert len(lev) == 1
        return lev[0]

    def index(self, w):
        """Index of an element given by its word (any word; for `G/P` the coset of the
        product is returned).  Integers are returned unchanged."""
        if isinstance(w, int):
            return w
        w = tuple(int(i) for i in w)
        k = self._word_index.get(w)
        if k is not None:
            return k
        v = self.rho
        rd = self.root_data
        for i in reversed(w):
            v = rd.reflect_weight(rd.position[i], v)
        k = self._index.get(v)
        if k is None:
            raise ValueError("element %s is not in the enumerated range" % (w,))
        return k

    def element(self, w):
        """Index of an element given by a word; an integer ``i`` means the word ``(i,)``
        (user-facing; use :meth:`index` for internal indices)."""
        if isinstance(w, int) or (not isinstance(w, (tuple, list)) and w in self.root_data.position):
            return self.index((int(w),))
        return self.index(tuple(w))

    def is_reduced_minimal(self, w):
        """True iff the word ``w`` is a reduced word of an element of `W^J`."""
        return self.lengths[self.index(w)] == len(w)

    def vector_index(self, v):
        return self._index.get(tuple(v))

    # ------------------------------------------------------------------
    #  left action
    # ------------------------------------------------------------------
    def left_descents(self, k):
        """Positions ``p`` (0-based) of the left descents of ``w_k``."""
        v = self.vectors[k]
        return [p for p in range(self.rank) if v[p] < 0]

    def left_multiply(self, p, k):
        """Index of the coset `s_p w_k W_J` (``p`` 0-based)."""
        return self.left[p][k]

    def left_word_multiply(self, u, k):
        """Coset of `u w_k` for a word ``u``."""
        rd = self.root_data
        for i in reversed(tuple(u)):
            k = self.left[rd.position[int(i)]][k]
        return k

    # ------------------------------------------------------------------
    #  right action (via the images w(alpha_j))
    # ------------------------------------------------------------------
    def _ensure_rootimg(self):
        if self._rootimg is not None:
            return
        rd = self.root_data
        r = self.rank
        unit = [tuple(1 if q == j else 0 for q in range(r)) for j in range(r)]
        img = [None] * self.size
        img[0] = unit
        for l in range(1, self.max_length + 1):
            for k in self._levels[l]:
                p, kp = self.parent[k]
                img[k] = [rd.reflect_root(p, c) for c in img[kp]]
        self._rootimg = img

    def root_image(self, k, j):
        """`w_k(\\alpha_j)` in root coordinates (``j`` 0-based)."""
        self._ensure_rootimg()
        return self._rootimg[k][j]

    def apply_to_root(self, k, c):
        """`w_k(\\beta)` in root coordinates for ``beta`` given in root coordinates."""
        self._ensure_rootimg()
        img = self._rootimg[k]
        r = self.rank
        out = [0] * r
        for j in range(r):
            cj = c[j]
            if cj:
                for q, x in enumerate(img[j]):
                    out[q] += cj * x
        return tuple(out)

    def right_descents(self, k):
        """Positions ``j`` (0-based) with `\\ell(w_k s_j) < \\ell(w_k)`."""
        self._ensure_rootimg()
        neg = self.root_data.is_negative
        return [j for j, c in enumerate(self._rootimg[k]) if neg(c)]

    def right_multiply(self, k, j):
        """Index of the coset `w_k s_j W_J` (``j`` 0-based)."""
        rhoj = self.rho[j]
        if rhoj == 0:
            return k
        self._ensure_rootimg()
        c = self._rootimg[k][j]
        wa = self.root_data.root_to_weight(c)
        v = tuple(x - rhoj * y for x, y in zip(self.vectors[k], wa))
        return self._index.get(v)

    def right_multiply_if_minimal(self, k, j):
        """Index of `w_k s_j` if it lies in `W^J` with length `\\ell(w_k)+1`, else ``None``."""
        if j in self._Jpos:
            return None
        self._ensure_rootimg()
        if self.root_data.is_negative(self._rootimg[k][j]):
            return None
        u = self.right_multiply(k, j)
        if u is None or self.lengths[u] != self.lengths[k] + 1:
            return None
        return u

    def right_multiply_reflection(self, k, beta):
        """Coset of `w_k s_\\beta` for a positive root ``beta`` (root coordinates)."""
        rd = self.root_data
        b = rd.positive_roots[rd.root_index(beta)]
        coef = sum(x * y for x, y in zip(self.rho, b.coroot))   # <rho_J, beta^vee>
        if coef == 0:
            return k
        wb = self.apply_to_root(k, beta)
        wa = rd.root_to_weight(wb)
        v = tuple(x - coef * y for x, y in zip(self.vectors[k], wa))
        return self._index.get(v)

    # ------------------------------------------------------------------
    #  reflections acting on the left
    # ------------------------------------------------------------------
    def reflect(self, b, k):
        """Coset `s_\\beta w_k W_J` for a positive root ``b`` (a ``PositiveRoot``)."""
        v = self.vectors[k]
        c = sum(x * y for x, y in zip(v, b.coroot))
        if c == 0:
            return k
        return self._index.get(tuple(x - c * y for x, y in zip(v, b.weight)))

    def upper_covers(self, k):
        """Bruhat covers of ``w_k`` in `W^J`, as a list of ``(index, PositiveRoot)``
        with `u = s_\\beta w_k` and `\\ell(u)=\\ell(w_k)+1`."""
        try:
            return self._ucov[k]
        except AttributeError:
            self._ucov = {}
        except KeyError:
            pass
        out = []
        l = self.lengths[k] + 1
        for b in self.root_data.positive_roots:
            u = self.reflect(b, k)
            if u is not None and u != k and self.lengths[u] == l:
                out.append((u, b))
        self._ucov[k] = out
        return out

    def lower_covers(self, k):
        out = []
        l = self.lengths[k] - 1
        for b in self.root_data.positive_roots:
            u = self.reflect(b, k)
            if u is not None and u != k and self.lengths[u] == l:
                out.append((u, b))
        return out

    def gkm_neighbours(self, k):
        """All `T`-curves at the fixed point ``w_k``: list of ``(index, PositiveRoot)``
        with `u = s_\\beta w_k \\neq w_k`."""
        out = []
        for b in self.root_data.positive_roots:
            u = self.reflect(b, k)
            if u is not None and u != k:
                out.append((u, b))
        return out

    # ------------------------------------------------------------------
    #  Bruhat order
    # ------------------------------------------------------------------
    def bruhat_le(self, v, w):
        """``True`` iff `w_v \\le w_w` in the Bruhat order (indices)."""
        return self._bruhat_le(v, w)

    @lru_cache(maxsize=None)
    def _bruhat_le(self, v, w):
        lv, lw = self.lengths[v], self.lengths[w]
        if lv > lw:
            return False
        if lv == lw:
            return v == w
        if lv == 0:
            return True
        vec_w = self.vectors[w]
        p = next(q for q in range(self.rank) if vec_w[q] < 0)
        sw = self.left[p][w]
        if self.vectors[v][p] < 0:
            return self._bruhat_le(self.left[p][v], sw)
        return self._bruhat_le(v, sw)

    def bruhat_upper_set(self, k, max_length=None):
        """All indices ``u`` with ``w_k <= u`` (optionally ``length(u) <= max_length``)."""
        top = self.max_length if max_length is None else min(max_length, self.max_length)
        seen = {k}
        frontier = [k]
        for l in range(self.lengths[k], top):
            new = []
            for x in frontier:
                for u, b in self.upper_covers(x):
                    if u not in seen:
                        seen.add(u)
                        new.append(u)
            frontier = new
        return sorted(seen, key=lambda u: (self.lengths[u], u))

    def bruhat_lower_set(self, k):
        seen = {k}
        frontier = [k]
        while frontier:
            new = []
            for x in frontier:
                for u, b in self.lower_covers(x):
                    if u not in seen:
                        seen.add(u)
                        new.append(u)
            frontier = new
        return sorted(seen, key=lambda u: (self.lengths[u], u))

    # ------------------------------------------------------------------
    #  group structure (only for J = empty)
    # ------------------------------------------------------------------
    def inverse(self, k):
        """Index of `w_k^{-1}` (only for `G/B`)."""
        if self.parabolic:
            raise ValueError("inverse is only defined for J = empty")
        if self._inverse is None:
            self._inverse = [None] * self.size
        inv = self._inverse
        if inv[k] is None:
            inv[k] = self.index(tuple(reversed(self.words[k])))
        return inv[k]

    def multiply(self, u, v):
        """Index of the product `w_u w_v` (cosets for `G/P`)."""
        return self.left_word_multiply(self.words[self.index(u)], self.index(v))

    def weight_action(self, k, lam):
        """`w_k(\\lambda)` for a weight in weight coordinates."""
        rd = self.root_data
        v = tuple(lam)
        for i in reversed(self.words[k]):
            v = rd.reflect_weight(rd.position[i], v)
        return v

    def __reduce__(self):
        return (WeylQuotient, (self.root_data, self.parabolic))
