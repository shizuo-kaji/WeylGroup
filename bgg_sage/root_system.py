"""
CartanTypeContext: wraps Sage's RootSystem, provides root system data and basic operations.
"""

from sage.all import (
    RootSystem, WeylGroup, CartanMatrix, QQ, SR, vector, matrix,
)
import operator


class CartanTypeContext:
    """Wraps Sage's RootSystem for a given Cartan type.

    Provides simple roots, positive roots, fundamental weights, reflection,
    and coordinate conversion between the ambient (e), simple-root (a), and
    fundamental-weight (w) bases.
    """

    def __init__(self, cartan_type):
        self.cartan_type = cartan_type
        self._init_root_system()

    def _init_root_system(self):
        ct = self.cartan_type
        if isinstance(ct, str):
            from sage.combinat.root_system.cartan_type import CartanType
            ct = CartanType(ct)
            self.cartan_type = ct
        RS = RootSystem(ct)
        self.RS = RS
        amb = RS.ambient_space()
        self._amb = amb

        # --- simple roots (B) ---
        index_set = list(RS.index_set())
        self.rank = len(index_set)
        self._index_set = index_set
        self.B = {i: vector(QQ, amb.simple_root(i)) for i in index_set}
        self.B_list = [vector(QQ, amb.simple_root(i)) for i in index_set]

        # --- positive roots ---
        try:
            pr = list(RS.root_lattice().positive_roots())
            self.positive_roots = [vector(QQ, pr[i].to_ambient()) for i in range(len(pr))]
        except Exception:
            self.positive_roots = [vector(QQ, p) for p in amb.positive_roots()]

        # --- fundamental weights ---
        fw_raw = [amb.fundamental_weight(i) for i in index_set]
        self.fundamental_weights = [vector(QQ, w) for w in fw_raw]

        # --- Cartan matrix and its inverse ---
        self._C = CartanMatrix(ct)
        Cmat = matrix(QQ, self._C)
        self._Cinv = Cmat.inverse()

        # --- dimension of standard representation ---
        self.dimr = self._compute_dimr()

        # --- Weyl group ---
        self.W = WeylGroup(RS, prefix='s')

        # --- inner product ---
        self._iprod = lambda v1, v2: v1.dot_product(v2)

    def _compute_dimr(self):
        ct = self.cartan_type
        t = ct.type()
        r = self.rank
        if t == 'A':
            return r + 1
        elif t == 'G':
            return 3
        elif t == 'E' and r in (6, 7):
            return 8
        elif t == 'E' and r == 8:
            return 8
        else:
            return r

    # ------------------------------------------------------------------
    #  Vector geometry
    # ------------------------------------------------------------------

    def reflect(self, root_vec, element_vec):
        """Reflect element_vec across the hyperplane orthogonal to root_vec."""
        rv = vector(QQ, root_vec)
        ev = vector(QQ, element_vec)
        return ev - 2 * (ev.dot_product(rv)) / (rv.dot_product(rv)) * rv

    def iprod(self, v1, v2):
        return vector(QQ, v1).dot_product(vector(QQ, v2))

    def reflect_by_seq(self, word, vec):
        """Apply reflections corresponding to a reduced word to vec."""
        v = vector(QQ, vec)
        for i in word:
            v = self.reflect(self.B[i], v)
        return v

    # ------------------------------------------------------------------
    #  Coordinate conversions (vector level)
    # ------------------------------------------------------------------

    def weight_coords(self, vec):
        """Express vec in fundamental-weight basis. Returns list of length rank."""
        vq = vector(QQ, vec)
        coords = []
        for i in self._index_set:
            # c_i = <vec, alpha_i^v> = 2 * <vec, alpha_i> / <alpha_i, alpha_i>
            alpha = self.B[i]
            c = 2 * vq.dot_product(alpha) / alpha.dot_product(alpha)
            coords.append(QQ(c))
        return coords

    def root_coords(self, vec):
        """Express vec in simple-root basis. Returns list of length rank."""
        wc = self.weight_coords(vec)
        wc_vec = vector(QQ, wc)
        # root_coords = C^{-1} * weight_coords
        rc = self._Cinv * wc_vec
        return list(rc)

    # ------------------------------------------------------------------
    #  Weyl group
    # ------------------------------------------------------------------

    def reduce_word(self, word):
        """Reduce a word (list of simple root indices) to a reduced word."""
        if not word:
            return tuple()
        w = self.W.from_reduced_word(list(word))
        return tuple(w.reduced_word())

    def longest_elt(self):
        """Return the longest element of the Weyl group as a reduced word tuple."""
        return tuple(self.W.long_element().reduced_word())

    def longest_element(self):
        """Return the longest Weyl group element as a reduced word."""
        return self.longest_elt()

    def degrees(self):
        """Return the degrees of the finite Weyl group."""
        try:
            return list(self.W.degrees())
        except Exception:
            pass
        t = self.cartan_type.type()
        r = self.rank
        if t == 'A':
            return list(range(2, r + 2))
        if t in ('B', 'C'):
            return [2 * i for i in range(1, r + 1)]
        if t == 'D':
            return [2 * i for i in range(1, r)] + [r]
        if t == 'G' and r == 2:
            return [2, 6]
        if t == 'F' and r == 4:
            return [2, 6, 8, 12]
        if t == 'E' and r == 6:
            return [2, 5, 6, 8, 9, 12]
        if t == 'E' and r == 7:
            return [2, 6, 8, 10, 12, 14, 18]
        if t == 'E' and r == 8:
            return [2, 8, 12, 14, 18, 20, 24, 30]
        raise ValueError(f"degrees not known for type {self.cartan_type}")

    # ------------------------------------------------------------------
    #  SR variable helpers
    # ------------------------------------------------------------------

    def _e_var(self, i):
        return SR.var(f'e{i}')

    def _w_var(self, i):
        return SR.var(f'w{i}')

    def _a_var(self, i):
        return SR.var(f'a{i}')

    def _x_var(self, i):
        return SR.var(f'x{i}')

    def _z_var(self, i):
        return SR.var(f'z{i}')

    def _u_var(self, i):
        return SR.var(f'u{i}')

    def _vec_to_e_expr(self, vec):
        """Convert a vector to a linear expression in e(i) variables."""
        vq = vector(QQ, vec)
        result = 0
        for i in range(len(vq)):
            if vq[i] != 0:
                result += QQ(vq[i]) * self._e_var(i + 1)
        return SR(result)

    # ------------------------------------------------------------------
    #  Symbolic coordinate conversions
    # ------------------------------------------------------------------

    def e_to_weight(self, expr):
        """Convert e-coordinate expression to fundamental-weight coordinates."""
        return self.e2w(expr)

    def e2w(self, expr):
        """Convert a vector (or linear e-polynomial) to w-coordinates."""
        if expr in QQ:
            return expr
        # Assume expr is a vector or a linear combination of e(i)
        # Build the vector from the expression
        if isinstance(expr, (list, tuple)):
            vq = vector(QQ, expr)
        elif hasattr(expr, 'parent') and 'Vector' in str(type(expr)):
            vq = vector(QQ, expr)
        else:
            # Symbolic expression: extract coefficients of e(i)
            vq = self._expr_to_e_vec(expr)
        coords = self.weight_coords(vq)
        return sum(QQ(coords[i]) * self._w_var(self._index_set[i])
                   for i in range(self.rank))

    def _expr_to_e_vec(self, expr):
        """Extract e-coordinate vector from a symbolic expression."""
        v = [QQ(0)] * self.dimr
        for i in range(1, self.dimr + 1):
            ei = self._e_var(i)
            if expr in QQ:
                break
            c = expr.coefficient(ei)
            if c != 0:
                v[i - 1] = QQ(c)
        return vector(QQ, v)

    def w2e(self, wpol):
        """Convert symbolic expression in w[i] to expression in e(i)."""
        subs_dict = {}
        for idx, i in enumerate(self._index_set):
            fw = self.fundamental_weights[idx]
            e_expr = sum(QQ(fw[j]) * self._e_var(j + 1) for j in range(len(fw)))
            subs_dict[self._w_var(i)] = e_expr
        return SR(wpol).subs(subs_dict)

    def weight_to_e(self, expr):
        """Convert fundamental-weight expression to e-coordinates."""
        return self.w2e(expr)

    def e2a(self, expr):
        """Convert a vector expression to a-coordinates."""
        if expr in QQ:
            return expr
        if isinstance(expr, (list, tuple)):
            vq = vector(QQ, expr)
        elif hasattr(expr, 'parent') and 'Vector' in str(type(expr)):
            vq = vector(QQ, expr)
        else:
            vq = self._expr_to_e_vec(expr)
        coords = self.root_coords(vq)
        return sum(QQ(coords[i]) * self._a_var(self._index_set[i])
                   for i in range(self.rank))

    def e_to_root(self, expr):
        """Convert e-coordinate expression to simple-root coordinates."""
        return self.e2a(expr)

    def a2e(self, apol):
        """Convert symbolic expression in a[i] to expression in e(i)."""
        subs_dict = {}
        for idx, i in enumerate(self._index_set):
            b = self.B[i]
            e_expr = sum(QQ(b[j]) * self._e_var(j + 1) for j in range(len(b)))
            subs_dict[self._a_var(i)] = e_expr
        return SR(apol).subs(subs_dict)

    def root_to_e(self, expr):
        """Convert simple-root expression to e-coordinates."""
        return self.a2e(expr)

    def a2w(self, apol):
        """Convert a-poly to w-poly."""
        subs_dict = {}
        for idx, i in enumerate(self._index_set):
            b = self.B[i]
            wc = self.weight_coords(b)
            w_expr = sum(QQ(wc[j]) * self._w_var(self._index_set[j])
                         for j in range(self.rank))
            subs_dict[self._a_var(i)] = w_expr
        return SR(apol).subs(subs_dict)

    def root_to_weight(self, expr):
        """Convert simple-root expression to fundamental-weight coordinates."""
        return self.a2w(expr)

    def w2a(self, wpol):
        """Convert w-poly to a-poly."""
        subs_dict = {}
        for idx, i in enumerate(self._index_set):
            fw = self.fundamental_weights[idx]
            rc = self.root_coords(fw)
            a_expr = sum(QQ(rc[j]) * self._a_var(self._index_set[j])
                         for j in range(self.rank))
            subs_dict[self._w_var(i)] = a_expr
        return SR(wpol).subs(subs_dict)

    def weight_to_root(self, expr):
        """Convert fundamental-weight expression to simple-root coordinates."""
        return self.w2a(expr)

    def e2x(self, expr):
        """Rename e to x."""
        d = {self._e_var(j): self._x_var(j) for j in range(1, self.dimr + 1)}
        return SR(expr).subs(d)

    def e_to_x(self, expr):
        """Rename e variables to x variables."""
        return self.e2x(expr)

    def x2e(self, expr):
        """Rename x to e."""
        d = {self._x_var(j): self._e_var(j) for j in range(1, self.dimr + 1)}
        return SR(expr).subs(d)

    def x_to_e(self, expr):
        """Rename x variables to e variables."""
        return self.x2e(expr)

    def a2z(self, expr):
        """Rename a to z."""
        d = {self._a_var(i): self._z_var(i) for i in self._index_set}
        return SR(expr).subs(d)

    def root_to_z(self, expr):
        """Rename simple-root variables a to z variables."""
        return self.a2z(expr)

    def e2u(self, expr):
        """Rename e to u."""
        d = {self._e_var(j): self._u_var(j) for j in range(1, self.dimr + 1)}
        return SR(expr).subs(d)

    def e_to_u(self, expr):
        """Rename e variables to u variables."""
        return self.e2u(expr)

    # ------------------------------------------------------------------
    #  Symmetric polynomials
    # ------------------------------------------------------------------

    def symmetric(self, deg, vars_list):
        """Elementary symmetric polynomial of degree `deg` in `vars_list`."""
        from sage.all import prod
        T = SR.var('_SYMTMP_')
        p = prod(T + v for v in vars_list)
        # Coefficient of T^(len(vars_list) - deg)
        n = len(vars_list)
        return SR(p.coefficient(T, n - deg))

    def c(self, deg, sym='t'):
        """Elementary symmetric polynomial c(deg) of t[1..rank]."""
        t_vars = [SR.var(f'{sym}{i}') for i in range(1, self.rank + 1)]
        return self.symmetric(deg, t_vars)
