"""
BGGMixin: BGG operators, Schubert basis expansion, top cohomology class.
"""

import operator as _operator
from sage.all import QQ, SR, ZZ, prod


def _is_rational_SR(f):
    try:
        return f in QQ
    except Exception:
        return False


def _is_sum_op(op):
    return op is _operator.add or 'add' in str(op).lower()


def _is_product_op(op):
    return op is _operator.mul or 'mul' in str(op).lower()


def _is_power_op(op):
    return op is _operator.pow or 'pow' in str(op).lower()


def _degree_bounds_SR(f):
    """Return (lowest total degree, highest total degree) for a polynomial."""
    if _is_rational_SR(f):
        return (0, 0)
    try:
        if f.is_symbol():
            return (1, 1)
    except Exception:
        pass
    try:
        op = f.operator()
    except (AttributeError, RuntimeError):
        op = None
    if op is None:
        try:
            return (0, 0) if not f.variables() else (1, 1)
        except Exception:
            return (0, 0)
    try:
        operands = f.operands()
    except (AttributeError, RuntimeError):
        operands = []
    if not operands:
        return (0, 0)
    if _is_sum_op(op):
        bounds = [_degree_bounds_SR(term) for term in operands]
        return (min(lo for lo, _ in bounds), max(hi for _, hi in bounds))
    if _is_product_op(op):
        bounds = [_degree_bounds_SR(term) for term in operands]
        return (sum(lo for lo, _ in bounds), sum(hi for _, hi in bounds))
    if _is_power_op(op) and len(operands) == 2:
        try:
            exp = int(operands[1])
        except Exception:
            return (0, 0)
        if exp < 0:
            return (0, 0)
        lo, hi = _degree_bounds_SR(operands[0])
        return (lo * exp, hi * exp)
    try:
        return (0, 0) if not f.variables() else (1, 1)
    except Exception:
        return (0, 0)


def _total_degree_SR(f):
    """Compute total degree of an SR expression (replacement for Maple's degree(f))."""
    return _degree_bounds_SR(f)[1]


class _BGGHelper:
    """Expression analysis helpers for SR expressions."""

    @staticmethod
    def is_rational(x):
        return x in QQ

    @staticmethod
    def is_monomial(f):
        try:
            op = f.operator()
            return op is None or not _is_sum_op(op)
        except (AttributeError, RuntimeError):
            return True

    @staticmethod
    def is_sum(f):
        try:
            op = f.operator()
            if op is None:
                return False
            return 'add' in str(op).lower() or op is _operator.add
        except (AttributeError, RuntimeError):
            return False

    @staticmethod
    def is_product(f):
        try:
            op = f.operator()
            if op is None:
                return False
            return 'mul' in str(op).lower() or op is _operator.mul
        except (AttributeError, RuntimeError):
            return False

    @staticmethod
    def is_power(f):
        try:
            op = f.operator()
            if op is None:
                return False
            return 'pow' in str(op)
        except (AttributeError, RuntimeError):
            return False

    @staticmethod
    def is_indexed_X(f, x_reverse):
        try:
            return f.is_symbol() and f in x_reverse
        except Exception:
            return False

    @staticmethod
    def has_X(f, x_reverse):
        try:
            for v in f.variables():
                if v in x_reverse:
                    return True
        except Exception:
            pass
        return False

    @staticmethod
    def operands(f):
        try:
            ops = f.operands()
            if ops:
                return ops
        except (AttributeError, RuntimeError):
            pass
        return [f]

    @staticmethod
    def degree_in(f, var):
        """Degree of f in variable var."""
        try:
            return f.degree(var)
        except Exception:
            return 0

    @staticmethod
    def ldegree(f):
        """Lowest total degree."""
        return _degree_bounds_SR(f)[0]


class BGGMixin:
    """Mixin providing BGG operators and Schubert calculus."""

    # ------------------------------------------------------------------
    #  ref_weight: action of simple reflection on a fundamental weight
    # ------------------------------------------------------------------

    def ref_weight(self, rt):
        """s_rt acting on fundamental weight w[rt]: returns w[rt] - e2w(B[rt])."""
        b = self.B[rt]
        return self._w_var(rt) - self.e2w(b)

    # ------------------------------------------------------------------
    #  ref_weyl: simple reflection on a Schubert cycle X[weyl]
    # ------------------------------------------------------------------

    def ref_weyl(self, rt, weyl_word):
        """Simple reflection on a Schubert cycle X[weyl_word]."""
        rw = tuple(weyl_word)
        w = self.word_product(rw, (rt,))
        if len(w) > len(rw):
            return self._X_var(rw)
        temp = self._X_var(rw)
        Brt = self.B[rt]
        for beta in self.positive_roots:
            # v = s_{rw} . s_beta . interior_pt(R)
            ip = vector([QQ(0)] * self.dimr)
            for idx in range(self.rank):
                ip += vector(QQ, self.fundamental_weights[idx])
            v = self.reflect_by_seq(w, self.reflect(beta, ip))
            u = self._vec2fc(v)
            if len(u) == len(rw):
                coeff = 2 * self.iprod(beta, Brt) / self.iprod(beta, beta)
                temp = temp - QQ(coeff) * self._X_var(u)
        return temp

    # ------------------------------------------------------------------
    #  ref_rt: simple reflection on a polynomial
    # ------------------------------------------------------------------

    def ref_rt(self, rt, f):
        """Simple reflection action on a polynomial."""
        h = _BGGHelper()
        if h.is_rational(f):
            return f
        ff = f
        # Substitute w[rt]
        wr = self._w_var(rt)
        ff = ff.subs({wr: self.ref_weight(rt)})
        # Substitute e(i)
        for j in range(1, self.dimr + 1):
            ej = self._e_var(j)
            ref_ej = self._vec_to_e_expr(self.reflect(self.B[rt],
                                         [QQ(1) if k == j - 1 else QQ(0) for k in range(self.dimr)]))
            ff = ff.subs({ej: ref_ej})
        # Handle X variables
        if h.has_X(ff, self._X_reverse):
            if h.is_indexed_X(ff, self._X_reverse):
                return self.ref_weyl(rt, self._X_reverse[ff])
            if h.is_sum(ff):
                result = 0
                for term in h.operands(ff):
                    result += self.ref_rt(rt, term)
                return result
            if h.is_product(ff):
                ops = h.operands(ff)
                result = 1
                for o in ops:
                    result = result * self.ref_rt(rt, o)
                return result
            if h.is_power(ff):
                ops = h.operands(ff)
                base = ops[0]
                exp = ops[1]
                return self.ref_rt(rt, base) ** exp
        return ff

    # ------------------------------------------------------------------
    #  BGG operators
    # ------------------------------------------------------------------

    def bgg_root(self, root, f):
        """BGG divided-difference operator with respect to an arbitrary root."""
        return self.BGG_root(root, f)

    def BGG_root(self, vec, f):
        """BGG operator for e-poly w.r.t. any root vector vec."""
        subs_dict = {}
        for j in range(1, self.dimr + 1):
            ej = self._e_var(j)
            ref_ej = self._vec_to_e_expr(self.reflect(vec,
                                         [QQ(1) if k == j - 1 else QQ(0) for k in range(self.dimr)]))
            subs_dict[ej] = ref_ej
        ve = self._vec_to_e_expr(vec)
        result = - (f - f.subs(subs_dict)) / ve
        try:
            return result.simplify_rational()
        except Exception:
            return SR(result)

    def bgg_e(self, simple_root, f):
        """BGG divided-difference operator in e-coordinates."""
        return self.BGG_e(simple_root, f)

    def BGG_e(self, rt, f):
        """BGG operator for e-poly."""
        Brt = self.B[rt]
        subs_dict = {}
        for j in range(1, self.dimr + 1):
            ej = self._e_var(j)
            ref_ej = self._vec_to_e_expr(self.reflect(Brt,
                                         [QQ(1) if k == j - 1 else QQ(0) for k in range(self.dimr)]))
            subs_dict[ej] = ref_ej
        num = f - f.subs(subs_dict)
        denom = self._vec_to_e_expr(Brt)
        result = - (num / denom)
        try:
            return result.simplify_rational()
        except Exception:
            return SR(result)

    def _total_degree(self, f):
        """Compute total degree of an SR expression."""
        return _total_degree_SR(f)

    def bgg_weight(self, simple_root, f):
        """BGG divided-difference operator in fundamental-weight coordinates."""
        return self.BGG_w(simple_root, f)

    def BGG_w(self, rt, f):
        """BGG operator for w-poly. Uses recursive Leibniz computation."""
        h = _BGGHelper()
        if h.is_rational(f):
            return 0
        deg = self._total_degree(f)
        if deg < 1:
            return 0
        if h.is_monomial(f):
            d = f.degree(self._w_var(rt))
            if d == 0:
                return 0
            rw = self.ref_weight(rt)
            wr = self._w_var(rt)
            result = 0
            for i in range(d):
                result -= rw**i * wr**(-i - 1) * f
            return SR(result).simplify_rational()
        if h.is_sum(f):
            result = 0
            for term in h.operands(f):
                result += self.BGG_w(rt, term)
            return result
        if h.is_product(f):
            ops = h.operands(f)
            if ops and h.is_rational(ops[0]):
                coeff = ops[0]
                rest = f / coeff
                return coeff * self.BGG_w(rt, rest)
            best_idx = 0
            for i, o in enumerate(ops):
                d_i = _total_degree_SR(o)
                d_best = _total_degree_SR(ops[best_idx])
                len_i = len(str(o))
                len_best = len(str(ops[best_idx]))
                if d_i <= d_best and len_i < len_best:
                    best_idx = i
            term1 = ops[best_idx]
            term2 = prod(ops[:best_idx]) * prod(ops[best_idx + 1:]) if len(ops) > 1 else 1
            return (self.BGG_w(rt, term1) * term2 +
                    self.ref_rt(rt, term1) * self.BGG_w(rt, term2))
        if h.is_power(f):
            ops = h.operands(f)
            base = ops[0]
            exp = ops[1]
            result = self.BGG_w(rt, base)
            inner = 0
            for i in range(1, int(exp) + 1):
                inner += base**(i - 1) * self.ref_rt(rt, base)**(int(exp) - i)
            return result * inner
        raise ValueError(f"Cannot compute BGG_w on {f}")

    def bgg_schubert(self, simple_root, f):
        """BGG operator on expressions in Schubert classes."""
        return self.BGG_X(simple_root, f)

    def BGG_X(self, rt, f):
        """BGG operator for Schubert class expressions."""
        h = _BGGHelper()
        if _total_degree_SR(f) < 1:
            return 0
        if h.is_indexed_X(f, self._X_reverse):
            weyl = self._X_reverse[f]
            w = self.word_product(weyl, (rt,))
            if len(w) == 0:
                return SR(1)
            if len(w) < len(weyl):
                return self._X_var(w)
            return 0
        if h.is_sum(f):
            result = 0
            for term in h.operands(f):
                result += self.BGG_X(rt, term)
            return result
        if h.is_product(f):
            ops = h.operands(f)
            if ops and h.is_rational(ops[0]):
                coeff = ops[0]
                rest = f / coeff
                return coeff * self.BGG_X(rt, rest)
            term1 = ops[0]
            term2 = prod(ops[1:]) if len(ops) > 1 else 1
            return (self.BGG_X(rt, term1) * term2 +
                    self.ref_rt(rt, term1) * self.BGG_X(rt, term2))
        if h.is_power(f):
            ops = h.operands(f)
            base = ops[0]
            exp = int(ops[1])
            result = self.BGG_X(rt, base)
            inner = 0
            for i in range(1, exp + 1):
                inner += base**(i - 1) * self.ref_rt(rt, base)**(exp - i)
            return result * inner
        raise ValueError(f"Error in BGG_X: {f}")

    # ------------------------------------------------------------------
    #  Schubert basis expansion
    # ------------------------------------------------------------------

    def expand_weight_in_schubert_basis(self, f):
        """Expand a weight-coordinate polynomial in the Schubert basis."""
        return self.Char_w(f)

    def Char_w(self, f):
        """Expand poly in w[i] and gam[i] in Schubert basis."""
        temp = self.gen2w(f)
        try:
            temp = SR(temp).expand()
        except Exception:
            pass
        h = _BGGHelper()
        deg = _total_degree_SR(temp)
        if deg < 1:
            return temp
        if deg != h.ldegree(temp):
            raise ValueError(f"not homogeneous: {temp}")
        if deg >= len(self.redu):
            return 0
        result = 0
        for weyl in self.redu[deg]:
            bw = self.WeylFunc(weyl, temp, self.BGG_w)
            result += bw * self._X_var(weyl)
        return result

    def expand_e_in_schubert_basis(self, f):
        """Expand an e-coordinate polynomial in the Schubert basis."""
        return self.Char_e(f)

    def Char_e(self, f):
        """Expand poly in e(i) in Schubert basis."""
        h = _BGGHelper()
        deg = _total_degree_SR(f)
        if deg < 1:
            return f
        if deg != h.ldegree(f):
            raise ValueError(f"not homogeneous: {f}")
        if deg >= len(self.redu):
            return 0
        result = 0
        for weyl in self.redu[deg]:
            result += self.WeylFunc(weyl, f, self.BGG_e) * self._X_var(weyl)
        return result

    def expand_schubert_expression(self, f):
        """Expand an expression in Schubert classes back in the Schubert basis."""
        return self.Char_X(f)

    def Char_X(self, f):
        """Expand poly in X[w] in Schubert basis."""
        h = _BGGHelper()
        deg = self.deg_X(f)
        if deg < 1:
            return f
        if deg >= len(self.redu):
            return 0
        result = 0
        for weyl in self.redu[deg]:
            result += self.WeylFunc(weyl, f, self.BGG_X) * self._X_var(weyl)
        return result

    # ------------------------------------------------------------------
    #  Top cohomology class
    # ------------------------------------------------------------------

    def top_class(self, roots_set=None):
        """Return the top cohomology class."""
        return self.top(roots_set=roots_set)

    def top(self, roots_set=None):
        """Top (point) cohomology class."""
        if roots_set and roots_set != set():
            RP = self.relative_roots(roots_set)
            return (-1)**len(RP) * prod(self._vec_to_e_expr(p) for p in RP) / len(self.reduw)
        ct = self.cartan_type
        t = ct.type()
        r = self.rank
        if t == 'F' and r == 4:
            g3 = self.gam.get(3, 0)
            g4 = self.gam.get(4, 0)
            return SR(-255887 * g3**4 * g4**3 + 178123 * g4**6) / 173408256000
        elif t == 'E' and r == 7:
            # E7/P2 top class with t[i] variables
            t_vars = {i: SR.var(f't{i}') for i in range(8)}
            temp = prod(t_vars[i] - t_vars[0] for i in range(1, 8))
            for i in range(1, 7):
                for j in range(i + 1, 8):
                    temp *= prod(t_vars[i] + t_vars[j] + t_vars[k] - t_vars[0]
                                 for k in range(j + 1, 8))
            return temp
        elif t == 'E' and r == 8:
            t_vars = {i: SR.var(f't{i}') for i in range(9)}
            temp = prod(t_vars[i] for i in range(1, 9))
            for i in range(1, 8):
                temp *= prod(t_vars[i] - t_vars[j] for j in range(i + 1, 9))
            for i in range(1, 8):
                temp *= prod(t_vars[i] + t_vars[j] - t_vars[0] for j in range(i + 1, 9))
            for i in range(1, 7):
                for j in range(i + 1, 8):
                    temp *= prod(t_vars[i] + t_vars[j] + t_vars[k] - t_vars[0]
                                 for k in range(j + 1, 9))
            return temp
        elif t == 'G' and r == 2:
            w1 = self._w_var(1)
            w2 = self._w_var(2)
            return (-9 * w1**6 + 6 * w1**5 * w2) / 12
        elif t == 'A':
            return prod(self._e_var(i)**(r - i + 1) for i in range(1, r + 1))
        elif t == 'B':
            return (-1)**r * prod(self._e_var(i)**(2 * i - 1) for i in range(1, r + 1)) / (2**r)
        elif t == 'C':
            return (-1)**r * prod(self._e_var(i)**(2 * i - 1) for i in range(1, r + 1))
        else:
            P = self.positive_roots
            return (-1)**len(P) * prod(self._vec_to_e_expr(p) for p in P) / prod(QQ(d) for d in self.degrees())

    # ------------------------------------------------------------------
    #  Schubert polynomials enumeration
    # ------------------------------------------------------------------

    def schubert_polynomials(self, f=None, top_weyl=None):
        """Enumerate Schubert polynomial representatives."""
        return self.schubert_polys(f=f, top_weyl=top_weyl)

    def schubert_polys(self, f=None, top_weyl=None):
        """Enumerate Schubert polynomials by applying BGG from the top class."""
        if f is None:
            top_class = self.top()
        else:
            top_class = self.gen2w(SR(f))
        if top_weyl is None:
            top_weyl = self.longest_elt()
        else:
            top_weyl = tuple(top_weyl)

        S = {}
        S[tuple()] = SR(1)
        ct = self.cartan_type
        t = ct.type()
        if t in ('G', 'F', 'E') or (t == 'D' and hasattr(ct, 'twisted_type')):
            bgg_func = self.BGG_w
        else:
            bgg_func = self.BGG_e

        for w in self.reduw:
            if len(w) <= len(top_weyl):
                w_inv = self.inv(w)
                prod_w = self.word_product(w_inv, top_weyl)
                S[w] = SR(self.WeylFunc(prod_w, top_class, bgg_func))
        self.S = S
        return S

    # ------------------------------------------------------------------
    #  Derivative / gradient / Hessian
    # ------------------------------------------------------------------

    def deriv(self, f, func):
        """Derivative-like application of func using Leibniz rule."""
        h = _BGGHelper()
        deg = _total_degree_SR(f)
        if deg < 1:
            return f
        if deg == 1:
            return func(f)
        if h.is_sum(f):
            result = 0
            for term in h.operands(f):
                result += self.deriv(term, func)
            return result
        if h.is_product(f):
            ops = h.operands(f)
            if ops and h.is_rational(ops[0]):
                coeff = ops[0]
                rest = f / coeff
                return coeff * self.deriv(rest, func)
            best_idx = 0
            for i, o in enumerate(ops):
                d_i = _total_degree_SR(o)
                d_best = _total_degree_SR(ops[best_idx])
                len_i = len(str(o))
                len_best = len(str(ops[best_idx]))
                if d_i <= d_best and len_i < len_best:
                    best_idx = i
            term1 = ops[best_idx]
            term2 = prod(ops[:best_idx]) * prod(ops[best_idx + 1:]) if len(ops) > 1 else 1
            return self.deriv(term1, func) * term2 + term1 * self.deriv(term2, func)
        if h.is_power(f):
            ops = h.operands(f)
            base = ops[0]
            exp = ops[1]
            return self.deriv(base, func) * exp * base**(exp - 1)
        raise ValueError(f"Cannot compute deriv on {f}")

    def grad(self, f, G):
        """Compute gradient of f defined by G."""
        h = _BGGHelper()
        deg = _total_degree_SR(G)
        if deg < 1:
            return f * G
        if G.is_symbol():
            return SR(f).diff(G)
        if h.is_sum(G):
            result = 0
            for term in h.operands(G):
                result += self.grad(f, term)
            return result
        if h.is_product(G):
            ops = h.operands(G)
            last = ops[-1]
            rest = prod(ops[:-1]) if len(ops) > 1 else 1
            return self.grad(self.grad(f, last), rest)
        if h.is_power(G):
            ops = h.operands(G)
            base = ops[0]
            exp = ops[1]
            return self.grad(self.grad(f, base), base**(exp - 1))
        raise ValueError(f"Cannot compute grad w.r.t. {G}")

    def gradient(self, f, operator):
        """Apply the differential operator represented by ``operator`` to ``f``."""
        return self.grad(f, operator)

    def hess(self, f, U):
        """Compute Hessian matrix of f w.r.t. basis U."""
        n = len(U)
        from sage.all import matrix
        A = matrix(SR, n, n)
        for i in range(n):
            for j in range(n):
                A[i, j] = self.grad(f, U[i] * U[j])
        return A

    # ------------------------------------------------------------------
    #  Utility
    # ------------------------------------------------------------------

    def deg_X(self, f):
        """Degree of a polynomial in X[w] variables."""
        h = _BGGHelper()
        if h.is_sum(f):
            max_d = 0
            for term in h.operands(f):
                d = self.deg_X(term)
                if d > max_d:
                    max_d = d
            return max_d
        if h.is_power(f):
            ops = h.operands(f)
            return self.deg_X(ops[0]) * int(ops[1])
        # Replace each X[w] by y^(len(w)) and compute degree in y
        temp = f
        for v in f.variables():
            if v in self._X_reverse:
                w = self._X_reverse[v]
                y = SR.var('_Y_tmp_degX_')
                temp = temp.subs({v: y**len(w)})
        try:
            return temp.degree(SR.var('_Y_tmp_degX_'))
        except Exception:
            return 0

    def list_monom(self, gens, degs, deg):
        """List all monomials of degree deg composed of gens with specified degrees."""
        result = set()
        for i, g in enumerate(gens):
            if deg - degs[i] > 0:
                sub = self.list_monom(gens, degs, deg - degs[i])
                for s in sub:
                    result.add(g * s)
            elif deg - degs[i] == 0:
                result.add(g)
        return result

    def Schubert_Polynomials(self, gens, deg):
        """Find polynomial representatives for Schubert classes in given degree using HNF."""
        M_list = sorted(self.list_monom(gens, [_total_degree_SR(self.gen2w(g)) for g in gens], deg))
        nX = len(self.redu[deg]) if deg < len(self.redu) else 0
        nM = len(M_list)
        if nX == 0:
            return []

        from sage.all import matrix
        A_rows = []
        for k, m in enumerate(M_list):
            ch = self.Char_w(m)
            row = [0] * (nX + nM)
            row[nX + k] = 1
            for j, weyl in enumerate(self.redu[deg]):
                xv = self._X_var(weyl)
                try:
                    c = ch.coefficient(xv)
                    row[j] = int(c) if c in QQ else 0
                except Exception:
                    row[j] = 0
            A_rows.append(row)
        A = matrix(ZZ, A_rows)
        H = A.hermite_form(include_zero_rows=False)

        result = []
        for row in H.rows():
            LHS = sum(QQ(row[j]) * self._X_var(self.redu[deg][j]) for j in range(nX))
            if LHS == 0:
                continue
            RHS = sum(QQ(row[nX + k]) * M_list[k] for k in range(nM))
            if RHS != 0:
                result.append((LHS, RHS))
        return result

    def schubert_representatives(self, generators, degree):
        """Find polynomial representatives for Schubert classes in a degree."""
        return self.Schubert_Polynomials(generators, degree)

    # ------------------------------------------------------------------
    #  Generator conversion
    # ------------------------------------------------------------------

    def gen2w(self, f):
        """Convert poly in gam[i], c(i), t[i] to poly in w[i]."""
        expr = SR(f)
        # First convert G[i] -> gam[i] if they exist
        if hasattr(self, 'gam'):
            for i, val in self.gam.items():
                Gv = SR.var(f'G{i}')
                if Gv in expr.variables():
                    expr = expr.subs({Gv: val})
        # Convert c(i) to symmetric polynomials in t[i]
        # (This is handled by the context's c() method)
        # Convert t[i] to expressions in w[i]
        if hasattr(self, '_t_subs'):
            expr = expr.subs(self._t_subs)
        # Convert c(i) -> symmetric
        c_vars = {}
        for v in expr.variables():
            s = str(v)
            if s.startswith('c') and len(s) > 1 and s[1:].isdigit():
                deg = int(s[1:])
                c_vars[v] = self.c(deg)
            elif s.startswith('c('):
                pass  # function call form
        if c_vars:
            expr = expr.subs(c_vars)
        return expr

    def generators_to_weight(self, f):
        """Convert Toda-Watanabe generator expressions to weight coordinates."""
        return self.gen2w(f)

    def relative_roots(self, roots_set):
        """Positive roots relative to a parabolic subgroup."""
        subsystem = [self.B[i] for i in roots_set]
        changed = True
        while changed:
            changed = False
            for root in list(subsystem):
                for i in roots_set:
                    reflected = self.reflect(self.B[i], root)
                    if not any(reflected == old for old in subsystem):
                        subsystem.append(reflected)
                        changed = True

        RP = []
        for pr in self.positive_roots:
            if not any(pr == root or pr == -root for root in subsystem):
                RP.append(pr)
        return RP

    def _vec_to_e_expr(self, vec):
        vq = vector(QQ, vec)
        result = 0
        for i in range(len(vq)):
            if vq[i] != 0:
                result += QQ(vq[i]) * self._e_var(i + 1)
        return SR(result)

    # helpers moved here from root_system for convenience
    def _X_var(self, word):
        return self._X_vars.get(tuple(word), SR.var('X_' + '_'.join(str(i) for i in word)))


from sage.all import vector
