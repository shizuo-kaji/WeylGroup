"""
EquivariantMixin: equivariant cohomology (GKM description, double Schubert polynomials).
"""

import operator as _operator
from sage.all import QQ, SR, prod, Set

from .bgg import _total_degree_SR


class EquivariantMixin:
    """Mixin for equivariant cohomology of G/B."""

    # ------------------------------------------------------------------
    #  Weyl group action on double polynomials
    # ------------------------------------------------------------------

    def act(self, weyl, f, LR='R'):
        """Weyl group action on double polynomials."""
        if isinstance(weyl, (tuple, list)) and len(weyl) == 0:
            return f
        if isinstance(weyl, (tuple, list)):
            if len(weyl) > 1:
                rest = tuple(weyl[:-1])
                last = weyl[-1]
                return self.act(rest, self.act((last,), f, LR), LR)
            rt = weyl[-1]
        else:
            rt = weyl
            weyl = (rt,)

        rt = int(rt)
        ff = SR(f)
        opt = getattr(self, 'optype', 'e')
        if LR == 'R':
            # Act on x and z variables - build all at once to avoid sequential overwriting
            subs_dict = {}
            for j in range(1, self.dimr + 1):
                xj = self._x_var(j)
                ref_e = self._vec_to_e_expr(self.reflect(self.B[rt],
                                            [QQ(1) if k == j - 1 else QQ(0) for k in range(self.dimr)]))
                new_x = ref_e.subs({self._e_var(k): self._x_var(k) for k in range(1, self.dimr + 1)})
                subs_dict[xj] = new_x
            for i in self._index_set:
                zi = self._z_var(i)
                rc = self.root_coords(self.reflect(self.B[rt], self.B[i]))
                new_z = sum(QQ(rc[j]) * self._z_var(self._index_set[j])
                            for j in range(self.rank))
                subs_dict[zi] = new_z
            ff = ff.subs(subs_dict)
            # Act on X variables
            x_vars = _indets_X(ff, self._X_reverse)
            for xv in x_vars:
                w = self._X_reverse[xv]
                new_val = self.ref_weyl_T(rt, w, LR)
                ff = ff.subs({xv: new_val})
            return ff
        elif LR == 'L':
            # Left action: substitute e(i) and a[i]
            for j in range(1, self.dimr + 1):
                ej = self._e_var(j)
                ref_e = self._vec_to_e_expr(self.reflect(self.B[rt],
                                            [QQ(1) if k == j - 1 else QQ(0) for k in range(self.dimr)]))
                ff = ff.subs({ej: ref_e})
            for i in self._index_set:
                ai = self._a_var(i)
                rc = self.root_coords(self.reflect(self.B[rt], self.B[i]))
                new_a = sum(QQ(rc[j]) * self._a_var(self._index_set[j])
                            for j in range(self.rank))
                ff = ff.subs({ai: new_a})
            x_vars = _indets_X(ff, self._X_reverse)
            for xv in x_vars:
                w = self._X_reverse[xv]
                new_val = self.ref_weyl_T(rt, w, LR)
                ff = ff.subs({xv: new_val})
            return ff
        raise ValueError(f"Error in act: {weyl}, {f}")

    def ref_weyl_T(self, rt, weyl_word, LR='R'):
        """Weyl group action on X in equivariant setting."""
        if LR == 'R':
            rw = tuple(weyl_word)
            w = self.word_product(rw, (int(rt),))
            if len(w) > len(rw):
                return self._X_var(rw)
            Brt = self.B[int(rt)]
            temp = self._X_var(rw) + self.act(w, self._vec_to_e_expr(Brt), 'L') * self._X_var(w)
            for beta in self.positive_roots:
                ip = vector([QQ(0)] * self.dimr)
                for idx in range(self.rank):
                    ip += vector(QQ, self.fundamental_weights[idx])
                v = self.reflect_by_seq(w, self.reflect(beta, ip))
                u = self._vec2fc(v)
                if len(u) == len(rw):
                    coeff = 2 * self.iprod(beta, Brt) / self.iprod(beta, beta)
                    temp = temp - QQ(coeff) * self._X_var(u)
            return temp
        elif LR == 'L':
            rw = tuple(weyl_word)
            w = self.reduce_word((int(rt),) + rw)
            if len(w) > len(rw):
                return self._X_var(rw)
            Brt = self.B[int(rt)]
            return -self._vec_to_e_expr(Brt) * self._X_var(w) + self._X_var(rw)
        raise ValueError(f"Error in ref_weyl_T: {rt}, {weyl_word}")

    # ------------------------------------------------------------------
    #  BGG operators for equivariant setting
    # ------------------------------------------------------------------

    def bgg_gkm(self, simple_root, values, lr='R'):
        """BGG operator on a GKM value list."""
        return self.BGG_GKM(simple_root, values, lr)

    def BGG_GKM(self, rt, f_list, LR='R'):
        """BGG operator on GKM polynomial (list indexed by reduw)."""
        opt = getattr(self, 'optype', 'e')
        n = len(self.reduw)
        ff = [SR(0)] * n
        if LR == 'R':
            for j in range(n):
                wj = self.reduw[j]
                # u = reflect(seq(B[wj[k]]), B[rt])
                u = self.reflect_by_seq(wj, self.B[rt])
                ws = self.word_product(wj, (rt,))
                try:
                    v_idx = self.reduw.index(ws)
                except ValueError:
                    continue
                if opt == 'e':
                    ff[j] = -SR((f_list[j] - f_list[v_idx]) / self._vec_to_e_expr(u))
                else:
                    ff[j] = -SR((f_list[j] - f_list[v_idx]) / self.e2a(u))
        elif LR == 'L':
            for j in range(n):
                wj = self.reduw[j]
                ws = self.reduce_word((rt,) + wj)
                try:
                    v_idx = self.reduw.index(ws)
                except ValueError:
                    continue
                if opt == 'e':
                    Brt_e = self._vec_to_e_expr(self.B[rt])
                    subs_dict = {}
                    for k in range(1, self.dimr + 1):
                        ek = self._e_var(k)
                        ref_e = self._vec_to_e_expr(self.reflect(self.B[rt],
                                                    [QQ(1) if m == k - 1 else QQ(0) for m in range(self.dimr)]))
                        subs_dict[ek] = ref_e
                    ff[j] = SR((f_list[j] - f_list[v_idx].subs(subs_dict)) / Brt_e)
                else:
                    subs_dict = {}
                    for k in self._index_set:
                        ak = self._a_var(k)
                        rc = self.root_coords(self.reflect(self.B[rt], self.B[k]))
                        new_a = sum(QQ(rc[m]) * self._a_var(self._index_set[m])
                                    for m in range(self.rank))
                        subs_dict[ak] = new_a
                    art = self._a_var(rt)
                    ff[j] = SR((f_list[j] - f_list[v_idx].subs(subs_dict)) / art)
        return ff

    def bgg_equivariant_e(self, simple_root, f, lr='R'):
        """Equivariant BGG operator in e/x coordinates."""
        return self.BGGT_e(simple_root, f, lr)

    def BGGT_e(self, rt, f, LR='R'):
        """BGG on double polynomials in e-coords."""
        if LR == 'R':
            return -SR((f - self.act((rt,), f)) / self.e2x(self._vec_to_e_expr(self.B[rt])))
        else:
            return SR((f - self.act((rt,), f, 'L')) / self._vec_to_e_expr(self.B[rt]))

    def bgg_equivariant_root(self, simple_root, f, lr='R'):
        """Equivariant BGG operator in simple-root/z coordinates."""
        return self.BGGT_a(simple_root, f, lr)

    def BGGT_a(self, rt, f, LR='R'):
        """BGG on double polynomials in a-coords."""
        if LR == 'R':
            return -SR((f - self.act((rt,), f)) / self._z_var(rt))
        else:
            return SR((f - self.act((rt,), f, 'L')) / self._a_var(rt))

    def bgg_equivariant_schubert(self, simple_root, f, lr='R'):
        """Equivariant BGG operator on Schubert class expressions."""
        return self.BGGT_X(simple_root, f, lr)

    def BGGT_X(self, rt, f, LR='R'):
        """BGG operator for poly in X[w] in equivariant setting."""
        h = _BGGHelper()
        try:
            if _total_degree_SR(f) < 1:
                return 0
        except Exception:
            pass
        if LR == 'L':
            opt = getattr(self, 'optype', 'e')
            if opt == 'e':
                return SR((f - self.act((rt,), f, 'L')) / self._vec_to_e_expr(self.B[rt]))
            else:
                return SR((f - self.act((rt,), f, 'L')) / self._a_var(rt))
        elif LR == 'R':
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
                    result += self.BGGT_X(rt, term, LR)
                return result
            if h.is_product(f):
                ops = h.operands(f)
                if ops and h.is_rational(ops[0]):
                    coeff = ops[0]
                    rest = f / coeff
                    return coeff * self.BGGT_X(rt, rest, LR)
                term1 = ops[0]
                term2 = prod(ops[1:]) if len(ops) > 1 else 1
                return (self.BGGT_X(rt, term1, LR) * term2 +
                        self.ref_rt(rt, term1) * self.BGGT_X(rt, term2, LR))
            if h.is_power(f):
                ops = h.operands(f)
                base = ops[0]
                exp = int(ops[1])
                result = self.BGGT_X(rt, base, LR)
                inner = 0
                for i in range(1, exp + 1):
                    inner += base**(i - 1) * self.act((rt,), base, LR)**(exp - i)
                return result * inner
            raise ValueError(f"Error in BGGT_X: {f}")

    def apply_equivariant_bgg(self, weyl, f, lr='R'):
        """Apply equivariant BGG operators along a Weyl word."""
        return self.BGGweylT(weyl, f, lr)

    def BGGweylT(self, weyl, f, LR='R'):
        """Apply BGG operators along a word."""
        if isinstance(weyl, (tuple, list)) and len(weyl) == 0:
            return f
        if not isinstance(weyl, (tuple, list)):
            weyl = (weyl,)
        if isinstance(f, list):
            # GKM list
            temp = list(f)
            for i in reversed(weyl):
                temp = self.BGG_GKM(i, temp, LR)
            return temp
        opt = getattr(self, 'optype', 'e')
        if hasattr(self, '_X_reverse') and _has_X(f, self._X_reverse):
            func = self.BGGT_X
        else:
            if opt == 'e':
                func = self.BGGT_e
            else:
                func = self.BGGT_a
        temp = SR(f)
        for i in reversed(weyl):
            temp = func(i, temp, LR)
        return temp

    # ------------------------------------------------------------------
    #  Decomposition and subwords
    # ------------------------------------------------------------------

    def decomp(self, weyl):
        """Decompose a word into products of smaller words using descents."""
        if len(weyl) == 1:
            return {tuple([tuple(weyl)])}
        temp = set()
        for i in self.descent(weyl):
            ws = self.word_product(weyl, (i,))
            for L in self.decomp(ws):
                L = list(L)
                if len(L) == 1:
                    temp.add(tuple(L + [tuple([i])]))
                    temp.add(tuple([self.word_product(L[0], (i,))]))
                else:
                    temp.add(tuple(L + [tuple([i])]))
                    temp.add(tuple(L[:-1] + [self.word_product(L[-1], (i,))]))
        return temp

    def subwords(self, weyl, long_weyl):
        """Enumerate subwords of long_weyl that equal weyl."""
        from sage.all import Combinations
        W = set()
        n = len(long_weyl)
        k = len(weyl)
        t_weyl = tuple(weyl)
        for L in Combinations(range(n), k):
            sub = tuple(long_weyl[i] for i in L)
            if self.reduce_word(sub) == t_weyl:
                W.add(tuple(L))
        return W

    # ------------------------------------------------------------------
    #  GKM (Billey's formula)
    # ------------------------------------------------------------------

    def gkm(self, weyl, upto=-1):
        """Compute GKM restrictions of a Schubert class."""
        return self.GKM(weyl, upto=upto)

    def GKM(self, weyl, upto=-1):
        """Compute GKM polynomials for Schubert class X[weyl]."""
        tw = tuple(weyl)
        result = []
        limit = upto if upto > 0 else len(self.reduw)
        for v in self.reduw[:limit]:
            result.append(self._GKM_internal(tw, v))
        return result

    def _GKM_internal(self, weyl, long_weyl):
        """Billey's formula: sum over subwords."""
        opt = getattr(self, 'optype', 'e')
        K = SR(0)
        t_weyl = tuple(weyl)
        for L in self.subwords(t_weyl, long_weyl):
            M = SR(1)
            for pos in L:
                i = long_weyl[pos]
                # reflect by prefix of long_weyl up to pos, then by the
                # simple root at that position of long_weyl.
                prefix = tuple(long_weyl[:pos])
                u = self.reflect_by_seq(prefix, self.B[i])
                if opt == 'e':
                    M = M * self._vec_to_e_expr(u)
                else:
                    M = M * self.e2a(self._vec_to_e_expr(u))
            K = K + M
        return SR(K)

    # ------------------------------------------------------------------
    #  Evaluation and push-forward
    # ------------------------------------------------------------------

    def evaluate_at_fixed_point(self, weyl, f):
        """Evaluate a double polynomial at the fixed point indexed by ``weyl``."""
        return self.ev(weyl, f)

    def ev(self, weyl, f):
        """Evaluate double polynomial at fixed point w."""
        tw = tuple(weyl)
        ff = self.act(tw, SR(f))
        # Substitute x[i] -> e(i), z[i] -> a[i]
        for j in range(1, self.dimr + 1):
            ff = ff.subs({self._x_var(j): self._e_var(j)})
        for i in self._index_set:
            ff = ff.subs({self._z_var(i): self._a_var(i)})
        return SR(ff)

    def orbit_sum(self, f):
        """Orbit sum (average over Weyl group)."""
        total = SR(0)
        for weyl in self.reduw:
            total += self.ev(weyl, f)
        return SR(total / self.W.cardinality())

    def push(self, f):
        """Push-forward in cohomology."""
        P = self.positive_roots
        d = prod(self.e2x(self._vec_to_e_expr(p)) for p in P)
        total = SR(0)
        for weyl in self.reduw:
            total += self.act(weyl, SR(f) / d)
        return SR(self.ev((), (-1)**len(P) * total))

    def push_forward(self, f):
        """Push forward a class to a point."""
        return self.push(f)

    # ------------------------------------------------------------------
    #  Conversions
    # ------------------------------------------------------------------

    def polynomial_to_schubert(self, f):
        """Convert a double polynomial to the Schubert basis."""
        return self.P2X(f)

    def P2X(self, f):
        """Convert double polynomial to Schubert basis."""
        temp = self.ev((), f)
        for i in range(1, min(self._degree_SR(f), len(self.redu)) + 1):
            for weyl in self.redu[i]:
                bt = self.BGGweylT(weyl, f)
                temp += self.ev((), bt) * self._X_var(weyl)
        return self.col(temp)

    def gkm_to_schubert(self, values):
        """Convert a GKM value list to the Schubert basis."""
        return self.GKM2X(values)

    def GKM2X(self, f_list):
        """Convert GKM list to X polynomial using upper triangularity."""
        n = len(f_list)
        for it in range(n):
            if f_list[it] != 0:
                break
        else:
            return 0
        w_it = self.reduw[it]
        gkm_w = self.GKM(w_it)
        lc = SR(f_list[it] / gkm_w[it])
        remainder = [SR(f_list[k] - lc * gkm_w[k]) for k in range(n)]
        return self.col(lc * self._X_var(w_it) + self.GKM2X(remainder))

    def schubert_to_gkm(self, f):
        """Convert an expression in Schubert classes to GKM values."""
        return self.X2GKM(f)

    def X2GKM(self, f):
        """Convert poly in X into GKM list."""
        result = []
        gkm_cache = {weyl: self.GKM(weyl) for weyl in self.reduw}
        for idx in range(len(self.reduw)):
            subs_dict = {
                self._X_var(weyl): gkm_cache[weyl][idx]
                for weyl in self.reduw
            }
            result.append(SR(f).subs(subs_dict))
        return result

    def polynomial_to_gkm(self, f):
        """Convert a double polynomial to GKM values."""
        return self.P2GKM(f)

    def P2GKM(self, f):
        """Convert double poly to GKM list."""
        return [SR(self.ev(w, f)) for w in self.reduw]

    def multiply_schubert_classes(self, f):
        """Multiply/collect an expression in Schubert classes via GKM restrictions."""
        return self.X2X(f)

    def X2X(self, f):
        """Convert X polynomial to Schubert basis (via GKM)."""
        return self.GKM2X(self.X2GKM(f))

    # ------------------------------------------------------------------
    #  Top classes
    # ------------------------------------------------------------------

    def top_equivariant(self):
        """Top single Schubert class in equivariant cohomology."""
        opt = getattr(self, 'optype', 'e')
        ct = self.cartan_type
        t = ct.type()
        r = self.rank
        if opt == 'e':
            if t == 'G' and r == 2:
                w1e = self.e2x(self._w_var(1))
                w2e = self.e2x(self._w_var(2))
                return (-3 * w1e**6 + 2 * w1e**5 * w2e) / 6
            elif t == 'A':
                return prod(self._x_var(i)**(r - i + 1) for i in range(1, r + 1))
            elif t == 'B':
                return (prod(self._x_var(i)**(r - i) for i in range(1, r + 1)) *
                        prod(self.c(i, 'x') / 2 for i in range(1, r + 1)))
            elif t == 'C':
                return prod(self._x_var(i)**(2 * r - 2 * i + 1) for i in range(1, r + 1))
            elif t == 'E' and r == 7:
                x_vars = [self._x_var(i) for i in range(1, 8)]
                c1x = self.c(1, 'x')
                temp = prod(x_vars[i] - c1x for i in range(7))
                for i in range(6):
                    for j in range(i + 1, 7):
                        temp *= prod(x_vars[i] + x_vars[j] + x_vars[k] - c1x for k in range(j + 1, 7))
                return temp
            elif t == 'E' and r == 8:
                t_vars = [SR.var(f't{i}') for i in range(9)]
                temp = prod(t_vars[i] for i in range(1, 9))
                for i in range(1, 8):
                    temp *= prod(t_vars[i] - t_vars[j] for j in range(i + 1, 9))
                for i in range(1, 8):
                    temp *= prod(t_vars[i] + t_vars[j] - t_vars[0] for j in range(i + 1, 9))
                for i in range(1, 7):
                    for j in range(i + 1, 8):
                        temp *= prod(t_vars[i] + t_vars[j] + t_vars[k] - t_vars[0] for k in range(j + 1, 9))
                return temp
            else:
                P = self.positive_roots
                return prod(self.e2x(self._vec_to_e_expr(p)) for p in P) / prod(QQ(d) for d in self.degrees())
        else:
            if t == 'G' and r == 2:
                return self._z_var(1)**5 * self._z_var(2) / 2
            else:
                P = self.positive_roots
                return prod(self.a2z(-self.e2a(self._vec_to_e_expr(p))) for p in P) / prod(QQ(d) for d in self.degrees())

    def topT(self):
        """Top double Schubert polynomial."""
        opt = getattr(self, 'optype', 'e')
        ct = self.cartan_type
        t = ct.type()
        r = self.rank
        w0 = self.longest_elt()
        if opt == 'e':
            if t == 'A':
                return prod(prod(self._x_var(i) - self._e_var(j)
                                 for j in range(1, r - i + 2))
                            for i in range(1, r + 2))
            elif t == 'B':
                return (prod(prod(self._x_var(i) - self._e_var(j) for j in range(1, i + 1))
                             for i in range(1, r + 1)) *
                        prod(prod(self._x_var(i) + self._e_var(j) for j in range(1, i))
                             for i in range(1, r + 1)) / ((-2)**r))
            elif t == 'C':
                return (prod(prod(self._x_var(i) - self._e_var(j) for j in range(1, i + 1))
                             for i in range(1, r + 1)) *
                        prod(prod(self._x_var(i) + self._e_var(j) for j in range(1, i))
                             for i in range(1, r + 1)))
            elif t == 'D':
                xv = [self._x_var(i) for i in range(1, r + 1)]
                ev = [self._e_var(i) for i in range(1, r + 1)]
                D = matrix(SR, r, r)
                for i in range(r):
                    for j in range(r):
                        kk = r + j - 2 * i
                        if 0 <= kk < r:
                            D[i, j] = (self.c(kk, 'x') +
                                       SR(self.c(kk, 't')).subs(
                                           {SR.var(f't{h}'): ev[h] for h in range(1, r + 1)}
                                       )) / 2
                detD = D.determinant()
                inner = prod(prod(ev[i] - ev[j] for j in range(i)) for i in range(1, r))
                return self.act(w0, inner * detD)
            elif t == 'G' and r == 2:
                x1, x2, x3 = [self._x_var(i) for i in range(1, 4)]
                e1, e2, e3 = [self._e_var(i) for i in range(1, 4)]
                return ((x1 - x2 + e2 - e1) / 2 * (x2 - x1 - e2 + e3) *
                        (x2 - x1 - e1 + e3) * (x1 - x2 - e2 + e3) *
                        (x1 - x2 - e1 + e3) * (-x1 + 2 * x2 - x3 + e2 - 2 * e1 + e3))
            else:
                return self.double(w0)
        elif opt == 'a':
            if t == 'G' and r == 2:
                z1 = self._z_var(1)
                z2 = self._z_var(2)
                a1 = self._a_var(1)
                a2 = self._a_var(2)
                return ((-z1 + a1) / 2 * (z1 + a1 + a2) * (z1 + 2 * a1 + a2) *
                        (-z1 + a1 + a2) * (-z1 + 2 * a1 + a2) *
                        (-z2 + 3 * a1 + a2))
            elif t == 'A':
                u_exprs = []
                s = sum(self._e_var(j) for j in range(1, r + 2))
                for i in range(1, r + 2):
                    u_exprs.append(self.e2a(self._vec_to_e_expr(
                        [QQ(1) if k == i - 1 else QQ(0) for k in range(r + 1)] + [QQ(0)]
                    ) - s / (r + 2)))
                u_z = [expr.subs({self._a_var(k): self._z_var(k) for k in self._index_set})
                       for expr in u_exprs]
                result = SR(1)
                for i in range(r + 1):
                    for j in range(1, r - i + 2):
                        result *= (u_z[i] - u_z[i + j - 1])
                return result
            else:
                return self.double(w0)

    def top_double_schubert(self):
        """Return the top double Schubert polynomial."""
        return self.topT()

    # ------------------------------------------------------------------
    #  Schubert polynomials in equivariant setting
    # ------------------------------------------------------------------

    def equivariant_schubert_polynomials(self):
        """Enumerate single equivariant Schubert polynomial representatives."""
        return self.schubert_polys_equivariant()

    def schubert_polys_equivariant(self):
        """Enumerate single Schubert polynomials in equivariant cohomology."""
        w0 = self.longest_elt()
        f = self.top_equivariant()
        S = {}
        for w in self.reduw:
            S[w] = SR(self.BGGweylT(self.word_product(self.inv(w), w0), f))
        self.S = S
        return S

    def double_schubert_polynomials(self):
        """Enumerate double Schubert polynomials."""
        return self.schubert_polys_double()

    def schubert_polys_double(self):
        """Enumerate double Schubert polynomials."""
        w0 = self.longest_elt()
        f = self.topT()
        ST = {}
        for w in self.reduw:
            ST[w] = SR(self.BGGweylT(self.word_product(self.inv(w), w0), f))
        self.ST = ST
        return ST

    # ------------------------------------------------------------------
    #  Single / double conversion
    # ------------------------------------------------------------------

    def double(self, weyl):
        """Convert single to double formula."""
        tw = tuple(weyl)
        opt = getattr(self, 'optype', 'e')
        result = SR(0)
        for L in self.decomp(tw):
            Llist = list(L)
            if opt == 'e':
                terms = [self.x2e(self.S.get(w, 0)) for w in Llist]
            else:
                terms = [self.z2a(self.S.get(w, 0)) for w in Llist]
            sign = (-1)**len(Llist)
            inner = prod(terms[:-1]) * (terms[-1] - self.S.get(Llist[-1], 0))
            result += sign * inner
        return result

    def single(self, f):
        """Double to single (set e(j)=0, a(j)=0)."""
        ff = SR(f)
        for j in range(1, self.dimr + 1):
            ff = ff.subs({self._e_var(j): 0})
        for i in self._index_set:
            ff = ff.subs({self._a_var(i): 0})
        return ff

    # ------------------------------------------------------------------
    #  Other formulas
    # ------------------------------------------------------------------

    def cauchy_formula(self):
        """Return the type-A Cauchy formula."""
        return self.Cauchy()

    def Cauchy(self):
        """Cauchy formula for type A."""
        w0 = self.longest_elt()
        result = SR(0)
        for weyl in self.reduw:
            result += (-1)**len(weyl) * self.e2x(self.S.get(weyl, 0)) * self.S.get(
                self.word_product(weyl, w0), 0)
        return SR(result).expand()

    def chevalley_formula(self, weyl, simple_root):
        """Return the Chevalley product formula for X_w * X_simple_root."""
        return self.Chev(weyl, simple_root)

    def Chev(self, weyl, rt):
        """Chevalley formula: compute X[weyl] . X[rt]."""
        tw = tuple(weyl)
        temp = SR(0)
        weight_rt = self.fundamental_weights[self._index_set.index(int(rt))]
        for v in self.positive_roots:
            reflection_word = self.e2ref(v)
            u_w = self.word_product(tw, reflection_word)
            if len(u_w) == len(tw) + 1:
                coeff = 2 * self.iprod(v, weight_rt) / self.iprod(v, v)
                temp += QQ(coeff) * self._X_var(u_w)
        wt_rt = self._w_var(int(rt))
        wt_ref_expr = self.e2w(self.reflect_by_seq(tw, weight_rt))
        return (wt_rt - wt_ref_expr) * self._X_var(tw) + temp

    def col(self, f):
        """Collect terms in Schubert presentation."""
        result = SR(f).expand()
        return result

    # ------------------------------------------------------------------
    #  Helpers
    # ------------------------------------------------------------------

    def _degree_SR(self, f):
        return _total_degree_SR(f)

    def z2a(self, expr):
        d = {self._z_var(i): self._a_var(i) for i in self._index_set}
        return SR(expr).subs(d)

    def z_to_root(self, expr):
        """Rename z variables to simple-root variables a."""
        return self.z2a(expr)


# ---- expression helpers (copied from weyl.py to avoid circular imports) ----

def _has_X(f, x_vars_reverse):
    try:
        for v in f.variables():
            if v in x_vars_reverse:
                return True
    except Exception:
        pass
    return False


def _indets_X(f, x_vars_reverse):
    result = []
    try:
        for v in f.variables():
            if v in x_vars_reverse:
                result.append(v)
    except Exception:
        pass
    return result


def _BGGHelper():
    # Simple namespace for inline helpers
    import operator as _op

    class H:
        @staticmethod
        def is_rational(x):
            return x in QQ

        @staticmethod
        def is_sum(f):
            try:
                return f.operator() == _op.add
            except Exception:
                return False

        @staticmethod
        def is_product(f):
            try:
                return f.operator() == _op.mul
            except Exception:
                return False

        @staticmethod
        def is_power(f):
            try:
                return f.operator() is not None and str(f.operator()) == 'pow'
            except Exception:
                return False

        @staticmethod
        def is_indexed_X(f, xrev):
            try:
                return f.is_symbol() and f in xrev
            except Exception:
                return False

        @staticmethod
        def operands(f):
            try:
                ops = f.operands()
                if ops:
                    return ops
            except Exception:
                pass
            return [f]
    return H()


from sage.all import matrix, vector
