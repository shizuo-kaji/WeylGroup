"""
KTheoryMixin: equivariant K-theory of G/B (isoBGG operators, Grothendieck polynomials).
"""

from sage.all import QQ, SR, exp, prod


class KTheoryMixin:
    """Mixin for K-theory computations."""

    # ------------------------------------------------------------------
    #  Weyl group action in K-theory
    # ------------------------------------------------------------------

    def actK(self, weyl, f, LR='R'):
        """Weyl group action on polynomials in K-theory."""
        if isinstance(weyl, (tuple, list)):
            if len(weyl) == 0:
                return SR(f)
            if len(weyl) > 1:
                rest = tuple(weyl[:-1])
                last = weyl[-1]
                return self.actK(rest, self.actK((last,), f, LR), LR)
            rt = weyl[-1]
        else:
            rt = weyl
        rt = int(rt)
        ff = SR(f)
        optK = getattr(self, 'optypeK', 'x')
        if LR == 'R':
            subs_dict = {}
            if optK == 'x':
                for j in range(1, self.dimr + 1):
                    xj = self._x_var(j)
                    new_val = self.refK(rt, xj)
                    subs_dict[xj] = new_val
            elif optK == 'u':
                for j in range(1, self.dimr + 1):
                    uj = self._u_var(j)
                    new_val = self.refK(rt, uj)
                    subs_dict[uj] = new_val
            ff = ff.subs(subs_dict)
        elif LR == 'L':
            subs_dict = {}
            if optK == 'x':
                for j in range(1, self.dimr + 1):
                    yj = SR.var(f'y{j}')
                    new_val = self.refK(rt, yj)
                    subs_dict[yj] = new_val
            elif optK == 'u':
                for j in range(1, self.dimr + 1):
                    ej = self._e_var(j)
                    ref_e = self._vec_to_e_expr(self.reflect(self.B[rt],
                                                [QQ(1) if k == j - 1 else QQ(0) for k in range(self.dimr)]))
                    subs_dict[ej] = ref_e
                for i in self._index_set:
                    ai = self._a_var(i)
                    new_val = self.refK(rt, ai)
                    subs_dict[ai] = new_val
            ff = ff.subs(subs_dict)
        return ff

    def refK(self, rt, f):
        """Reflection action on a symbol in K-theory."""
        rt = int(rt)
        if f.is_symbol():
            s = str(f)
            name = s.rstrip('0123456789')
            idx_part = s[len(name):]
            if idx_part == '':
                return f
            i = int(idx_part)
            if name in ('x', 'y'):
                v = self.reflect(self.B[rt],
                                 [QQ(1) if k == i - 1 else QQ(0) for k in range(self.dimr)])
                # Check if reflection gives ±e_j
                from sage.all import vector
                vv = vector(QQ, v)
                for j in range(self.dimr):
                    basis = [QQ(1) if k == j else QQ(0) for k in range(self.dimr)]
                    if vv == vector(QQ, basis):
                        return SR.var(f'{name}{j + 1}')
                    if vv == vector(QQ, [-x for x in basis]):
                        return -self.dual(SR.var(f'{name}{j + 1}'))
                raise ValueError(f"refK not implemented for non-classical types")
            elif name == 'u':
                v = self.reflect(self.B[rt],
                                 [QQ(1) if k == i - 1 else QQ(0) for k in range(self.dimr)])
                return self.e2u(self._vec_to_e_expr(v))
            elif name == 'a':
                rc = self.root_coords(self.reflect(self.B[rt], self.B[i]))
                return sum(QQ(rc[j]) * self._a_var(self._index_set[j])
                           for j in range(self.rank))
        return f

    def dual(self, f):
        """Class of the dual bundle in K-theory."""
        g = SR(f)
        for i in range(1, self.dimr + 1):
            g = g.subs({self._u_var(i): -self._u_var(i)})
            g = g.subs({self._e_var(i): -self._e_var(i)})
        for i in range(1, self.dimr + 1):
            xi = self._x_var(i)
            g = g.subs({xi: xi / (xi - 1)})
            yi = SR.var(f'y{i}')
            if yi in g.variables():
                g = g.subs({yi: yi / (yi - 1)})
        return SR(g)

    # ------------------------------------------------------------------
    #  isoBGG (isobaric / Demazure) operators
    # ------------------------------------------------------------------

    def isobaric_demazure(self, simple_root, f, lr='R'):
        """Apply the isobaric Demazure operator."""
        return self.isoBGG(simple_root, f, lr)

    def isoBGG(self, rt, f, LR='R'):
        """Isobaric BGG (Demazure) operator for K-theory."""
        rt = int(rt)
        optK = getattr(self, 'optypeK', 'x')
        if LR == 'R':
            if optK == 'u':
                e_u = self.e2u(self._vec_to_e_expr(self.B[rt]))
                return SR((f - exp(e_u) * self.actK((rt,), f)) / (1 - exp(e_u)))
            elif optK == 'x':
                return SR(((1 - self._x_var(rt + 1)) * f - (1 - self._x_var(rt)) * self.actK((rt,), f)) /
                           (self._x_var(rt) - self._x_var(rt + 1)))
        else:
            raise NotImplementedError("isoBGG LR='L' not implemented")

    def demazure_difference(self, simple_root, f, lr='R'):
        """Apply the Demazure operator minus the identity."""
        return self.isoBGG_dem(simple_root, f, lr)

    def isoBGG_dem(self, rt, f, LR='R'):
        """isoBGG - identity."""
        return self.isoBGG(rt, f, LR) - f

    def apply_isobaric_demazure(self, weyl, f, operator='isoBGG', lr='R'):
        """Apply isobaric Demazure operators along a Weyl word."""
        return self.isoBGGweyl(weyl, f, operator, lr)

    def isoBGGweyl(self, weyl, f, func='isoBGG', LR='R'):
        """Apply isoBGG along a word."""
        if isinstance(weyl, (tuple, list)):
            if len(weyl) == 0:
                return f
            temp = SR(f)
            for i in reversed(weyl):
                if func == 'isoBGG':
                    temp = self.isoBGG(i, temp, LR)
                elif func == 'isoBGG_dem':
                    temp = self.isoBGG_dem(i, temp, LR)
                else:
                    temp = func(i, temp, LR)
            return temp
        return self.isoBGG(weyl, f, LR)

    # ------------------------------------------------------------------
    #  Evaluation and K2GKM
    # ------------------------------------------------------------------

    def evaluate_k_at_fixed_point(self, weyl, f):
        """Evaluate a K-theory class at a fixed point."""
        return self.evK(weyl, f)

    def evK(self, weyl, f):
        """Evaluation at fixed point in K-theory."""
        tw = tuple(weyl)
        optK = getattr(self, 'optypeK', 'x')
        if optK == 'x':
            ff = self.actK(tw, SR(f))
            for i in range(1, self.dimr + 1):
                yi = SR.var(f'y{i}')
                xi = self._x_var(i)
                ff = ff.subs({xi: yi / (yi - 1)})
            return SR(ff)
        elif optK == 'u':
            ff = self.actK(tw, SR(f))
            for i in range(1, self.dimr + 1):
                ff = ff.subs({self._u_var(i): self._e_var(i)})
            return SR(ff)

    def k_to_gkm(self, f):
        """Convert a K-theory class to GKM values."""
        return self.K2GKM(f)

    def K2GKM(self, f):
        """Double polynomial to GKM presentation in K-theory."""
        return [SR(self.evK(w, f)) for w in self.reduw]

    # ------------------------------------------------------------------
    #  Top Grothendieck polynomial
    # ------------------------------------------------------------------

    def top_k_class(self):
        """Return the top double Grothendieck polynomial."""
        return self.topK()

    def topK(self):
        """Top double Grothendieck polynomial."""
        optK = getattr(self, 'optypeK', 'x')
        ct = self.cartan_type
        t = ct.type()
        r = self.rank
        if optK == 'u':
            if t == 'A':
                result = SR(1)
                for i in range(1, self.dimr):
                    for j in range(1, self.dimr - i + 1):
                        result *= (1 - exp(-self._u_var(i) + self._e_var(j)))
                return result
            elif t == 'B':
                result = SR(1)
                for i in range(1, r + 1):
                    for j in range(1, i):
                        result *= (1 - exp(self._u_var(i) - self._e_var(j)))
                        result *= (1 - exp(self._u_var(i) + self._e_var(j)))
                    result *= (1 - exp((self._u_var(i) - self._e_var(i)) / 2))
                return result
            elif t == 'C':
                result = SR(1)
                for i in range(1, r + 1):
                    for j in range(1, i + 1):
                        result *= (1 - exp(self._u_var(i) - self._e_var(j)))
                    for j in range(1, i):
                        result *= (1 - exp(self._u_var(i) + self._e_var(j)))
                return result
            elif t == 'G' and r == 2:
                u1, u2, u3 = [self._u_var(i) for i in range(1, 4)]
                e1, e2, e3 = [self._e_var(i) for i in range(1, 4)]
                return ((1 - exp((-u1 + u2 - e2 + e1) / 2)) *
                        (1 - exp(-u2 + u1 + e2 - e3)) *
                        (1 - exp(-u2 + u1 + e1 - e3)) *
                        (1 - exp(-u1 + u2 + e2 - e3)) *
                        (1 - exp(-u1 + u2 + e1 - e3)) *
                        (1 - exp(u1 - 2 * u2 + u3 - e2 + 2 * e1 - e3)))
        elif optK == 'x':
            if t == 'A':
                result = SR(1)
                for i in range(1, self.dimr):
                    for j in range(1, self.dimr - i + 1):
                        result *= (self._x_var(i) + SR.var(f'y{j}') -
                                   self._x_var(i) * SR.var(f'y{j}'))
                return result
            elif t == 'C':
                result = SR(1)
                for i in range(1, r + 1):
                    for j in range(1, i + 1):
                        xi = self._x_var(i)
                        yj = SR.var(f'y{j}')
                        result *= (xi * yj - xi - yj) / ((xi - 1) * (yj - 1))
                    for j in range(1, i):
                        xi = self._x_var(i)
                        yj = SR.var(f'y{j}')
                        result *= (xi - yj) / (xi - 1)
                return result
        raise NotImplementedError(f"topK not implemented for {ct}")

    # ------------------------------------------------------------------
    #  Schubert polynomials in K-theory
    # ------------------------------------------------------------------

    def grothendieck_polynomials(self):
        """Enumerate double Grothendieck polynomials."""
        return self.schubert_polys_K()

    def schubert_polys_K(self):
        """Enumerate double Grothendieck polynomials."""
        w0 = self.longest_elt()
        f = self.topK()
        SK = {}
        for w in self.reduw:
            SK[w] = SR(self.isoBGGweyl(self.word_product(self.inv(w), w0), f))
        self.SK = SK
        return SK

    def dual_grothendieck_polynomials(self):
        """Enumerate dual Grothendieck polynomials."""
        return self.schubert_polys_KD()

    def schubert_polys_KD(self):
        """Enumerate dual Grothendieck polynomials."""
        w0 = self.longest_elt()
        SKD = {}
        for w in self.reduw:
            SKD[w] = SR(self.isoBGGweyl(self.inv(w), self.SK.get(w0, 0), 'isoBGG_dem'))
            SKD[w] = self.actK(w0, SKD[w], 'L')
        self.SKD = SKD
        return SKD

    # ------------------------------------------------------------------
    #  Strong Bruhat
    # ------------------------------------------------------------------

    def strong_bruhat(self):
        """Compute strong Bruhat order on reduced words."""
        from sage.all import vector
        U = {}
        inv_reduw = [self.inv(w) for w in self.reduw]
        for w in inv_reduw:
            U[w] = {w}
            for beta in self.positive_roots:
                ip = vector([QQ(0)] * self.dimr)
                for idx in range(self.rank):
                    ip += vector(QQ, self.fundamental_weights[idx])
                v = self.reflect(beta, ip)
                w_ref = self._vec2fc(v)
                w_prod = self.word_product(w_ref, w)
                if len(w_prod) > len(w):
                    if w_prod in U:
                        U[w] = U[w].union(U[w_prod])
            self._ubruhat = U
        return U

    # ------------------------------------------------------------------
    #  Push-forward in K-theory
    # ------------------------------------------------------------------

    def push_forward_k(self, f):
        """Push forward a K-theory class to a point."""
        return self.pushK(f)

    def pushK(self, f):
        """Push-forward in K-theory."""
        d_list = self.K2GKM(SR(f) / self.tangentK())
        return SR(sum(d_list))

    def tangentK(self):
        """K-theoretic top Chern class of the tangent bundle."""
        optK = getattr(self, 'optypeK', 'x')
        ct = self.cartan_type
        t = ct.type()
        r = self.rank
        if optK == 'x':
            if t == 'A':
                result = SR(1)
                for i in range(1, self.dimr + 1):
                    for j in range(1, i):
                        result *= (self._x_var(i) - self._x_var(j)) / (self._x_var(i) - 1)
                return result
        elif optK == 'u':
            P = self.positive_roots
            return prod(1 - exp(self.e2u(self._vec_to_e_expr(b))) for b in P)
        raise NotImplementedError(f"tangentK not implemented for {ct}")

    def c_K(self, i):
        """K-theoretic first Chern class for line bundle L_a[i]."""
        optK = getattr(self, 'optypeK', 'x')
        if optK == 'x':
            if self.cartan_type.type() == 'A':
                return (self._x_var(i + 1) - self._x_var(i) +
                        self._x_var(i + 1) * self._x_var(i))
        elif optK == 'u':
            return 1 - exp(-self.e2u(self._vec_to_e_expr(self.B[i])))
        raise NotImplementedError(f"c_K not implemented")

    # ------------------------------------------------------------------
    #  Conversions
    # ------------------------------------------------------------------

    def k_polynomial_to_schubert(self, f):
        """Convert a double K-polynomial to the K-Schubert basis."""
        return self.P2XK(f)

    def P2XK(self, f):
        """Double poly to K-theoretic Schubert basis."""
        result = SR(0)
        for weyl in self.reduw:
            result += self.pushK(SR(f) * self.SKD.get(weyl, 0)) * self._XK_var(weyl)
        return self.col(result)

    def x_to_exponential(self, f):
        """Convert x/y variables to exponential u/e coordinates."""
        return self.x2exp(f)

    def x2exp(self, f):
        """Convert x/y variables to 1-exp(-u[i]) / 1-exp(e(i))."""
        g = SR(f)
        for i in range(1, self.dimr + 1):
            xi = self._x_var(i)
            g = g.subs({xi: 1 - exp(-self._u_var(i))})
            yi = SR.var(f'y{i}')
            if yi in g.variables():
                g = g.subs({yi: 1 - exp(self._e_var(i))})
        return g

    # ------------------------------------------------------------------
    #  Helpers
    # ------------------------------------------------------------------

    def _XK_var(self, word):
        """Return symbolic variable for XK[word]."""
        name = 'XK_' + '_'.join(str(i) for i in word) if word else 'XK_empty'
        return SR.var(name)

    def col(self, f):
        """Collect terms."""
        return SR(f).expand()

    def _vec_to_e_expr(self, vec):
        from sage.all import vector
        vq = vector(QQ, vec)
        result = 0
        for i in range(len(vq)):
            if vq[i] != 0:
                result += QQ(vq[i]) * self._e_var(i + 1)
        return SR(result)
