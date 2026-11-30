r"""
Toda--Watanabe type generators for the exceptional types (ported from ``BGG.mpl``
and ``E8gen.mpl``).

The Maple code is written in Stembridge's convention, whose BGG operator is
`-\partial_i`; equivalently its fundamental weights are `-\omega_i`.  We therefore
substitute ``w[i] -> -omega_i``.  With this substitution every expansion computed by
Maple (``Char_w``) is reproduced *verbatim* by
:meth:`~bgg_sage.cohomology.Cohomology.to_schubert`; e.g. for `E_8/P_2` the class
``x3 = G3 - t0^3`` expands to ``X[5,4,2]``.

Symbols: ``t0, t1, ...`` (the `t_i`), ``c1, c2, ...`` (elementary symmetric functions
of `t_1,\dots,t_n`), ``G3, G4, ...`` (the generators `\gamma_i`), ``w1, w2, ...``
(fundamental weights in Maple's sign), ``u1, u6, u10, u15`` (auxiliary, `E_8` only).
"""

import re

from sage.all import QQ, PolynomialRing

from ._e8data import E8_ORDER, E8_FORMULAS, E8_AUX

_T = {
    ('G', 2): {1: '-w[1]', 2: '-w[1]+w[2]', 3: '2*w[1]-w[2]'},
    ('F', 4): {1: '-w[4]', 2: 'w[1]-w[4]', 3: '-w[1]+w[2]-w[4]', 4: '-w[2]+2*w[3]-w[4]', 0: 'w[3]-2*w[4]'},
    ('E', 6): {1: '-w[1]+w[2]', 2: 'w[1]+w[2]-w[3]', 3: 'w[2]+w[3]-w[4]', 4: 'w[4]-w[5]', 5: 'w[5]-w[6]',
               6: 'w[6]', 0: 'w[2]'},
    ('E', 7): {1: '-w[1]+w[2]', 2: 'w[1]+w[2]-w[3]', 3: 'w[2]+w[3]-w[4]', 4: 'w[4]-w[5]', 5: 'w[5]-w[6]',
               6: 'w[6]-w[7]', 7: 'w[7]', 0: 'w[2]'},
    ('E', 8): {int(k[2:-1]): E8_FORMULAS[k] for k in E8_ORDER if k.startswith('t[')},
}

_GAM = {
    ('G', 2): {3: '(1/2)*t[1]*t[2]*t[3]'},
    ('F', 4): {3: '(1/2)*c(3)', 4: '(1/3)*c(4)-(2/3)*t[0]*c(3)+(8/3)*t[0]^4'},
    ('E', 6): {3: 'c(3)', 4: 'c(4)+2*t[0]^4'},
    ('E', 7): {3: '1/2*c(3)', 4: '1/3*(c(4)+2*t[0]^4)', 5: '1/2*(c(5)-t[0]*c(4)+t[0]^2*c(3)-2*t[0]^5)',
               9: '1/2*(c(6)*c(3)+t[0]^2*c(7)-3*t[0]^3*c(6))'},
    ('E', 8): {int(k[4:-1]): E8_FORMULAS[k] for k in E8_ORDER if k.startswith('gam[')},
}

_RHO = {
    ('G', 2): {2: 'w[2]^2+3*w[1]^2-3*w[1]*w[2]'},
    ('F', 4): {2: 'c(2)-2*t[0]^2',
               6: 'gam[3]^2-3*t[0]^2*gam[4]-4*t[0]^3*gam[3]+8*t[0]^6',
               8: '3*gam[4]^2+6*t[0]*gam[3]*gam[4]-3*t[0]^4*gam[4]-13*t[0]^8'},
    ('E', 8): {int(k[4:-1]): E8_FORMULAS[k] for k in E8_ORDER
               if k.startswith('rho[') and int(k[4:-1]) in (2, 8, 12, 14, 18, 20, 24, 30)},
}

_X = {
    ('E', 8): {int(k[2:-1]): E8_FORMULAS[k] for k in E8_ORDER if k.startswith('x[')},
}

_TOP = {
    ('G', 2): '(-9*w[1]^6+6*w[1]^5*w[2])/12',
    ('F', 4): '(-255887*gam[3]^4*gam[4]^3+178123*gam[4]^6)/173408256000',
}


def maple_to_sage(s):
    """Translate a Maple expression of ``E8gen.mpl``/``BGG.mpl`` into Sage syntax."""
    s = s.replace('gam[', 'G[')
    s = re.sub(r'c\((\d+)\)', r'c\1', s)
    s = re.sub(r'\b([tcGwux])\[(\d+)\]', r'\1\2', s)
    s = re.sub(r'\bt\b', 't0', s)
    return s


class GeneratorSystem:
    r"""Special generators of `H^*(G/P)` for an exceptional type.

    Attributes
    ----------
    ring : the polynomial ring of symbols
    values : dict symbol -> Borel polynomial
    relations : dict degree -> symbolic relation ``rho``
    schubert_generators : dict degree -> symbolic ``x`` (E8)
    """

    def __init__(self, flag):
        typ, n = flag._type()
        key = (typ, n)
        if key not in _T:
            raise ValueError("no special generators for type %s" % (flag.cartan_type,))
        self.flag = flag
        H = flag.cohomology()
        self.cohomology = H
        r = flag.root_data.rank
        gam_idx = sorted(_GAM.get(key, {}))
        nt = max(_T[key])
        names = (['t%d' % i for i in range(nt + 1)] + ['c%d' % i for i in range(1, n + 1)]
                 + ['G%d' % i for i in gam_idx] + ['w%d' % i for i in range(1, r + 1)]
                 + ['u1', 'u6', 'u10', 'u15'])
        self.ring = PolynomialRing(QQ, names)
        Rg = self.ring
        B = H.borel_ring
        # w[i] (Maple) = -omega_i
        val = {'w%d' % i: -H.weight(i) for i in range(1, r + 1)}
        for nm in ('u1', 'u6', 'u10', 'u15'):
            val[nm] = B.zero()
        val['t0'] = B.zero()

        def ev(expr):
            f = Rg(maple_to_sage(expr)) if isinstance(expr, str) else expr
            return f(*[val.get(str(g), B.zero()) for g in Rg.gens()])

        for i, e in sorted(_T[key].items()):
            val['t%d' % i] = ev(e)
        ts = [val['t%d' % i] for i in range(1, n + 1)]
        from sage.all import prod
        from itertools import combinations
        for k in range(1, n + 1):
            val['c%d' % k] = sum((prod(c) for c in combinations(ts, k)), B.zero())
        for i in gam_idx:
            val['G%d' % i] = ev(_GAM[key][i])
        self.values = val
        self._ev = ev
        self.relations = {}
        for d, e in sorted(_RHO.get(key, {}).items()):
            f = Rg(maple_to_sage(e))
            if key == ('E', 8) and d in (20, 24, 30):
                for a in E8_AUX:
                    lhs, rhs = a.split('=', 1)
                    lhs = Rg(maple_to_sage(lhs.strip()))
                    if lhs == Rg('t0'):
                        continue
                    f = f.subs({lhs: Rg(maple_to_sage(rhs))})
            self.relations[d] = f
        self.schubert_generators = {d: Rg(maple_to_sage(e)) for d, e in sorted(_X.get(key, {}).items())}
        self._top = _TOP.get(key)

    def __getitem__(self, name):
        """Value (a Borel polynomial) of a symbol, e.g. ``TW['G3']``."""
        return self.values[str(name)]

    def __call__(self, f):
        """Evaluate a symbolic expression (string in Maple or Sage syntax, or element of
        :attr:`ring`) as a Borel polynomial."""
        if isinstance(f, str):
            f = self.ring(maple_to_sage(f))
        return self._ev(self.ring(f))

    def gens(self):
        return self.ring.gens()

    def relation(self, d):
        """The relation ``rho[d]`` as a Borel polynomial."""
        return self(self.relations[d])

    def schubert_generator(self, d):
        """``x[d]`` (E8) as a Borel polynomial."""
        return self(self.schubert_generators[d])

    def maple_top_class(self):
        """The top class used by ``BGG.mpl`` (G2, F4) as a Borel polynomial, or ``None``."""
        return None if self._top is None else self(self._top)

    def __repr__(self):
        return "Toda-Watanabe generators for %s" % (self.flag,)


def toda_watanabe(flag):
    return GeneratorSystem(flag)
