r"""
Toda--Watanabe type generators for the exceptional types (ported from ``BGG.mpl``
and ``E8gen.mpl``).

The Maple code is written in Stembridge's convention, whose BGG operator is
`-\partial_i`; equivalently its fundamental weights are `-\omega_i`.  We therefore
substitute ``w[i] -> -omega_i``.  The resulting Borel polynomials can be expanded by
:meth:`~bgg_sage.cohomology.Cohomology.to_schubert`; e.g. for `E_8/P_2` the class
``x3 = G3 - t0^3`` expands to ``-X[5,4,2]``.

Symbols: ``t0, t1, ...`` (the `t_i`), ``c1, c2, ...`` (elementary symmetric functions
of `t_1,\dots,t_n`), ``G3, G4, ...`` (the generators `\gamma_i`), ``w1, w2, ...``
(fundamental weights in Maple's sign), ``u1, u6, u10, u15`` (auxiliary, `E_8` only).
"""

import re
from functools import cache

from sage.all import Family, QQ, PolynomialRing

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
    values : family of Borel polynomials indexed by symbol name, evaluated on demand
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
        weights = {'w%d' % i: -H.weight(i) for i in flag.root_data.index_set}
        ts = {'t%d' % i: e for i, e in _T[key].items()}
        gs = {'G%d' % i: e for i, e in _GAM[key].items()}
        aux = {}
        if key == ('E', 8):
            for equation in E8_AUX:
                lhs, rhs = equation.split('=', 1)
                name = maple_to_sage(lhs.strip())
                if name != 't0':
                    aux[name] = rhs
        nt = max(_T[key])
        cnames = ['c%d' % i for i in range(1, nt + 1)]
        names = list(ts) + cnames + list(gs) + list(weights) + list(aux)
        self.ring = R = PolynomialRing(QQ, names)
        self._positions = {g: i for i, g in enumerate(R.gens())}
        formulas = {name: R(maple_to_sage(e))
                    for name, e in {**ts, **gs, **aux}.items()}

        # Coefficients of prod(1 + t_i z).
        elementary = [R.one()] + [R.zero()] * nt
        for i in range(1, nt + 1):
            t = R('t%d' % i)
            for j in range(i, 0, -1):
                elementary[j] += t * elementary[j - 1]
        formulas.update(zip(cnames, elementary[1:]))

        @cache
        def value(name):
            if name in weights:
                return weights[name]
            return self(formulas[name])

        self.values = Family(names, value, lazy=True)
        self.relations = {d: R(maple_to_sage(e)) for d, e in _RHO.get(key, {}).items()}
        self.schubert_generators = {d: R(maple_to_sage(e)) for d, e in _X.get(key, {}).items()}

    def __getitem__(self, name):
        """Value (a Borel polynomial) of a symbol, e.g. ``TW['G3']``."""
        return self.values[str(name)]

    def __call__(self, f):
        """Evaluate a symbolic expression (string in Maple or Sage syntax, or element of
        :attr:`ring`) as a Borel polynomial."""
        if isinstance(f, str):
            f = self.ring(maple_to_sage(f))
        f = self.ring(f)
        B = self.cohomology.borel_ring
        arguments = [B.zero()] * self.ring.ngens()
        for symbol in f.variables():
            arguments[self._positions[symbol]] = self[str(symbol)]
        return B(f(*arguments))

    def gens(self):
        return self.ring.gens()

    def relation(self, d):
        """The relation ``rho[d]`` as a Borel polynomial."""
        return self(self.relations[d])

    def schubert_generator(self, d):
        """``x[d]`` (E8) as a Borel polynomial."""
        return self(self.schubert_generators[d])

    def __repr__(self):
        return "Toda-Watanabe generators for %s" % (self.flag,)


def toda_watanabe(flag):
    return GeneratorSystem(flag)
