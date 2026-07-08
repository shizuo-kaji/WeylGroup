"""
BGGContext: main context class for BGG computations.

Inherits from CartanTypeContext and mixes in WeylGroupMixin, BGGMixin,
EquivariantMixin, KTheoryMixin, GraphMixin.
"""

from sage.all import QQ, SR

from .root_system import CartanTypeContext
from .weyl import WeylGroupMixin
from .bgg import BGGMixin
from .equivariant import EquivariantMixin
from .ktheory import KTheoryMixin
from .graph import GraphMixin


class BGGContext(
    WeylGroupMixin,
    BGGMixin,
    EquivariantMixin,
    KTheoryMixin,
    GraphMixin,
    CartanTypeContext,
):
    """Main context for BGG computations.

    Manages polynomial rings, coordinate conversions, and provides
    a unified interface to all BGG-related operations.
    """

    def __init__(self, cartan_type=None):
        if cartan_type is not None:
            CartanTypeContext.__init__(self, cartan_type)
            self._init_X_vars()
            self._init_polynomial_vars()

    def setup(self, lie_type, roots_set=(), upto=0):
        """Initialize everything for a given Cartan type.

        Args:
            lie_type: Cartan type string (e.g. 'A3', 'B2', 'G2', 'F4', 'E6')
            roots_set: set/tuple of simple root indices for parabolic subgroup
            upto: maximum length for reduced word enumeration (0 = all)
        """
        CartanTypeContext.__init__(self, lie_type)
        self._init_polynomial_vars()
        self._init_exceptional_generators(lie_type)
        self._init_X_vars()

        maxlen = upto if upto > 0 else len(self.longest_elt())
        self.parabolic_reduced_words(roots_set=set(roots_set), maxlen=maxlen)
        self._init_X_vars()  # re-init after reduw is populated

        self.optype = 'e'
        self.optypeK = 'x' if self.cartan_type.type() == 'A' else 'u'

        self.S = {}
        self.ST = {}
        self.SK = {}
        self.SKD = {}

    def expr(self, expression):
        """Return a Sage symbolic expression."""
        return SR(expression)

    def schubert_class(self, word):
        """Return the symbolic Schubert class X_word."""
        return self._X_var(tuple(word))

    @property
    def Re(self):
        return SR

    @property
    def Rw(self):
        return SR

    @property
    def Ra(self):
        return SR

    @property
    def Rx(self):
        return SR

    @property
    def Rz(self):
        return SR

    def _init_polynomial_vars(self):
        """Pre-declare symbolic variables for all coordinate systems."""
        r = self.rank
        d = self.dimr
        # Create all variables
        for i in range(1, max(d, r) + 2):
            SR.var(f'e{i}')
            SR.var(f'x{i}')
            SR.var(f'u{i}')
        for i in range(1, r + 1):
            SR.var(f'w{i}')
            SR.var(f'a{i}')
            SR.var(f'z{i}')

    def _init_X_vars(self):
        """Create symbolic variables for Schubert classes X[w]."""
        self._X_vars = {}
        self._X_reverse = {}
        # Empty word
        v = SR.var('X_empty')
        self._X_vars[tuple()] = v
        self._X_reverse[v] = tuple()
        # All reduced words
        for w in getattr(self, 'reduw', []):
            name = 'X_' + '_'.join(str(i) for i in w)
            v = SR.var(name)
            tw = tuple(w)
            self._X_vars[tw] = v
            self._X_reverse[v] = tw

    def _init_exceptional_generators(self, lie_type):
        """Initialize generators for exceptional types (gam, t, rho)."""
        ct = self.cartan_type
        t_name = ct.type()
        r = self.rank
        self.gam = {}
        self._t_subs = {}

        if t_name == 'G' and r == 2:
            w1, w2 = self._w_var(1), self._w_var(2)
            self._t_subs[SR.var('t1')] = -w1
            self._t_subs[SR.var('t2')] = -w1 + w2
            self._t_subs[SR.var('t3')] = 2 * w1 - w2
            self.gam[3] = SR(1) / 2 * (-w1) * (-w1 + w2) * (2 * w1 - w2)

        elif t_name == 'F' and r == 4:
            w1, w2, w3, w4 = [self._w_var(i) for i in range(1, 5)]
            self._t_subs[SR.var('t0')] = w3 - 2 * w4
            self._t_subs[SR.var('t1')] = -w4
            self._t_subs[SR.var('t2')] = w1 - w4
            self._t_subs[SR.var('t3')] = -w1 + w2 - w4
            self._t_subs[SR.var('t4')] = -w2 + 2 * w3 - w4
            c3 = self.c(3).subs(self._t_subs)
            c4 = self.c(4).subs(self._t_subs)
            self.gam[3] = c3 / 2
            self.gam[4] = c4 / 3 - 2 * self._t_subs[SR.var('t0')] * c3 / 3 + 8 * self._t_subs[SR.var('t0')]**4 / 3

        elif t_name == 'E' and r == 6:
            w1, w2, w3, w4, w5, w6 = [self._w_var(i) for i in range(1, 7)]
            self._t_subs[SR.var('t0')] = w2
            self._t_subs[SR.var('t1')] = -w1 + w2
            self._t_subs[SR.var('t2')] = w1 + w2 - w3
            self._t_subs[SR.var('t3')] = w2 + w3 - w4
            self._t_subs[SR.var('t4')] = w4 - w5
            self._t_subs[SR.var('t5')] = w5 - w6
            self._t_subs[SR.var('t6')] = w6
            self.gam[3] = self.c(3).subs(self._t_subs)
            self.gam[4] = self.c(4).subs(self._t_subs) + 2 * self._t_subs[SR.var('t0')]**4

        elif t_name == 'E' and r == 7:
            w = [self._w_var(i) for i in range(1, 8)]
            w1, w2, w3, w4, w5, w6, w7 = w
            t0 = w2
            self._t_subs[SR.var('t0')] = t0
            self._t_subs[SR.var('t1')] = -w1 + w2
            self._t_subs[SR.var('t2')] = w1 + w2 - w3
            self._t_subs[SR.var('t3')] = w2 + w3 - w4
            self._t_subs[SR.var('t4')] = w4 - w5
            self._t_subs[SR.var('t5')] = w5 - w6
            self._t_subs[SR.var('t6')] = w6 - w7
            self._t_subs[SR.var('t7')] = w7
            c3, c4, c5, c6, c7 = [self.c(i).subs(self._t_subs) for i in range(3, 8)]
            self.gam[3] = c3 / 2
            self.gam[4] = (c4 + 2 * t0**4) / 3
            self.gam[5] = (c5 - t0 * c4 + t0**2 * c3 - 2 * t0**5) / 2
            self.gam[9] = (c6 * c3 + t0**2 * c7 - 3 * t0**3 * c6) / 2

        elif t_name == 'E' and r == 8:
            w = [self._w_var(i) for i in range(1, 9)]
            w1, w2, w3, w4, w5, w6, w7, w8 = w
            t0 = w2
            self._t_subs[SR.var('t0')] = t0
            self._t_subs[SR.var('t1')] = -w1 + w2
            self._t_subs[SR.var('t2')] = w1 + w2 - w3
            self._t_subs[SR.var('t3')] = w2 + w3 - w4
            self._t_subs[SR.var('t4')] = w4 - w5
            self._t_subs[SR.var('t5')] = w5 - w6
            self._t_subs[SR.var('t6')] = w6 - w7
            self._t_subs[SR.var('t7')] = w7 - w8
            self._t_subs[SR.var('t8')] = w8
            c3, c4, c5, c6, c7, c8 = [self.c(i).subs(self._t_subs) for i in range(3, 9)]
            self.gam[3] = c3 / 2
            self.gam[4] = (c4 + 2 * t0**4) / 3
            self.gam[5] = (c5 - 3 * t0 * self.gam[4] + 2 * t0**2 * self.gam[3]) / 2
            self.gam[6] = (c6 - 2 * self.gam[3]**2 - t0 * self.gam[5] + t0**2 * self.gam[4] - 2 * t0**6) / 5
            self.gam[9] = (2 * c6 * self.gam[3] + t0 * c8 + t0**2 * c7 - 3 * t0**3 * c6) / 2
            self.gam[10] = (self.gam[5]**2 - 2 * c7 * self.gam[3] - t0**2 * c8 + 3 * t0**3 * c7) / 3
