"""
bgg_sage - SageMath package for BGG operators, Schubert basis expansions,
equivariant cohomology (GKM description), and K-theory for flag manifolds G/B and G/P.
"""

from .root_system import CartanTypeContext
from .weyl import WeylGroupMixin
from .bgg import BGGMixin
from .equivariant import EquivariantMixin
from .ktheory import KTheoryMixin
from .graph import GraphMixin
from .context import BGGContext


def setup(cartan_type, roots_set=(), upto=0):
    """Create and initialize a BGGContext for the given Cartan type.

    Args:
        cartan_type: string like 'A3', 'B2', 'C3', 'D4', 'G2', 'F4', 'E6', 'E7', 'E8'
        roots_set: simple root indices to exclude (parabolic subgroup)
        upto: maximum length for reduced word enumeration (0 = all)

    Returns:
        BGGContext instance ready for computations.
    """
    ctx = BGGContext()
    ctx.setup(cartan_type, roots_set=roots_set, upto=upto)
    return ctx