r"""
bgg_sage -- Schubert calculus on flag manifolds `G/P` in SageMath.

The (equivariant) cohomology and `K`-theory of `G/P` in three presentations:

* **Borel** (polynomials),
* **Schubert** (basis indexed by the Weyl group, `W^P`),
* **GKM** (functions on the fixed points / the GKM graph),

with fast conversions between them.  Start with :class:`FlagManifold`::

    sage: from bgg_sage import FlagManifold
    sage: HT = FlagManifold('A3').equivariant_cohomology()
"""

from .roots import RootData
from .weyl import WeylQuotient
from .flag import FlagManifold

__all__ = ['FlagManifold', 'RootData', 'WeylQuotient']
