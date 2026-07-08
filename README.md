# Ordinary and Equivariant Cohomology/K-theory of Flag Manifolds

BGG operators, Schubert basis expansions, and GKM descriptions for the (equivariant) cohomology and K-theory of flag manifolds G/B and G/P.

- Author: Shizuo Kaji

References
- S. Kaji, *Three presentations of torus equivariant cohomology of flag manifolds*, arXiv:1504.01091
- S. Kaji, *Geometric representations of finite groups on real toric spaces*, arXiv:1704.08591
- S. Kaji, *Suspension splittings and self-maps of flag manifolds*, arXiv:1802.01809
- J. R. Stembridge, *coxeter and weyl package*, <http://www.math.lsa.umich.edu/~jrs/maple.html>


## Sage/Python port — `bgg_sage`

### Requirements

- SageMath

### Quick start

```python
from bgg_sage import *

# setup type A3 / B
ctx = setup("A3")

# enumerate reduced words (auto-done by setup)
print(len(ctx.reduw), "reduced words")  # 24

# compute Schubert polynomials [classical types use bgg_e; exceptional types use bgg_weight]
ctx.schubert_polynomials()
print(ctx.S[tuple()])           # -1  (identity class)
print(ctx.S[(1,)])              # e1

# BGG operator on e- and w-polynomials
ctx.bgg_e(1, ctx.expr('e1^2'))     # -e1 - e2
ctx.bgg_weight(1, ctx.expr('w1^2'))     # -w2

# expand in Schubert basis
ctx.expand_e_in_schubert_basis(ctx.expr('e1*e2'))      # X_1_2
ctx.expand_weight_in_schubert_basis(ctx.expr('w1*w2'))      # X_1_2 + X_2_1

# equivariant cohomology
ctx.equivariant_schubert_polynomials()
ctx.double_schubert_polynomials()
print(ctx.top_double_schubert())                # top double Schubert polynomial
print(ctx.gkm((1,)))             # GKM values of X[(1,)]

# K-theory
ctx.optypeK = 'x'  # type A
ctx.grothendieck_polynomials()
print(ctx.SK[(1,)])              # Grothendieck polynomial

# parabolic example: A3 / P_{1}
ctxP = setup("A3", roots_set=(1,))
print(len(ctxP.reduw))           # 6 minimal coset reps

# Bruhat / GKM graph
edges, labels = ctx.weak_bruhat_graph(side='L')
edges2, labels2, edge_labels = ctx.strong_bruhat_graph()
print("Strong Bruhat edges:", len(edges2))
```

### Module overview

| Module | Contents |
|--------|----------|
| `root_system.py` | `CartanTypeContext` — wraps Sage `RootSystem`, provides roots, weights, reflection, and coordinate conversions such as `e_to_weight`, `weight_to_e`, `e_to_root` |
| `weyl.py` | `WeylGroupMixin` — reduced word ops (`inverse_word`, `multiply_words`, `descent`, `minrep`), `parabolic_reduced_words`, `apply_weyl_operators`, `root_to_reflection`, `oneline` |
| `bgg.py` | `BGGMixin` — `bgg_root`/`bgg_e`/`bgg_weight`/`bgg_schubert`, `expand_weight_in_schubert_basis`, `expand_e_in_schubert_basis`, `expand_schubert_expression`, `top_class`, `schubert_polynomials`, `gradient` |
| `equivariant.py` | `EquivariantMixin` — `gkm`, `evaluate_at_fixed_point`, `push_forward`, `polynomial_to_schubert`, `gkm_to_schubert`, `schubert_to_gkm`, `top_double_schubert`, `equivariant_schubert_polynomials`, `double_schubert_polynomials`, `cauchy_formula`, `chevalley_formula` |
| `ktheory.py` | `KTheoryMixin` — `isobaric_demazure`, `apply_isobaric_demazure`, `top_k_class`, `grothendieck_polynomials`, `dual_grothendieck_polynomials`, `push_forward_k`, `tangentK` |
| `graph.py` | `GraphMixin` — `weak_bruhat_graph`, `strong_bruhat_graph`, `reflection_bruhat_graph` |
| `context.py` | `BGGContext` — polynomial variable management, exceptional type generators |

## Maple usage

Requires Stembridge's *coxeter and weyl* and *posets* packages.
Download the "Vanilla" editions into the `data/` directory with:

```bash
python3 scripts/download_stembridge_packages.py
```

Use `--force` to overwrite existing local copies.

Typical Maple session:

```maple
restart:
read "data/coxeter.txt":
read "data/posets.txt":
read "src/maplesrc/WeylOps.mpl":
read "src/maplesrc/BGG.mpl":

# setup Lie type A3 / B
setup(A3, {});

# compute Schubert polynomials
schubertpolys();

# expand a polynomial in Schubert basis
Char_e(e1*e2 + e1^2);
```

## Directory structure

```
BGG/
├── README.md                  This file
├── src/maplesrc/              Maple source scripts (.mpl)
│   ├── WeylOps.mpl            Weyl group operations
│   ├── BGG.mpl                Ordinary cohomology (BGG operators, Schubert basis)
│   ├── BGGT.mpl               Equivariant cohomology (GKM, double Schubert polynomials)
│   ├── BGGKT.mpl              Equivariant K-theory
│   ├── BGG_graph.mpl          Weak / strong / reflection Bruhat diagrams
│   ├── E8gen.mpl              Generators for E8
├── worksheets/                Maple worksheets (.mw)
│   ├── BGG_example.mw         Example: ordinary cohomology
│   ├── BGGT_example.mw        Example: equivariant cohomology
│   ├── BGGKT_example.mw       Example: K-theory
│   ├── BGG_graph_example.mw   Example: Bruhat / GKM graphs
│   ├── Hessian.mw             Hessian computations
│   ├── ex-hessenberg.mw       Hessenberg variety example
│   ├── weyl-representation.mw Weyl representation on real toric varieties
│   ├── idempotent-in-weyl.mw  Idempotents in the Weyl group ring
│   ├── HRR.mw                 Hirzebruch–Riemann–Roch
├── data/                      External packages and data
│   ├── coxeter.txt            Stembridge's coxeter & weyl package
│   ├── posets.txt             Stembridge's posets package
│   ├── bruhat_order.txt       Bruhat order support
│   ├── traverse.txt           Traverse support
│   ├── E8data.m               Reduced words for E8 up to length 15
│   └── E8data-P2.m            Reduced words for E8/P2
└── bgg_sage/                  Sage/Python port
    ├── __init__.py
    ├── root_system.py         Root system context
    ├── weyl.py                Weyl group operations
    ├── bgg.py                 BGG / Demazure operators
    ├── equivariant.py         Equivariant cohomology & GKM
    ├── ktheory.py             K-theory
    ├── graph.py               Bruhat / GKM graphs
```
