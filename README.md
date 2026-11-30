# Ordinary and Equivariant Cohomology/K-theory of Flag Manifolds

Schubert calculus on generalised flag manifolds `G/P` (any finite crystallographic type,
any parabolic): BGG/Demazure operators, Schubert and Grothendieck polynomials, GKM
localisation, structure constants, and fast conversion between the
**three presentations** of the (equivariant) cohomology and K-theory.

- Author: Shizuo Kaji

References
- S. Kaji, *Three presentations of torus equivariant cohomology of flag manifolds*, arXiv:1504.01091
- S. Kaji, *Geometric representations of finite groups on real toric spaces*, arXiv:1704.08591
- S. Kaji, *Suspension splittings and self-maps of flag manifolds*, arXiv:1802.01809
- S. Billey, *Kostant polynomials and the cohomology ring for G/B*, Duke Math. J. 96 (1999)
- J. R. Stembridge, *coxeter and weyl package*, <http://www.math.lsa.umich.edu/~jrs/maple.html>

The repository contains the original **Maple** code (`src/maplesrc/`, `worksheets/`) and
a complete rewrite for **SageMath** (`bgg_sage/`).

---

## The three presentations

For `T ⊂ B ⊂ P ⊂ G`, let `S = Q[y] = H*_T(pt)` and `W^P` the minimal coset representatives.
`H*_T(G/P; Q)` has three descriptions, and `bgg_sage` converts between all of them:

```
                         Borel presentation
             polynomials f(x, y) in  Q[x]^{W_P} ⊗_{Q[x]^W} Q[y]
                ▲                    │                      │
  Σ c_w(y) 𝔖_w(x,y)                  │ f ↦ Σ_w (∂_w f)|_{x=y} X_w     │ f ↦ ( f(v(y), y) )_{v ∈ W^P}
  (double Schubert polynomials)      ▼                      ▼
      Schubert presentation  ───────────────────▶  GKM presentation
   Σ_w c_w X_w,  c_w ∈ S,  w ∈ W^P    X_w ↦ (X_w|_v)    functions W^P → S satisfying
   (basis indexed by the Weyl group)  (Billey)          f(v) ≡ f(s_γ v) mod γ   (GKM graph)
                         ◀───────────────────
                    upper-triangular solve:  c_v = r(v) / X_v|_v
```

| from → to | method | algorithm |
|---|---|---|
| Borel → Schubert | `to_schubert(f)` | `f = Σ_w (∂_w f)\|_{x=y} X_w`; one divided difference per element (BFS over `W^P`) |
| Borel → GKM | `to_gkm(f)` | localisation `x ↦ v(y)` at every fixed point |
| Schubert → GKM | `c.to_gkm()` | Billey's formula in recursive form (memoised) |
| GKM → Schubert | `to_schubert(g)` | upper triangularity w.r.t. Bruhat order (exact division; raises if not GKM) |
| Schubert → Borel | `c.to_borel()` | `Σ c_w 𝔖_w(x, y)`, double Schubert polynomials from the top class by `∂` |
| GKM → Borel | `to_borel(g)` | GKM → Schubert → Borel |

The same holds for ordinary cohomology (Borel ↔ Schubert, `y = 0`) and for equivariant
K-theory (Laurent polynomials, structure sheaves of Schubert varieties, Demazure operators).

## Requirements

- SageMath (tested with 10.7). No other dependencies.

```bash
sage -python -m pytest tests          # or: python -m pytest tests  inside the Sage environment
```

## Quick start

```python
from bgg_sage import FlagManifold

X  = FlagManifold('A2')                      # SL_3/B ; FlagManifold('E8', parabolic=[1,3,4,5,6,7,8]) = E8/P2
X.elements()                                 # W^P as canonical (lex-least) reduced words
# [(), (1,), (2,), (2, 1), (1, 2), (1, 2, 1)]

HT = X.equivariant_cohomology()              # H_T^*(G/P)
x1, x2, x3, y1, y2, y3 = HT.borel_ring.gens()

c = HT.to_schubert(x1^2)                     # Borel  -> Schubert
# y1^2*X[] + (y1+y2)*X[1] + X[2,1]
g = c.to_gkm()                               # Schubert -> GKM
# y1^2*pt[] + y2^2*pt[1] + y2^2*pt[1,2] + y3^2*pt[1,2,1] + y1^2*pt[2] + y3^2*pt[2,1]
HT.to_schubert(g) == c                       # GKM -> Schubert : True
c.to_borel()                                 # Schubert -> Borel : x1^2

X1 = HT.schubert_class(1)                    # an integer i means the word (i,)
X1 * X1                                      # equivariant structure constants
# -(y1-y2)*X[1] + X[2,1]
HT.double_schubert_polynomial((1,2,1)).factor()
# (-1) * (-x1 + y2) * (x2 - y1) * (x1 - y1)       = (x1-y1)(x1-y2)(x2-y1)
HT.integral(x1^2*x2)                         # push-forward to a point: 1
HT.left_divided_difference(1, HT.X((1,2)))   # X[2]     (acts on y)
HT.right_divided_difference(2, HT.X((1,2)))  # X[1]     (acts on x, G/B only)

H = X.cohomology()                           # ordinary cohomology
H.schubert_polynomials()
# {(): 1, (1,): x1, (2,): x1 + x2, (2, 1): x1^2, (1, 2): x1*x2, (1, 2, 1): x1^2*x2}
H.to_schubert(x1*x2 + x1^2)                  # Maple's Char_e : X[1,2] + X[2,1]
H.X(1) * H.X(2)                              # X[1,2] + X[2,1]

Gr = FlagManifold('A3', parabolic=[1,3])     # Grassmannian Gr(2,4)
s = Gr.cohomology().X(2);  s^4               # 2*X[2,1,3,2]

K = FlagManifold('A2').k_theory()            # K_T(G/P) ⊗ Q
O = K.schubert_class
O(1) * O(2)                                  # O[1,2] + (-1)*O[1,2,1] + O[2,1]
K.to_xy(K.grothendieck_polynomial((1,2))).factor()   # Lascoux–Schützenberger variables
# (x2*y1 - x2 - y1) * (x1*y1 - x1 - y1)

E = FlagManifold('E7', parabolic=[1,2,3,4,5,6])      # Freudenthal variety E7/P7
h = E.cohomology().X(7);  E.cohomology().integral(h^27)   # degree 13110   (0.03 s)
```

## Conventions

All conventions are the standard ones in Sage's (Bourbaki) labelling and realisation.

- **Coordinates.** `FlagManifold(..., coordinates=...)` chooses the basis of `t*` used for the
  variables: `'e'` (ambient `ε_k`, default for types A–D), `'w'` (fundamental weights,
  default for E, F, G) or `'a'` (simple roots). `x_k` and `y_k` both stand for the `k`-th basis
  vector, on the `G/P` side and on the `BT` side respectively. In `'e'` coordinates type A is
  `GL_n` (the centre is kept).
- **BGG operators.** `∂_i f = (f − s_i f)/α_i` on `x`; `∂_w = ∂_{b_1}⋯∂_{b_k}` for
  `w = s_{b_1}⋯s_{b_k}`; `∂_i X_w = X_{ws_i}` if `ws_i < w`, else 0. Schubert polynomials
  `S_w = ∂_{w^{-1}w_0} S_{w_0}`; `X_{s_i} = ω_i` (in `'e'` coordinates, Sage's ambient fundamental weight).
- **Localisation.** `f(x,y)|_v = f(v(y), y)`, so `X_{s_i}|_v = vω_i − ω_i` and
  `X_w|_w = ∏_{β>0, w^{-1}β<0} (−β)` (Billey's formula with negative roots); the tangent
  weights at `v ∈ W^P` are `v(Φ^+ \ Φ_P^+)`.
- **Left operators.** `δ_i` acts on the equivariant parameters,
  `(δ_i f)(v) = (s_i(f(s_i v)) − f(v))/α_i`, and `δ_i X_w = X_{s_i w}` if `s_i w < w`.
- Type `A_{n}` in `'e'` coordinates gives exactly the Lascoux–Schützenberger Schubert and double
  Schubert polynomials, `𝔖_{w_0} = ∏_{i+j≤n+1}(x_i − y_j)`, and structure constants agree with
  Sage's `SchubertPolynomialRing`.
- **K-theory.** Variables `X_k = e^{x_k}`, `Y_k = e^{y_k}`; Demazure operator
  `π_i f = (f − X^{−α_i} s_i f)/(1 − X^{−α_i})`, `π_i O_w = O_{ws_i}` (`ws_i < w`);
  `O_w|_w = ∏(1 − Y^β)`; `χ(O_w) = 1`. `K.to_xy` rewrites in `x_i = 1 − X_i^{-1}`, `y_i = 1 − Y_i`.
- **Words.** Elements of `W^P` are written by their lexicographically least reduced word
  (the same normal form as Stembridge's `reduce`). In the user API an integer `i` means `(i,)`.

### Relation with the Maple code

The Maple code uses Stembridge's realisation, whose positive roots are the *negatives* of
Bourbaki's in type A (`α_j = e_{j+1} − e_j`), and BGG operator `Δ_i = −(f − s_i f)/α_i`.

| type | Maple → Sage |
|---|---|
| A | identical (same polynomials, same words) |
| B, C, D | `e_i ↦ −e_{n+1−i}`, node `i ↦ n+1−i` |
| E, F, G (weight coordinates) | `w_i ↦ −ω_i` (labels agree; Maple's F4 uses the transposed Cartan matrix = Bourbaki F4) |

`X.toda_watanabe_generators()` transports the Toda–Watanabe generators `t_i, γ_i, ρ_i, x_i`
of `BGG.mpl`/`E8gen.mpl` by `w_i ↦ −ω_i`, so that **every Maple `Char_w` expansion is
reproduced verbatim**, e.g. for `E8/P2`

```python
E = FlagManifold('E8', parabolic=[1,3,4,5,6,7,8]); H = E.cohomology(); TW = E.toda_watanabe_generators()
H.to_schubert(TW('(-G[3]+t[0]^3)*(-t[0])'))    # X[3,5,4,2] + X[6,5,4,2]   (BGG_example.mw)
H.to_schubert(TW.relation(8))                   # 0
H.to_schubert(TW.schubert_generator(3))         # -X[5,4,2]   (E8gen.mpl's x[3] is X[[5,4,2]] up to (-1)^3)
```

Formulas from the worksheets can be pasted in Maple syntax (`G[3]`, `t[0]`, `c(3)`, `w[2]`).

## API overview

`FlagManifold(cartan_type, parabolic=(), coordinates=None, product_method='gkm')`

| object | main methods |
|---|---|
| `FlagManifold` | `elements()`, `dimension()`, `weyl` (`WeylQuotient`), `minimal_representative`, `multiply`, `inverse`, `length`, `left_descents`, `right_descents`, `bruhat_le`, `reflection_word`, `one_line`, `relative_positive_roots`, `bruhat_graph`, `gkm_graph`, `weak_order_graph`, `reflection_bruhat_graph`, `toda_watanabe_generators`, `set_top_class` |
| `X.cohomology()` | `borel_ring`, `schubert_class`/`X`, `to_schubert` (= Maple `Char`), `to_borel`, `schubert_polynomial(s)`, `top_class`, `relative_top_class`, `structure_constants`, `chevalley`, `multiply_by_weight`, `integral`, `poincare_pairing`, `divided_difference`, `apply_divided_differences`, `right_action`, `integral_representatives` (HNF; Maple `Schubert_Polynomials`), `gradient`, `hessian` |
| `X.equivariant_cohomology()` | `base_ring` (`S`), `borel_ring`, `schubert_basis`, `gkm_space`, `to_schubert`/`to_gkm`/`to_borel`, `xi`/`localization` (Billey), `gkm_class`, `localize`, `double_schubert_polynomial(s)`, `structure_constants`, `chevalley`, `left/right_divided_difference`, `left/right_action`, `integral`, `euler_class`, `point_class`, `is_gkm`, `forget`, `orbit_sum` |
| `X.k_theory()` | `to_schubert`/`to_gkm`/`to_borel`, `psi` (K-Billey), `grothendieck_polynomial(s)` (types A, C; `set_top_class` otherwise), `demazure`, `demazure_word`, `euler_characteristic`, `ideal_sheaf_class`, `left_action`, `first_chern_class`, `tangent_class`, `dual`, `to_xy`, `forget` |

Elements of the Schubert presentation (`X[w]`, K-theory `O[w]`) and of the GKM presentation
(`pt[v]`) are Sage `CombinatorialFreeModule` elements: they support `+`, `*`, scalars from `S`,
and the methods `.to_gkm()`, `.to_borel()`, `.to_schubert()`, `.integral()`.

### Maple → Sage correspondence

| Maple | Sage |
|---|---|
| `setup(R, roots)`, `setupT` | `FlagManifold(R, parabolic=roots)` |
| `redu`, `reduw`, `PReducedWd` | `X.elements()`, `X.weyl.level(l)` |
| `w . v`, `inv`, `descent`, `minrep`, `e2ref`, `oneline` | `multiply`, `inverse`, `right_descents`, `minimal_representative`, `reflection_word`, `one_line` |
| `e2w`, `w2e`, `e2a`, `a2e`, ... | choose `coordinates='e'/'w'/'a'`; `RootData.coordinates(c).conversion_matrix(...)` |
| `BGG_e`, `BGG_w`, `BGG_root`, `WeylFunc` | `divided_difference`, `apply_divided_differences` |
| `top`, `schubertpolys`, `S[w]` | `top_class`, `relative_top_class`, `schubert_polynomials`, `set_top_class` |
| `Char_e`, `Char_w`, `Char` | `H.to_schubert(f)` |
| `Char_X`, `BGG_X`, `X2X` | products of Schubert classes (`*`) |
| `Schubert_Polynomials` | `integral_representatives` |
| `ref`, `ref_weyl` | `right_action`, `left_action` |
| `GKM`, `GKM_internal` (Billey) | `HT.xi(w, v)`, `gkm_class(w)` |
| `ev`, `P2GKM`, `X2GKM`, `GKM2X`, `GKM2X2`, `P2X` | `localize`, `to_gkm`, `to_schubert` |
| `topT`, `schubertpolysT`, `double`, `single` | `double_schubert_polynomial(s)`, `forget` |
| `BGG_GKM`, `BGGT_*`, `BGGweylT` (L/R) | `left_divided_difference`, `right_divided_difference` |
| `push`, `orbit_sum`, `Chev`, `Cauchy` | `integral`, `orbit_sum`, `chevalley` |
| `isoBGG`, `isoBGG_dem`, `topK`, `schubertpolysK` | `demazure`, `demazure_word`, `grothendieck_polynomials` |
| `evK`, `K2GKM`, `P2XK`, `pushK`, `tangentK`, `c_K`, `dual`, `x2exp` | `localize`, `to_gkm`, `to_schubert`, `euler_characteristic`, `tangent_class`, `first_chern_class`, `dual`, `to_xy` |
| `wbruhat`, `sbruhat`, `refbruhat` | `weak_order_graph`, `bruhat_graph`/`gkm_graph`, `reflection_bruhat_graph` (Sage `DiGraph`s) |
| `grad`, `hess` | `gradient`, `hessian` |
| `E8gen.mpl`, exceptional `setup` | `toda_watanabe_generators()` |

## Implementation and performance

- `W^P` is enumerated through the orbit of `ρ_P = Σ_{i∉P} ω_i` (integer vectors); left/right
  multiplication, descents, Bruhat order and reflections are table look-ups.
- Polynomials live in Singular-backed rings. Divided differences on the `x` side are computed
  in an internal basis (fundamental weights + centre) where each simple reflection changes one
  variable, i.e. a single Singular `subst`.
- Localisations use Billey's formula in recursive form (right recursion on `G/B`, left recursion on `G/P`).
- Ordinary structure constants are computed exactly from localisations evaluated at a
  regular point (they have degree 0), which makes products on large `G/P` immediate.

Timings (Apple M-series, SageMath 10.7):

| task | time |
|---|---|
| enumerate `W` for E6 (51 840) / `W^P` for E8/P2 (17 280) | 0.56 s / 0.16 s |
| all Schubert polynomials A5/B (720) / F4/B (1152) | 0.86 s / 1.2 s |
| all double Schubert polynomials A4/B / D4/B | 0.2 s / 11.5 s |
| Borel → Schubert, degree-7 equivariant polynomial on A4/B | 0.03 s |
| `X_7^27` on E7/P7 (degree 13110) | 0.03 s |
| `Char(ρ_12)` on E8/P2 | 0.4 s |

## Changes from the previous Sage port

The previous port (`bgg_sage` before this rewrite, Symbolic Ring based) has been replaced. Problems fixed:

- Maple formulas written in Stembridge's realisation were combined with Sage's Bourbaki roots
  and with Maple's sign of `Δ`, so signs were wrong (e.g. `S_{()} = −1` and `Char(e1) = −X_1`
  for A2) and top classes of types B, C were wrong (`∂_{w_0} T ≠ 1`).
- Billey's formula applied the prefix reflections in the wrong order (`X_{s_1}|_{w_0}` was `−e_2+e_3`).
- Exceptional top classes (E7, E8) were left in unevaluated `t`-variables; right operators on `G/P`
  silently returned 0; equivariant `BGGT_X` used the non-equivariant action.
- Everything ran in the Symbolic Ring with Maxima simplification (slow, and expressions such as
  `S_{()}` were returned unsimplified).

Notes on the Maple code found while porting: the F4 top class in `BGG.mpl`
(`(−255887γ3⁴γ4³+178123γ4⁶)/173408256000`) lies in the ideal (its expansion is 0, as are those of
`γ3⁸`, `γ4⁶`, `t0²⁴`), so `bgg_sage` uses `∏β/|W|` for F4.

## Maple usage

Requires Stembridge's *coxeter and weyl* and *posets* packages.
Download the "Vanilla" editions into the `data/` directory with:

```bash
python3 scripts/download_stembridge_packages.py
```

Use `--force` to overwrite existing local copies.

```maple
restart:
read "data/coxeter.txt":
read "data/posets.txt":
read "src/maplesrc/WeylOps.mpl":
read "src/maplesrc/BGG.mpl":
setup(A3, {});          # Lie type A3 / B
schubertpolys();        # Schubert polynomials
Char_e(e1*e2 + e1^2);   # expand a polynomial in the Schubert basis
```

## Directory structure

```
BGG/
├── README.md
├── bgg_sage/                  SageMath package
│   ├── __init__.py            exports FlagManifold, RootData, WeylQuotient
│   ├── flag.py                FlagManifold (front end, top classes, Schubert polynomials)
│   ├── roots.py               root data, coordinate systems (e, w, a)
│   ├── weyl.py                fast W^P combinatorics (orbit encoding, Bruhat order, actions)
│   ├── _poly.py               polynomial rings, internal basis, fast reflections/localisation
│   ├── cohomology.py          Cohomology / EquivariantCohomology (Borel, Schubert, GKM)
│   ├── ktheory.py             EquivariantKTheory (Borel, Schubert, GKM)
│   ├── graphs.py              Bruhat, GKM, weak order and reflection-subgroup graphs
│   ├── exceptional.py         Toda–Watanabe generators (G2, F4, E6, E7, E8)
│   └── _e8data.py             E8 data extracted from E8gen.mpl
├── tests/                     pytest suite (Sage, LS polynomials, Billey, positivity, Maple values)
├── demo.ipynb                 demonstration notebook
├── src/maplesrc/              Maple sources (.mpl)
├── worksheets/                Maple worksheets (.mw)
├── data/                      Stembridge packages and E8 data for Maple
└── scripts/                   helper scripts
```
