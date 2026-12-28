# Ordinary and Equivariant Cohomology/K-theory of Flag Manifolds

> **Interactive Web Demo:** [shizuo-kaji.github.io/WeylGroup](https://shizuo-kaji.github.io/WeylGroup/) — exact client-side computation for root systems (`A₂`, `A₃`, `B₂`, `C₂`, `G₂`), Weyl chambers, strong Bruhat Hasse diagrams, and BGG / Demazure operators (EN / 日本語).

Schubert calculus on generalised flag manifolds `G/P` in SageMath and Maple, by Shizuo Kaji.
The Sage package computes Schubert products, BGG and Demazure operators, and fixed-point
localisations for finite crystallographic types and their parabolics.

## Getting started with SageMath

Start SageMath in the repository root. The Sage package runs independently of Maple and
requires no downloaded data. The [demo notebook](demo.ipynb) includes calculations for
Grassmannians and exceptional types.

```python
from bgg_sage import FlagManifold

X = FlagManifold('A2')
HT = X.equivariant_cohomology()
x1, x2 = HT.borel_ring.gens()[:2]
y1, y2 = HT.base_ring.gens()[:2]  # coefficients in the Schubert basis

c = HT.to_schubert(x1**2)
assert c == y1**2 * HT.X(()) + (y1 + y2) * HT.X(1) + HT.X((2, 1))
assert HT.to_schubert(c.to_gkm()) == c
assert c.to_borel() == x1**2
assert HT.integral(x1**2 * x2) == 1
```

The `parabolic` argument lists the simple reflections of the **Levi subgroup**.
For example, node 2 is omitted for the Grassmannian of 2-planes in dimension 4.
Integration of the fourth power of the hyperplane class gives its Plücker degree.

```python
H = FlagManifold('A3', parabolic=[1, 3]).cohomology()
assert H.integral(H.X(2)**4) == 2
```

For equivariant K-theory, `K.O(w)` denotes the structure sheaf of the opposite
Schubert variety. A double Grothendieck polynomial represents the same class in
Laurent coordinates.

```python
K = FlagManifold('G2').k_theory()
w = (1, 2, 1)
G = K.grothendieck_polynomial(w)
assert K.to_schubert(G) == K.O(w)
assert K.to_gkm(G) == K.O(w).to_gkm()
```

The examples below run on SageMath 10.10. Run the tests with
`sage -python -m pytest tests` from the repository root.

## Computing generators and defining relations

`X.borel_presentation(k)` presents the ordinary cohomology ring over
`k = QQ`, `ZZ`, or `GF(p)` for prime `p`. Set `equivariant=True` to present
the torus-equivariant ring over the same coefficients. For example, the
integral presentation of the projective plane gives the hyperplane relation.

```python
from sage.all import GF, QQ, ZZ
from bgg_sage import FlagManifold

X = FlagManifold('A2', parabolic=[2])
P = X.borel_presentation(ZZ)
h, = P.gens()
assert P.degrees == (1,)           # h has cohomological degree two
assert h**3 in P.ideal()
assert P.schubert_coordinates(h**2) == {(2, 1): 1}

T = X.equivariant_cohomology().borel_presentation(GF(2))
assert len(T.parameters()) == 3   # ambient GL_3 torus
assert all(T.schubert_coordinates(r) == {} for r in T.relations)
```

`P.ring` is the polynomial ring containing `P.relations`, and
`P.quotient_ring()` constructs its quotient. The fibre generators in
`P.gens()` have cohomological degrees twice the entries of `P.degrees`.
Each equivariant parameter has degree two. `P.schubert_coordinates(f)`
returns a dictionary indexed by reduced words, with coefficients in
`P.coefficient_ring` (a polynomial ring in the torus parameters in the
equivariant case). `P.schubert_lifts()` and `P.borel_lifts()` identify the
generators in the package's rational Schubert and Borel models. Borel
representatives can involve denominators even for integral classes.
For an integral or modular equivariant calculation, the torus coordinates
must express the roots of each acting factor over the chosen coefficient ring.
Fundamental-weight (`'w'`) and simple-root (`'a'`) coordinates satisfy this
condition and specify the corresponding torus actions.

For standard types A and C the construction compares the total Chern
classes of the tautological blocks. Types B and D also use block formulas
when two is invertible and the torus weights are defined in the chosen
coordinates. In the general case the construction computes generator
products on the Schubert basis of the quotient. This cost grows with
`|W/W_P|`, especially for equivariant products on large flags.
Integral lattices and linear algebra over the chosen field detect changes
in generators at torsion primes. For example, on `G2/B` the two divisor
classes generate over `QQ`, while `ZZ` and `GF(2)` also require a
generator of cohomological degree six.

## The three presentations

For `T ⊂ B ⊂ P ⊂ G`, let `S = H*_T(pt; Q) = Q[y]` and let `W^P` be the set of minimal
representatives of `W/W_P`. An equivariant cohomology class can be given by a Borel
polynomial, its coefficients in the Schubert basis over `S`, or its values at the
torus fixed points. In the diagram, `S_x` and `S_y` denote the polynomial rings
on the character space in the two sets of variables. A Borel representative on
`G/P` is invariant under the Levi Weyl group in the `x` variables.

<p align="center">
  <img src="docs/three_presentations.svg" alt="Borel, Schubert and GKM presentations and the conversions between them" width="860">
</p>

| Conversion | Method | Calculation |
|---|---|---|
| Borel → Schubert | `HT.to_schubert(f)` | The coefficient of `X_w` is `∂_w f` evaluated at `x = y`. |
| Borel → GKM | `HT.to_gkm(f)` | Restrict to each fixed point by substituting `x = v(y)`. |
| Schubert → GKM | `c.to_gkm()` | Compute fixed-point restrictions by Billey's formula. |
| GKM → Schubert | `HT.to_schubert(g)` | Solve the triangular system in Bruhat order. |
| Schubert → Borel | `c.to_borel()` | Sum the double Schubert polynomials with their Schubert coefficients. |
| GKM → Borel | `HT.to_borel(g)` | Expand in the Schubert basis, then convert to a polynomial. |

Ordinary cohomology uses the Borel and Schubert presentations with `y = 0`.
Equivariant K-theory uses the same three conversion methods with Laurent polynomials.
For a reduced word `w = (b₁,…,bₖ)`, the coefficient of `O_w` in a Borel polynomial
is `((π_{b₁}−1)⋯(π_{bₖ}−1) f)` evaluated at `X = Y`.

| Object | Further computations |
|---|---|
| `FlagManifold` | `elements()`, `dimension()`, `bruhat_le`, `bruhat_graph`, `gkm_graph`, `weak_order_graph` |
| `X.cohomology()` | `schubert_polynomials`, `structure_constants`, `chevalley`, `integral`, `poincare_pairing`, `integral_representatives` |
| `X.equivariant_cohomology()` | `double_schubert_polynomial`, `localize`, `is_gkm`, `euler_class`, `point_class`, `integral`, `forget` |
| `X.k_theory()` | `grothendieck_polynomial`, `demazure`, `ideal_sheaf_class`, `euler_characteristic`, `tangent_class`, `dual`, `forget` |

### Conventions

- **Words.** The package uses Sage's Bourbaki node labels and the lexicographically least reduced word. The integer `i` denotes the word `(i,)`, and `()` is the identity. On a quotient, `X.left_word_action(u, v)` gives the coset of `uv`. Group multiplication, inversion and the right weak order are available on `G/B`.
- **Coordinates.** Choose `coordinates='e'` for ambient coordinates, `'w'` for fundamental weights, or `'a'` for simple roots. Cohomology defaults to `'e'` in types A–D and `'w'` in exceptional types. Ambient coordinates in type A retain the centre of `GL_n`. Coordinate conversion to the ambient space embeds the semisimple weight space in the root span. The method `from_weight` in ambient coordinates selects Sage’s fundamental-weight lifts.
- **Divided differences.** On the `x` variables, `∂_i f = (f − s_i f)/α_i`. For `w = s_{b₁}⋯s_{bₖ}`, use `∂_w = ∂_{b₁}⋯∂_{bₖ}`. The right operator sends `X_w` to `X_{ws_i}` at a right descent and to zero otherwise. Right operators on classes require the full flag manifold. The left operator acts on the equivariant parameters and removes a left descent.
- **Localisation.** At the fixed point `v`, the divisor `X_{s_i}` restricts to `vω_i − ω_i`. The diagonal restriction of `X_w` is the product of `−β` over positive roots with `w⁻¹β < 0`.
- **K-theory.** The variables are `X_k = exp(x_k)` and `Y_k = exp(y_k)`. The Demazure operator is `π_i f = (f − X^{−α_i} s_i f)/(1 − X^{−α_i})`. The default exponent lattice uses ambient coordinates for flags in types A and C with `coordinates='e'`, and fundamental weights otherwise. Use `K.to_xy(G)` for the variables `x_i = 1 − X_i⁻¹`, `y_i = 1 − Y_i`.

### Double Grothendieck polynomials

For a minimal representative `w ∈ W^P`, `K.grothendieck_polynomial(w)` returns
a Laurent polynomial for `O_w`. The default representatives of the unit and a
simple divisor are `1` and `1 − Y^{ω_i}/X^{ω_i}`. Higher classes use Demazure
operators along a chain from the full-flag point class.

| Type | Top class in ambient coordinates |
|---|---|
| `A_n` | `∏_{i+j≤n+1} (1 − Y_j/X_i)` |
| `C_n` | `∏_{i≤j} (1 − Y_j/X_i) · ∏_{i<j} (1 − 1/(X_i Y_j))` |

When a closed top formula is unavailable, the package computes it in Steinberg's weight basis.
This construction uses the full Weyl group and has a limit of 1,000 elements, including
when the parabolic quotient is small. For larger groups such as F4, use Schubert or GKM
classes directly, or supply a full-flag point representative with `K.set_top_class(f)`.

The boundary ideal sheaf is computed by Möbius inversion in the Bruhat order
on `W^P`. For the projective plane its Euler characteristic gives a short check.

```python
K = FlagManifold('A2', parabolic=[1]).k_theory()
I = K.ideal_sheaf_class(())
assert I == K.O(()) - K.O(2)
assert K.euler_characteristic(I) == 0
```

The K-theoretic Euler class `K.tangent_class()` is
`λ₋₁(T*G/P) = ∏ (1 − X^{−β})` over positive roots outside the Levi.

## Exceptional generators and reflection invariants

The Toda–Watanabe generators are available in the flag's Borel ring.
Expressions from the Maple worksheets can use `G[3]`, `t[0]`, `c(3)` and `w[2]`.
For example, the degree-eight relation on `E8/P2` vanishes in the Schubert presentation.

```python
E = FlagManifold('E8', parabolic=[1, 3, 4, 5, 6, 7, 8])
H = E.cohomology()
TW = E.toda_watanabe_generators()
assert H.to_schubert(TW.relation(8)) == 0
assert H.to_schubert(TW('(-G[3]+t[0]^3)*(-t[0])')) == H.X((3, 5, 4, 2)) + H.X((6, 5, 4, 2))
```

For the noncrystallographic reflection groups H3 and H4, `icosahedral_invariants`
returns a dictionary of orbit sums indexed by polynomial degree. Each sum takes one
linear form per antipodal vertex pair.

| Type | Default field | Orbit | Polynomial degrees |
|---|---|---|---|
| H3 | `GF(11)` | 6 pairs of icosahedron vertices | 2, 6, 10 |
| H4 | `GF(31)` | 60 pairs of 600-cell vertices | 2, 12, 20, 30 |

To work over another exact field, pass a root of `t² = t + 1` as `golden_ratio`.
For instance, if `a` generates `QuadraticField(5, 'a')`, use
`icosahedral_invariants('H4', golden_ratio=(1+a)/2)` for the characteristic-zero sums.

With each variable in cohomological degree two, `steenrod_P1` computes the first
Steenrod reduced power. To express the result in homogeneous generators, use
`invariant_expansion`. It solves for the coefficients separately in each degree.
For H4, reducing the result modulo the squares of the four generators gives

```python
from bgg_sage import icosahedral_invariants, invariant_expansion, steenrod_P1

F = icosahedral_invariants('H4')
generators = [F[d] for d in (2, 12, 20, 30)]
power = invariant_expansion(steenrod_P1(F[2]), generators, names=('f2', 'f12', 'f20', 'f30'))
assert power(*generators) == steenrod_P1(F[2])
R = power.parent()
f2, f12, f20, f30 = R.gens()
squares = R.ideal([g**2 for g in R.gens()])
assert squares.reduce(power) == 15*f2*f30 - 5*f12*f20
```

`newton_power_sum(d, [e1, …, en])` evaluates `Σ u_i^d` from the elementary
symmetric functions of the `u_i`. Newton's identities use only addition and
multiplication, so the `e_i` can be elements of a finite field or a polynomial
quotient ring. Worked examples include the full F4 short-root product, an E8
root reflection and power sums modulo 23 and 37. [Demo notebook](demo.ipynb)

## Maple usage

Run the following command from the repository root to download the Vanilla editions of
Stembridge's `coxeter`/`weyl` and `posets` packages and the `traverse` worksheet helper.
It creates a local `data/` directory. Use `--force` to refresh an existing copy.

```bash
python3 scripts/download_stembridge_packages.py
```

Start Maple in the same directory.

```maple
restart:
read "data/coxeter.txt":
read "data/posets.txt":
read "src/maplesrc/WeylOps.mpl":
read "src/maplesrc/BGG.mpl":
setup(A3, {}):
schubertpolys():
Char_e(e1*e2 + e1^2);
```

For manual installation, save the two Vanilla files as `data/coxeter.txt` and
`data/posets.txt`, and the `traverse` example as `data/traverse.txt`.
[Maple packages](https://websites.umich.edu/jrs/maple.html) · [Coxeter examples](https://websites.umich.edu/~jrs/software/coxexamples.html)

The [Maple worksheets](worksheets/) use bare filenames in their initialisation cells.
When running from the repository root, prefix the package and `traverse.txt` reads with
`data/` and the project's `.mpl` reads with `src/maplesrc/`. The Weyl representation
worksheet uses `traverse.txt` to enumerate orbits.

For ordinary cohomology, `setup(E8, {1,3,4,5,6,7,8})` selects `E8/P2`.
The third argument bounds the precomputed word length. For instance,
`setup(E8, {}, 8)` computes through degree eight on the full flag.
For equivariant calculations `setupT(R, roots)` enumerates the entire quotient.
Maple provides integral top-class formulas for equivariant K-theory in types
A and C. The Sage implementation also computes with the full weight lattice
in types such as B and G2. With the Stembridge packages installed, run the Maple
checks from the repository root with `maple -q -e2 tests/test_maple.mpl`.

### Maple to Sage correspondence

Maple uses Stembridge's conventions, including `Δ_i = −(1 − s_i)/α_i`.
For type A of rank at least two, the ambient variables and node labels agree. For types B and C,
send `e_i` to `−e_{n+1−i}` and node `i` to `n+1−i`. In the exceptional weight
coordinates used by the Maple worksheets, `w_i` corresponds to `−ω_i`.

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

## References

- Shizuo Kaji, “Three presentations of torus equivariant cohomology of flag manifolds.”
  In *Perspectives and Developments in Mathematics*, edited by V. F. Payne, D. O. A. Ajayi, and H. P. Adeyemo. National Mathematical Centre, Abuja, and Department of Mathematics, University of Ibadan, 2015, pp. 37–54. ISBN 978-8141-26-9. [arXiv:1504.01091](https://arxiv.org/abs/1504.01091)
- Soojin Cho, Suyoung Choi, and Shizuo Kaji, “Geometric representations of finite groups on real toric spaces.”
  *Journal of the Korean Mathematical Society* **56** (2019), no. 5, 1265–1283. [DOI](https://doi.org/10.4134/JKMS.j180646) · [arXiv:1704.08591](https://arxiv.org/abs/1704.08591)
- Shizuo Kaji and Stephen Theriault, “Suspension splittings and self-maps of flag manifolds.”
  *Acta Mathematica Sinica, English Series* **35** (2019), no. 4, 445–462. [DOI](https://doi.org/10.1007/s10114-019-8051-z) · [arXiv:1802.01809](https://arxiv.org/abs/1802.01809)
- I. N. Bernstein, I. M. Gel'fand, and S. I. Gel'fand, “Schubert cells and cohomology of the spaces G/P.”
  *Russian Mathematical Surveys* **28** (1973), no. 3, 1–26. [DOI](https://doi.org/10.1070/RM1973v028n03ABEH001557)
- Sara C. Billey, “Kostant polynomials and the cohomology ring for G/B.”
  *Duke Mathematical Journal* **96** (1999), no. 1, 205–224. [DOI](https://doi.org/10.1215/S0012-7094-99-09606-0)
- Haibao Duan and Xuezhi Zhao, “Schubert presentation of the cohomology ring of flag manifolds G/T.”
  *LMS Journal of Computation and Mathematics* **18** (2015), no. 1, 489–506. [DOI](https://doi.org/10.1112/S1461157015000133) · [arXiv:0801.2444](https://arxiv.org/abs/0801.2444)
- Bertram Kostant and Shrawan Kumar, “T-equivariant K-theory of generalized flag varieties.”
  *Journal of Differential Geometry* **32** (1990), no. 2, 549–603. [DOI](https://doi.org/10.4310/jdg/1214445320)
- Robert Steinberg, “On a theorem of Pittie.”
  *Topology* **14** (1975), no. 2, 173–177. [DOI](https://doi.org/10.1016/0040-9383(75)90025-7)
- Hirosi Toda and Takashi Watanabe, “The integral cohomology rings of F₄/T and E₆/T.”
  *Journal of Mathematics of Kyoto University* **14** (1974), no. 2, 257–286. [DOI](https://doi.org/10.1215/kjm/1250523239)
- John R. Stembridge, `coxeter`/`weyl` and `posets` Maple packages, University of Michigan. [Software and documentation](https://websites.umich.edu/jrs/maple.html)

## Acknowledgments

Portions of the SageMath refactoring and the browser-based interactive demonstration were developed with AI coding assistance. Mathematical conventions and algebraic identities were verified against the repository's SageMath test suite (for `bgg_sage`) and standalone Node.js algebraic checks (for the browser demo).
