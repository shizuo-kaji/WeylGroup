from sage.all import SR

from bgg_sage import setup


def assert_zero(expr):
    assert bool(SR(expr).expand() == 0)


def test_type_a_schubert_expansion_and_x_product():
    ctx = setup("A2")
    ctx.schubert_polynomials()

    e1 = ctx.expr("e1")
    e2 = ctx.expr("e2")
    x12 = ctx.schubert_class((1, 2))
    x21 = ctx.schubert_class((2, 1))
    expected = x12 + x21

    assert ctx.reduw == [(), (1,), (2,), (2, 1), (1, 2), (1, 2, 1)]
    assert_zero(ctx.S[()] + 1)
    assert_zero(ctx.S[(1,)] - e1)
    assert_zero(ctx.S[(2,)] - (e1 + e2))
    assert_zero(ctx.expand_e_in_schubert_basis(e1 * (e1 + e2)) - expected)
    assert_zero(ctx.expand_schubert_expression(ctx.schubert_class((1,)) * ctx.schubert_class((2,))) - expected)
    assert_zero(ctx.multiply_schubert_classes(ctx.schubert_class((1,)) * ctx.schubert_class((2,))) - expected)


def test_gkm_billey_values_for_a2_simple_class():
    ctx = setup("A2")
    e1, e2, e3 = ctx.expr("e1"), ctx.expr("e2"), ctx.expr("e3")

    expected = [0, e1 - e2, 0, e1 - e3, e1 - e2, -e2 + e3]
    actual = ctx.gkm((1,))

    assert len(actual) == len(expected)
    for got, want in zip(actual, expected):
        assert_zero(got - want)


def test_cauchy_formula_matches_top_double_schubert_class():
    ctx = setup("A2")
    ctx.schubert_polynomials()

    assert_zero(ctx.cauchy_formula() - ctx.top_double_schubert())


def test_parabolic_reduced_words_and_relative_top_class():
    ctx = setup("A3", roots_set=(1, 3))
    e1, e2, e3, e4 = [ctx.expr(f"e{i}") for i in range(1, 5)]
    expected_top = (e1 - e3) * (e2 - e3) * (e1 - e4) * (e2 - e4) / 6

    assert len(ctx.reduw) == 6
    for w in ctx.reduw:
        assert not (ctx.descent(w) & {1, 3})
    assert_zero(ctx.top_class({1, 3}) - expected_top)

    ctx_p1 = setup("A3", roots_set=(1,))
    assert len(ctx_p1.reduw) == 12


def test_d4_top_uses_weyl_group_degrees_fallback():
    ctx = setup("D4")

    assert sorted(ctx.degrees()) == [2, 4, 4, 6]
    assert ctx.top_class() != 0


def test_chevalley_formula_matches_maple_translation_for_a2():
    ctx = setup("A2")

    assert_zero(ctx.chevalley_formula((), 1) - ctx.schubert_class((1,)))
    assert_zero(ctx.chevalley_formula((1,), 2) - ctx.schubert_class((1, 2)) - ctx.schubert_class((2, 1)))


def test_g2_bgg_w_recognizes_sums_before_monomials():
    ctx = setup("G2")
    ctx.schubert_polynomials()

    assert ctx._total_degree(ctx.expr("w1*(w1+w2)")) == 2
    assert_zero(ctx.S[()] - 1)
    assert_zero(ctx.S[(1,)] + ctx.expr("w1"))
    assert_zero(ctx.S[(2,)] + ctx.expr("w2"))
    for w, poly in ctx.S.items():
        assert ctx._total_degree(poly) == len(w)
