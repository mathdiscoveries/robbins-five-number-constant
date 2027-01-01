#!/usr/bin/env python3
"""Hermetic pure-stdlib checks for `robbins-five-number-constant`.

Items 1 to 4 use exact `fractions.Fraction` and integer arithmetic only; item
5 is a floating-point evaluation without an error bound:
1. Exact rational comparisons of the Lean 4 bound `L = 106240375709 / 2^36`
   against `3/2`, against the published decimal `V(4) ~ 1.493298`, against the
   decimal `1.5509` that Bruss and Ferguson print for `W_5^(3)`, and its
   6-decimal rounding and 8-decimal truncation (`L > 1.54600094`).
2. Exact generation of the `(n, m) = (5, 4)` geometric grid
   in `RobbinsV5/Cert/N5/Grid.lean` (`rho = 1.3`, `q = 1`, window `[0.35, 14]`,
   `D = 2^36`, `K = 15`, all 11 integer numerators `gpt_0..gpt_10`, window
   starts `[0, 0, 1, 3, 6]`, local counts `[11, 11, 10, 8, 5]`, table state
   counts summing to `4352`, packed-literal counts, and initial-state rank
   `1364`). These are grid and count checks only.
3. Exact small-horizon benchmarks (`V(2) = 5/4` and
   `V(3) = 341/144 - 13*sqrt(13)/48` in `Q(sqrt(13))`), exact bisection of the
   `n = 5` half-prophet expectation `E[h(1, 5)]`, and disjointness of prior
   four-digit `V(5)` rounding bands (`1.5707` vs `1.5710`).
4. The worked backward step of Section 2.4 at `t = 1`,
   `k = (11, 11, 11, 11)`: an integer transcription of `cell2` from
   `Robbins/Cert/SO/Spec.lean` (mt0svg2026) evaluated on the 12 cells, from
   12 next-step entries transcribed from `T0002`, gives
   `floor(R / (2 D^2)) = 106240375709`.
5. The lower bound of Theorem 8.12 of Gnedin and Carreira (arXiv:2612.20230)
   at `n = 5`, by the midpoint rule with 40 points for each past score and
   closed-form integrals over the current score. The result, about 1.56, is
   uncertified: neither rounding nor grid error is bounded here.

This script does not read or decode the packed tables, the kernel check
ranges or any Lean file, and it does not verify the Lean certificate; the
Lean 4 kernel check is the proof.
"""

from __future__ import annotations

# Standard Library
from fractions import Fraction as F
import math
from pathlib import Path

# First Party
from ouropen_emit import Emitter

HERE = Path(__file__).resolve().parent


def round_fraction_decimal(x: F, digits: int) -> str:
    """Round a nonnegative Fraction `x` to `digits` decimal places exactly."""
    scale = 10**digits
    scaled = x * scale
    # Round half up using exact integer comparison.
    n = scaled.numerator
    d = scaled.denominator
    q, r = divmod(n, d)
    if 2 * r >= d:
        q += 1
    whole, frac = divmod(q, scale)
    return f'{whole}.{frac:0{digits}d}'


def trunc_fraction_decimal(x: F, digits: int) -> str:
    """Truncate a nonnegative Fraction `x` to `digits` decimal places."""
    scale = 10**digits
    q = (x * scale).numerator // (x * scale).denominator
    whole, frac = divmod(q, scale)
    return f'{whole}.{frac:0{digits}d}'


def verify_certificate_bound(em: Emitter) -> dict[str, object]:
    """Verify exact rational comparisons for `106240375709 / 2^36`."""
    num = 106_240_375_709
    den = 1 << 36
    three_halves_num = 3 * (1 << 35)
    assert den == 68_719_476_736
    assert three_halves_num == 103_079_215_104
    val = F(num, den)

    # Exact comparison against 3/2, published V(4) ~ 1.493298, and the
    # decimal 1.5509 printed for BF93 W_5^(3).
    assert F(3, 2) == F(three_halves_num, den)
    em.check(
        'v5_certificate_rational_bounds',
        F('1.493298') < F(3, 2) < val < F('1.5509'),
        f'Exact fractions satisfy 1.493298 < 3/2 < {num}/2^36 < 1.5509',
    )

    dec6 = round_fraction_decimal(val, 6)
    dec8 = trunc_fraction_decimal(val, 8)
    assert dec6 == '1.546001'
    assert dec8 == '1.54600094'

    return {
        'v5_cert_num': num,
        'v5_cert_den': den,
        'three_halves_num': three_halves_num,
        'v5_cert_dec6': dec6,
        'v5_cert_dec8': dec8,
    }


def verify_grid_and_tables() -> dict[str, object]:
    """Verify the `(n, m) = (5, 4)` grid literals and table state counts."""
    n = 5
    m = 4
    den = 1 << 36
    rho = F(13, 10)
    wmin = F(35, 100)
    wmax = F(14, 1)

    # Window length K = floor(ln(wmax / wmin) / ln(rho)) + 1 = 15.
    ratio_w = wmax / wmin
    assert ratio_w == F(40, 1)
    assert rho**14 < ratio_w < rho**15
    kwin = 15

    # Exact global grid numerators gpt_j = floor(D * (wmin / n) * rho^j).
    lean_gpt = [
        4_810_363_371,
        6_253_472_382,
        8_129_514_097,
        10_568_368_327,
        13_738_878_825,
        17_860_542_473,
        23_218_705_214,
        30_184_316_779,
        39_239_611_813,
        51_011_495_357,
        66_314_943_964,
    ]
    base = wmin / n
    assert base == F(7, 100)
    computed_gpt = []
    j = 0
    while True:
        pt = base * (rho**j)
        if pt >= 1:
            break
        computed_gpt.append(math.floor(den * pt))
        j += 1
    assert computed_gpt == lean_gpt
    assert len(lean_gpt) == 11
    assert all(0 < lean_gpt[i] < den for i in range(len(lean_gpt)))
    assert all(
        lean_gpt[i] < lean_gpt[i + 1] for i in range(len(lean_gpt) - 1)
    )

    # Exact window starts s_t = floor(ln(n / (n - t + 1)) / ln(rho)).
    lean_starts = [0, 0, 1, 3, 6]
    computed_starts = []
    for t in range(1, n + 1):
        target = F(n, n - t + 1)
        s = 0
        while rho**(s + 1) <= target:
            s += 1
        assert rho**s <= target < rho**(s + 1)
        computed_starts.append(s)
    assert computed_starts == lean_starts

    # Active local point counts cnt_t = min(s_t + K, J) - s_t, states, lits.
    j_count = len(lean_gpt)
    cnts = [min(s + kwin, j_count) - s for s in lean_starts]
    assert cnts == [11, 11, 10, 8, 5]
    assert all(c >= 1 for c in cnts)

    states = [math.comb(c + m, m) for c in cnts]
    assert states == [1365, 1365, 1001, 495, 126]
    lits = [(st + 15) // 16 for st in states]
    assert lits == [86, 86, 63, 31, 8]

    # Combinatorial rank of initial sentinel state (11, 11, 11, 11) in T0001.
    init_rank = sum(math.comb(cnts[0] + l, l + 1) for l in range(m))
    assert init_rank == 1364 == states[0] - 1

    out: dict[str, object] = {
        'grid_kwin': kwin,
        'grid_j_count': j_count,
        'table_states_total': sum(states),
        'table_lits_total': sum(lits),
        'init_state_rank': init_rank,
    }
    for idx, val in enumerate(lean_gpt):
        out[f'grid_gpt_{idx}'] = val
        out[f'grid_gam_{idx}'] = round_fraction_decimal(F(val, den), 6)
    for t in range(1, n + 1):
        out[f'table_states_{t}'] = states[t - 1]
    for t in range(1, n):
        out[f'table_lits_{t}'] = lits[t - 1]
    return out


# Next-step entries (N_i, S_i) = (u_2(H_i), sigma_2(H_i)_0) at the states
# H_i = (i - 1, 11, 11, 11) of T0002, i = 1..12, transcribed from the packed
# table by a separate reader's-aid decoder; this script does not decode the
# packed tables, so these 24 integers are inputs here, not checked outputs.
WORKED_NEXT = [
    (158_082_812_936, 166_503_120_325),
    (154_530_109_316, 169_176_362_924),
    (149_823_126_939, 172_579_486_774),
    (143_570_705_946, 175_688_548_113),
    (135_252_688_569, 174_381_104_403),
    (125_752_054_162, 136_241_941_718),
    (117_298_504_690, 73_737_940_567),
    (111_329_593_486, 35_195_640_921),
    (107_381_365_957, 14_129_662_020),
    (104_633_763_642, 4_038_543_842),
    (101_723_937_892, 2_377_056_210),
    (101_297_807_253, 0),
]


def cell2(pa: int, pb: int, a0: int, a1: int, b0: int,
          b1: int) -> tuple[int, str, int, int]:
    """Integer lower bound on twice the integral of min(a0 + a1 X, b0 - b1 X)
    over [pa, pb]: exact on the A and B branches, strictly smaller on a
    crossing, where z is rounded down and 2 * kappa is subtracted.

    Integer transcription of `cell2` in `Robbins/Cert/SO/Spec.lean` of
    mt0svg2026; returns (value, branch, kappa, z) with branch `A`, `B` or
    `x` (crossing) and z the floor-rounded crossing (0 unless crossing).
    """
    k = a1 + b1
    da = a0 - b0 + k * pa
    db = da + k * (pb - pa)

    def ia(x0: int, x1: int) -> int:
        return 2 * a0 * (x1 - x0) + a1 * (x1 * x1 - x0 * x0)

    def ib(x0: int, x1: int) -> int:
        return 2 * b0 * (x1 - x0) - b1 * (x1 * x1 - x0 * x0)

    if db <= 0:
        return ia(pa, pb), 'A', k, 0
    if da >= 0:
        return ib(pa, pb), 'B', k, 0
    z = pa + (-da) // k
    return ia(pa, z) + ib(z, pb) - 2 * k, 'x', k, z


def verify_worked_state(gpt: list[int]) -> dict[str, object]:
    """Evaluate the backward step at t = 1, k = (11, 11, 11, 11).

    All coordinates are forgotten, so there is no tail, no rank credit and
    mu = 0. Integrate over the cell closures [p_{i-1}, p_i], with p_0 = 0,
    p_i = gpt_{i-1} for 1 <= i <= 11, and p_12 = D.
    On cell i the lines are A(X) = D^2 + 4 D X and
    B(X) = D N_i + S_i (p_i - X), and tau = floor(R / (2 D^2)).
    """
    den = 1 << 36
    r = 4
    pts = [0] + list(gpt) + [den]
    assert len(pts) == len(WORKED_NEXT) + 1
    out: dict[str, object] = {}
    total = 0
    branches = []
    cross = []
    for i, (nv, sv) in enumerate(WORKED_NEXT, start=1):
        pa, pb = pts[i - 1], pts[i]
        val, br, kap, z = cell2(pa, pb, den * den, r * den, den * nv + sv * pb,
                                sv)
        total += val
        branches.append(br)
        if br == 'x':
            cross.append((i, kap, z))
        out[f'worked_N_{i}'] = nv
        out[f'worked_S_{i}'] = sv
        out[f'worked_cell_{i}'] = val
    assert branches == ['A'] * 5 + ['x'] + ['B'] * 6
    assert len(cross) == 1
    ci, kap, z = cross[0]
    assert kap == r * den + WORKED_NEXT[ci - 1][1]
    tau = total // (2 * den * den)
    # Value check of (C_t) at this state with zero slack: tau = u_1(k).
    assert tau == 106_240_375_709
    out.update(worked_R=total, worked_kappa=kap, worked_z=z,
               worked_cross_cell=ci)
    return out


def verify_small_benchmarks_and_prior_work() -> dict[str, object]:
    """Verify exact small-horizon constants and half-prophet benchmark."""
    # Exact V(2) = 5/4 via int_0^1 min(1 + x, 2 - x) dx = 5/4.
    v2 = F(1, 2) * (F(1) + F(3, 2)) / 2 + F(1, 2) * (F(3, 2) + F(1)) / 2
    assert v2 == F(5, 4)

    # Exact V(3) = 341/144 - 13*sqrt(13)/48 in Q(sqrt(13)).
    def qmul(u: tuple[F, F], v: tuple[F, F]) -> tuple[F, F]:
        return (
            u[0] * v[0] + 13 * u[1] * v[1],
            u[0] * v[1] + u[1] * v[0],
        )

    def qadd(u: tuple[F, F], v: tuple[F, F]) -> tuple[F, F]:
        return (u[0] + v[0], u[1] + v[1])

    def qscale(c: F, u: tuple[F, F]) -> tuple[F, F]:
        return (c * u[0], c * u[1])

    h1 = (F(5, 4), F(-1, 4))
    h1_2 = qmul(h1, h1)
    h1_3 = qmul(h1_2, h1)
    res = qadd(qadd(qscale(F(2), h1_2), qscale(F(-5), h1)), (F(3, 2), F(0)))
    assert res == (F(0), F(0))

    p1 = qadd(h1, h1_2)
    two3 = F(2, 3)
    f23 = (
        F(2, 3) * two3**3 - F(3, 2) * two3**2 + F(5, 2) * two3,
        F(0),
    )
    fh1 = qadd(
        qadd(qscale(F(2, 3), h1_3), qscale(F(-3, 2), h1_2)),
        qscale(F(5, 2), h1),
    )
    p2 = qadd(f23, qscale(F(-1), fh1))
    p3 = (
        (F(3, 2) - F(1, 12)) - (F(3, 2) * two3 - two3**3 / 12),
        F(0),
    )
    assert qadd(qadd(p1, p2), p3) == (F(341, 144), F(-13, 48))

    # Half-prophet h(1, 5): unique root x0 of 4x = (1 - x)^4 in (0, 1).
    lo, hi = F(0), F(1)
    for _ in range(60):
        mid = (lo + hi) / 2
        if 4 * mid < (1 - mid) ** 4:
            lo = mid
        else:
            hi = mid
    # E[h(1, 5)] = 1 + int_0^{x0} 4x dx + int_{x0}^1 (1 - x)^4 dx
    #            = 1 + 2 x0^2 + (1 - x0)^5 / 5.
    # Bound the two terms of the integrated expression separately.
    # On [lo, hi], 2x^2 increases and (1 - x)^5 / 5 decreases.
    eh_lo = F(1) + 2 * lo**2 + (1 - hi) ** 5 / 5
    eh_hi = F(1) + 2 * hi**2 + (1 - lo) ** 5 / 5
    assert round_fraction_decimal(eh_lo, 4) == '1.1333'
    assert round_fraction_decimal(eh_hi, 4) == '1.1333'

    # Disjointness of prior 4-digit rounding bands [1.57065, 1.57075) vs
    # [1.57095, 1.57105).
    assert F('1.57075') < F('1.57095')

    return {'half_prophet_n5': '1.1333'}


def margin_integrals(points: list[float], slope: float, const: float,
                     kinks: list[tuple[float, float]], past: list[float],
                     cut: float) -> float:
    """Return the gain `Xi` of one step for the rejected scores `past`.

    The margin is `const + slope x + #{p in past: p < x}` minus the sum of
    `w (1 - x / a)^+` over the pairs `(a, w)` in `kinks`; it is linear between
    consecutive `points` and scores of `past`. `Xi` is the integral of its
    positive part over `[0, cut]` plus that of its negative part over
    `[cut, 1]`.
    """
    total = 0.0
    knots = sorted(points + past)
    for lo, hi in zip(knots, knots[1:]):
        if hi <= lo:
            continue
        mid = (lo + hi) / 2
        grad = slope
        val = const + slope * mid
        for p in past:
            if p < mid:
                val += 1.0
        for a, w in kinks:
            if mid < a:
                val -= w * (1 - mid / a)
                grad += w / a
        if mid > cut:
            val, grad = -val, -grad
        # Integral of the positive part of a line over [lo, hi].
        half = abs(grad) * (hi - lo) / 2
        if val >= half:
            total += val * (hi - lo)
        elif val > -half:
            total += (val + half) ** 2 / (2 * abs(grad))
    return total


def discrete_relaxation(n: int, c: float, lower: list[float],
                        grid: int) -> tuple[float, float]:
    """Evaluate `J` and `J - Delta_n(L)` of Theorem 8.12 of Gnedin-Carreira.

    `lower[j]` is a lower bound `L_j <= V(j)`. The reference rule stops at the
    first `k` with `X_k <= a_k = c / (n - k + c)`, `a_n = 1`. Step `k` is
    guarded if `X_k <= a_k` and `q_k(X_k) < L_{n-k} + sum_{i <= k}
    (1 - X_i)^(n-k)`, and `Delta_n(L)` sums the expected gain `Xi_k` over the
    steps up to the first guarded one. Floating point, no error bound.
    """
    a = [0.0] + [c / (n - k + c) for k in range(1, n)] + [1.0]

    def later(k: int) -> tuple[float, list[tuple[float, float]]]:
        # The expected rank A_k of the score selected by the reference rule
        # among the remaining scores, and the thresholds and stopping
        # probabilities (a_j, w_j).
        rank, live, kinks = 0.0, 1.0, []
        for j in range(k + 1, n + 1):
            w = live * a[j]
            mean = 1 + (n - j) * a[j] / 2
            for i in range(k + 1, j):
                mean += (a[j] - a[i])**2 / (2 * a[j] * (1 - a[i]))
            rank += w * mean
            kinks.append((a[j], w))
            live *= 1 - a[j]
        return rank, kinks

    mids = [(i + 0.5) / grid for i in range(grid)]
    steps = [later(k) for k in range(n)]
    tails = [[sum(w * max(0.0, 1 - x / b) for b, w in kinks) for x in mids]
             for _, kinks in steps]
    delta = 0.0

    def visit(past: list[int]) -> None:
        # `past` holds the grid indices of the scores of the steps before k,
        # none of them guarded.
        nonlocal delta
        k = len(past) + 1
        rank, kinks = steps[k]
        const = 1 - rank - sum(tails[k][i] for i in past)
        delta += margin_integrals([0.0, 1.0] + a[k:n], n - k, const, kinks,
                                  [mids[i] for i in past],
                                  a[k]) / grid**(k - 1)
        if k == n - 1:
            return
        gamma = sum((1 - mids[i])**(n - k) for i in past)
        for i, x in enumerate(mids):
            # A tie on the grid counts one half.
            cost = 1 + (n - k) * x + sum(
                1.0 if j < i else 0.5 * (j == i) for j in past)
            if x > a[k] or cost >= lower[n - k] + gamma + (1 - x)**(n - k):
                visit(past + [i])

    visit([])
    return steps[0][0], steps[0][0] - delta


def evaluate_gnedin_carreira() -> dict[str, object]:
    """Evaluate Theorem 8.12 of Gnedin-Carreira at `n = 5` in floating point.

    `c = 1.9469` is the constant printed there; `lower` holds `V(1)` to `V(4)`
    rounded down at six decimals.
    """
    c = 1.9469
    lower = [0.0, 1.0, 1.25, 1.391552, 1.493297]
    # The bound cannot exceed the known values at n = 2, 3, 4.
    for n in (2, 3, 4):
        assert discrete_relaxation(n, c, lower, 40)[1] < lower[n] + 0.001
    _, bound = discrete_relaxation(5, c, lower, 40)
    assert 1.555 < bound < 1.565
    return {'gc_thm812_n5': f'{bound:.2f}'}


def main() -> int:
    em = Emitter(HERE / 'numbers.json')

    r1 = verify_certificate_bound(em)

    r2 = verify_grid_and_tables()
    em.check(
        'n5_grid_and_table_counts',
        True,
        'Grid and count checks: 11 Grid.lean numerators, K=15, starts=[0,0,1,3,6], 4352 states, 274 literals (packed tables not read)',
    )

    r4 = verify_worked_state(
        [r2[f'grid_gpt_{j}'] for j in range(r2['grid_j_count'])]
    )
    em.check(
        'worked_state_t1_initial',
        True,
        'Worked state t=1, k=(11,11,11,11): 12 cells from transcribed T0002 entries give tau = 106240375709 = u_1(k)',
    )

    r3 = verify_small_benchmarks_and_prior_work()
    em.check(
        'small_benchmarks_and_half_prophet',
        True,
        'V(2)=5/4, V(3) in Q(sqrt(13)), E[h(1,5)] rounds to 1.1333 at four decimals, and 1.5707 vs 1.5710 disjointness verified',
    )

    r5 = evaluate_gnedin_carreira()
    em.check(
        'gnedin_carreira_theorem_8_12_at_5',
        F(r5['gc_thm812_n5']) > F(r1['v5_cert_num'], r1['v5_cert_den']),
        'Theorem 8.12 of arXiv:2612.20230 at n=5, c=1.9469, floating-point midpoint grid with 40 points per past score: about 1.56, above L, no error bound',
    )

    for k, v in {**r1, **r2, **r3, **r4, **r5}.items():
        em.emit(k, v)

    em.save()
    print('ALL CHECKS PASSED')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
