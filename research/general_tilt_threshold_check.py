"""Independent checks for the general-tilt threshold derivative (research/GENERAL_TILT_THRESHOLD.md).

Prior density f_eps = 1 + eps*h on [0,1], int h = 0.  Not machine-checked; a cross-check only.

Part A (exact, sympy): the candidate
    B'(0) = sum_{j=1}^{N-1} (N-j)(d_j + d_{j+1}) / (N(N-1)),
    d_j = uniform within-cell covariance of (theta, h) on [x_{j-1}, x_j],
    x_i = i(i-1)/(N(N-1)),  d_1 = 0,
is evaluated exactly; for h = 2t-1 it is compared with (N^2-N+1)/(9N^2(N-1)^2), and for
N = 3, h = +-(6t^2-6t+1) with -+1/162.

Part B (numerics, mpmath, a method different from the existing shooting script): for each
eps the N-1 indifference equations with x_1 = 0 (cell 1 collapsed) are solved by
multidimensional Newton in (x_2..x_{N-1}, b) using the unit-parametrised centroid; a central
difference in eps is compared with Part A.  It also checks, at eps = +-1e-3, that solutions with
x_1 > 0 have strictly smaller b (the branch decreases in x_1), and that a forward shooting
bisection (all equilibria with the first cell of length x_1 -> 0) agrees with the Newton value.
"""
import sympy as sp
import mpmath as mp

t = sp.symbols('t')


def candidate_exact(h, N):
    x = [sp.Rational(i * (i - 1), N * (N - 1)) for i in range(N + 1)]
    d = {}
    for j in range(1, N + 1):
        p, q = x[j - 1], x[j]
        if p == q:
            d[j] = sp.Integer(0)
            continue
        w = q - p
        mean_t = (p + q) / 2
        d[j] = sp.simplify(sp.integrate((t - mean_t) * h, (t, p, q)) / w)
    return sp.nsimplify(sum((N - j) * (d[j] + d[j + 1]) for j in range(1, N)) / (N * (N - 1))), d


def part_a():
    print('Part A (exact)')
    for N in range(2, 9):
        val, _ = candidate_exact(2 * t - 1, N)
        target = sp.Rational(N * N - N + 1, 9 * N * N * (N - 1) ** 2)
        assert sp.simplify(val - target) == 0, (N, val, target)
        print(f'  linear tilt N={N}: {val} == (N^2-N+1)/(9N^2(N-1)^2)')
    # equivalent kernel form: sum_{j=2}^N (2N - 2j + 1) d_j / (N(N-1))
    for N in range(2, 9):
        for hh in (2 * t - 1, 6 * t ** 2 - 6 * t + 1, t ** 3 - sp.Rational(1, 4)):
            val, d = candidate_exact(hh, N)
            alt = sum((2 * N - 2 * j + 1) * d[j] for j in range(2, N + 1)) / (N * (N - 1))
            assert sp.simplify(val - alt) == 0
    print('  kernel form sum_{j>=2} (2N-2j+1) d_j / (N(N-1)) agrees (N = 2..8)')
    # N = 3, quadratic h = a t^2 + b t + c: (19 a + 21 b) / 1944 (also proved in Lean)
    a_, b_, c_ = sp.symbols('a b c')
    val, _ = candidate_exact(a_ * t ** 2 + b_ * t + c_, 3)
    assert sp.simplify(val - (19 * a_ + 21 * b_) / 1944) == 0
    print('  N=3 quadratic: B\'(0) = (19a + 21b)/1944')
    h2 = 6 * t ** 2 - 6 * t + 1
    assert sp.integrate(h2, (t, 0, 1)) == 0
    assert sp.integrate(t * h2, (t, 0, 1)) == 0  # prior mean unchanged: 1/2 for every eps
    for sign in (1, -1):
        val, d = candidate_exact(sign * h2, 3)
        print(f'  N=3, h={sign:+d}*(6t^2-6t+1): d = {[d[j] for j in (1, 2, 3)]}, B\'(0) = {val}')
        assert val == sp.Rational(-sign, 162)
    # N = 3, h = +-(20t^3 - 30t^2 + 12t - 1): same mean AND variance as uniform, slopes +-1/54
    h3 = 20 * t ** 3 - 30 * t ** 2 + 12 * t - 1
    for k in range(3):
        assert sp.integrate(t ** k * h3, (t, 0, 1)) == 0  # mass, mean, variance unchanged
    for sign in (1, -1):
        val, d = candidate_exact(sign * h3, 3)
        print(f'  N=3, h={sign:+d}*(20t^3-30t^2+12t-1): d = {[d[j] for j in (1, 2, 3)]}, B\'(0) = {val}')
        assert val == sp.Rational(sign, 54)
        assert [d[j] for j in (1, 2, 3)] == [0, sp.Rational(sign, 27), 0]


def make_centroid(h, eps):
    f = lambda s: 1 + eps * h(s)

    def Y(p, q):
        num = mp.quad(lambda u: (p + u * (q - p)) * f(p + u * (q - p)), [0, 1])
        den = mp.quad(lambda u: f(p + u * (q - p)), [0, 1])
        return num / den
    return Y


def branch(h, eps, N, x1, guess):
    """Solve the N-1 indifference equations for (x_2..x_{N-1}, b) with x_0=0, x_1 fixed, x_N=1."""
    Y = make_centroid(h, eps)

    def G(*z):
        a = [mp.mpf(0), mp.mpf(x1)] + list(z[:-1]) + [mp.mpf(1)]
        b = z[-1]
        return [Y(a[i - 1], a[i]) + Y(a[i], a[i + 1]) - 2 * a[i] - 2 * b for i in range(1, N)]
    sol = mp.findroot(G, guess)
    return list(sol) if isinstance(sol, mp.matrix) else [sol]


def uniform_guess(N):
    return [mp.mpf(i * (i - 1)) / (N * (N - 1)) for i in range(2, N)] + [mp.mpf(1) / (2 * N * (N - 1))]


def shoot_sup(h, eps, N):
    """Independent route: forward shooting from x_1 = 0+ and bisection on b (cf. existing script)."""
    Y = make_centroid(h, eps)

    def end(b):
        a = [mp.mpf(0), mp.mpf(0)]
        for i in range(1, N):
            target = 2 * a[i] + 2 * b - (Y(a[i - 1], a[i]) if a[i] > a[i - 1] else a[i])
            if Y(a[i], mp.mpf(1)) < target:
                return mp.mpf(2)
            a.append(mp.findroot(lambda q: Y(a[i], q) - target, (a[i] + mp.mpf('1e-30'), mp.mpf(1)),
                                 solver='anderson'))
        return a[N]
    b0 = mp.mpf(1) / (2 * N * (N - 1))
    lo, hi = b0 / 2, 2 * b0
    for _ in range(80):
        mid = (lo + hi) / 2
        if end(mid) < 1:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def part_b():
    mp.mp.dps = 30
    print('Part B (numerics)')
    tests = {
        '2t-1': (2 * t - 1, lambda s: 2 * s - 1),
        '6t^2-6t+1': (6 * t ** 2 - 6 * t + 1, lambda s: 6 * s ** 2 - 6 * s + 1),
        '-(6t^2-6t+1)': (-(6 * t ** 2 - 6 * t + 1), lambda s: -(6 * s ** 2 - 6 * s + 1)),
        'P3': (20 * t ** 3 - 30 * t ** 2 + 12 * t - 1,
               lambda s: 20 * s ** 3 - 30 * s ** 2 + 12 * s - 1),
        '-P3': (-(20 * t ** 3 - 30 * t ** 2 + 12 * t - 1),
                lambda s: -(20 * s ** 3 - 30 * s ** 2 + 12 * s - 1)),
        'cos 2pi t': (sp.cos(2 * sp.pi * t), lambda s: mp.cos(2 * mp.pi * s)),
        't^3-1/4': (t ** 3 - sp.Rational(1, 4), lambda s: s ** 3 - mp.mpf(1) / 4),
    }
    hstep = mp.mpf('1e-6')
    for N in (2, 3, 4):
        for name, (hs, hm) in tests.items():
            exact, _ = candidate_exact(hs, N)
            g = uniform_guess(N)
            bp = branch(hm, hstep, N, 0, g)[-1]
            bm = branch(hm, -hstep, N, 0, g)[-1]
            fd = (bp - bm) / (2 * hstep)
            err = abs(fd - mp.mpf(sp.N(exact, 30)))
            print(f'  N={N} h={name:14s} newton-FD={mp.nstr(fd, 14):>20s} exact={str(exact):>28s} '
                  f'|diff|={mp.nstr(err, 3)}')
            assert err < mp.mpf('1e-8')
    # branch decreasing in x_1, and shooting supremum equals the x_1 = 0 branch value
    for N in (2, 3, 4):
        for name in ('6t^2-6t+1', '-(6t^2-6t+1)', 'cos 2pi t', 'P3', '-P3'):
            hm = tests[name][1]
            for eps in (mp.mpf('1e-3'), mp.mpf('-1e-3')):
                g = uniform_guess(N)
                B = branch(hm, eps, N, 0, g)[-1]
                prev = B
                for x1 in ('1e-4', '1e-3', '1e-2'):
                    bx = branch(hm, eps, N, mp.mpf(x1), g)[-1]
                    assert bx < prev, (N, name, eps, x1)
                    prev = bx
                S = shoot_sup(hm, eps, N)
                assert abs(S - B) < mp.mpf('1e-15'), (N, name, eps, S, B)
            print(f'  N={N} h={name:14s}: b decreasing in x_1; shooting sup == branch value at eps=+-1e-3')


if __name__ == '__main__':
    part_a()
    part_b()
    print('all checks passed')
