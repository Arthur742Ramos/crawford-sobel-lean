"""Numerical check: critical bias of N-cell CS equilibria under prior f_e = 1 + e g.

Centroid y(p,q) is the genuine Bayesian posterior mean on [p,q] (degenerate cell -> point).
Critical configuration: a_0=a_1=0, indifference y_i + y_{i+1} = 2 a_i + 2 b at a_1..a_{N-1}, a_N = 1.
"""
import mpmath as mp
mp.mp.dps = 40

def make(g, e):
    f = lambda t: 1 + e * g(t)
    def y(p, q):
        if q - p < mp.mpf('1e-30'):
            return p
        # unit-parameter representation
        num = mp.quad(lambda s: (p + s*(q-p)) * f(p + s*(q-p)), [0, 1])
        den = mp.quad(lambda s: f(p + s*(q-p)), [0, 1])
        return num / den
    return y

def shoot(y, b, N):
    a = [mp.mpf(0), mp.mpf(0)]
    for i in range(1, N):
        target = 2*a[i] + 2*b - y(a[i-1], a[i])
        # solve y(a_i, q) = target for q >= a_i ; y increasing in q
        lo, hi = a[i], a[i] + 1
        if y(a[i], mp.mpf(3)) < target:  # beyond
            return mp.mpf(10)
        hi = mp.mpf(3)
        q = mp.findroot(lambda q: y(a[i], q) - target, (lo, hi), solver='anderson')
        a.append(q)
    return a[N]

def crit(g, e, N):
    y = make(g, e)
    b0 = mp.mpf(1)/(2*N*(N-1))
    lo,hi=b0*mp.mpf('0.3'),b0*2
    for _ in range(90):
        mid=(lo+hi)/2
        if shoot(y,mid,N)<1: lo=mid
        else: hi=mid
    return (lo+hi)/2

def formula(g, N):
    b0 = mp.mpf(1)/(2*N*(N-1))
    w = [4*b0*(i-1) for i in range(1, N+1)]
    a = [mp.mpf(0)]
    for wi in w: a.append(a[-1]+wi)
    D = []
    for i in range(N):
        if w[i] == 0: D.append(mp.mpf(0)); continue
        m = (a[i]+a[i+1])/2
        D.append(mp.quad(lambda t: (t-m)*g(t), [a[i], a[i+1]])/w[i])
    return sum((N-i)*(D[i-1]+D[i]) for i in range(1, N)) / (N*(N-1))

if __name__ == '__main__':
    tests = {
        'linear 2t-1': lambda t: 2*t-1,
        'cos 2pi t': lambda t: mp.cos(2*mp.pi*t),
        'sin pi t - 2/pi': lambda t: mp.sin(mp.pi*t) - 2/mp.pi,
        't^3 - 1/4': lambda t: t**3 - mp.mpf(1)/4,
    }
    for N in [2, 3, 4, 5]:
        for name, g in tests.items():
            h = mp.mpf('1e-6')
            d = (crit(g, h, N) - crit(g, -h, N)) / (2*h)
            print(N, name, mp.nstr(d, 12), mp.nstr(formula(g, N), 12))
    # linear tilt exact slope 8 b0^2 S_N / (3 N (N-1))
    for N in [2,3,4,5]:
        b0 = mp.mpf(1)/(2*N*(N-1))
        S = sum((N-k)*((k-1)**2 + k**2) for k in range(1, N))
        print('lin slope', N, S, mp.nstr(8*b0**2*S/(3*N*(N-1)), 12))
