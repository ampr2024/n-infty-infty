#!/usr/bin/env python3
r"""Certified verification of Proposition E.6 [prop:cert] for 10 <= n <= 14:
the lists that give the rotation conditions (R1)_k and (R2)_k of Appendix E.

Paper: K. Gongopadhyay and A. Pratoussevitch, Schwartz's conjecture for
(n, infinity, infinity) complex hyperbolic triangle groups.  Numbers such as
"Lemma E.5" refer to the current version of the paper; the LaTeX label is
given in brackets, e.g. [lem:reduce].  The conditions (R1)_k and (R2)_k were
called (W2)_k and (W3)_k in earlier versions of the paper; the file names
cert_W2W3.py and certificates_W2W3.json keep the old names.

Statement checked.  For 10 <= n <= 14, every admissible pair (eps, t), where
eps = +1 or -1 is the sign in front of the root in (24) [eq:eta], and every
2 <= j <= n-2, the lists of Table 10 [tab:lists]
        (R1):  PhiJ, -Phi_j, Phi_{j+1}          (R2):  PhiJ, D_j
are certified with respect to H = diag(1,1,-1): there are rationals mu_i >= 0
with H - sum_i mu_i Q_i positive definite (Definition E.3 [def:cert],
Lemma E.4 [lem:slemma]).  By Lemma E.5 [lem:reduce], this gives (R1)_k and
(R2)_k for every 2 <= k <= n-2.
The matrices are those of (28) [eq:AB], (44) [eq:FG] and Lemma 10.1
[lem:Npm], with t as parameter, eta from (24) [eq:eta] with the sign eps in
front of the root, and delta, sin(theta) from (25) [eq:delta].

Two modes.
  search   For each n and eps, bisect t in [1/4, 1].  A box is discarded if
           admissibility provably fails on all of it.  Otherwise, for each list
           not yet certified on an ancestor box, multipliers are found
           numerically (floating point, at the midpoint) and rounded to
           rationals; the candidate is then checked on the whole box in exact
           interval arithmetic.  Lists that fail are retried on the halves.
           Writes the certificates to a JSON file.
  check    Reads the JSON file and redoes every verification in exact rational
           interval arithmetic.  No floating-point number is used.  It checks
           that the terminal boxes tile [1/4, 1], that every discarded box is
           provably non-admissible, and that for every terminal box and every
           list there is a certificate on a box containing it.
The proof is the check mode; how the multipliers were found plays no role.
Every verification in the check mode is an explicit test that raises
CheckFailed, not an assert statement, so it is also done under python3 -O.

Arithmetic.  Intervals with rational endpoints, rounded outwards to multiples
of 2**-K.  Square roots by integer square roots.  pi from
3.14159265358979 < pi < 3.14159265358980; sin and cos of pi/n from alternating
Taylor bounds.  Complex numbers are pairs of real intervals.  A matrix with
interval entries is shown positive definite for every matrix in the box by
its leading principal minors M11 > 0, M11 M22 - |M12|^2 > 0, det M > 0.

Usage:
  python3 cert_W2W3.py search [--n 10 11 12 13 14] [--out certificates_W2W3.json]
  python3 cert_W2W3.py check  [--n ...]           [--inp certificates_W2W3.json]
"""
import argparse
import json
import math
import sys
import time
from fractions import Fraction as F
from math import isqrt, floor, ceil

K = 96
SCALE = 1 << K


def rd(q):
    return F(floor(q * SCALE), SCALE)


def ru(q):
    return F(ceil(q * SCALE), SCALE)


# ----------------------------------------------------------- real intervals --
class I:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        self.lo = F(lo)
        self.hi = self.lo if hi is None else F(hi)
        if self.lo > self.hi:
            raise ValueError("empty interval")

    @staticmethod
    def c(x):
        if isinstance(x, I):
            return x
        if isinstance(x, CI):
            return None
        return I(x)

    def __add__(a, b):
        b = I.c(b)
        if b is None:
            return NotImplemented
        return I(rd(a.lo + b.lo), ru(a.hi + b.hi))
    __radd__ = __add__

    def __neg__(a):
        return I(-a.hi, -a.lo)

    def __sub__(a, b):
        b = I.c(b)
        if b is None:
            return NotImplemented
        return a + (-b)

    def __rsub__(a, b):
        return I.c(b) - a

    def __mul__(a, b):
        b = I.c(b)
        if b is None:
            return NotImplemented
        p = (a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi)
        return I(rd(min(p)), ru(max(p)))
    __rmul__ = __mul__

    def __truediv__(a, b):
        b = I.c(b)
        if b.lo <= 0 <= b.hi:
            raise ZeroDivisionError("interval division by an interval containing 0")
        return a * I(rd(1 / b.hi), ru(1 / b.lo))

    def __rtruediv__(a, b):
        return I.c(b) / a

    def __pow__(a, k):
        r = I(1)
        for _ in range(k):
            r = r * a
        return r

    def sq(a):
        if a.lo >= 0:
            return I(rd(a.lo * a.lo), ru(a.hi * a.hi))
        if a.hi <= 0:
            return I(rd(a.hi * a.hi), ru(a.lo * a.lo))
        return I(0, ru(max(a.lo * a.lo, a.hi * a.hi)))

    def meet(a, lo=None, hi=None):
        """Intersection with [lo, hi]; None if empty."""
        l = a.lo if lo is None else max(a.lo, F(lo))
        h = a.hi if hi is None else min(a.hi, F(hi))
        return None if l > h else I(l, h)


def isqrt_down(q):
    return F(isqrt(floor(q * SCALE * SCALE)), SCALE)


def isqrt_up(q):
    return F(isqrt(ceil(q * SCALE * SCALE)) + 1, SCALE)


def sqrt_I(a):
    """Enclosure of sqrt on a; the caller guarantees that the true value is >= 0,
    so a negative lower end is clamped to 0."""
    lo = max(a.lo, F(0))
    if a.hi < 0:
        raise ValueError("sqrt of a negative interval")
    return I(isqrt_down(lo), isqrt_up(a.hi))


# -------------------------------------------------------- complex intervals --
class CI:
    __slots__ = ("re", "im")

    def __init__(self, re, im=None):
        self.re = I.c(re)
        self.im = I(0) if im is None else I.c(im)

    @staticmethod
    def c(x):
        return x if isinstance(x, CI) else CI(x)

    def __add__(a, b):
        b = CI.c(b); return CI(a.re + b.re, a.im + b.im)
    __radd__ = __add__

    def __neg__(a):
        return CI(-a.re, -a.im)

    def __sub__(a, b):
        b = CI.c(b); return CI(a.re - b.re, a.im - b.im)

    def __rsub__(a, b):
        return CI.c(b) - a

    def __mul__(a, b):
        b = CI.c(b)
        return CI(a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re)
    __rmul__ = __mul__

    def conjugate(a):
        return CI(a.re, -a.im)

    def abs2(a):
        return a.re.sq() + a.im.sq()


# ------------------------------------------------------------------ backends --
PI = I(F("3.14159265358979"), F("3.14159265358980"))


def sin_cos_pi_over(n):
    x = PI / n                       # 0 < x < 1: Taylor series alternate
    l, h = x.lo, x.hi
    s = I(rd(l - l**3 / 6 + l**5 / 120 - l**7 / 5040 + l**9 / 362880 - l**11 / 39916800),
          ru(h - h**3 / 6 + h**5 / 120 - h**7 / 5040 + h**9 / 362880))
    c = I(rd(1 - h**2 / 2 + h**4 / 24 - h**6 / 720 + h**8 / 40320 - h**10 / 3628800),
          ru(1 - l**2 / 2 + l**4 / 24 - l**6 / 720 + l**8 / 40320))
    return s, c


class IntervalOps:
    exact = True

    def __init__(self, n):
        self.s, self.c = sin_cos_pi_over(n)
        self.eia = CI(self.c, self.s)
        self.sqrt = sqrt_I
        self.C = CI

    @staticmethod
    def conj(z):
        return z.conjugate() if isinstance(z, CI) else z


class FloatOps:
    """Used only to search for multipliers.  Mirrors the intersections of the
    interval backend by clamping."""
    exact = False

    def __init__(self, n):
        a = math.pi / n
        self.s, self.c = math.sin(a), math.cos(a)
        self.eia = complex(math.cos(a), math.sin(a))
        self.sqrt = lambda x: math.sqrt(max(x, 0.0))
        self.C = complex

    @staticmethod
    def conj(z):
        return z.conjugate()


DISCARD, BISECT = "discard", "bisect"


def params(n, eps, t, ops):
    """Admissibility test and the vectors a_re, a_im, the numbers eta, r, N+-.
    Interval backend: returns DISCARD if (eps, t) is non-admissible for every t
    in the box; BISECT if a denominator cannot be shown positive; otherwise the
    enclosures, intersected with the admissibility conditions (which keeps every
    admissible parameter)."""
    s, c = ops.s, ops.c
    S = s * s
    m = 3 - 4 * S
    rad = 16 * (t * t - S) * (t**4 + (3 - S) * t * t + S)
    if ops.exact:
        if rad.hi < 0:
            return DISCARD, "radicand < 0"
    eta = t * (4 * t * t + m + 3) + eps * ops.sqrt(rad)
    if ops.exact:
        eta = eta.meet(2, None)
        if eta is None:
            return DISCARD, "eta < 2"
    else:
        eta = max(eta, 2.0)
    delta = (4 * S - 2 * t * t + eta * t) / 8
    if ops.exact:
        delta = delta.meet(S.lo, F(1, 8))
        if delta is None:
            return DISCARD, "delta > 1/8 or delta < S"
    else:
        delta = min(max(delta, S), 0.125)
    X = 2 * delta - delta * delta - S
    if ops.exact and X.hi < 0:
        return DISCARD, "2delta - delta^2 - S < 0"
    sin_th = ops.sqrt(X) / c
    if ops.exact:
        sin_th = sin_th.meet(0, F(1, 3))
        if sin_th is None:
            return DISCARD, "sin(theta) > 1/3"
    else:
        sin_th = min(sin_th, 1 / 3)
    r = ops.sqrt(2 * delta / S - 1)
    Np = ops.sqrt((delta + s * sin_th) / S)
    Nm = ops.sqrt((delta - s * sin_th) / S)
    y = ops.sqrt(1 - t * t)
    E0 = eta - 2 * t * (1 - 2 * S)
    E1 = 4 * c * y
    Dp, Dm = E0 + s * E1, E0 - s * E1
    if ops.exact and (Dp.lo <= 0 or Dm.lo <= 0 or r.lo <= 0):
        return BISECT, "denominator"
    ceta0 = c * (eta - 2 * t)                      # c eta_0, with eta_0 = eta - 2t
    a = [Np / r * (ceta0 + 2 * s * y) / Dp, Nm / r * (ceta0 - 2 * s * y) / Dm, -1]
    b = [Np / r * s / Dp, -(Nm / r * s / Dm), 0]
    return "ok", dict(a=a, b=b, eta=eta, r=r, Np=Np, Nm=Nm)


def matrices(n, eps, t, ops):
    """The matrices H, PhiJ, Phi_j (all j), D_j (all j) as 3x3 nested lists."""
    st, p = params(n, eps, t, ops)
    if st != "ok":
        return st, p
    a, b, eta, r, Np, Nm = p["a"], p["b"], p["eta"], p["r"], p["Np"], p["Nm"]
    C, conj = ops.C, ops.conj
    zero = 0 * a[0]
    Phi = [[C(zero, a[k] * b[l] - b[k] * a[l]) for l in range(3)] for k in range(3)]
    e2 = ops.eia * ops.eia                                   # e^{2 i alpha}
    pw = {0: C(1 + zero, zero)}
    for j in range(1, n + 1):
        pw[j] = pw[j - 1] * e2
        pw[-j] = conj(pw[j])
    d = lambda k, j: (pw[j], pw[-j], pw[0])[k]               # k-th eigenvalue of R^j
    inner = [[(eta * eta - 2) * Phi[k][l]
              - C(eta * a[k] * a[l] + eta * (eta * eta - 4) * b[k] * b[l], zero)
              for l in range(3)] for k in range(3)]
    PhiJ = [[(conj(d(k, 1)) * inner[k][l] * d(l, 1)) * F(1, 2) for l in range(3)] for k in range(3)]
    eia, emia = ops.eia, conj(ops.eia)
    dvec = [2 * r * Np * emia, 2 * r * Nm * eia, C(-1 - 2 * r * r, zero)]   # the vector d of (44)
    P = [C(zero, zero), C(zero, zero), C(1 + zero, zero)]
    D = [[P[k] * conj(P[l]) - dvec[k] * conj(dvec[l]) for l in range(3)] for k in range(3)]

    def Phi_j(j):
        return [[conj(d(k, j)) * Phi[k][l] * d(l, j) for l in range(3)] for k in range(3)]

    def D_j(j):
        return [[conj(d(k, -j)) * D[k][l] * d(l, -j) for l in range(3)] for k in range(3)]
    return "ok", dict(PhiJ=PhiJ, Phi_j=Phi_j, D_j=D_j)


def list_keys(n):
    return [("R%d,j=%d" % (w, j)) for j in range(2, n - 1) for w in (1, 2)]


def lists(n, M):
    """The lists of Table 10 [tab:lists]: key -> list of matrices."""
    out = {}
    for j in range(2, n - 1):
        out["R1,j=%d" % j] = [M["PhiJ"], neg(M["Phi_j"](j)), M["Phi_j"](j + 1)]
        out["R2,j=%d" % j] = [M["PhiJ"], M["D_j"](j)]
    return out


def neg(A):
    return [[-x for x in row] for row in A]


# ------------------------------------------------------ positive definiteness --
def pd_certified(Qs, mu):
    """Exact test: H - sum mu_i Q_i is positive definite for every matrix in the
    interval box (Sylvester's criterion on the leading principal minors)."""
    Hd = (F(1), F(1), F(-1))
    M = [[CI(I(Hd[k] if k == l else 0)) for l in range(3)] for k in range(3)]
    for m_i, Q in zip(mu, Qs):
        if m_i < 0:
            return False
        for k in range(3):
            for l in range(3):
                M[k][l] = M[k][l] - Q[k][l] * m_i
    m11, m22, m33 = M[0][0].re, M[1][1].re, M[2][2].re
    if m11.lo <= 0:
        return False
    p2 = m11 * m22 - M[0][1].abs2()
    if p2.lo <= 0:
        return False
    det = (m11 * m22 * m33 + 2 * (M[0][1] * M[1][2] * M[2][0]).re
           - m11 * M[1][2].abs2() - m22 * M[0][2].abs2() - m33 * M[0][1].abs2())
    return det.lo > 0


def find_mu(Qf):
    """Numerical search (floating point): maximise the smallest eigenvalue of
    H - sum mu_i Q_i over mu >= 0, with mu = x^2.  Returns rational mu."""
    import numpy as np
    from scipy.optimize import minimize
    H = np.diag([1.0, 1.0, -1.0])
    Qs = [np.array(Q, dtype=complex) for Q in Qf]

    def f(x):
        M = H - sum(xi * xi * Q for xi, Q in zip(x, Qs))
        return -np.linalg.eigvalsh((M + M.conj().T) / 2)[0]
    best = None
    for x0 in (1.0, 0.3, 3.0, 0.1, 10.0):
        res = minimize(f, np.full(len(Qs), x0), method="Nelder-Mead",
                       options=dict(xatol=1e-10, fatol=1e-12, maxiter=4000))
        if best is None or res.fun < best.fun:
            best = res
    return [F(float(xi * xi)).limit_denominator(10**6) for xi in best.x], -best.fun


# -------------------------------------------------------------------- search --
def search(n, eps, max_depth=40, verbose=False):
    iops, fops = IntervalOps(n), FloatOps(n)
    keys = list_keys(n)
    terminal = []          # [lo, hi, "discard", reason] or [lo, hi, "cert", {key: [blo, bhi, mu]}]
    stack = [(F(1, 4), F(1), 0, {})]
    last_mu = {}
    while stack:
        lo, hi, depth, done = stack.pop()
        if depth > max_depth:
            raise RuntimeError("n=%d eps=%+d: maximal depth reached at [%s, %s]" % (n, eps, lo, hi))
        st, M = matrices(n, eps, I(lo, hi), iops)
        if st == DISCARD:
            terminal.append([str(lo), str(hi), "discard", M]); continue
        mid = (lo + hi) / 2
        if st == BISECT:
            stack += [(mid, hi, depth + 1, done), (lo, mid, depth + 1, done)]; continue
        Ls = lists(n, M)
        Mf = None
        done = dict(done)
        for key in keys:
            if key in done:
                continue
            ok = False
            if key in last_mu:
                mu = last_mu[key]
                ok = pd_certified(Ls[key], mu)
            if not ok:
                if Mf is None:
                    stf, Mf = matrices(n, eps, float(mid), fops)
                    Lf = lists(n, Mf)
                mu, lam = find_mu(Lf[key])
                ok = lam > 0 and pd_certified(Ls[key], mu)
            if ok:
                last_mu[key] = mu
                done[key] = [str(lo), str(hi), [str(m) for m in mu]]
        if len(done) == len(keys):
            terminal.append([str(lo), str(hi), "cert", done])
        else:
            stack += [(mid, hi, depth + 1, done), (lo, mid, depth + 1, done)]
        if verbose:
            print("   [%.6f, %.6f] depth %d: %d/%d lists" % (lo, hi, depth, len(done), len(keys)))
    terminal.sort(key=lambda b: F(b[0]))
    return terminal


# --------------------------------------------------------------------- check --
class CheckFailed(Exception):
    """A verification step of the check mode failed."""


def require(condition, message):
    """Explicit test: unlike an assert statement, it cannot be switched off by
    running python3 with -O."""
    if not condition:
        raise CheckFailed(message)


def check(n, eps, terminal):
    iops = IntervalOps(n)
    keys = list_keys(n)
    # 1. the terminal boxes tile [1/4, 1]
    require(len(terminal) > 0, "no terminal boxes")
    edges = [(F(b[0]), F(b[1])) for b in terminal]
    require(edges[0][0] == F(1, 4) and edges[-1][1] == F(1), "boxes do not start at 1/4 or end at 1")
    for (l1, h1), (l2, h2) in zip(edges, edges[1:]):
        require(h1 == l2 and l1 < h1, "boxes do not tile [1/4, 1]")
    require(edges[-1][0] < edges[-1][1], "boxes do not tile [1/4, 1]")
    verified = {}           # (lo, hi, key) -> bool, so that each ancestor box is checked once
    mats = {}
    nd = nc = 0
    for b in terminal:
        lo, hi = F(b[0]), F(b[1])
        if b[2] == "discard":
            st, _ = matrices(n, eps, I(lo, hi), iops)
            require(st == DISCARD, "box [%s, %s] is not provably non-admissible" % (b[0], b[1]))
            nd += 1
            continue
        certs = b[3]
        require(set(certs) == set(keys), "missing lists on [%s, %s]" % (b[0], b[1]))
        for key in keys:
            blo, bhi, mu = F(certs[key][0]), F(certs[key][1]), [F(m) for m in certs[key][2]]
            require(blo <= lo and hi <= bhi, "certificate box does not contain the terminal box")
            tag = (blo, bhi, key, tuple(mu))
            if tag not in verified:
                if (blo, bhi) not in mats:
                    st, M = matrices(n, eps, I(blo, bhi), iops)
                    require(st == "ok", "certificate box [%s, %s] does not give matrices" % (blo, bhi))
                    mats[(blo, bhi)] = lists(n, M)
                verified[tag] = pd_certified(mats[(blo, bhi)][key], mu)
                require(verified[tag], "certificate for %s on [%s, %s] fails" % (key, blo, bhi))
        nc += 1
    return nd, nc, len(verified)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("mode", choices=["search", "check"])
    ap.add_argument("--n", type=int, nargs="+", default=[10, 11, 12, 13, 14])
    ap.add_argument("--signs", type=int, nargs="+", default=[1, -1])
    ap.add_argument("--out", default="certificates_W2W3.json")
    ap.add_argument("--inp", default="certificates_W2W3.json")
    ap.add_argument("--verbose", action="store_true")
    a = ap.parse_args()
    if a.mode == "search":
        data = {}
        for n in a.n:
            for eps in a.signs:
                t0 = time.time()
                term = search(n, eps, verbose=a.verbose)
                data["%d,%+d" % (n, eps)] = term
                nd = sum(1 for b in term if b[2] == "discard")
                print("search n=%d eps=%+d: %d terminal boxes (%d discarded, %d certified), %.1f s"
                      % (n, eps, len(term), nd, len(term) - nd, time.time() - t0), flush=True)
        with open(a.out, "w") as fh:
            json.dump(data, fh, indent=0)
        print("certificates written to", a.out)
    else:
        with open(a.inp) as fh:
            data = json.load(fh)
        for n in a.n:
            for eps in a.signs:
                t0 = time.time()
                try:
                    nd, nc, nv = check(n, eps, data["%d,%+d" % (n, eps)])
                except CheckFailed as err:
                    print("check n=%d eps=%+d: FAILED: %s" % (n, eps, err), flush=True)
                    sys.exit(1)
                print("check n=%d eps=%+d: ok  (%d discarded boxes, %d certified boxes, %d certificates verified), %.1f s"
                      % (n, eps, nd, nc, nv, time.time() - t0), flush=True)
        print("Proposition E.6 [prop:cert] verified for n in %s, signs %s." % (a.n, a.signs))


if __name__ == "__main__":
    main()
