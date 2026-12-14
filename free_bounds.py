"""Exact verification of the numerical inequalities in Part 3 of the paper
(the proof of Theorem A for n >= 10 without computer search or certificates)
and in its Appendices B, C and D.

Paper: K. Gongopadhyay and A. Pratoussevitch, Schwartz's conjecture for
(n, infinity, infinity) complex hyperbolic triangle groups.  Numbers such as
"Lemma 11.4" refer to the current version of the paper; the LaTeX label is
given in brackets, e.g. [lem:region].

What is checked, in the order of the paper:
  Lemma 11.1 [lem:elem]          enclosures of sin(pi/n), cos(pi/n), n = 10..17
  Lemma 11.2 [lem:range]         the numerical steps of its proof
  Lemma 11.3 [lem:tenclose]      the numerical step of its proof
  Lemma 11.4 [lem:region]        parts (a), (b), (c) and their proofs (Table 6)
  Lemma 11.5 [lem:ids]           part (a)
  Proposition 13.4 [prop:closed] the bound used in its proof (Appendix B)
  Proposition B.2 [prop:B12]     the cone condition (W2) for n >= 12
  Proposition B.3 [prop:B1011]   the cone condition (W2) for n = 10, 11, with
                                 Table 7
  Lemma C.1 [lem:E2]             the elementary slice inequality
  Lemma C.2 [lem:E2univ]         the conditional slice inequality (not used in
                                 the proof of Theorem A)
  Proposition C.3 [prop:C24]     the slices for n >= 17
  Lemma D.2 [lem:box]            the general bounds in its proof
  Proposition 16.2 [prop:K1014]  via Tables 8 and 9 (proof in Appendix D)
  Proposition D.3 [prop:n10cone] the order n = 10 from the cone condition
  Part 3, "Numerical bounds"     the margins quoted there

How it is checked.  Every inequality is decided in exact rational
arithmetic.  Real numbers are enclosed in intervals with rational endpoints,
rounded outwards to multiples of 2**-K.  Square roots are enclosed with the
integer square root, pi by 3.14159265 < pi < 3.14159266, and sin(pi/n),
cos(pi/n) by the Taylor bounds of Lemma 11.1(a).  Polynomial identities are
checked exactly: as identities between polynomials with rational
coefficients, or, for identities between rational functions, at more
rational points than the degree of the cleared numerator.  Root counts on
intervals use Sturm sequences of exact rational polynomials.  No
floating-point number decides anything; floats appear only in the printed
output.

Every test, including the preconditions of the interval arithmetic, is an
explicit test and not an assert statement, so python3 -O does not skip any.

Not checked: the analytic (non-numerical) steps of the proofs, and the
numerical observations of Remark 16.5, which are not used in the proofs.  The
polynomial identities and numerical comparisons of Sections 3, 4 and 7 are
checked by identities.py.

Usage:  python3 free_bounds.py      (prints each check; exit code 1 on failure)
"""
from fractions import Fraction as F
from math import isqrt, floor, ceil
import sys

K = 160                      # outward rounding to multiples of 2**-K
SCALE = 1 << K
Q = F                        # decimal literals: Q("0.1847") is exactly 1847/10000


def rd(q):  # round down
    return F(floor(q * SCALE), SCALE)


def ru(q):  # round up
    return F(ceil(q * SCALE), SCALE)


def require(condition, message):
    """Explicit test: unlike an assert statement, it is not skipped under python3 -O."""
    if not condition:
        raise ArithmeticError(message)


class I:
    """Closed interval [lo, hi] with rational endpoints."""

    def __init__(self, lo, hi=None):
        lo = F(lo)
        hi = lo if hi is None else F(hi)
        require(lo <= hi, "empty interval")
        self.lo, self.hi = lo, hi

    @staticmethod
    def c(x):
        return x if isinstance(x, I) else I(x)

    def __add__(a, b):
        b = I.c(b); return I(rd(a.lo + b.lo), ru(a.hi + b.hi))
    __radd__ = __add__

    def __neg__(a):
        return I(-a.hi, -a.lo)

    def __sub__(a, b):
        return a + (-I.c(b))

    def __rsub__(a, b):
        return I.c(b) - a

    def __mul__(a, b):
        b = I.c(b)
        p = [a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi]
        return I(rd(min(p)), ru(max(p)))
    __rmul__ = __mul__

    def inv(a):
        require(a.lo > 0 or a.hi < 0, "division by an interval containing 0")
        return I(rd(1 / a.hi), ru(1 / a.lo))

    def __truediv__(a, b):
        return a * I.c(b).inv()

    def __rtruediv__(a, b):
        return I.c(b) * a.inv()

    def __pow__(a, k):
        r = I(1)
        for _ in range(k):
            r = r * a
        return r

    def __repr__(self):
        return "[%.7f, %.7f]" % (float(self.lo), float(self.hi))


def sqrt_down(q):
    require(q >= 0, "square root of a negative number")
    return F(isqrt(floor(q * SCALE * SCALE)), SCALE)


def sqrt_up(q):
    r = F(isqrt(ceil(q * SCALE * SCALE)) + 1, SCALE)
    require(r * r >= q, "upper bound for a square root is too small")
    return r


def sqrt(a):
    a = I.c(a)
    return I(sqrt_down(a.lo), sqrt_up(a.hi))


def lo(x):
    return x.lo if isinstance(x, I) else F(x)


def hi(x):
    return x.hi if isinstance(x, I) else F(x)


def show(x):
    return repr(x) if isinstance(x, I) else "%.7f" % float(x)


# ------------------------------------------- polynomials over the rationals ---
class P:
    """Polynomial c[0] + c[1] x + c[2] x^2 + ... with rational coefficients."""

    def __init__(self, c):
        c = [F(v) for v in c]
        while len(c) > 1 and c[-1] == 0:
            c.pop()
        self.c = c if c else [F(0)]

    @staticmethod
    def of(x):
        return x if isinstance(x, P) else P([x])

    def deg(self):
        return -1 if self.c == [0] else len(self.c) - 1

    def __add__(a, b):
        b = P.of(b); n = max(len(a.c), len(b.c))
        return P([(a.c[i] if i < len(a.c) else 0) + (b.c[i] if i < len(b.c) else 0) for i in range(n)])
    __radd__ = __add__

    def __neg__(a):
        return P([-v for v in a.c])

    def __sub__(a, b):
        return a + (-P.of(b))

    def __rsub__(a, b):
        return P.of(b) - a

    def __mul__(a, b):
        b = P.of(b)
        r = [F(0)] * (len(a.c) + len(b.c) - 1)
        for i, u in enumerate(a.c):
            if u:
                for j, v in enumerate(b.c):
                    r[i + j] += u * v
        return P(r)
    __rmul__ = __mul__

    def __pow__(a, k):
        r = P([1])
        for _ in range(k):
            r = r * a
        return r

    def __eq__(a, b):
        return (a - P.of(b)).c == [0]

    def __call__(a, x):          # Horner; x may be a Fraction or an interval
        r = F(0)
        for v in reversed(a.c):
            r = r * x + v
        return r

    def d(a):                    # derivative
        return P([i * a.c[i] for i in range(1, len(a.c))] or [0])


X = P([0, 1])


def pdivmod(a, b):
    q, r = P([0]), P(a.c)
    while r.deg() >= b.deg() >= 0:
        t = P([0] * (r.deg() - b.deg()) + [r.c[-1] / b.c[-1]])
        q, r = q + t, r - t * b
    return q, r


def sturm(p):
    seq = [p, p.d()]
    while True:
        _, r = pdivmod(seq[-2], seq[-1])
        if r.deg() < 0:
            return seq
        seq.append(-r)


def nroots(p, a, b):
    """Number of distinct real roots of p in (a, b], by Sturm's theorem."""
    def var(x):
        v = [u for u in (q(x) for q in seq) if u != 0]
        return sum(1 for u, w in zip(v, v[1:]) if (u > 0) != (w > 0))
    seq = sturm(p)
    return var(F(a)) - var(F(b))


class R5:
    """Exact numbers a + b*sqrt(5) with rational a, b."""

    def __init__(self, a, b=0):
        self.a, self.b = F(a), F(b)

    @staticmethod
    def of(x):
        return x if isinstance(x, R5) else R5(x)

    def __add__(x, y):
        y = R5.of(y); return R5(x.a + y.a, x.b + y.b)
    __radd__ = __add__

    def __neg__(x):
        return R5(-x.a, -x.b)

    def __sub__(x, y):
        return x + (-R5.of(y))

    def __rsub__(x, y):
        return R5.of(y) - x

    def __mul__(x, y):
        y = R5.of(y); return R5(x.a * y.a + 5 * x.b * y.b, x.a * y.b + x.b * y.a)
    __rmul__ = __mul__

    def __truediv__(x, y):
        y = R5.of(y); n = y.a * y.a - 5 * y.b * y.b
        return x * R5(y.a / n, -y.b / n)

    def __eq__(x, y):
        y = R5.of(y); return x.a == y.a and x.b == y.b


# -------------------------------------------------------------------- checks ---
FAIL = []
COUNT = [0]


def check(name, cond, info=""):
    COUNT[0] += 1
    print(("  ok   " if cond else "  FAIL ") + name + ("   " + info if info else ""))
    if not cond:
        FAIL.append(name)


def section(title):
    print("\n" + title)


# =========================================================== Lemma 11.1 (a) ===
PI = I(Q("3.14159265"), Q("3.14159266"))


def sin_lo(x):   # x - x^3/6 + x^5/120 - x^7/5040 < sin x            (0 < x <= 1)
    return x - x**3 / 6 + x**5 / 120 - x**7 / 5040


def sin_hi(x):   # sin x < x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880
    return sin_lo(x) + x**9 / 362880


def cos_lo(x):   # 1 - x^2/2 + x^4/24 - x^6/720 < cos x
    return 1 - x**2 / 2 + x**4 / 24 - x**6 / 720


def cos_hi(x):   # cos x < 1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320
    return cos_lo(x) + x**8 / 40320


def sin_cos_pi_over(n):
    """Lemma 11.1(a): the bounds applied at the endpoints of the enclosure of pi/n
    (sin increases and cos decreases on (0, 1])."""
    x = PI / n
    l, h = x.lo, x.hi
    require(0 < l and h <= 1, "pi/n is not in (0, 1]")
    return I(rd(sin_lo(l)), ru(sin_hi(h))), I(rd(cos_lo(h)), ru(cos_hi(l)))


section("Lemma 11.1 [lem:elem](a): enclosures of s = sin(pi/n) and c = cos(pi/n)")
SC = {}
for n in range(10, 18):
    s, c = sin_cos_pi_over(n)
    SC[n] = (s, c, s * s)
    check("n=%d: s+ - s- < 1e-7 and c+ - c- < 1e-7" % n,
          s.hi - s.lo < Q(1, 10**7) and c.hi - c.lo < Q(1, 10**7), "s in %s, c in %s" % (s, c))
s5, c5 = sin_cos_pi_over(5)                  # sin(pi/5), used in the proof of Lemma D.2
s10, c10, S10 = SC[10]
s11, c11, S11 = SC[11]
s12, c12, S12 = SC[12]
s17, c17, S17 = SC[17]
SQ2, SQ3, SQ5, SQ7, SQ15 = sqrt(2), sqrt(3), sqrt(5), sqrt(7), sqrt(15)


def artanh_up(x):
    """Lemma 11.1(b): artanh x <= x + x^3/(3(1-x^2)) for 0 <= x < 1."""
    x = F(x)
    require(0 <= x < 1, "the bound for artanh x needs 0 <= x < 1")
    return x + x**3 / (3 * (1 - x * x))


def L0(t, S):      # Lambda_0(t, S), eq. (31) [eq:L0]
    t = I.c(t)
    return 4 * (1 + t * t - S) + 4 * sqrt((1 - S / (t * t)) * (t**4 + (3 - S) * t * t + S))


def eta_plus(t, S):
    return I.c(t) * (L0(t, S) + 2)


def ups(t, S):     # Upsilon(t, S)
    t = I.c(t)
    return sqrt(1 - t * t) * (eta_plus(t, S) + 2 * t)


# ============================================================== Lemma 11.2 ===
section("Lemma 11.2 [lem:range]: the numerical steps of the proof")
M10 = (3 + SQ5) / 2           # m = 3 - 4S >= (3+sqrt5)/2 for n >= 10


def theta2(t, m):             # Theta_2 from the proof of Lemma 7.5 [lem:spectral]
    return m * m + 4 * m * t * t - 4 * m * t - 6 * m - 16 * t**3 + 24 * t * t - 12 * t + 13


check("t_B < 7/20: 2/(m + 13/4) < 7/20 for m >= (3+sqrt5)/2", hi(2 / (M10 + Q(13, 4))) < Q(7, 20),
      "2/(m+13/4) <= %s" % show(hi(2 / (M10 + Q(13, 4)))))
ms = [Q(0), Q(1), Q(2)]       # identities of quadratic polynomials in m: three points suffice
check("Theta_2(1/3) = (m - 23/9)(m - 13/3)",
      all(theta2(Q(1, 3), m) == (m - Q(23, 9)) * (m - Q(13, 3)) for m in ms))
check("Theta_2(7/20) = m^2 - 6.91 m + 11.054",
      all(theta2(Q(7, 20), m) == m * m - Q("6.91") * m + Q("11.054") for m in ms))
check("Theta_2(1) = (m - 3)^2", all(theta2(Q(1), m) == (m - 3)**2 for m in ms))
check("Theta_2(1/3) < 0 for (3+sqrt5)/2 <= m < 3: (3+sqrt5)/2 > 23/9 and 3 < 13/3",
      lo(M10) > Q(23, 9) and 3 < Q(13, 3))
v1, v2 = M10 * M10 - Q("6.91") * M10 + Q("11.054"), 9 - Q("6.91") * 3 + Q("11.054")
check("m^2 - 6.91 m + 11.054 < 0 at m = (3+sqrt5)/2 and at m = 3 (convex in m)",
      hi(v1) < 0 and v2 < 0, "%s, %s" % (show(v1), show(v2)))
# eta_+(1/3, S) from eq. (eq:eta) with m = 3 - 4S: compare the two radicands (quadratic in S)
check("eta_+(1/3,S) = (1/3)(m + 31/9) + sqrt((8/9)(m - 23/9)(41/9 - m)), m = 3 - 4S",
      all(Q(1, 3) * (Q(4, 9) + (3 - 4 * S) + 3) == Q(1, 3) * ((3 - 4 * S) + Q(31, 9)) and
          16 * (Q(1, 9) - S) * (Q(1, 81) + (3 - S) / 9 + S) ==
          Q(8, 9) * ((3 - 4 * S) - Q(23, 9)) * (Q(41, 9) - (3 - 4 * S)) for S in ms))


def eta13(m):
    return (m + Q(31, 9)) / 3 + sqrt(Q(8, 9) * (m - Q(23, 9)) * (Q(41, 9) - m))


check("eta_+(1/3,S) increases with m on [(3+sqrt5)/2, 3]: the radicand peaks at m = 32/9 > 3",
      Q(32, 9) > 3)
check("its minimum, at m = (3+sqrt5)/2, is at least 2.34", lo(eta13(M10)) >= Q("2.34"), show(eta13(M10)))
check("its maximum, at m = 3, is (58 + 8 sqrt7)/27 < 2.94",
      (3 + Q(31, 9)) / 3 == Q(58, 27) and Q(8, 9) * (3 - Q(23, 9)) * (Q(41, 9) - 3) == 64 * 7 / Q(27**2)
      and hi((58 + 8 * SQ7) / 27) < Q("2.94"), show((58 + 8 * SQ7) / 27))
v = (2 * SQ2 / 3) * (Q("2.34") + Q(2, 3))
check("(2 sqrt2/3)(2.34 + 2/3) > 2.83 > 8/3", lo(v) > Q("2.83") > Q(8, 3), show(v))
check("2 sqrt2 - 1/2 < 7/3", hi(2 * SQ2 - Q(1, 2)) < Q(7, 3), show(2 * SQ2 - Q(1, 2)))
section("Lemma 11.3 [lem:tenclose]: the numerical step of the proof")
check("(1/3)(2.94 + 2/3) < 2", (Q("2.94") + Q(2, 3)) / 3 < 2)

# ============================================================== Lemma 11.4 ===
section("Lemma 11.4 [lem:region](a): all n >= 10")
t2 = Q("0.272")
v = L0(t2, 0)
check("Lambda_0(0.272, 0) < 6.2036", v.hi < Q("6.2036"), show(v))
v = 8 / (3 * t2 * sqrt(1 - t2 * t2))
check("8/(3 t2 sqrt(1 - t2^2)) < 10.189 for t2 = 0.272", v.hi < Q("10.189"), show(v))
check("6.2036 <= 6.21 and 10.189 - 4 <= 6.21, so Lambda <= 6.21",
      Q("6.2036") <= Q("6.21") and Q("10.189") - 4 <= Q("6.21"))
check("min(6.21 t, 7/3 - 2t) <= 6.21 * 7/(3 * 8.21) < 1.765",
      Q("6.21") * Q(7, 3) / Q("8.21") == Q(7, 3) - 2 * (Q(7, 3) / Q("8.21"))
      and Q("6.21") * 7 / (3 * Q("8.21")) < Q("1.765"), "%.7f" % float(Q("6.21") * 7 / (3 * Q("8.21"))))
check("t(7/3 - 2t) <= 5/9 for t <= 1/3 (it increases up to t = 7/12 > 1/3)",
      Q(1, 3) * (Q(7, 3) - Q(2, 3)) == Q(5, 9) and Q(7, 12) > Q(1, 3))

section("Lemma 11.4 [lem:region](b): n >= 12")
t1 = Q("0.2855")
check("t1 = 0.2855 > sin(pi/12) >= s", t1 > s12.hi)
v = L0(t1, S12)
check("Lambda_0(0.2855, sin^2(pi/12)) > 5.0022 >= 5", v.lo > Q("5.0022") >= 5, show(v))
check("2/0.2855 - 2 > 5.005 >= 5", 2 / t1 - 2 > Q("5.005") >= 5, "%.7f" % float(2 / t1 - 2))
check("max(5t, 2 - 2t) >= 10/7 (the two lines cross at t = 2/7)",
      5 * Q(2, 7) == Q(10, 7) == 2 - 2 * Q(2, 7))

section("Lemma 11.4 [lem:region](c): n >= 17")
check("sin(pi/17) < 0.18375, sin^2(pi/17) < 0.03377, cos(pi/17) > 0.98297",
      s17.hi < Q("0.18375") and S17.hi < Q("0.03377") and c17.lo > Q("0.98297"),
      "s %s, S %s, c %s" % (s17, S17, c17))
v = ups(Q("0.284"), S17)
check("Upsilon(0.284, sin^2(pi/17)) > 2.6686 > 8/3, so t < 0.284", v.lo > Q("2.6686") > Q(8, 3), show(v))
t1p = Q("0.2642")
v = L0(t1p, S17)
check("Lambda_0(0.2642, sin^2(pi/17)) > 5.5687 >= 5.568", v.lo > Q("5.5687") >= Q("5.568"), show(v))
check("2/0.2642 - 2 > 5.570 >= 5.568", 2 / t1p - 2 > Q("5.570") >= Q("5.568"), "%.7f" % float(2 / t1p - 2))
tc = 2 / Q("7.568")               # crossing of 5.568 t and 2 - 2t
check("max(5.568 t, 2 - 2t) >= 11.136/7.568 > 1.471",
      Q("5.568") * tc == 2 - 2 * tc == Q("11.136") / Q("7.568") and Q("11.136") / Q("7.568") > Q("1.471"),
      "%.7f" % float(Q("11.136") / Q("7.568")))
check("t(2 - 2t) >= 3/8 on [1/4, 2/7.568] (it increases up to t = 1/2 > 2/7.568)",
      Q(1, 4) * (2 - Q(1, 2)) == Q(3, 8) and tc < Q(1, 2))
check("5.568 (2/7.568)^2 > 0.388 > 3/8", Q("5.568") * tc * tc > Q("0.388") > Q(3, 8),
      "%.7f" % float(Q("5.568") * tc * tc))
t = Q("0.284")
v = 8 * t / (3 * sqrt(1 - t * t)) - 4 * t * t
check("8 * 0.284 < 8/3, and 8t/(3 sqrt(1-t^2)) - 4t^2 < 0.4673 < 0.468 at t = 0.284",
      8 * t < Q(8, 3) and v.hi < Q("0.4673") < Q("0.468"), show(v))

# ========================================================== Lemma 11.5 (a) ===
section("Lemma 11.5 [lem:ids](a)")
check("(4/3) cos(pi/10) > 1.26 and 2 sin(pi/10) < 0.62",
      (Q(4, 3) * c10).lo > Q("1.26") and (2 * s10).hi < Q("0.62"))

# ============================================================== Appendix B ===
section("Proposition 13.4 [prop:closed] (proof in Appendix B)")
check("E_0 <= 11/6 + (4/3) sin^2(pi/10) < 2", (Q(11, 6) + Q(4, 3) * S10).hi < 2)
v = 4 * (2 * SQ2 / 3) * sqrt(Q(3, 8))
check("2 < 4 y sqrt(t eta_0) for y > 2 sqrt2/3 and t eta_0 >= 3/8", v.lo > 2, show(v))
check("t(2 - 2t) >= 3/8 on [1/4, 1/3]", Q(1, 4) * (2 - Q(1, 2)) == Q(3, 8))

section("Proposition B.2 [prop:B12]: the cone condition (W2) for n >= 12")
check("sin^2(pi/12) < 0.06699", S12.hi < Q("0.06699"), show(S12))
check("0.161 <= 1/Lambda <= 0.2 (5 <= Lambda <= 6.21)", 1 / Q("6.21") >= Q("0.161") and Q(1, 5) == Q("0.2"))
check("0.9428 < 2 sqrt2/3 and sqrt15/4 < 0.96825", (2 * SQ2 / 3).lo > Q("0.9428") and (SQ15 / 4).hi < Q("0.96825"))
check("4 * 0.161 * 0.839 - 0.5 > 0.0403", 4 * Q("0.161") * Q("0.839") - Q("0.5") > Q("0.0403"))
check("v_1 <= 1 + 4 (15/16)/(10/7)^2 = 1 + (15/4)(49/100) = 2.8375",
      1 + 4 * Q(15, 16) / Q(10, 7)**2 == 1 + Q(15, 4) * Q(49, 100) == Q("2.8375"))
check("S v_1 < 0.06699 * 2.8375 < 0.1901", Q("0.06699") * Q("2.8375") < Q("0.1901"))
check("(1 + 2 * 0.2)^2 = 1.96", (1 + 2 * Q("0.2"))**2 == Q("1.96"))
check("1.96 * 2.8375/0.8099 < 6.867, with 0.8099 = 1 - 0.1901",
      Q("1.96") * Q("2.8375") / Q("0.8099") < Q("6.867") and Q("0.8099") == 1 - Q("0.1901"),
      "%.7f" % float(Q("1.96") * Q("2.8375") / Q("0.8099")))
check("2/(t eta_0) >= 2/(5/9) = 3.6", 2 / Q(5, 9) == Q("3.6"))
check("a_0 >= 0.0403 - 3.267 * 0.06699 > -0.1786, with 3.267 = 6.867 - 3.6",
      Q("6.867") - Q("3.6") == Q("3.267") and Q("0.0403") - Q("3.267") * Q("0.06699") > Q("-0.1786"))
check("8y + 16 y/Lambda + 8/Lambda <= 7.746 + 3.099 + 1.6 = 12.445",
      8 * Q("0.96825") == Q("7.746") and 16 * Q("0.2") * Q("0.96825") <= Q("3.099") and 8 * Q("0.2") == Q("1.6")
      and Q("7.746") + Q("3.099") + Q("1.6") == Q("12.445"))
check("6 * 0.9428 * 1.322^2 > 9.886, with 1.322 = 1 + 2 * 0.161; 12.445 - 9.886 = 2.559",
      1 + 2 * Q("0.161") == Q("1.322") and 6 * Q("0.9428") * Q("1.322")**2 > Q("9.886")
      and Q("12.445") - Q("9.886") == Q("2.559"))
check("b_0 >= 4 * 0.9428 - 2 - 0.06699 * 2.559 > 1.599", 4 * Q("0.9428") - 2 - Q("0.06699") * Q("2.559") > Q("1.599"))
v = 2 * SQ5 - SQ15
check("w_0 >= 2 sqrt5 - sqrt15 > 0.5991", v.lo > Q("0.5991"), show(v))
check("eta_0^2 <= 1.765^2 < 3.1153, and 0.5991/3.1153 >= 0.1923",
      Q("1.765")**2 < Q("3.1153") and Q("0.5991") / Q("3.1153") >= Q("0.1923"))
check("-0.1786 + 0.1923 * 1.599 > 0.128", Q("-0.1786") + Q("0.1923") * Q("1.599") > Q("0.128"))

section("Proposition B.3 [prop:B1011] and Table 7 [tab:rows]")
ROWS = {  # n: t-, t+, eta+(t-) <=, Ups(t+) - 8c/3 >=, Lambda-, Lambda+, a0 >=, w0/eta_0^2 >=, b0 >=, final
    10: ("0.312", "0.315", "1.9816", "0.0055", "4.3509", "4.5017", "-0.2206", "0.1847", "1.6967", "0.092"),
    11: ("0.296", "0.302", "1.9985", "0.0049", "4.7514", "4.9046", "-0.0849", "0.2455", "1.7191", "0.337"),
}
check("s < 0.3091 < t- for n = 10 and s < 0.2818 < t- for n = 11",
      s10.hi < Q("0.3091") < Q("0.312") and s11.hi < Q("0.2818") < Q("0.296"))
for n, row in ROWS.items():
    tm, tp, e1, u1, Lm, Lp, a0, w0, b0, fin = map(Q, row)
    s, c, S = SC[n]
    print(" n=%d" % n)
    check("s < t- < t+ <= 1/3", s.hi < tm < tp <= Q(1, 3))
    v = eta_plus(tm, S); check("eta+(t-) <= %s < 2" % row[2], v.hi <= e1 < 2, show(v))
    v = ups(tp, S) - Q(8, 3) * c; check("Ups(t+) - 8c/3 >= %s > 0" % row[3], v.lo >= u1 > 0, show(v))
    v = L0(tm, S); check("Lambda_0(t-) >= Lambda- = %s" % row[4], v.lo >= Lm, show(v))
    v = L0(tp, S); check("Lambda_0(t+) <= Lambda+ = %s" % row[5], v.hi <= Lp, show(v))
    ym, yp = sqrt(1 - tm * tm), sqrt(1 - tp * tp)
    vs = 1 + 4 * ym * ym / (tm * Lm) ** 2
    A0 = 4 / Lp * (1 - 1 / Lp) - Q(1, 2) + 2 * S / (tp * tp * Lp) - (1 + 2 / Lm) ** 2 * S * vs / (1 - S * vs)
    check("a0 bound >= %s" % row[6], A0.lo >= a0, show(A0))
    W0 = (2 * sqrt(Lm) - 4 * ym) / (tp * Lp) ** 2
    check("w0/eta_0^2 bound >= %s" % row[7], W0.lo >= w0, show(W0))
    B0 = 4 * yp * (1 - 2 * S - 4 * S / Lm) - 2 * (1 + 4 * S / Lm) + 6 * S * yp * (1 + 2 / Lp) ** 2
    check("b0 bound >= %s" % row[8], B0.lo >= b0, show(B0))
    check("%s + %s * %s > %s" % (row[6], row[7], row[8], row[9]), a0 + w0 * b0 > fin and b0 >= 0,
          "%.5f" % float(a0 + w0 * b0))

# ============================================================== Appendix C ===
section("Lemma C.1 [lem:E2]: the elementary slice inequality")
s0 = Q("0.3249")
check("s_0 = 0.3249 = 0.57^2", s0 == Q("0.57")**2)
check("x <= 3T/(1+T^2) < 1.3 for T <= 0.57, and (9/10) * 0.57 * 1.3 < 1",
      3 * Q("0.57") / (1 + Q("0.57")**2) < Q("1.3") and Q(9, 10) * Q("0.57") * Q("1.3") < 1)
Ts = [Q(k, 13) for k in range(1, 13)]           # rational sample points in (0, 1)
hs = [Q(0), Q(1, 2), Q(1), Q(2)]
check("2 xhat_T - T = T(3 - T^2)/(1+T^2) <= 3T/(1+T^2)",
      all(2 * (2 * T / (1 + T * T)) - T == T * (3 - T * T) / (1 + T * T) for T in Ts))


def rhoT(T, h):
    xh = 2 * T / (1 + T * T)
    return 2 * xh * (T * (1 + h)) - T * (2 * xh - T)


check("rho_T = s_T(1 + 4h + s_T)/(1 + s_T)",
      all(rhoT(T, h) == T * T * (1 + 4 * h + T * T) / (1 + T * T) for T in Ts for h in hs))
check("(xhat_T - T)^2 = s_T(1 - s_T)^2/(1 + s_T)^2",
      all((2 * T / (1 + T * T) - T)**2 == T * T * (1 - T * T)**2 / (1 + T * T)**2 for T in Ts))
f_num, f_den = X * (1 - X)**2, (1 + X)**2        # f(s) = s(1-s)^2/(1+s)^2
check("f'(s) = (1-s)(1-4s-s^2)/(1+s)^3 for f(s) = s(1-s)^2/(1+s)^2",
      (f_num.d() * f_den - f_num * f_den.d()) * (1 + X)**3 == (1 - X) * (1 - 4 * X - X * X) * f_den**2)
r = R5(-2, 1)                                    # sqrt5 - 2
check("s = sqrt5 - 2 solves 1 - 4s - s^2 = 0, and f(sqrt5 - 2) = (5 sqrt5 - 11)/2 (exact in Q(sqrt5))",
      1 - 4 * r - r * r == 0 and r * (1 - r) * (1 - r) / ((1 + r) * (1 + r)) == R5(Q(-11, 2), Q(5, 2)))
v = (5 * SQ5 - 11) / 2
check("(5 sqrt5 - 11)/2 < 1/11 < 1/9, so 1/(1 + (xhat_T - T)^2) > 11/12 > 9/10",
      v.hi < Q(1, 11) < Q(1, 9) and 1 / (1 + Q(1, 11)) == Q(11, 12) > Q(9, 10), show(v))


def Qh(s_, h):     # the quadratic Q(h) of Step 3
    return ((1 + s_)**2 * (3 * (1 + h)**2 - Q(9, 5) * (1 + h) + Q(729, 1000) * s_ * (1 + h)**2)
            - (1 + 4 * h + s_) * (1 + s_) - s_ * (1 + 4 * h + s_)**2)


def stepQ(T, h):   # (1+s_T)^2/s_T times the bound of Step 2 at d = 9T/10, with 1/(1+...) replaced by 9/10
    x, d, r_ = T * (1 + h), Q(9, 10) * T, rhoT(T, h)
    return (1 + T * T)**2 / (T * T) * (3 * x * x - 2 * d * x - r_ * (1 + r_) + Q(9, 10) * d * d * x * x)


# For fixed h, (1+T^2)^2 [...] and T^2 Q(T^2, h) are polynomials in T of degree <= 8: 12 points suffice.
check("(1+s_T)^2/s_T * [Step 2 bound at d = 9T/10] = Q(h)", all(stepQ(T, h) == Qh(T * T, h) for T in Ts for h in hs))
q0 = (1 + X)**2 * (200 - 271 * X) * Q(1, 1000)
q1 = (1 + X) * (100 - 1171 * X + 729 * X * X) * Q(1, 500)
q2 = (3000 - 9271 * X + 4458 * X * X + 729 * X**3) * Q(1, 1000)
check("Q = q_0 + q_1 h + q_2 h^2 with the stated q_0, q_1, q_2 (degree <= 3 in s_T, 2 in h)",
      all(Qh(s_, h) == q0(s_) + q1(s_) * h + q2(s_) * h * h for s_ in Ts[:6] for h in hs))
check("q_0 > 0 on [0, s_0]: 200 - 271 s_0 > 0", 200 - 271 * s0 > 0)
V = 1000 * q2
check("V = 1000 q_2 has V' = -9271 + 8916 s + 2187 s^2", V.d() == P([-9271, 8916, 2187]))
check("V' < 0 on [0, s_0]: V'' = 8916 + 4374 s > 0 there and V'(s_0) < 0",
      V.d().d() == P([8916, 4374]) and V.d()(s0) < 0, "V'(s_0) = %.4f" % float(V.d()(s0)))
check("V(s_0) > 483.4", V(s0) > Q("483.4"), "%.7f" % float(V(s0)))
u1 = 1171 * X - 100 - 729 * X * X
check("q_1^2 - 4 q_0 q_2 = (1+s)^2 (u_1^2 - (200 - 271 s) V)/250000",
      q1 * q1 - 4 * q0 * q2 == (1 + X)**2 * (u1 * u1 - (200 - 271 * X) * V) * Q(1, 250000))
check("u_1 increases on [0, s_0]: u_1' = 1171 - 1458 s > 0 at s_0", u1.d() == P([1171, -1458]) and u1.d()(s0) > 0)
check("u_1(s_0) < 203.6 and 203.6^2 < 41500", u1(s0) < Q("203.6") and Q("203.6")**2 < 41500,
      "u_1(s_0) = %.7f" % float(u1(s0)))
check("(200 - 271 s_T) V >= 111.9 * 483.4 > 54000 > 41500",
      200 - 271 * s0 >= Q("111.9") and Q("111.9") * Q("483.4") > 54000 > 41500)

section("Lemma C.2 [lem:E2univ]: the conditional slice inequality (not used in the proof of Theorem A)")
check("x^+ <= xhat_T + (5/6)(xhat_T - T) = T(17 - 5 s_T)/(6(1 + s_T)), with xhat_T - T = T(1-s_T)/(1+s_T)",
      all(2 * T / (1 + T * T) - T == T * (1 - T * T) / (1 + T * T) and
          2 * T / (1 + T * T) + Q(5, 6) * (2 * T / (1 + T * T) - T) == T * (17 - 5 * T * T) / (6 * (1 + T * T))
          for T in Ts))
g_num = 17 - 10 * X - 5 * X * X     # numerator of the derivative of s(17-5s)/(1+s)
check("d x <= (4/5) s_T (17 - 5 s_T)/(6(1+s_T)) < 1 for s_T < 1: increasing (17 - 10s - 5s^2 > 0 on [0,1]), "
      "value 4/5 at s_T = 1", g_num(0) > 0 and nroots(g_num, 0, 1) == 0 and Q(4, 5) * 1 * (17 - 5) / (6 * 2) == Q(4, 5))
p2 = P([675, -2106, 2119, -536, 100])
p1 = P([-720, 2677, -2186, 517])
p0 = P([-133020, 423721, -465948, -4714, 221600, -72375, 10000])
A2 = (1 - X)**2 * p2 * Q(1, 324)
A1 = (X - 1) * p1 * Q(1, 135)
A0 = -p0 * Q(1, 32400)


def E2univ_lhs(T, sg):   # (1+s_T)^4/s_T times the lower bound for Q at x = xhat + s_x rhat
    S_ = T * T
    xh, rh, d = 2 * T / (1 + S_), Q(5, 6) * T * (1 - S_) / (1 + S_), Q(4, 5) * T
    x = xh + sg * rh
    w = rh * rh * (1 - sg * sg)
    rho = x * x + w
    xp = xh + rh
    E = 3 * x * x - 2 * d * x - rho * (1 + rho) + d * d * x * x - d * d * xp * xp * w
    return E * (1 + S_)**4 / S_


# For fixed s_x, E (1+T^2)^4 and T^2 P_quad(T^2) are polynomials in T of degree <= 14; P_quad is
# quadratic in s_x.  So 16 values of T and 3 of s_x prove the identity.
Ts16 = [Q(k, 17) for k in range(1, 17)]
check("(1+s_T)^4/s_T * [lower bound for Q] = A_2 s_x^2 + A_1 s_x + A_0 with the stated A_j",
      all(E2univ_lhs(T, sg) == A2(T * T) * sg * sg + A1(T * T) * sg + A0(T * T)
          for T in Ts16 for sg in [Q(-1), Q(0), Q(1, 2), Q(1)]))
check("(1) A_2/(1-s)^2 has no root in [0,1]; its values at 0 and 1 are 25/12 and 7/9",
      p2(0) / 324 == Q(25, 12) and p2(1) / 324 == Q(7, 9) and nroots(p2, 0, 1) == 0)
Dred = 4 * A0 * p2 * Q(1, 324) - p1 * p1 * Q(1, 135**2)      # (4 A_0 A_2 - A_1^2)/(1-s)^2
check("(4 A_0 A_2 - A_1^2)/(1-s)^2 is this polynomial", 4 * A0 * A2 - A1 * A1 == (1 - X)**2 * Dred)
check("(2) the reduced discriminant is positive on [0, 9/20]: no root there, positive at 0",
      Dred(0) > 0 and Dred(Q(9, 20)) != 0 and nroots(Dred, 0, Q(9, 20)) == 0)
check("    its first positive root lies in (0.4941, 0.4943), i.e. near 0.4942",
      nroots(Dred, 0, Q("0.4941")) == 0 and Dred(Q("0.4941")) * Dred(Q("0.4943")) < 0)
ered = -p1 * Q(1, 135) + 2 * (1 - X) * p2 * Q(1, 324)       # (A_1 + 2 A_2)/(1-s)
check("(A_1 + 2 A_2)/(1-s) is this polynomial", A1 + 2 * A2 == (1 - X) * ered)
check("(3) (A_1 + 2 A_2)/(1-s) has a single root in [0,1], in (0.4230, 0.4232) (near 0.4231), "
      "and is negative on [9/20, 1]",
      ered(0) != 0 and nroots(ered, 0, 1) == 1 and ered(Q("0.4230")) * ered(Q("0.4232")) < 0
      and ered(Q(9, 20)) < 0, "value %.6f at 9/20" % float(ered(Q(9, 20))))
check("P_quad(+1) = (17 - 5s)(61 - 49s)(360 - 1133s + 922s^2 - 5s^3)/32400",
      A2 + A1 + A0 == (17 - 5 * X) * (61 - 49 * X) * (360 - 1133 * X + 922 * X * X - 5 * X**3) * Q(1, 32400))
check("360 - 1133s + 922s^2 - 5s^3 >= 922s^2 - 1133s + 355 > 0 on [0,1]: discriminant 1133^2 - 4*922*355 = -25551",
      1133**2 - 4 * 922 * 355 == -25551)

section("Proposition C.3 [prop:C24]: the slices for n >= 17")
cmin, Smax, smax = Q("0.98297"), Q("0.03377"), Q("0.18375")
ymin, ymax = sqrt(1 - Q("0.284")**2), SQ15 / 4
check("0.161 < 1/6.21 <= 1/Lambda <= 1/5.568 < 0.1796", 1 / Q("6.21") > Q("0.161") and 1 / Q("5.568") < Q("0.1796"))
check("3/32 <= Z = t eta_0/4 < 0.117 (3/8 <= t eta_0 < 0.468)", Q(3, 8) / 4 == Q(3, 32) and Q("0.468") / 4 == Q("0.117"))
v = (1 + cmin) / 2 - (1 - cmin) * Smax / (2 * Q(3, 32))
check("((1+c) delta - S)/Z = (1+c)/2 - (1-c)S/(2Z) >= 0.9884 (smallest at c = 0.98297, S = 0.03377, Z = 3/32)",
      v >= Q("0.9884"), "%.7f" % float(v))
v = 1 - Q("0.117") / 4 - Smax / 2 - Smax**2 / (4 * Q("0.117"))
check("rho_0^2 = 1 - Z/4 - S/2 - S^2/(4Z) > 0.95142 (decreasing in Z > S and in S; Z = 0.117, S = 0.03377)",
      Q(3, 32) > Smax and v > Q("0.95142"), "%.7f" % float(v))
check("rho_0 > 0.9754 (0.9754^2 < 0.95142)", Q("0.9754")**2 < Q("0.95142"))
check("E_0 = eta_0(1 + 4S/Lambda) < 1.0243 eta_0", 1 + 4 * Smax * Q("0.1796") < Q("1.0243"))
check("rho_x >= 2 * 0.9754/(t sqrt Lambda) = 1.9508/(t sqrt Lambda)", 2 * Q("0.9754") >= Q("1.9508"))
check("rho_x <= 2/(0.9884 t sqrt Lambda) < 2.0235/(t sqrt Lambda)", 2 / Q("0.9884") < Q("2.0235"))
check("rho_E = 4cy/E_0 > (4 * 0.98297/1.0243) y/(t Lambda) > 3.8386 y/(t Lambda)", 4 * cmin / Q("1.0243") > Q("3.8386"))
v = Q("2.0235") / sqrt(Q(3, 8))
check("rho_x <= 2.0235/sqrt(t eta_0) <= 2.0235/sqrt(3/8) < 3.305", v.hi < Q("3.305"), show(v))
v = 4 * ymax / Q("1.471")
check("rho_E <= 4 y_max/eta_0 <= 4 y_max/1.471 < 2.633", v.hi < Q("2.633"), show(v))
check("A < 0.18375 * 3.305 < 0.6073, B < 0.18375 * 2.633 < 0.4839, AB < 0.6073 * 0.4839 < 0.2939",
      smax * Q("3.305") < Q("0.6073") and smax * Q("2.633") < Q("0.4839") and Q("0.6073") * Q("0.4839") < Q("0.2939"))
check("8 y_min > 1.9508 sqrt(6.21) and 2 * 3.8386 y_min > 2.0235 sqrt(6.21) (monotonicity in Lambda)",
      (8 * ymin).lo > (Q("1.9508") * sqrt(Q("6.21"))).hi and (2 * Q("3.8386") * ymin).lo > (Q("2.0235") * sqrt(Q("6.21"))).hi)
A1c, B1c = Q("1.9508") / sqrt(Q("5.568")), 4 / Q("5.568")
A2c, B2c = Q("2.0235") / sqrt(Q("6.21")), Q("3.8386") / Q("6.21")
check("A_1 = 1.9508/sqrt(5.568) > 0.8267 > 0.7493 > B_1/y_min, B_1 = 4/5.568",
      A1c.lo > Q("0.8267") > Q("0.7493") > (B1c / ymin).hi, "A_1 %s, B_1/y_min %s" % (A1c, B1c / ymin))
check("A_2 = 2.0235/sqrt(6.21) > 0.8120 > 0.6447 > B_2/y_min, B_2 = 3.8386/6.21",
      A2c.lo > Q("0.8120") > Q("0.6447") > (B2c / ymin).hi, "A_2 %s, B_2/y_min %s" % (A2c, B2c / ymin))
v = (A1c - B1c * ymin) / Q("0.284")
check("g_1(0.284) = (A_1 - B_1 sqrt(1 - 0.284^2))/0.284 > 0.4856", v.lo > Q("0.4856"), show(v))
v = (A2c - B2c * ymax) / Q(1, 4)
check("g_2(1/4) = (A_2 - B_2 sqrt(15)/4)/(1/4) < 0.8540", v.hi < Q("0.8540"), show(v))
check("tanh beta_0 < 0.8540 * 0.18375/(1 - 0.2939) < 0.2223", Q("0.8540") * smax / (1 - Q("0.2939")) < Q("0.2223"),
      "%.7f" % float(Q("0.8540") * smax / (1 - Q("0.2939"))))
v = (2 * ymax + 1) / (cmin * Q("1.471"))
check("d_w <= s(2 y_max + 1)/(0.98297 * 1.471) < 2.0309 s, and 2.0309 * 0.18375 < 0.3732 < 9/10",
      v.hi < Q("2.0309") and Q("2.0309") * smax < Q("0.3732") < Q(9, 10), show(v))
check("eps_w <= s(1 + 2/5.568)/0.98297 < 1.3828 s", (1 + 2 / Q("5.568")) / cmin < Q("1.3828"),
      "%.7f" % float((1 + 2 / Q("5.568")) / cmin))
check("T_w <= (0.2223 + 0.3732)/(1 + 0.2223 * 0.3732) < 0.550 < 0.57",
      (Q("0.2223") + Q("0.3732")) / (1 + Q("0.2223") * Q("0.3732")) < Q("0.550") < Q("0.57"),
      "%.7f" % float((Q("0.2223") + Q("0.3732")) / (1 + Q("0.2223") * Q("0.3732"))))
ds = [Q(1, 10), Q(1, 5), Q(1, 3), Q(1, 2), Q(2, 3)]
check("artanh(10d/9) - artanh d = artanh u with u = d/(9 - 10d^2) (Lemma 11.1(c))",
      all((Q(10, 9) * d - d) / (1 - Q(10, 9) * d * d) == d / (9 - 10 * d * d) for d in ds))


def kappa(d):      # coefficient in artanh u <= kappa(d) d, increasing in d on [0, 9/10)
    u = d / (9 - 10 * d * d)
    return (1 + u * u / (3 * (1 - u * u))) / (9 - 10 * d * d)


check("kappa(0.3732) < 0.1316 and 0.1316 * 2.0309 < 0.2673",
      kappa(Q("0.3732")) < Q("0.1316") and Q("0.1316") * Q("2.0309") < Q("0.2673"), "%.7f" % float(kappa(Q("0.3732"))))
v = (1 + 2 / Q("5.568") - 3 / (7 * Q("1.765"))) / cmin
check("case Y <= Y_c + 1/eta: eps_w <= s(1 + 2/5.568 - 3/(7 * 1.765))/0.98297 < 1.1358 s", v < Q("1.1358"),
      "%.7f" % float(v))
v = Q("1.1358")**2 * smax / (4 * (1 - Q("0.3732"))**2)
check("  1.1358^2 * 0.18375/(4(1 - 0.3732)^2) < 0.1509, and 0.2673 + 0.1509 = 0.4182 < 0.4856",
      v < Q("0.1509") and Q("0.2673") + Q("0.1509") == Q("0.4182") < Q("0.4856"), "%.7f" % float(v))
v = (2 * ymax + SQ3 / 2) / (cmin * Q("1.471"))
check("case Y >= Y_c + 1/eta: d_w <= s(2 y_max + sqrt3/2)/(0.98297 * 1.471) < 1.9382 s, and 1.9382 * 0.18375 < 0.3562",
      v.hi < Q("1.9382") and Q("1.9382") * smax < Q("0.3562"), show(v))
check("  kappa(0.3562) < 0.1295 and 0.1295 * 1.9382 < 0.2510",
      kappa(Q("0.3562")) < Q("0.1295") and Q("0.1295") * Q("1.9382") < Q("0.2510"), "%.7f" % float(kappa(Q("0.3562"))))
v = Q("1.3828")**2 * smax / (4 * (1 - Q("0.3562"))**2)
check("  1.3828^2 * 0.18375/(4(1 - 0.3562)^2) < 0.2120, and 0.2510 + 0.2120 = 0.4630 < 0.4856",
      v < Q("0.2120") and Q("0.2510") + Q("0.2120") == Q("0.4630") < Q("0.4856"), "%.7f" % float(v))

# ============================================================== Appendix D ===
section("Lemma D.2 [lem:box]: the general bounds in its proof (n >= 10)")
check("S <= sin^2(pi/10) < 0.1", S10.hi < Q("0.1"))
check("2 sin(2 pi/n) <= 2 sin(pi/5) < 1.18", (2 * s5).hi < Q("1.18"), show(2 * s5))
check("(4/3) * 0.1 + 1.18 < 13/5", Q(4, 3) * Q("0.1") + Q("1.18") < Q(13, 5))
check("m = 4c^2 - 1 >= 4 cos^2(pi/10) - 1 > 13/5", (4 * c10 * c10 - 1).lo > Q(13, 5))
check("(8/3) S < c", (Q(8, 3) * S10).hi < c10.lo)
check("tan(pi/10) < 1/2, i.e. 2 sin(pi/10) < cos(pi/10)", (2 * s10).hi < c10.lo)
check("Y_b <= 7/3 - 6/7 < 3/2 and (3/2)^2 < 32/9 <= 4 y_b^2", Q(7, 3) - Q(6, 7) < Q(3, 2) and Q(9, 4) < Q(32, 9))

section("Proposition 16.2 [prop:K1014]: the interval of t (Tables 7 and 8)")
check("s <= sin(pi/10) < 0.31 < 0.312 for n = 10, s < 0.29 < 0.296 for n = 11",
      s10.hi < Q("0.31") < Q("0.312") and s11.hi < Q("0.29") < Q("0.296"))
TAB5 = {12: ("0.285", "0.295", "1.9928", "0.0124"), 13: ("0.278", "0.290", "1.9954", "0.0110"),
        14: ("0.273", "0.286", "1.9971", "0.0036"), 15: ("0.269", "0.284", "1.9951", "0.0091"),
        16: ("0.266", "0.282", "1.9944", "0.0073")}
check("s <= sin(pi/12) < 0.26 < t- for 12 <= n <= 16", s12.hi < Q("0.26") < min(Q(r[0]) for r in TAB5.values()))
print(" Table 8 [tab:tint1214]")
for n, row in TAB5.items():
    tm, tp, e1, u1 = map(Q, row)
    s, c, S = SC[n]
    v1 = eta_plus(tm, S); v2 = ups(tp, S) - Q(8, 3) * c
    check("n=%d: s < t- < t+ <= 1/3; eta+(t-) <= %s < 2; Ups(t+) - 8c/3 >= %s > 0" % (n, row[2], row[3]),
          s.hi < tm < tp <= Q(1, 3) and v1.hi <= e1 < 2 and v2.lo >= u1 > 0, "%s %s" % (v1, v2))
T_RANGE = {n: (Q(ROWS[n][0]), Q(ROWS[n][1])) for n in ROWS}
T_RANGE.update({n: (Q(TAB5[n][0]), Q(TAB5[n][1])) for n in TAB5})


def n_plus(chi, S, c):
    return (1 + chi) / 2 + sqrt(chi - S * (1 + chi) * (1 + chi) / 4) / c


def n_minus(chi, S, c):
    return (1 - chi) * (1 - chi) / (4 * c * c * n_plus(chi, S, c))


def box(n, ta, tb, La, Lb):
    """The quantities of Lemma D.2 [lem:box] and eq. (43) [eq:box] for one row of Table 9."""
    ta, tb, La, Lb = I(ta), I(tb), I(La), I(Lb)
    s, c, S = SC[n]
    ya, yb = sqrt(1 - ta * ta), sqrt(1 - tb * tb)
    la, lb = ta * La, tb * Lb
    chia, chib = 4 * S / (ta * ta * La), 4 * S / (tb * tb * Lb)
    vsb = S / (tb * tb)
    etaa_lo = max(F(2), (ta * (La + 2)).lo)          # lower end of eta_a = max{2, t_a(Lambda_a + 2)}
    etab = tb * (Lb + 2)
    Yb = etab - 2 / etab
    Eap = la + 4 * S * ta + 4 * s * c * yb
    Eam = la + 4 * S * ta - 4 * s * c * ya
    E2a = (la + 4 * S * ta) * (la + 4 * S * ta) - 16 * S * c * c * ya * ya
    beta = (2 * s / I(etaa_lo)) * sqrt(n_plus(chia, S, c) / (Eap * Eap) + n_minus(chib, S, c) / (Eam * Eam))
    m0 = 2 * S * ya * Yb * (1 - chib) / (c * E2a)
    mp = 4 * s * ya * n_plus(chia, S, c) * (c * la + 2 * s * yb) / (Eap * Eap)
    Ebm = lb + 4 * S * tb - 4 * s * c * yb
    mm = 4 * s * yb * n_minus(chia, S, c) * (c * lb - 2 * s * yb) / (Ebm * Ebm)
    c1 = (2 * c * Lb * (Lb - 4 * vsb) / ((La + 4 * S) * (La + 4 * S) - 16 * c * c * ya * ya * vsb)
          * sqrt(1 - vsb * (4 * yb * yb - Yb * Yb) / (c * c * Lb * Lb)))
    return dict(s=s, c=c, S=S, ya=ya, yb=yb, la=la, lb=lb, chia=chia, chib=chib, vsb=vsb, etab=etab,
                Eam=Eam, beta=beta, m0=m0, mp=mp, mm=mm, c1=c1, fourYb2=4 * yb * yb - Yb * Yb,
                tb2Lb=tb * tb * Lb)


section("Proposition 16.2 [prop:K1014]: Table 9 [tab:dual] and Lemma D.2 [lem:box]")
# n, t_a, t_b, Lambda_a (lower), Lambda_b (upper), beta^, m0^, m+^ (upper), m-^ (lower), c0^ (lower),
# c1^ (upper), r^ (lower); then the difference r^ - c1^ listed in the proof
TAB6 = [
    (10, "0.312", "0.315", "4.3509", "4.5017", "0.1713", "0.0318", "0.6236", "0.0070", "0.6549", "0.5304", "0.9904", "0.4600"),
    (11, "0.296", "0.302", "4.7514", "4.9046", "0.1632", "0.0437", "0.5560", "0.0277", "0.6565", "0.9116", "1.1441", "0.2325"),
    (12, "0.285", "0.290", "4.9921", "5.0904", "0.1537", "0.0406", "0.5051", "0.0485", "0.6756", "1.0717", "1.2638", "0.1921"),
    (12, "0.290", "0.295", "5.0903", "5.1825", "0.1455", "0.0423", "0.4843", "0.0534", "0.6878", "1.1169", "1.3120", "0.1951"),
    (13, "0.278", "0.284", "5.1774", "5.2755", "0.1456", "0.0393", "0.4590", "0.0636", "0.6906", "1.2456", "1.3496", "0.1040"),
    (13, "0.284", "0.290", "5.2754", "5.3689", "0.1365", "0.0406", "0.4380", "0.0674", "0.7050", "1.2849", "1.3955", "0.1106"),
    (14, "0.2730", "0.2775", "5.3151", "5.3806", "0.1368", "0.0349", "0.4196", "0.0778", "0.7102", "1.3388", "1.4267", "0.0879"),
    (14, "0.2775", "0.2820", "5.3805", "5.4444", "0.1305", "0.0357", "0.4057", "0.0796", "0.7203", "1.3640", "1.4552", "0.0912"),
    (14, "0.2820", "0.2860", "5.4443", "5.4999", "0.1241", "0.0360", "0.3924", "0.0818", "0.7312", "1.3800", "1.4837", "0.1037"),
    (15, "0.2690", "0.2740", "5.4167", "5.4833", "0.1298", "0.0323", "0.3867", "0.0857", "0.7249", "1.4408", "1.4818", "0.0410"),
    (15, "0.2740", "0.2790", "5.4832", "5.5485", "0.1233", "0.0330", "0.3729", "0.0869", "0.7356", "1.4633", "1.5091", "0.0458"),
    (15, "0.2790", "0.2840", "5.5484", "5.6126", "0.1170", "0.0335", "0.3598", "0.0877", "0.7461", "1.4842", "1.5346", "0.0504"),
    (16, "0.2660", "0.2700", "5.4974", "5.5475", "0.1228", "0.0288", "0.3579", "0.0932", "0.7406", "1.5039", "1.5317", "0.0278"),
    (16, "0.2700", "0.2740", "5.5474", "5.5969", "0.1180", "0.0293", "0.3478", "0.0936", "0.7486", "1.5195", "1.5508", "0.0313"),
    (16, "0.2740", "0.2780", "5.5968", "5.6457", "0.1131", "0.0297", "0.3381", "0.0938", "0.7568", "1.5343", "1.5693", "0.0350"),
    (16, "0.2780", "0.2820", "5.6456", "5.6941", "0.1085", "0.0301", "0.3288", "0.0938", "0.7646", "1.5484", "1.5866", "0.0382"),
]
MARGIN = {10: "0.46", 11: "0.23", 12: "0.19", 13: "0.10", 14: "0.08", 15: "0.04", 16: "0.027"}   # Proposition 16.2
BOXES = []
for row in TAB6:
    n = row[0]
    ta, tb, La, Lb, bt, m0t, mpt, mmt, c0t, c1t, rt, diff = map(Q, row[1:])
    s, c, S = SC[n]
    v = box(n, ta, tb, La, Lb)
    BOXES.append(v)
    hyps = [ta > s.hi, Q(1, 4) <= ta < tb <= Q(1, 3), 4 < La < Lb,
            La <= L0(ta, S).lo, Lb >= L0(tb, S).hi,
            v["chia"].hi < 1, v["etab"].hi <= Q("2.1698") < Q(7, 3), v["Eam"].lo > 0,
            v["fourYb2"].lo > 0, v["tb2Lb"].hi < 1]
    vals = [v["beta"].hi <= bt, v["m0"].hi <= m0t, v["mp"].hi <= mpt, v["mm"].lo >= mmt, v["c1"].hi <= c1t]
    r_low = (sqrt(I(c0t - mpt)) + sqrt(I(c0t + mmt))).lo if c0t > mpt else None
    derived = [bt < 1, c0t <= (1 - bt) ** 2 - m0t, mpt < c0t, r_low is not None and rt <= r_low,
               c1t < rt, rt - c1t == diff, diff >= Q(MARGIN[n])]
    ok = all(hyps) and all(vals) and all(derived)
    check("n=%d [%s,%s]" % (n, row[1], row[2]), ok,
          "beta<=%.5f m0<=%.5f m+<=%.5f m->=%.5f c1<=%.5f | r^-c1^=%s >= %s" % (
              float(v["beta"].hi), float(v["m0"].hi), float(v["mp"].hi), float(v["mm"].lo), float(v["c1"].hi),
              row[12], MARGIN[n]) + ("" if ok else "  hyps=%s vals=%s derived=%s" % (hyps, vals, derived)))
etab_hi = [b["etab"].hi for b in BOXES]
check("the largest eta_b = t_b(Lambda_b + 2) occurs in the last row and is <= 2.1698 < 7/3",
      etab_hi.index(max(etab_hi)) == len(TAB6) - 1 and max(etab_hi) <= Q("2.1698"), "%.7f" % float(max(etab_hi)))
chia_hi, eam_lo = [b["chia"].hi for b in BOXES], [b["Eam"].lo for b in BOXES]
check("chi_a < 1 and E_a^- > 0 are closest to failing in the first row, where chi_a <= 0.9019 and E_a^- >= 0.3597",
      chia_hi.index(max(chia_hi)) == 0 and eam_lo.index(min(eam_lo)) == 0
      and chia_hi[0] <= Q("0.9019") and eam_lo[0] >= Q("0.3597"),
      "chi_a <= %.5f, E_a^- >= %.5f" % (float(chia_hi[0]), float(eam_lo[0])))
for n in range(10, 17):
    pieces = sorted((Q(r[1]), Q(r[2])) for r in TAB6 if r[0] == n)
    cov = pieces[0][0] == T_RANGE[n][0] and pieces[-1][1] == T_RANGE[n][1] and \
        all(pieces[i][1] == pieces[i + 1][0] for i in range(len(pieces) - 1))
    check("n=%d: the pieces cover [t-, t+] = [%s, %s]" % (n, T_RANGE[n][0], T_RANGE[n][1]), cov)

section("Proposition D.3 [prop:n10cone]: the order n = 10 from the cone condition")
v = BOXES[0]                                      # first row of Table 9
s, c, S = v["s"], v["c"], v["S"]
La, Lb = Q("4.3509"), Q("4.5017")
Bp_low = s * sqrt(n_plus(v["chib"], S, c)) / (v["lb"] + 4 * S * Q("0.315") + 4 * s * c * v["ya"])
Bm_up = s * sqrt(n_minus(v["chib"], S, c)) / v["Eam"]
Cs_up = (s / v["la"]) * Lb * (Lb - 4 * v["vsb"]) / ((La + 4 * S) * (La + 4 * S) - 16 * c * c * v["ya"] * v["ya"] * v["vsb"])
check("b+ >= 0.1583", Bp_low.lo >= Q("0.1583"), show(Bp_low))
check("b- <= 0.0481", Bm_up.hi <= Q("0.0481"), show(Bm_up))
check("c* <= 0.0681", Cs_up.hi <= Q("0.0681"), show(Cs_up))
check("sqrt2 * 0.0681 < 0.0964 < 0.1102 = 0.1583 - 0.0481",
      2 * Q("0.0681") ** 2 < Q("0.0964") ** 2 and Q("0.0964") < Q("0.1102") == Q("0.1583") - Q("0.0481"))

# ======================================================= Part 3, margins ===
section("Part 3, 'Numerical bounds': the margins quoted there")
etas = {n: Q(r[2]) for n, r in ROWS.items()}; etas.update({n: Q(r[2]) for n, r in TAB5.items()})
upss = {n: Q(r[3]) for n, r in ROWS.items()}; upss.update({n: Q(r[3]) for n, r in TAB5.items()})
check("the largest eta+(t-) bound in Tables 7 and 8 is 1.9985 < 2, for n = 11",
      max(etas.values()) == Q("1.9985") and max(etas, key=etas.get) == 11)
check("the smallest Upsilon(t+) - 8c/3 bound in Tables 7 and 8 is 0.0036, for n = 14",
      min(upss.values()) == Q("0.0036") and min(upss, key=upss.get) == 14)
gaps = [Q(r[9]) - Q(r[7]) for r in TAB6]
check("the smallest c0^ - m+^ in Table 9 is 0.0313, for n = 10", min(gaps) == Q("0.0313") and TAB6[gaps.index(min(gaps))][0] == 10)
diffs = [Q(r[11]) - Q(r[10]) for r in TAB6]
k = diffs.index(min(diffs))
check("the smallest r^ - c1^ in Table 9 is for n = 16, where c1^ <= 1.5039 < 1.5317 <= r^",
      TAB6[k][0] == 16 and TAB6[k][10] == "1.5039" and TAB6[k][11] == "1.5317")

print("\n%d checks, all passed." % COUNT[0] if not FAIL else "\nFAILED: %d of %d checks" % (len(FAIL), COUNT[0]))
sys.exit(1 if FAIL else 0)
