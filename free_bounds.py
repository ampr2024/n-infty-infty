"""Exact verification of the numerical bounds used in Part 4 (the proof without
computer for n >= 10: the cone condition (W4), the slices for n >= 15 and the
criterion on the complement of M for 10 <= n <= 14) and in its appendices.

Every claimed inequality is checked in exact rational arithmetic.  Real
numbers are enclosed in intervals with rational endpoints; endpoints are
rounded outwards to multiples of 2**-K.  Square roots are enclosed with the
integer square root, sin and cos of pi/n by alternating Taylor bounds, and
pi by 3.14159265 < pi < 3.14159266.  No floating-point number decides any
inequality; floats appear only in printed output.

Usage:  python3 free_bounds.py        (prints each check; exit code 1 on failure)
"""
from fractions import Fraction as F
from math import isqrt, floor, ceil
import sys

K = 160                      # outward rounding to multiples of 2**-K
SCALE = 1 << K


def rd(q):  # round down
    return F(floor(q * SCALE), SCALE)


def ru(q):  # round up
    return F(ceil(q * SCALE), SCALE)


class I:
    """Closed interval [lo, hi] with rational endpoints."""

    def __init__(self, lo, hi=None):
        lo = F(lo)
        hi = lo if hi is None else F(hi)
        assert lo <= hi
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
        assert a.lo > 0 or a.hi < 0, "division by an interval containing 0"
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
    assert q >= 0
    return F(isqrt(floor(q * SCALE * SCALE)), SCALE)


def sqrt_up(q):
    r = F(isqrt(ceil(q * SCALE * SCALE)) + 1, SCALE)
    assert r * r >= q
    return r


def sqrt(a):
    a = I.c(a)
    return I(sqrt_down(a.lo), sqrt_up(a.hi))


PI = I(F(314159265, 10**8), F(314159266, 10**8))


def sin_cos_pi_over(n):
    """Enclosures of sin(pi/n), cos(pi/n) for n >= 4 (so 0 < pi/n < 1).
    For 0 < x <= 1 the Taylor series of sin and cos alternate with
    decreasing terms, so
      x - x^3/6 + x^5/120 - x^7/5040 <= sin x <= x - x^3/6 + x^5/120,
      1 - x^2/2 + x^4/24 - x^6/720 <= cos x <= 1 - x^2/2 + x^4/24."""
    x = PI / n
    l, h = x.lo, x.hi
    s = I(rd(l - l**3 / 6 + l**5 / 120 - l**7 / 5040), ru(h - h**3 / 6 + h**5 / 120))
    c = I(rd(1 - h**2 / 2 + h**4 / 24 - h**6 / 720), ru(1 - l**2 / 2 + l**4 / 24))
    return s, c


def artanh_up(x):
    """Upper bound: artanh x <= x + x^3/(3(1-x^2)) for 0 <= x < 1."""
    x = F(x); assert 0 <= x < 1
    return x + x**3 / (3 * (1 - x * x))


FAIL = []


def check(name, cond, info=""):
    print(("  ok   " if cond else "  FAIL ") + name + ("   " + info if info else ""))
    if not cond:
        FAIL.append(name)


def L0(t, S):
    t = I.c(t)
    return 4 * (1 + t * t - S) + 4 * sqrt((1 - S / (t * t)) * (t**4 + (3 - S) * t * t + S))


def eta_plus(t, S):
    return I.c(t) * (L0(t, S) + 2)


def ups5(t, S):
    t = I.c(t)
    return sqrt(1 - t * t) * (eta_plus(t, S) + 2 * t)


Q = F  # shorthand for decimal literals: Q("0.1847")

# ---------------------------------------------------------------- inputs ---
print("Enclosures of s = sin(pi/n), c = cos(pi/n), S = s^2")
SC = {}
for n in list(range(10, 24)) + [24]:
    s, c = sin_cos_pi_over(n)
    SC[n] = (s, c, s * s)
    print("  n=%2d  s in %s  width %.1e" % (n, s, float(s.hi - s.lo)))

# ------------------------------------------- Lemma region (decimals) ---
print("\nLemma 'region' and related estimates")
s10, c10, S10 = SC[10]
s12, c12, S12 = SC[12]
s24, c24, S24 = SC[24]
check("L0(0.272, 0) < 6.2036", L0(Q("0.272"), I(0)).hi < Q("6.2036"))
t2 = Q("0.272")
check("8/(3 t2 sqrt(1-t2^2)) < 10.189", (8 / (3 * t2 * sqrt(1 - t2 * t2))).hi < Q("10.189"))
check("6.2036 <= 6.21 and 10.189 - 4 <= 6.21", Q("6.2036") <= Q("6.21") and Q("10.189") - 4 <= Q("6.21"))
check("L0(0.2855, sin^2(pi/12)) > 5.0022", L0(Q("0.2855"), S12).lo > Q("5.0022"))
check("0.2855 > sin(pi/12)", Q("0.2855") > s12.hi)
check("2/0.2855 - 2 > 5.005", 2 / Q("0.2855") - 2 > Q("5.005"))
check("sin^2(pi/24) < 0.017038 (and < 0.01704)", S24.hi < Q("0.017038"))
check("L0(1/4, sin^2(pi/24)) > 5.735", L0(Q(1, 4), S24).lo > Q("5.735"))
check("sin(pi/24) < 0.13054, cos(pi/24) > 0.99144", s24.hi < Q("0.13054") and c24.lo > Q("0.99144"))
check("(4/3) cos(pi/10) > 1.26,  2 sin(pi/10) < 0.62", (Q(4, 3) * c10).lo > Q("1.26") and (2 * s10).hi < Q("0.62"))
check("sin^2(pi/12) < 0.06699", S12.hi < Q("0.06699"))
check("11/6 + (4/3) sin^2(pi/10) < 2", (Q(11, 6) + Q(4, 3) * S10).hi < 2)
check("2 sqrt5 - sqrt15 > 0.5991", (2 * sqrt(5) - sqrt(15)).lo > Q("0.5991"))

# ------------------------------------------- Proposition C24 (n >= 24) ---
print("\nProposition 'C24' (n >= 24): the artanh/tanh steps")
check("artanh(0.1393) < 0.141", artanh_up(Q("0.1393")) < Q("0.141"))
a, b = Q("0.1393"), Q("0.2614")
check("tanh(artanh 0.1393 + artanh 0.2614) = (a+b)/(1+ab) < 0.39", (a + b) / (1 + a * b) < Q("0.39"))
u = Q("0.2614") / 9 / (1 - 10 * Q("0.2614")**2 / 9)
check("artanh(d/9 / (1-10d^2/9)) <= 0.1204 d for 0 < d <= 0.2614",
      artanh_up(u) / Q("0.2614") <= Q("0.1204"))

# ---------------------------------------- Table tab:rows (n = 10, 11) ---
print("\nTable 'rows' (Proposition B1011)")
ROWS = {  # n: t-, t+, eta+(t-) <=, Ups5(t+) - 8c/3 >=, L-, L+, a0 >=, w0/l0^2 >=, b0 >=, final
    10: ("0.312", "0.315", "1.9816", "0.0055", "4.3509", "4.5017", "-0.2206", "0.1847", "1.6967", "0.092"),
    11: ("0.296", "0.302", "1.9985", "0.0049", "4.7514", "4.9046", "-0.0849", "0.2455", "1.7191", "0.337"),
}
for n, row in ROWS.items():
    tm, tp, e1, u1, Lm, Lp, a0, w0, b0, fin = map(Q, row)
    s, c, S = SC[n]
    print(" n=%d" % n)
    check("t- > s", tm > s.hi)
    v = eta_plus(tm, S); check("eta+(t-) <= %s < 2" % row[2], v.hi <= e1 < 2, str(v))
    v = ups5(tp, S) - Q(8, 3) * c; check("Ups5(t+) - 8c/3 >= %s > 0" % row[3], v.lo >= u1 > 0, str(v))
    v = L0(tm, S); check("L0(t-) >= L- = %s" % row[4], v.lo >= Lm, str(v))
    v = L0(tp, S); check("L0(t+) <= L+ = %s" % row[5], v.hi <= Lp, str(v))
    ym, yp = sqrt(1 - tm * tm), sqrt(1 - tp * tp)
    vs = 1 + 4 * ym * ym / (tm * Lm) ** 2
    A0 = 4 / Lp * (1 - 1 / Lp) - Q(1, 2) + 2 * S / (tp * tp * Lp) - (1 + 2 / Lm) ** 2 * S * vs / (1 - S * vs)
    check("a0 bound >= %s" % row[6], A0.lo >= a0, str(A0))
    W0 = (2 * sqrt(Lm) - 4 * ym) / (tp * Lp) ** 2
    check("w0/l0^2 bound >= %s" % row[7], W0.lo >= w0, str(W0))
    B0 = 4 * yp * (1 - 2 * S - 4 * S / Lm) - 2 * (1 + 4 * S / Lm) + 6 * S * yp * (1 + 2 / Lp) ** 2
    check("b0 bound >= %s" % row[8], B0.lo >= b0, str(B0))
    check("a0 + (w0/l0^2) b0 > %s" % row[9], a0 + w0 * b0 > fin and b0 >= 0, "%.5f" % float(a0 + w0 * b0))

# --------------------------------------- Table tab:tint (15 <= n <= 23) ---
print("\nTable 'tint' (Proposition C1623)")
TINT = {15: ("0.269", "0.284", "1.9951", "0.0091"), 16: ("0.266", "0.282", "1.9944", "0.0073"),
        17: ("0.264", "0.281", "1.9976", "0.0122"), 18: ("0.262", "0.279", "1.9958", "0.0020"),
        19: ("0.260", "0.279", "1.9905", "0.0125"), 20: ("0.259", "0.278", "1.9929", "0.0095"),
        21: ("0.258", "0.277", "1.9933", "0.0050"), 22: ("0.257", "0.277", "1.9919", "0.0109"),
        23: ("0.256", "0.276", "1.9893", "0.0044")}
for n, row in TINT.items():
    tm, tp, e1, u1 = map(Q, row)
    s, c, S = SC[n]
    v1 = eta_plus(tm, S); v2 = ups5(tp, S) - Q(8, 3) * c
    check("n=%d: t- > s; eta+(t-) <= %s < 2; Ups5(t+)-8c/3 >= %s > 0" % (n, row[2], row[3]),
          tm > s.hi and v1.hi <= e1 < 2 and v2.lo >= u1 > 0, "%s %s" % (v1, v2))

# -------------------------------------- Table tab:slices (15 <= n <= 23) ---
print("\nTable 'slices' (Proposition C1623)")
# n, t_a, t_b, tau- >=, tau+ <=, d1, d2, eps2, eps1, nu <=, T <=
SLICES = [
    (15, "0.269", "0.273", "0.1853", "0.2244", "0.4269", "0.4074", "0.2911", "0.2213", "0.1730", "0.595"),
    (15, "0.273", "0.277", "0.1818", "0.2186", "0.4162", "0.3972", "0.2903", "0.2236", "0.1664", "0.582"),
    (15, "0.277", "0.281", "0.1785", "0.2132", "0.4060", "0.3874", "0.2896", "0.2258", "0.1604", "0.570"),
    (15, "0.281", "0.284", "0.1800", "0.2048", "0.3962", "0.3780", "0.2889", "0.2272", "0.1548", "0.556"),
    (16, "0.266", "0.274", "0.1467", "0.2135", "0.3983", "0.3801", "0.2713", "0.2090", "0.0983", "0.564"),
    (16, "0.274", "0.282", "0.1434", "0.2034", "0.3792", "0.3619", "0.2700", "0.2129", "0.0919", "0.541"),
    (17, "0.264", "0.281", "0.0990", "0.2188", "0.3726", "0.3556", "0.2541", "0.2013", "0.0849", "0.547"),
    (18, "0.262", "0.279", "0.0906", "0.2000", "0.3511", "0.3350", "0.2392", "0.1892", "0.0749", "0.515"),
    (19, "0.260", "0.279", "0.0777", "0.1896", "0.3327", "0.3175", "0.2259", "0.1794", "0.0672", "0.492"),
    (20, "0.259", "0.278", "0.0721", "0.1757", "0.3149", "0.3005", "0.2141", "0.1701", "0.0606", "0.465"),
    (21, "0.258", "0.277", "0.0673", "0.1640", "0.2992", "0.2856", "0.2034", "0.1616", "0.0552", "0.442"),
    (22, "0.257", "0.277", "0.0608", "0.1560", "0.2854", "0.2723", "0.1938", "0.1543", "0.0508", "0.423"),
    (23, "0.256", "0.276", "0.0572", "0.1472", "0.2730", "0.2605", "0.1851", "0.1473", "0.0470", "0.404"),
]


def slice_values(n, ta, tb):
    s, c, S = SC[n]
    La, Lb = L0(ta, S), L0(tb, S)
    ya, yb = sqrt(1 - ta * ta), sqrt(1 - tb * tb)
    Za, Zb = ta * ta * La / 4, tb * tb * Lb / 4
    etab = tb * (Lb + 2)

    def rho_x(Z):
        return sqrt(Z) * sqrt(1 - (Z + S) ** 2 / (4 * Z)) / ((1 + c) * Z / 2 - (1 - c) * S / 2)

    def rho_E(t, L, y):
        return 4 * c * y / (t * (L + 4 * S))
    A_lo = (s * rho_x(Zb)).lo; B_hi = (s * rho_E(ta, La, ya)).hi
    A_hi = (s * rho_x(Za)).hi; B_lo = (s * rho_E(tb, Lb, yb)).lo
    assert A_lo * B_hi < 1 and A_hi * B_lo < 1
    tau_lo = (A_lo - B_hi) / (1 - A_lo * B_hi)
    tau_hi = (A_hi - B_lo) / (1 - A_hi * B_lo)
    d1 = (s * (2 * ya + 1) / (c * ta * La)).hi
    d2 = (s * (2 * ya + sqrt(3) / 2) / (c * ta * La)).hi
    e2 = (s / c * (1 + 2 / La)).hi
    e1 = (s / c * (1 + 2 / La - 1 / (etab * tb * Lb))).hi
    return dict(Za=Za, S=S, tau_lo=tau_lo, tau_hi=tau_hi, d1=d1, d2=d2, e2=e2, e1=e1)


def n_up(d, e, kap):
    """Upper bound for artanh(d/kap) - artanh d + e^2/(4(1-d)^2), 0 <= d < kap < 1:
    the difference of artanh's is artanh(u), u = d(1-kap)/(kap-d^2)."""
    u = d * (1 - kap) / (kap - d * d)
    return artanh_up(u) + e * e / (4 * (1 - d) ** 2)


def run_slices(table):
    for row in table:
        n = row[0]
        ta, tb, tl, th, d1, d2, e2, e1, nu, T = map(Q, row[1:])
        kap = Q(41, 50) if n == 15 else Q(9, 10)
        v = slice_values(n, ta, tb)
        ok = [v["Za"].lo > Q("0.09") > v["S"].hi,
              v["tau_lo"] >= tl, v["tau_hi"] <= th,
              v["d1"] <= d1, v["d2"] <= d2, v["e2"] <= e2, v["e1"] <= e1,
              d1 < kap and d2 < kap,
              max(n_up(d1, e1, kap), n_up(d2, e2, kap)) <= nu,
              nu < tl,
              (th + d1) / (1 + th * d1) <= T]
        check("n=%d [%s,%s]" % (n, row[1], row[2]), all(ok),
              "tau-=%.5f tau+=%.5f nu=%.5f margin tau- - nu = %.4f T=%.5f %s" % (
                  float(v["tau_lo"]), float(v["tau_hi"]),
                  float(max(n_up(d1, e1, kap), n_up(d2, e2, kap))), float(tl - nu),
                  float((th + d1) / (1 + th * d1)), "" if all(ok) else str(ok)))
    # coverage of [t-, t+] by the pieces
    for n in TINT:
        pieces = sorted((Q(r[1]), Q(r[2])) for r in table if r[0] == n)
        cov = pieces[0][0] == Q(TINT[n][0]) and pieces[-1][1] == Q(TINT[n][1]) and \
            all(pieces[i][1] == pieces[i + 1][0] for i in range(len(pieces) - 1))
        check("n=%d: the pieces cover [t-, t+]" % n, cov)


if __name__ == "__main__" and len(sys.argv) > 1 and sys.argv[1] == "--raw":
    for n, ta, tb in [(15, "0.269", "0.273"), (15, "0.273", "0.277"), (15, "0.277", "0.281"), (15, "0.281", "0.284"),
                      (16, "0.266", "0.274"), (16, "0.274", "0.282")] + \
                     [(n, TINT[n][0], TINT[n][1]) for n in range(17, 24)]:
        v = slice_values(n, Q(ta), Q(tb))
        kap = Q(41, 50) if n == 15 else Q(9, 10)
        print(n, ta, tb, " ".join("%s=%.6f" % (k, float(v[k])) for k in
                                  ["tau_lo", "tau_hi", "d1", "d2", "e2", "e1"]),
              "nu=%.6f" % float(max(n_up(v["d1"], v["e1"], kap), n_up(v["d2"], v["e2"], kap))))
    sys.exit(0)

run_slices(SLICES)

# ------------------------ Appendix 'dual': the orders 10 <= n <= 14 ---
print("\nTable 'tint1214' (Proposition K1014, n = 12, 13, 14)")
TINT1214 = {12: ("0.285", "0.295", "1.9928", "0.0124"), 13: ("0.278", "0.290", "1.9954", "0.0110"),
            14: ("0.273", "0.286", "1.9971", "0.0036")}
for n, row in TINT1214.items():
    tm, tp, e1, u1 = map(Q, row)
    s, c, S = SC[n]
    v1 = eta_plus(tm, S); v2 = ups5(tp, S) - Q(8, 3) * c
    check("n=%d: t- > s; eta+(t-) <= %s < 2; Ups5(t+)-8c/3 >= %s > 0" % (n, row[2], row[3]),
          tm > s.hi and v1.hi <= e1 < 2 and v2.lo >= u1 > 0, "%s %s" % (v1, v2))

T_DUAL = {10: ("0.312", "0.315"), 11: ("0.296", "0.302"), 12: ("0.285", "0.295"), 13: ("0.278", "0.290"),
          14: ("0.273", "0.286")}   # [t-, t+] from Tables 'rows' (n = 10, 11) and 'tint1214'
# n, t_a, t_b, L_a, L_b, beta^, m0^, m+^, m-^, c0^, c1^, r^, listed difference r^ - c1^
DUAL = [
    (10, "0.312", "0.315", "4.3509", "4.5017", "0.1713", "0.0318", "0.6236", "0.0070", "0.6549", "0.5304", "0.9904", "0.4600"),
    (11, "0.296", "0.302", "4.7514", "4.9046", "0.1632", "0.0437", "0.5560", "0.0277", "0.6565", "0.9116", "1.1441", "0.2325"),
    (12, "0.285", "0.290", "4.9921", "5.0904", "0.1537", "0.0406", "0.5051", "0.0485", "0.6756", "1.0717", "1.2638", "0.1921"),
    (12, "0.290", "0.295", "5.0903", "5.1825", "0.1455", "0.0423", "0.4843", "0.0534", "0.6878", "1.1169", "1.3120", "0.1951"),
    (13, "0.278", "0.284", "5.1774", "5.2755", "0.1456", "0.0393", "0.4590", "0.0636", "0.6906", "1.2456", "1.3496", "0.1040"),
    (13, "0.284", "0.290", "5.2754", "5.3689", "0.1365", "0.0406", "0.4380", "0.0674", "0.7050", "1.2849", "1.3955", "0.1106"),
    (14, "0.2730", "0.2775", "5.3151", "5.3806", "0.1368", "0.0349", "0.4196", "0.0778", "0.7102", "1.3388", "1.4267", "0.0879"),
    (14, "0.2775", "0.2820", "5.3805", "5.4444", "0.1305", "0.0357", "0.4057", "0.0796", "0.7203", "1.3640", "1.4552", "0.0912"),
    (14, "0.2820", "0.2860", "5.4443", "5.4999", "0.1241", "0.0360", "0.3924", "0.0818", "0.7312", "1.3800", "1.4837", "0.1037"),
]
EPS_N = {10: "0.46", 11: "0.23", 12: "0.19", 13: "0.10", 14: "0.08"}


def n_plus(chi, S, c):
    return (1 + chi) / 2 + sqrt(chi - S * (1 + chi) * (1 + chi) / 4) / c


def n_minus(chi, S, c):
    return (1 - chi) * (1 - chi) / (4 * c * c * n_plus(chi, S, c))


def dual_box(n, ta, tb, La, Lb):
    """The quantities of Lemma 'box' (eq. 'box'); t_a, t_b, L_a, L_b exact rationals."""
    ta, tb, La, Lb = I(ta), I(tb), I(La), I(Lb)
    s, c, S = SC[n]
    ya, yb = sqrt(1 - ta * ta), sqrt(1 - tb * tb)
    la, lb = ta * La, tb * Lb
    chia, chib = 4 * S / (ta * ta * La), 4 * S / (tb * tb * Lb)
    vsb = S / (tb * tb)
    etaa_lo = max(F(2), (ta * (La + 2)).lo)          # lower end of eta_a = max{2, t_a(L_a+2)}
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
                Eam=Eam, beta=beta, m0=m0, mp=mp, mm=mm, c1=c1, fourYb2=4 * yb * yb - Yb * Yb)


print("\nTable 'dual' (Proposition K1014)")
for row in DUAL:
    n = row[0]
    ta, tb, La, Lb, beta_t, m0_t, mp_t, mm_t, c0_t, c1_t, r_t, diff = map(Q, row[1:])
    s, c, S = SC[n]
    v = dual_box(n, ta, tb, La, Lb)
    hyps = [ta > s.hi, ta >= Q(1, 4), ta < tb <= Q(1, 3), La > 4, La < Lb,
            La <= L0(ta, S).lo, Lb >= L0(tb, S).hi,
            v["chia"].hi < 1, v["etab"].hi <= Q("2.1450") < Q(7, 3), v["Eam"].lo > 0, v["fourYb2"].lo > 0]
    vals = [v["beta"].hi <= beta_t, v["m0"].hi <= m0_t, v["mp"].hi <= mp_t, v["mm"].lo >= mm_t,
            v["c1"].hi <= c1_t]
    r_low = (sqrt(I(c0_t - mp_t)) + sqrt(I(c0_t + mm_t))).lo if c0_t > mp_t else None
    derived = [beta_t < 1, c0_t <= (1 - beta_t) ** 2 - m0_t, mp_t < c0_t,
               r_low is not None and r_t <= r_low, c1_t < r_t, r_t - c1_t >= diff, diff >= Q(EPS_N[n])]
    ok = all(hyps) and all(vals) and all(derived)
    check("n=%d [%s,%s]" % (n, row[1], row[2]), ok,
          "chi_a<=%.4f E_a^->=%.4f eta_b<=%.4f | r^-c1^=%.4f%s" % (
              float(v["chia"].hi), float(v["Eam"].lo), float(v["etab"].hi), float(r_t - c1_t),
              "" if ok else "  hyps=%s vals=%s derived=%s" % (hyps, vals, derived)))
check("first row: chi_a <= 0.9019 and E_a^- >= 0.3597",
      dual_box(10, Q("0.312"), Q("0.315"), Q("4.3509"), Q("4.5017"))["chia"].hi <= Q("0.9019")
      and dual_box(10, Q("0.312"), Q("0.315"), Q("4.3509"), Q("4.5017"))["Eam"].lo >= Q("0.3597"))
for n in range(10, 15):
    pieces = sorted((Q(r[1]), Q(r[2])) for r in DUAL if r[0] == n)
    cov = pieces[0][0] == Q(T_DUAL[n][0]) and pieces[-1][1] == Q(T_DUAL[n][1]) and \
        all(pieces[i][1] == pieces[i + 1][0] for i in range(len(pieces) - 1))
    check("n=%d: the pieces cover [t-, t+]" % n, cov)

print("\nProposition 'n10cone'")
v = dual_box(10, Q("0.312"), Q("0.315"), Q("4.3509"), Q("4.5017"))
s, c, S = v["s"], v["c"], v["S"]
La, Lb = Q("4.3509"), Q("4.5017")
Bp_low = s * sqrt(n_plus(v["chib"], S, c)) / (v["lb"] + 4 * S * Q("0.315") + 4 * s * c * v["ya"])
Bm_up = s * sqrt(n_minus(v["chib"], S, c)) / v["Eam"]
Cs_up = (s / v["la"]) * Lb * (Lb - 4 * v["vsb"]) / ((La + 4 * S) * (La + 4 * S) - 16 * c * c * v["ya"] * v["ya"] * v["vsb"])
check("b+ >= 0.1583", Bp_low.lo >= Q("0.1583"), str(Bp_low))
check("b- <= 0.0481", Bm_up.hi <= Q("0.0481"), str(Bm_up))
check("c* <= 0.0681", Cs_up.hi <= Q("0.0681"), str(Cs_up))
check("sqrt2 * 0.0681 < 0.0964 < 0.1102 = 0.1583 - 0.0481",
      2 * Q("0.0681") ** 2 < Q("0.0964") ** 2 and Q("0.0964") < Q("0.1102") == Q("0.1583") - Q("0.0481"))

print("\nAll checks passed." if not FAIL else "\nFAILED: %d checks" % len(FAIL))
sys.exit(1 if FAIL else 0)
