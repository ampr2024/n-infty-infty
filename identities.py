"""Symbolic verification of the polynomial identities, and of the numerical
comparisons, in Sections 3, 4 and 7 of the paper (Parts 1 and 2).

Paper: K. Gongopadhyay and A. Pratoussevitch, Schwartz's conjecture for
(n, infinity, infinity) complex hyperbolic triangle groups.  Numbers such as
"Lemma 3.5" refer to the current version of the paper; the LaTeX label is
given in brackets, e.g. [lem:discWB].

What is checked, in the order of the paper:
  Proposition 3.1 [prop:Jfk]     (5) [eq:mirror] and tr W_A
  Lemma 3.4 [lem:traces]         the expansion of the trace of a product of
                                 three lifts, and tr W_B
  Lemma 3.5 [lem:discWB]         Goldman's discriminant of tr W_B is
                                 256 G_c(cos theta); G_c(c) and G_c(+-1)
  Lemma 3.6 [lem:numbers]        the comparisons in its proof
  Proposition 3.7 [prop:WB]      the expansion of G_c(c - y) and the bounds
                                 for its coefficients
  Lemma 3.9 [lem:6164]           G_c(61/(64c)) = -(1 - c^2) U(c^2)/512 and the
                                 values of U and U'
  Proposition 3.10 [prop:limit]  G_1(x) = (1 - x)^2 (61 - 64x); the value
                                 125/3; the arithmetic of the remark on
                                 Liao and Parker's theorem after it
  Theorem 3.12 [thm:endpoint]    the trace computations in its proof
  Lemma 4.4 [lem:bound]          (11)-(14) [eq:Halpha, eq:suffu, eq:twoterms,
                                 eq:aminusE]
  Corollary 4.5 [prop:bound]     the inequalities in its proof
  Proposition 4.6 [prop:second]  the identities and comparisons in its proof
  Proposition 4.7 [prop:third]   the identities and comparisons in its proof,
                                 including delta_0 K(1/3) = P(epsilon)
  Lemma 4.8 [lem:cubicP]         the discriminant of P' and the value P(1/20)
  Lemma 4.10 [lem:C0] and
  Proposition 4.11 [prop:endpoint]  the comparisons at theta = pi/n
  Lemma 7.3 [lem:qq]             det(zeta + R) and the formula for
                                 <e+perp, e-perp>
  Lemma 7.4 [lem:Tpsi]           (a) the trace relation Theta = 0; (b) the
                                 identity for cosh^2(l) |Pi_0|^2 - |Pi_1|^2,
                                 with the expansions of |Pi_0|^2 and |Pi_1|^2
                                 displayed in its proof
  Lemma 7.5 [lem:spectral]       Theta_2, the discriminant, (24) and (25)
                                 [eq:eta, eq:delta]
  Theorem 7.1 [thm:W1]           Psi + 2t(1+t^2) Theta = Psi_1 (eta - eta_mid)
                                 - 16 t Psi_2, with the intermediate forms
                                 displayed in its proof, and the signs of the
                                 coefficients of Psi_1 and Psi_2

How it is checked.  Every identity is decided exactly by sympy: the
difference of the two sides is written as a single fraction, and its
numerator is expanded and must be 0.  The coefficients are rational numbers
and square roots of positive integers.  Relations between the variables,
such as c^2 + s^2 = 1 or t^2 = S + x, are used by substitution, as stated
at each check.  Every numerical comparison is reduced, as in the paper, to
a comparison of integers or rational numbers, which is decided exactly.  No
floating-point number decides anything.

Not checked: the analytic (non-algebraic) steps of the proofs.  The
inequalities of Part 3 and of Appendices B, C and D are checked by
free_bounds.py.

Usage:  python3 identities.py      (prints each check; exit code 1 on failure)
Requires sympy (tested with sympy 1.14 and Python 3.13).
"""
import sys

import sympy as sp
from sympy import Rational as R, sqrt, expand, symbols, sin, cos, pi, I, exp

FAIL = []
COUNT = [0]


def check(name, cond):
    COUNT[0] += 1
    ok = bool(cond)
    print(("  ok   " if ok else "  FAIL ") + name)
    if not ok:
        FAIL.append(name)


def section(title):
    print("\n" + title)


def is_zero(expr):
    """Exact test that a rational expression is identically zero."""
    num, _ = sp.fraction(sp.together(expand(expr)))
    return expand(num) == 0


def identity(name, lhs, rhs):
    check(name, is_zero(lhs - rhs))


def trig_identity(name, lhs, rhs, var):
    """An identity between polynomials in sin(var) and cos(var): substitute
    e^(i var) = W, so that both sides become Laurent polynomials in W."""
    W = sp.Symbol("W", positive=True)
    d = (lhs - rhs).rewrite(exp).subs(var, -I*sp.log(W))
    check(name, is_zero(sp.powsimp(expand(d))))


def coeffs_positive(poly, gens):
    """True if every coefficient of poly in the variables gens is positive."""
    P = sp.Poly(expand(poly), *gens)
    return all(co > 0 for co in P.coeffs())


c, s, x, y, X, C, t, m, eta, S, L, w, z, u, v, eps, th = symbols(
    "c s x y X C t m eta S L w z u v epsilon theta")
p, r, om, dl, ups = symbols("p r omega delta upsilon", positive=True)


def G(cc, xx):
    """The cubic G_c(x) of (1) [eq:cubicG]."""
    return ((cc**8 + 15*cc**6 + 30*cc**4 + 7*cc**2 + 8)
            - 2*cc*(4*cc**6 + 37*cc**4 + 32*cc**2 + 20)*xx
            + cc**2*(4*cc**2 + 5)*(4*cc**2 + 17)*xx**2 - 64*cc**3*xx**3)


# ============================================================== Section 3 ===
section("Proposition 3.1 [prop:Jfk]")
phi, hr, hi_, al = symbols("phi h_re h_im alpha", real=True)
h_ = hr + I*hi_
NM = cos(phi) + h_*sin(phi)                                     # <N, M> by (3)
trig_identity("|<N,M>|^2 - 1 = -sin^2(phi) + 2 sin(phi) cos(phi) Re h + r^2 sin^2(phi)  (r^2 = |h|^2)",
              expand(NM*sp.conjugate(NM)) - 1, -sin(phi)**2 + 2*sin(phi)*cos(phi)*hr + (hr**2 + hi_**2)*sin(phi)**2, phi)
cosT = symbols("cos_theta", real=True)
identity("with Re h = (cos(theta) - c)/s and r^2 - 1 = 2c(c - cos(theta))/s^2: = 2(c - cos(theta))/s^2 sin(phi)(c sin(phi) - s cos(phi))",
         -sin(phi)**2 + 2*sin(phi)*cos(phi)*(cosT - c)/s + (1 + 2*c*(c - cosT)/s**2)*sin(phi)**2,
         2*(c - cosT)/s**2*sin(phi)*(c*sin(phi) - s*cos(phi)))
trig_identity("c sin(phi) - s cos(phi) = sin(phi - alpha)  (c = cos(alpha), s = sin(alpha))",
              cos(al)*sin(phi) - sin(al)*cos(phi), sin(phi - al), phi)
A_, B_ = symbols("A B", commutative=False)
identity("(-1 + 2A)(-1 + 2B) = 1 - 2A - 2B + 4AB, so tr = 3 - 2 - 2 + 4 tr(AB) for traces tr A = tr B = 1",
         (-1 + 2*A_)*(-1 + 2*B_), 1 - 2*A_ - 2*B_ + 4*A_*B_)
identity("k = 2: 4(1 + 2(c - cos(theta))/s^2 sin(2 alpha) sin(alpha)) - 1 = 3 + 16c^2 - 16c cos(theta)  (sin(2 alpha) = 2sc)",
         4*(1 + 2*(c - cosT)/s**2*(2*s*c)*s) - 1, 3 + 16*c**2 - 16*c*cosT)

section("Lemma 3.4 [lem:traces]")
P0_, P1_, P2_ = symbols("P_0 P_1 P_2", commutative=False)
identity("(-1 + 2P_0)(-1 + 2P_1)(-1 + 2P_2) = -1 + 2(P_0 + P_1 + P_2) - 4(P_0P_1 + P_0P_2 + P_1P_2) + 8P_0P_1P_2",
         (-1 + 2*P0_)*(-1 + 2*P1_)*(-1 + 2*P2_),
         -1 + 2*(P0_ + P1_ + P2_) - 4*(P0_*P1_ + P0_*P2_ + P1_*P2_) + 8*P0_*P1_*P2_)
identity("tr W_B = -3 + 6 - 4(1 + 1 + c^2) + 8c e^(i theta) = -5 - 4c^2 + 8c e^(i theta)",
         -3 + 6 - 4*(1 + 1 + c**2) + 8*c*exp(I*th), -5 - 4*c**2 + 8*c*exp(I*th))

section("Lemma 3.5 [lem:discWB]: Goldman's discriminant of tr W_B")
tau0, tau1 = -5 - 4*c**2, 8*c
re_tau, im_tau = tau0 + tau1*x, tau1*sqrt(1 - x**2)          # x = cos(theta)
abs2 = expand(re_tau**2 + im_tau**2)
re3 = expand(re_tau**3 - 3*re_tau*im_tau**2)
identity("|tau|^2 = tau0^2 + tau1^2 + 2 tau0 tau1 x", abs2,
         tau0**2 + tau1**2 + 2*tau0*tau1*x)
identity("Re tau^3 = tau0^3 + 3 tau0^2 tau1 x + 3 tau0 tau1^2 (2x^2-1) + tau1^3 (4x^3-3x)",
         re3, tau0**3 + 3*tau0**2*tau1*x + 3*tau0*tau1**2*(2*x**2 - 1) + tau1**3*(4*x**3 - 3*x))
identity("Disc(tau) = |tau|^4 - 8 Re tau^3 + 18 |tau|^2 - 27 = 256 G_c(x)",
         abs2**2 - 8*re3 + 18*abs2 - 27, 256*G(c, x))
identity("G_c(c) = (c^2-1)^3 (9c^2-8)", G(c, c), (c**2 - 1)**3*(9*c**2 - 8))
identity("(c^2-1)^3 (9c^2-8) = s^6 (9s^2-1)  (c^2 = 1 - s^2)",
         ((c**2 - 1)**3*(9*c**2 - 8)).subs(c, sqrt(1 - s**2)), s**6*(9*s**2 - 1))
identity("G_c(1) = (1-c)^2 (c^2-2c+2)^3", G(c, 1), (1 - c)**2*(c**2 - 2*c + 2)**3)
identity("G_c(-1) = (1+c)^2 (c^2+2c+2)^3", G(c, -1), (1 + c)**2*(c**2 + 2*c + 2)**3)

section("Lemma 3.6 [lem:numbers]")
identity("sin 3u = 3 sin u - 4 sin^3 u, so phi_3(sin(pi/9)) = sin(pi/3)",
         sp.expand_trig(sin(3*th)), 3*sin(th) - 4*sin(th)**3)
identity("phi_3'(u) = 3 - 12u^2 = 3(1 - 2u)(1 + 2u) >= 0 on [0, 1/2]",
         sp.diff(3*u - 4*u**3, u), 3*(1 - 2*u)*(1 + 2*u))
check("phi_3(1/3) = 23/27", 3*R(1, 3) - 4*R(1, 3)**3 == R(23, 27))
check("(27 sqrt3)^2 = 2187 > 2116 = 46^2, so 23/27 < sqrt3/2",
      (27*sqrt(3))**2 == 2187 and 46**2 == 2116 and 2187 > 2116)
identity("sin(pi/10) = (sqrt5 - 1)/4", sin(pi/10), (sqrt(5) - 1)/4)
check("(3 sqrt5)^2 = 45 < 49, so 3 sqrt5 < 7 and (sqrt5 - 1)/4 < 1/3",
      (3*sqrt(5))**2 == 45 and 45 < 49)

section("Proposition 3.7 [prop:WB]")
s2 = 1 - c**2                                                   # s^2
identity("G_c(c-y) = s^6(9s^2-1) + 2cs^2(12c^4-33c^2+20) y + c^2(16c^4-104c^2+85) y^2 + 64c^3 y^3",
         G(c, c - y),
         s2**3*(9*s2 - 1) + 2*c*s2*(12*c**4 - 33*c**2 + 20)*y
         + c**2*(16*c**4 - 104*c**2 + 85)*y**2 + 64*c**3*y**3)
for quad, vertex, value in [(12*C**2 - 33*C + 20, R(11, 8), R(4, 27)),
                            (16*C**2 - 104*C + 85, R(13, 4), R(421, 81))]:
    check("%s: vertex at C = %s > 8/9, so it decreases on [0, 8/9]; value %s at C = 8/9"
          % (quad, vertex, value),
          sp.solve(sp.diff(quad, C), C) == [vertex] and vertex > R(8, 9)
          and quad.subs(C, R(8, 9)) == value and value > 0)
identity("9s^2 - 1 = 8 - 9c^2, so 9s^2 > 1 iff c^2 < 8/9  (s^2 = 1 - c^2)", 9*(1 - c**2) - 1, 8 - 9*c**2)

section("Lemma 3.9 [lem:6164]")
U = 512*X**3 + 4288*X**2 - 9022*X + 4261
identity("G_c(61/(64c)) = -(1-c^2) U(c^2)/512", G(c, R(61, 64)/c), -(1 - c**2)*U.subs(X, c**2)/512)
check("U(61/64) = 333/512", U.subs(X, R(61, 64)) == R(333, 512))
check("U'(x) = 1536x^2 + 8576x - 9022, and U''(x) = 3072x + 8576 > 0 for x > 0",
      is_zero(sp.diff(U, X) - (1536*X**2 + 8576*X - 9022))
      and is_zero(sp.diff(U, X, 2) - (3072*X + 8576)))
check("U'(61/64) = 4379/8 > 0", sp.diff(U, X).subs(X, R(61, 64)) == R(4379, 8))

section("Proposition 3.10 [prop:limit] and the remark after it")
identity("G_1(x) = (1-x)^2 (61-64x)", G(1, x), (1 - x)**2*(61 - 64*x))
check("cos theta = 61/64 gives cot^2(theta/2) = (1 + cos theta)/(1 - cos theta) = 125/3",
      (1 + R(61, 64))/(1 - R(61, 64)) == R(125, 3))
trig_identity("w = 1 + 2 cos(2u) = 3 - 4 sin^2 u", 1 + 2*cos(2*th), 3 - 4*sin(th)**2, th)
identity("with x = 3: (w + x) - 50/9 = 4(1/9 - s^2), so w + x >= 50/9 iff 3s <= 1",
         (3 - 4*s**2 + 3) - R(50, 9), 4*(R(1, 9) - s**2))
identity("with x = y = 3: y - (3/2 (w + x) - 16/3) = 6(s^2 - 1/9), so the condition of (b) is 3s >= 1",
         3 - (R(3, 2)*(3 - 4*s**2 + 3) - R(16, 3)), 6*(s**2 - R(1, 9)))

section("Theorem 3.12 [thm:endpoint]")
identity("Re tr W_B <= -5 - 4c^2 + 8c = -1 - 4(1-c)^2", -5 - 4*c**2 + 8*c, -1 - 4*(1 - c)**2)
identity("e^(2 pi i/3) = -1/2 + (sqrt3/2) i", sp.expand_complex(exp(2*pi*I/3)), R(-1, 2) + sqrt(3)/2*I)
identity("|3 e^(+-2 pi i/3) - (-5 - 4c^2)|^2 - (8c)^2 = 16c^4 - 36c^2 + 19",
         (R(-3, 2) + 5 + 4*c**2)**2 + (3*sqrt(3)/2)**2 - 64*c**2, 16*c**4 - 36*c**2 + 19)
identity("cos^2(pi/10) = (5 + sqrt5)/8", cos(pi/10)**2, (5 + sqrt(5))/8)
check("(5 + sqrt5)/8 > 7/8, since (sqrt5)^2 = 5 > 4", sqrt(5)**2 == 5 and 5 > 4)
check("16X^2 - 36X + 19 has its vertex at X = 9/8 >= 1, so it decreases on [7/8, 1], from -1/4",
      sp.solve(sp.diff(16*X**2 - 36*X + 19, X), X) == [R(9, 8)]
      and (16*X**2 - 36*X + 19).subs(X, R(7, 8)) == R(-1, 4))

# ============================================================== Section 4 ===
# Parametrisation of Section 2 and (4), (8): r >= 1, 1 + r^2 = 2 delta/S,
# a = 1 + 2r^2, b = 2r sqrt(1 + r^2), omega = r/sqrt(1 + r^2), p + q = 1 and
# 2 sqrt(pq) = (r^2 - 1)/(c (1 + r^2)) [eq:dict, eq:product].
section("Lemma 4.4 [lem:bound]: (11)-(14)")
q = 1 - p
xi = p - q
a_ = 1 + 2*r**2
b_ = 2*r*sqrt(1 + r**2)
omega = r/sqrt(1 + r**2)
sqpq = (r**2 - 1)/(2*c*(1 + r**2))                              # sqrt(pq), r >= 1
identity("p(1-xi)^2 + q(1+xi)^2 = 4pq for xi = p - q, p + q = 1", p*(1 - xi)**2 + q*(1 + xi)**2, 4*p*q)
identity("xi^2 = 1 - 4pq", xi**2, 1 - 4*p*q)
identity("1 + xi^2 cot^2(alpha) = (1 - 4pq c^2)/s^2  (s^2 = 1 - c^2)",
         1 + (1 - 4*p*q)*c**2/(1 - c**2), (1 - 4*p*q*c**2)/(1 - c**2))
identity("1 - 4pq c^2 = (2r/(1 + r^2))^2 when 2 sqrt(pq) = (r^2-1)/(c(1+r^2))",
         1 - 4*sqpq**2*c**2, (2*r/(1 + r**2))**2)
identity("2r/(1 + r^2) = 2 omega sqrt(1 - omega^2), omega = r/sqrt(1+r^2)",
         (2*omega*sqrt(1 - omega**2))**2, (2*r/(1 + r**2))**2)
identity("Xi := 2bc sqrt(pq) = 2r(r^2-1)/sqrt(1+r^2)", 2*b_*c*sqpq, 2*r*(r**2 - 1)/sqrt(1 + r**2))
identity("a - Xi = 3 + 2(r^2-1)(1-omega)", a_ - 2*r*(r**2 - 1)/sqrt(1 + r**2), 3 + 2*(r**2 - 1)*(1 - omega))
identity("1 - omega^2 = 1/(1 + r^2)", 1 - omega**2, 1/(1 + r**2))
identity("r^2 - 1 = (2 omega^2 - 1)/(1 - omega^2)", r**2 - 1, (2*omega**2 - 1)/(1 - omega**2))
identity("3 + 2(2 omega^2 - 1)/(1 + omega) = (4 omega^2 + 3 omega + 1)/(1 + omega)",
         3 + 2*(2*om**2 - 1)/(1 + om), (4*om**2 + 3*om + 1)/(1 + om))
identity("s^2 = 2 delta (1 - omega^2), from 1 + r^2 = 2 delta/S",
         2*dl*(1 - omega**2), 2*dl/(1 + r**2))
identity("(2 omega sqrt(1-omega^2)/s)^2 = 2 omega^2/delta when s^2 = 2 delta (1 - omega^2)",
         4*om**2*(1 - om**2)/(2*dl*(1 - om**2)), 2*om**2/dl)
identity("2 omega^2/delta <= (4 omega^2+3 omega+1)^2/(1+omega)^2 is (12) after multiplying by delta (1+omega)^2",
         (2*om**2/dl)*dl*(1 + om)**2, 2*om**2*(1 + om)**2)

section("Corollary 4.5 [prop:bound]")
identity("(4 omega^2 + 3 omega + 1) - 4 omega (1 + omega) = 1 - omega >= 0", 4*om**2 + 3*om + 1 - 4*om*(1 + om), 1 - om)
identity("(4 omega (1 + omega))^2/8 = 2 omega^2 (1 + omega)^2", (4*om*(1 + om))**2/8, 2*om**2*(1 + om)**2)
identity("1 + r^2 - 2r = (r - 1)^2 >= 0", 1 + r**2 - 2*r, (r - 1)**2)

section("Proposition 4.6 [prop:second]")
identity("2 omega^2 - 1 = 1 - upsilon for omega^2 = 1 - S/(2 delta), upsilon = S/delta",
         2*(1 - S/(2*dl)) - 1, 1 - S/dl)
identity("(4 omega^2+3 omega+1)/(1+omega) - (2 + 2 omega^2) = (1-omega)(2 omega^2-1)/(1+omega)",
         (4*om**2 + 3*om + 1)/(1 + om) - (2 + 2*om**2), (1 - om)*(2*om**2 - 1)/(1 + om))
identity("cos(2a) - c = (2c+1)(c-1) <= 0 (c = cos a), so 0 < cos(2a) <= c",
         sp.expand_trig(cos(2*th)) - cos(th), (2*cos(th) + 1)*(cos(th) - 1))
identity("cot^2(2a) = cos^2(2a)/(4 S c^2), S = sin^2 a, c = cos a",
         sp.expand_trig(sin(2*th))**2, 4*sin(th)**2*cos(th)**2)
identity("sin^2(theta)/(4 delta^2) = (2 - upsilon - delta)/(4 c^2 delta) when c^2 sin^2(theta) = 2 delta - delta^2 - S",
         (2*dl - dl**2 - S)/(c**2*4*dl**2), (2 - S/dl - dl)/(4*c**2*dl))
check("4 (8/9)(3/64) = 1/6, so c^2 > 8/9 and delta > 3/64 give 4 c^2 delta > 1/6",
      4*R(8, 9)*R(3, 64) == R(1, 6))
check("c cos(theta) < 61/64 gives delta = 1 - c cos(theta) > 3/64", 1 - R(61, 64) == R(3, 64))
identity("(4 - upsilon)^2 - (1 + 6(2 - upsilon)) = 2 + (1 - upsilon)^2", (4 - ups)**2 - (1 + 6*(2 - ups)), 2 + (1 - ups)**2)

section("Proposition 4.7 [prop:third]")
check("sqrt(1 + (12/5)^2) = 13/5 = k_0", sqrt(1 + R(12, 5)**2) == R(13, 5))
check("delta < 1/8 gives cos(theta) > 7/8, so sin^2(theta) < 15/64, and x/sqrt(1-x^2) < sqrt15/7 < 5/9 (15*81 = 1215 < 1225 = 25*49)",
      1 - R(7, 8)**2 == R(15, 64) and R(15, 64)/(1 - R(15, 64)) == R(15, 49)
      and 15*81 == 1215 and 25*49 == 1225 and 1215 < 1225)
check("cos(pi/10)^2 = (5 + sqrt5)/8 > (19/20)^2, since 400 sqrt5 > 888 (800000 > 788544)",
      is_zero(cos(pi/10)**2 - (5 + sqrt(5))/8)
      and is_zero((5 + sqrt(5))/8 - R(361, 400) - (400*sqrt(5) - 888)/3200)
      and 400**2*5 == 800000 and 888**2 == 788544 and 800000 > 788544)
# p - q = s x/delta (x = sin theta), xi = 12 s/(5c), S = s^2 = 1 - c^2, upsilon = S/delta
pq_diff = s*x/dl
xi7 = 12*s/(5*c)
cc2 = 1 - s**2
cc = sqrt(cc2)
p7 = (1 + pq_diff)/2                               # p + q = 1, p - q = s x/delta
q7 = 1 - p7
lhs = (cc2*(p7*(1 - xi7)**2 + q7*(1 + xi7)**2)).subs(c, cc)
identity("c^2 (p(1-xi)^2 + q(1+xi)^2) = c^2 (1 + 144S/(25c^2) - 24Sx/(5c delta))  (xi = 12s/(5c), p + q = 1, p - q = sx/delta)",
         lhs, (cc2*(1 + 144*s**2/(25*c**2) - 24*s**2*x/(5*c*dl))).subs(c, cc))
identity("c^2 (p(1-xi)^2 + q(1+xi)^2) = 1 + 119/25 upsilon delta - 24/5 c upsilon x  (upsilon = S/delta, c^2 = 1 - S)",
         lhs, (1 + R(119, 25)*(s**2/dl)*dl - R(24, 5)*cc*(s**2/dl)*x))
a7 = 4/ups - 1
b7sq = a7**2 - 1
identity("a = 4/upsilon - 1 and b^2 = a^2 - 1 = 8(2 - upsilon)/upsilon^2", b7sq, 8*(2 - ups)/ups**2)
check("a = 4 delta/S - 1 = 4/upsilon - 1 (eq:dict)", is_zero((4*dl/S - 1) - (4/(S/dl) - 1)))
k0, k2 = R(13, 5), R(81, 50)
k1 = R(24, 5)*c*x - R(119, 25)*dl
Cterm = 1 + R(119, 25)*ups*dl - R(24, 5)*c*ups*x
identity("(upsilon/8)((a - k_0)^2 - b^2 (1 + 119/25 upsilon delta - 24/5 c upsilon x)) = K = (2-upsilon) k_1 + upsilon k_2 - 13/5",
         ups/8*((a7 - k0)**2 - b7sq*Cterm), (2 - ups)*k1 + ups*k2 - k0)
check("k_2 = (k_0 + 1)^2/8 = 81/50", (k0 + 1)**2/8 == k2)
dlx = 1 - c*sqrt(1 - x**2)                    # delta as a function of x = sin(theta), c fixed
identity("delta' = c x/sqrt(1 - x^2)", sp.diff(dlx, x), c*x/sqrt(1 - x**2))
identity("k_1' = c (24/5 - 119/25 x/sqrt(1 - x^2))", sp.diff(R(24, 5)*c*x - R(119, 25)*dlx, x),
         c*(R(24, 5) - R(119, 25)*x/sqrt(1 - x**2)))
check("24/5 - 119/25 * 5/9 > 0 and 19/20 (24/5 - 119/25 * 5/9) = 1843/900",
      R(24, 5) - R(119, 25)*R(5, 9) > 0 and R(19, 20)*(R(24, 5) - R(119, 25)*R(5, 9)) == R(1843, 900))
identity("k_1(1/3) = c(8/5 + 238 sqrt2/75) - 119/25  (delta = 1 - 2 sqrt2 c/3 at x = 1/3)",
         (R(24, 5)*c*x - R(119, 25)*dlx).subs(x, R(1, 3)), c*(R(8, 5) + 238*sqrt(2)/75) - R(119, 25))
identity("at c = 19/20: k_1(1/3) - 51/50 = (2261 sqrt2 - 3195)/750",
         R(19, 20)*(R(8, 5) + 238*sqrt(2)/75) - R(119, 25) - R(51, 50), (2261*sqrt(2) - 3195)/750)
check("2 * 2261^2 = 10224242 > 10208025 = 3195^2", 2*2261**2 == 10224242 and 3195**2 == 10208025 and 10224242 > 10208025)
check("k_2 - 51/50 = 3/5", k2 - R(51, 50) == R(3, 5))
check("sqrt(1 - x^2) <= 2 sqrt2/3 < 17/18 for x >= 1/3 (288 < 289), and 1 + 17/18 = 35/18",
      (2*sqrt(2)/3)**2 == R(8, 9) and R(8, 9) == R(288, 324) and R(17, 18)**2 == R(289, 324)
      and 1 + R(17, 18) == R(35, 18))
identity("delta = (S + c^2 x^2)/(1 + c sqrt(1 - x^2))  (S = 1 - c^2)", dlx, (1 - c**2 + c**2*x**2)/(1 + c*sqrt(1 - x**2)))
identity("(S + c^2 x^2)^2 - 4 S c^2 x^2 = (S - c^2 x^2)^2 >= 0", (S + c**2*x**2)**2 - 4*S*c**2*x**2, (S - c**2*x**2)**2)
check("4 (18/35)^2 = 1296/1225", 4*R(18, 35)**2 == R(1296, 1225))
identity("(x sqrt(1-x^2))' = (1 - 2x^2)/sqrt(1-x^2), positive for x^2 < 1/2",
         sp.diff(x*sqrt(1 - x**2), x), (1 - 2*x**2)/sqrt(1 - x**2))
check("x sqrt(1 - x^2) >= 2 sqrt2/9 on [1/3, sqrt15/8] (15/64 < 1/2), and (2 sqrt2/9)^2 = 8/81 > 25/256 = (5/16)^2 (2048 > 2025)",
      R(15, 64) < R(1, 2) and (R(1, 3)*2*sqrt(2)/3)**2 == R(8, 81) and 8*256 == 2048 and 25*81 == 2025 and 2048 > 2025)
identity("-upsilon' = S delta'/delta^2 for upsilon = S/delta(x)", -sp.diff(S/dlx, x), S*sp.diff(dlx, x)/dlx**2)
check("1225/1296 * 20/19 * 16/5 = 4900/1539", R(1225, 1296)*R(20, 19)*R(16, 5) == R(4900, 1539))
upsx = sp.Function("upsilon")(x)
k1x = sp.Function("k1")(x)
Kx = (2 - upsx)*k1x + upsx*k2 - k0
identity("K' = (2 - upsilon) k_1' - (-upsilon')(k_2 - k_1)", sp.diff(Kx, x),
         (2 - upsx)*sp.diff(k1x, x) - (-sp.diff(upsx, x))*(k2 - k1x))
check("1843/900 - 4900/1539 * 3/5 = 7051/51300 > 0",
      R(1843, 900) - R(4900, 1539)*R(3, 5) == R(7051, 51300) and R(7051, 51300) > 0)
kap = [922*sqrt(2)/75 - R(3911, 225), R(5239, 225) - 1238*sqrt(2)/75,
       554*sqrt(2)/75 - R(4519, 450), -R(8, 5) - 238*sqrt(2)/75]
Peps = sum(k*eps**i for i, k in enumerate(kap))
c0 = 1 - eps
S0 = 2*eps - eps**2
d0 = 1 - 2*sqrt(2)/3*(1 - eps)
k1_0 = R(8, 5)*c0 - R(119, 25)*d0                     # k_1(1/3)
identity("S = 1 - c^2 = 2 epsilon - epsilon^2 for c = 1 - epsilon", 1 - c0**2, S0)
identity("delta_0 K(1/3) = (2 delta_0 - S) k_1(1/3) + 81/50 S - 13/5 delta_0  (upsilon delta_0 = S)",
         d0*((2 - S0/d0)*k1_0 + S0/d0*k2 - k0), (2*d0 - S0)*k1_0 + k2*S0 - k0*d0)
identity("delta_0 K(1/3) = P(epsilon) of Lemma 4.8", (2*d0 - S0)*k1_0 + k2*S0 - k0*d0, Peps)

section("Lemma 4.8 [lem:cubicP]")
check("kappa_3 = -8/5 - 238 sqrt2/75 < 0", kap[3].is_negative)
identity("kappa_2^2 - 3 kappa_1 kappa_3 = 1508689/202500 - 19984 sqrt2/3375",
         kap[2]**2 - 3*kap[1]*kap[3], R(1508689, 202500) - 19984*sqrt(2)/3375)
check("19984/3375 * 202500 = 1199040, so the discriminant is negative iff 1508689^2 < 2 * 1199040^2",
      R(19984, 3375)*202500 == 1199040)
check("1508689^2 = 2276142498721 < 2875393843200 = 2 * 1199040^2",
      1508689**2 == 2276142498721 and 2*1199040**2 == 2875393843200 and 2276142498721 < 2875393843200)
identity("P(1/20) = (10337463 sqrt2 - 14618975)/900000", Peps.subs(eps, R(1, 20)),
         (10337463*sqrt(2) - 14618975)/900000)
check("2 * 10337463^2 - 14618975^2 = 11852502113 > 0", 2*10337463**2 - 14618975**2 == 11852502113)

section("Lemma 4.10 [lem:C0] and Proposition 4.11 [prop:endpoint]")
check("r = 1 gives a = 1 + 2r^2 = 3 and b = 2r sqrt(1 + r^2) = 2 sqrt2",
      a_.subs(r, 1) == 3 and b_.subs(r, 1) == 2*sqrt(2))
check("(3/(2 sqrt2))^2 = 9/8 = 1 + (1/(2 sqrt2))^2, so the circle meets |zeta| = 1 orthogonally",
      (3/(2*sqrt(2)))**2 == R(9, 8) and 1 + (1/(2*sqrt(2)))**2 == R(9, 8))
check("sin(phi_0) = (1/(2 sqrt2))/(3/(2 sqrt2)) = 1/3", (1/(2*sqrt(2)))/(3/(2*sqrt(2))) == R(1, 3))
trig_identity("9 cos^2(a) - 8 = 1 - 9 sin^2(a), so 3 cos(a) <= 2 sqrt2 iff 3 sin(a) >= 1",
              9*cos(th)**2 - 8, 1 - 9*sin(th)**2, th)
trig_identity("|3 - 2 sqrt2 e^(ia)|^2 = 17 - 12 sqrt2 cos(a)",
              (3 - 2*sqrt(2)*cos(th))**2 + (2*sqrt(2)*sin(th))**2, 17 - 12*sqrt(2)*cos(th), th)
check("12 sqrt2 * 2 sqrt2/3 = 16, so 3 cos(a) > 2 sqrt2 gives d_0^2 < 17 - 16 = 1",
      12*sqrt(2)*2*sqrt(2)/3 == 16)

# ============================================================== Section 7 ===
section("Lemma 7.3 [lem:qq]")
identity("(zeta + 1)(zeta + v)(zeta + 1/v) = zeta^3 + m zeta^2 + m zeta + 1 with m = 1 + v + 1/v, v = e^(2 i alpha)",
         (z + 1)*(z + v)*(z + 1/v), z**3 + (1 + v + 1/v)*z**2 + (1 + v + 1/v)*z + 1)
lam, lamb = L*w, L/w                                   # lambda = L e^(i psi), w = e^(i psi), |w| = 1
identity("2 lambda (lambda - 1/conj(lambda)) (lambda - conj(lambda)/lambda) = 2(lambda^3 + 1 - |lambda|^2 - lambda^2/conj(lambda))",
         2*lam*(lam - 1/lamb)*(lam - lamb/lam), 2*(lam**3 + 1 - lam*lamb - lam**2/lamb))
Pi0 = lam**3 + m*lam**2 + m*lam + 1
Pi1 = lam**3 - m*lam**2 - m*lam + 1 - 2*L**2 - 2*L*w**3
identity("2(lambda^3 + 1 - e^(2l) - e^(l + 3 i psi)) - Pi_0 = Pi_1", 2*(lam**3 + 1 - L**2 - L*w**3) - Pi0, Pi1)
identity("Pi_0 has the coefficient list (1, mL, mL^2, L^3) in powers of e^(i psi)",
         Pi0, 1 + m*L*w + m*L**2*w**2 + L**3*w**3)
identity("Pi_1 has the coefficient list (1 - 2L^2, -mL, -mL^2, L^3 - 2L) in powers of e^(i psi)",
         Pi1, (1 - 2*L**2) - m*L*w - m*L**2*w**2 + (L**3 - 2*L)*w**3)

section("Lemma 7.4 [lem:Tpsi]")
etaL = L + 1/L
Theta = eta**2 - 2*t*eta*(4*t**2 + m + 3) + (m - 3)**2 + 4*t**2*(m + 6)
Psi = (m*(eta*(t**2 - 1) - 2*t*(t**2 - 3)) - 2*t*(t**2 + 1)*eta**2
       + (4*t**4 + 9*t**2 + 3)*eta - 18*t + 6*t**3)
cpsi = {1: -t, 2: 2*t**2 - 1, 3: -4*t**3 + 3*t}       # cos(k psi) for t = -cos(psi)
identity("tau = lambda + 1/conj(lambda) + conj(lambda)/lambda = eta e^(i psi) + e^(-2 i psi)",
         lam + 1/lamb + lamb/lam, etaL*w + w**-2)
trig_identity("cos(2 psi) = 2t^2 - 1 for t = -cos(psi)", cos(2*th), (2*t**2 - 1).subs(t, -cos(th)), th)
trig_identity("cos(3 psi) = -4t^3 + 3t for t = -cos(psi)", cos(3*th), (-4*t**3 + 3*t).subs(t, -cos(th)), th)
# tau = eta w + w^-2 with |w| = 1: Re tau = eta cos(psi) + cos(2 psi), |tau|^2 = eta^2 + 2 eta cos(3 psi) + 1
re_t = -eta*t + 2*t**2 - 1
abs2_t = eta**2 + 2*eta*cpsi[3] + 1
identity("|tau|^2 = (eta w + w^-2)(eta/w + w^2) = eta^2 + eta (w^3 + w^-3) + 1",
         (eta*w + w**-2)*(eta/w + w**2), eta**2 + eta*(w**3 + w**-3) + 1)
identity("|tau|^2 + 2(m+6) Re tau + (m+6)^2 - 16(m+1) = Theta(eta, t)",
         abs2_t + 2*(m + 6)*re_t + (m + 6)**2 - 16*(m + 1), Theta)
identity("64c^2 = 16(m+1) for m = 4c^2 - 1", 64*c**2, 16*((4*c**2 - 1) + 1))
bs = symbols("b0:4")
identity("|sum b_j w^j|^2 = sum b_j^2 + sum_k (w^k + w^-k) sum_j b_j b_(j+k) for real b_j, |w| = 1",
         sum(bs[j]*w**j for j in range(4))*sum(bs[j]*w**(-j) for j in range(4)),
         sum(bj**2 for bj in bs) + sum((w**k + w**(-k))*sum(bs[j]*bs[j + k] for j in range(4 - k)) for k in (1, 2, 3)))


def sqmod(lst):
    return (sum(bj**2 for bj in lst)
            + 2*sum(cpsi[k]*sum(lst[j]*lst[j + k] for j in range(4 - k)) for k in (1, 2, 3)))


A0 = sqmod([1, m*L, m*L**2, L**3])
A1 = sqmod([1 - 2*L**2, -m*L, -m*L**2, L**3 - 2*L])
F = (eta - 2*t)*Theta - 4*Psi
identity("(eta - 2t) Theta - 4 Psi = eta^3 - 2mt eta^2 + (m^2 + 4mt^2 - 2m - 3) eta - 2t(m^2 + 6m + 36t^2 - 27)",
         F, eta**3 - 2*m*t*eta**2 + (m**2 + 4*m*t**2 - 2*m - 3)*eta - 2*t*(m**2 + 6*m + 36*t**2 - 27))
FL = F.subs(eta, etaL)
identity("L^3 ((eta - 2t) Theta - 4 Psi) = (L^6 + 1) - 2mt(L^5 + L) + (m^2 + 4mt^2 - 2m)(L^4 + L^2) - 2t(m^2 + 8m + 36t^2 - 27) L^3",
         L**3*FL, (L**6 + 1) - 2*m*t*(L**5 + L) + (m**2 + 4*m*t**2 - 2*m)*(L**4 + L**2)
         - 2*t*(m**2 + 8*m + 36*t**2 - 27)*L**3)
identity("|Pi_0|^2 = L^3 ((eta - 2t) Theta - 4 Psi) + 16 t (m + 4t^2 - 3) L^3",
         A0, L**3*FL + 16*t*(m + 4*t**2 - 3)*L**3)
identity("|Pi_1|^2 = L^3 ((eta - 2t) Theta - 4 Psi) + 4 t (m + 4t^2 - 3) L (L^2 + 1)^2",
         A1, L**3*FL + 4*t*(m + 4*t**2 - 3)*L*(L**2 + 1)**2)
identity("cosh^2(l) = (L^2 + 1)^2/(4L^2), so cosh^2(l) 16 t (m+4t^2-3) L^3 = 4 t (m+4t^2-3) L (L^2+1)^2",
         (etaL/2)**2*16*t*(m + 4*t**2 - 3)*L**3, 4*t*(m + 4*t**2 - 3)*L*(L**2 + 1)**2)
identity("Lemma 7.4(b): cosh^2(l) |Pi_0|^2 - |Pi_1|^2 = e^(3l) sinh^2(l) ((eta - 2t) Theta - 4 Psi)",
         (etaL/2)**2*A0 - A1, L**3*((L - 1/L)/2)**2*FL)

section("Lemma 7.5 [lem:spectral]")
Theta2 = m**2 + 4*m*t**2 - 4*m*t - 6*m - 16*t**3 + 24*t**2 - 12*t + 13
identity("Theta = Theta_2 + (eta - 2)(eta + 2 - 2t(4t^2 + m + 3))", Theta,
         Theta2 + (eta - 2)*(eta + 2 - 2*t*(4*t**2 + m + 3)))
identity("d Theta_2/dm = 2(m - 3 - 2t(1 - t))", sp.diff(Theta2, m), 2*(m - 3 - 2*t*(1 - t)))
identity("Theta_2 = 4(1 - t)^2 (1 - 4t) at m = 3", Theta2.subs(m, 3), 4*(1 - t)**2*(1 - 4*t))
check("for t <= 1/4 and m < 3: 2t(4t^2 + m + 3) < (1/2)(1/4 + 6) = 25/8 < 4 < eta + 2",
      R(1, 2)*(R(1, 4) + 6) == R(25, 8) and R(25, 8) < 4)
trig_identity("Im tau = eta sin(psi) - sin(2 psi) = sin(psi)(eta - 2 cos(psi)) for tau = eta e^(i psi) + e^(-2 i psi)",
              eta*sin(th) - sin(2*th), sin(th)*(eta - 2*cos(th)), th)
identity("at psi = pi: tau = -eta + 1; with tau = -5 - 4c^2 - 8c this is eta = 6 + 8c + 4c^2 = 4(1+c)^2 + 2",
         1 - (-5 - 4*c**2 - 8*c), 4*(1 + c)**2 + 2)
identity("t^2 (4t^2 + m + 3)^2 - (m - 3)^2 - 4t^2 (m + 6) = (m + 4t^2 - 3)(m t^2 - m + 4t^4 + 9t^2 + 3)",
         t**2*(4*t**2 + m + 3)**2 - (m - 3)**2 - 4*t**2*(m + 6),
         (m + 4*t**2 - 3)*(m*t**2 - m + 4*t**4 + 9*t**2 + 3))
identity("with m = 3 - 4S this is 16(t^2 - S)(t^4 + (3 - S)t^2 + S), the radicand of (24)",
         ((m + 4*t**2 - 3)*(m*t**2 - m + 4*t**4 + 9*t**2 + 3)).subs(m, 3 - 4*S),
         16*(t**2 - S)*(t**4 + (3 - S)*t**2 + S))
identity("the roots of Theta(., t) are eta = t(4t^2 + m + 3) -+ sqrt(radicand)",
         Theta.subs(eta, t*(4*t**2 + m + 3) + z), z**2 - (t**2*(4*t**2 + m + 3)**2 - (m - 3)**2 - 4*t**2*(m + 6)))
check("t^2 = S, m = 3 - 4S: t(4t^2 + m + 3) = 6t", is_zero((t*(4*t**2 + m + 3)).subs(m, 3 - 4*t**2) - 6*t))
identity("at theta = pi (t = 1, m = 4c^2 - 1): t(4t^2 + m + 3) = 6 + 4c^2", (t*(4*t**2 + m + 3)).subs({t: 1, m: 4*c**2 - 1}), 6 + 4*c**2)
identity("at theta = pi (t = 1, S = 1 - c^2): the radicand is 64c^2 = (8c)^2",
         (16*(t**2 - S)*(t**4 + (3 - S)*t**2 + S)).subs({t: 1, S: 1 - c**2}), 64*c**2)
identity("Re tau: -6 - m + 8c cos(theta) = -1 + 4S - 8 delta (m = 3 - 4S, c cos(theta) = 1 - delta)",
         -6 - (3 - 4*S) + 8*(1 - dl), -1 + 4*S - 8*dl)
identity("-eta t + 2t^2 - 1 = -1 + 4S - 8 delta is 8 delta = 4S - 2t^2 + eta t",
         (-eta*t + 2*t**2 - 1) - (-1 + 4*S - 8*dl), 8*dl - (4*S - 2*t**2 + eta*t))
identity("c^2 sin^2(theta) = c^2 - (c cos(theta))^2 = 2 delta - delta^2 - S (c^2 = 1 - S, c cos(theta) = 1 - delta)",
         (1 - S) - (1 - dl)**2, 2*dl - dl**2 - S)

section("Theorem 7.1 [thm:W1]")
Psi1_tm = 3 - m - 3*(m + 1)*t**2 - 4*(m + 6)*t**4 - 16*t**6
Psi0_tm = m**2 - 3*m + (m**2 - 3*m + 36)*t**2 + 4*(m + 6)*t**4
identity("Psi + 2t(1 + t^2) Theta = Psi_1 eta + 2t Psi_0, Psi_1 = 3 - m - 3(m+1)t^2 - 4(m+6)t^4 - 16t^6, Psi_0 = m^2 - 3m + (m^2-3m+36)t^2 + 4(m+6)t^4",
         Psi + 2*t*(1 + t**2)*Theta, Psi1_tm*eta + 2*t*Psi0_tm)


def in_Sx(expr):
    """Substitute m = 3 - 4S and t^2 = S + x into an expression that is even in t."""
    e = expand(expr.subs(m, 3 - 4*S))
    assert_even = is_zero(e - e.subs(t, -t))
    return expand(e.subs(t, sqrt(S + x))), assert_even


Psi1 = -(8*S*(3*S + 1) + 4*(4*S**2 + 15*S + 3)*x + 4*(8*S + 9)*x**2 + 16*x**3)
Psi2 = 4*S**2 + S*(14*S + 17)*x + (4*S**2 + 29*S + 12)*x**2 + (8*S + 15)*x**3 + 4*x**4
Psi1_Sx, even1 = in_Sx(Psi1_tm)
Psi0_Sx, even2 = in_Sx(Psi0_tm)
check("Psi_1 and Psi_0 are even in t", even1 and even2)
identity("m = 3 - 4S, t^2 = S + x: Psi_1 = -[8S(3S+1) + 4(4S^2+15S+3)x + 4(8S+9)x^2 + 16x^3]", Psi1_Sx, Psi1)
identity("m = 3 - 4S, t^2 = S + x: Psi_0 = 8S(5S+3) + 4(9+15S-4S^2)x + 4(9-4S)x^2", Psi0_Sx,
         8*S*(5*S + 3) + 4*(9 + 15*S - 4*S**2)*x + 4*(9 - 4*S)*x**2)
identity("eta_mid = t(4t^2 + m + 3) = 2t(2t^2 + 3 - 2S)  (m = 3 - 4S)",
         (t*(4*t**2 + m + 3)).subs(m, 3 - 4*S), 2*t*(2*t**2 + 3 - 2*S))
identity("2t(2t^2 + 3 - 2S) = 2t(2x + 3)  (S = t^2 - x)",
         (2*t*(2*t**2 + 3 - 2*S)).subs(S, t**2 - x), 2*t*(2*x + 3))
identity("Psi_0 + (2x + 3) Psi_1 = -8 Psi_2", Psi0_Sx + (2*x + 3)*Psi1, -8*Psi2)
eta_mid = 2*t*(2*x + 3)
both = (Psi + 2*t*(1 + t**2)*Theta).subs(m, 3 - 4*S)
identity("Psi + 2t(1+t^2) Theta = Psi_1 (eta - eta_mid) - 16 t Psi_2  (m = 3 - 4S, S = t^2 - x)",
         both.subs(S, t**2 - x), (Psi1*(eta - eta_mid) - 16*t*Psi2).subs(S, t**2 - x))
check("all coefficients of -Psi_1 and of Psi_2, as polynomials in S and x, are positive",
      coeffs_positive(-Psi1, (S, x)) and coeffs_positive(Psi2, (S, x)))
identity("eta - eta_mid = sqrt(16 x (t^4 + (3 - S) t^2 + S)) by (24): the radicand with t^2 = S + x",
         16*(t**2 - S)*(t**4 + (3 - S)*t**2 + S), (16*x*(t**4 + (3 - S)*t**2 + S)).subs(x, t**2 - S))

print("\n%d checks, all passed." % COUNT[0] if not FAIL else "\nFAILED: %d of %d checks" % (len(FAIL), COUNT[0]))
sys.exit(1 if FAIL else 0)
