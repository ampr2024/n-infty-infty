# cert_W2W3.py — certified check of Proposition 11.2 for 10 ≤ n ≤ 14

**What it proves.** For 10 ≤ n ≤ 14, every admissible pair (ε, t) and every 2 ≤ j ≤ n−2, the lists of Table 4 are certified with respect to 𝐇 = diag(1, 1, −1):

- (W2): 𝚽ᴶ, −𝚽ⱼ, 𝚽ⱼ₊₁
- (W3): 𝚽ᴶ, 𝐃ⱼ

That is, there are rationals μᵢ ≥ 0 with 𝐇 − Σ μᵢ𝐐ᵢ positive definite. By Lemma 10.9, this gives (W2)ₖ and (W3)ₖ for every 2 ≤ k ≤ n−2.

The matrices are coded exactly as in Section 10:
- eq. (10.2) for η, with the sign ε in front of the root, and eq. (10.3) for δ and sin θ;
- Lemma 10.3 for r and N±;
- eq. (10.5) for 𝐚_re and 𝐚_im, and eq. (10.6) for 𝚽, 𝚽ᴶ and 𝐃;
- 𝚽ⱼ = (Rʲ)*𝚽Rʲ and 𝐃ⱼ = (R⁻ʲ)*𝐃R⁻ʲ, with R = diag(e^{2iα}, e^{−2iα}, 1) and α = π/n.

**Two modes.**

- `python3 cert_W2W3.py search` builds the certificates and writes them to `certificates_W2W3.json`. For each n and ε it bisects t ∈ [1/4, 1].
  - A box is discarded if admissibility provably fails on all of it: the radicand of (10.2) is negative, η < 2, δ ∉ [S, 1/8], 2δ − δ² − S < 0, or sin θ > 1/3.
  - On the other boxes, for each list not yet certified on an ancestor box, it takes the previous box's multipliers or else searches numerically at the midpoint (Nelder–Mead, floating point), and rounds μ to rationals.
  - It then checks positive definiteness on the whole box in exact interval arithmetic. Lists that fail are retried on the halves.
- `python3 cert_W2W3.py check` reads the JSON file and redoes every verification in exact rational interval arithmetic. It checks that:
  - the terminal boxes tile [1/4, 1] for each n and ε;
  - every discarded box is provably non-admissible;
  - every terminal box has, for every list, a certificate on a box containing it.

  **This mode is the proof.** It uses no floating-point number, and how the multipliers were found plays no role.

**Arithmetic.** Real numbers are intervals with `Fraction` endpoints, rounded outwards to multiples of 2⁻⁹⁶:
- square roots via `math.isqrt`;
- π from 3.14159265358979 < π < 3.14159265358980;
- sin and cos of π/n from alternating Taylor bounds;
- complex numbers as pairs of real intervals.

Positive definiteness of every matrix in an interval box is shown by Sylvester's criterion: M₁₁ > 0, M₁₁M₂₂ − |M₁₂|² > 0 and det M > 0. Each entry is enclosed separately.

**Tests done when writing it.**
- At sample parameters for n = 10, 12, 14, the matrices 𝚽, 𝚽ᴶ, 𝐃, 𝚽₁ and 𝐃₁ agree, up to positive factors and to about 10⁻¹³, with an independent first-principles model. That model builds the group from the reflections, computes the eigenvectors of g numerically, and changes to the eigenbasis of R.
- A deliberately false list (𝚽ᴶ, −𝐃₄) cannot be certified.

**Requirements.**
- `check`: Python 3 only (standard library).
- `search`: also numpy and scipy.

**Result of the run (12 Dec 2026).** The search took about 18 minutes on one core, and the exact check about 4 minutes. All checks pass. The full output of the check is in `cert_W2W3_check_output.txt`.

| n | ε = + : terminal boxes (discarded / certified) | certificates verified | ε = − : boxes, all discarded |
|---|---|---|---|
| 10 | 105 (18 / 87) | 445 | 161 |
| 11 | 265 (21 / 244) | 1265 | 236 |
| 12 | 508 (16 / 492) | 2148 | 331 |
| 13 | 956 (18 / 938) | 3535 | 440 |
| 14 | 1110 (22 / 1088) | 4616 | 572 |

The sign ε = − never gives an admissible parameter: every box is discarded. So the statement for "every admissible (ε, t)" in Proposition 11.2 holds, and the minus branch is in fact empty.

These box counts differ from the authors' (187 terminal boxes for n = 10). This program finds multipliers box by box instead of using three stored choices per order and list, and it starts the bisection from the whole interval [1/4, 1].
