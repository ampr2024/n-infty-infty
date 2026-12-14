# cert_W2W3.py — certified check of Proposition E.6 for 10 ≤ n ≤ 14

Numbers such as "Lemma E.5" refer to the current version of the paper (K. Gongopadhyay and A. Pratoussevitch, *Schwartz's conjecture for (n, ∞, ∞) complex hyperbolic triangle groups*); the LaTeX label is given in brackets. The rotation conditions (R1)ₖ and (R2)ₖ of Appendix E were called (W2)ₖ and (W3)ₖ in earlier versions of the paper; the file names `cert_W2W3.py` and `certificates_W2W3.json` keep the old names.

**What it proves.** For 10 ≤ n ≤ 14, every admissible pair (±, t), where ± is the sign in front of the root in (24) (`eps` = +1 or −1 in the program), and every 2 ≤ j ≤ n−2, the lists of Table 10 [tab:lists] are certified with respect to 𝐇 = diag(1, 1, −1):

- (R1): 𝚽ᴶ, −𝚽ⱼ, 𝚽ⱼ₊₁
- (R2): 𝚽ᴶ, 𝐃ⱼ

That is, there are rationals μᵢ ≥ 0 with 𝐇 − Σ μᵢ𝐐ᵢ positive definite (Definition E.3 [def:cert], Lemma E.4 [lem:slemma]). By Lemma E.5 [lem:reduce], this gives (R1)ₖ and (R2)ₖ for every 2 ≤ k ≤ n−2. This is Proposition E.6 [prop:cert].

The matrices are coded exactly as in the paper:
- eq. (24) [eq:eta] for η, with the sign ± in front of the root, and eq. (25) [eq:delta] for δ and sin θ;
- Lemma 10.1 [lem:Npm] for r and N±;
- eq. (28) [eq:AB] for 𝐚_re and 𝐚_im, and eq. (44) [eq:FG] for 𝚽, 𝚽ᴶ, 𝐃 and the vector 𝐝 (`dvec` in the program);
- 𝚽ⱼ = (Rʲ)*𝚽Rʲ and 𝐃ⱼ = (R⁻ʲ)*𝐃R⁻ʲ, with R = diag(e^{2iα}, e^{−2iα}, 1) and α = π/n.

In the certificate file the lists are stored under the keys `R1,j=…` and `R2,j=…`.

**Two modes.**

- `python3 cert_W2W3.py search` builds the certificates and writes them to `certificates_W2W3.json`. For each n and each sign it bisects t ∈ [1/4, 1].
  - A box is discarded if admissibility provably fails on all of it: the radicand of (24) is negative, η < 2, δ ∉ [S, 1/8], 2δ − δ² − S < 0, or sin θ > 1/3.
  - On the other boxes, for each list not yet certified on an ancestor box, it takes the previous box's multipliers or else searches numerically at the midpoint (Nelder–Mead, floating point), and rounds μ to rationals.
  - It then checks positive definiteness on the whole box in exact interval arithmetic. Lists that fail are retried on the halves.
- `python3 cert_W2W3.py check` reads the JSON file and redoes every verification in exact rational interval arithmetic. It checks that:
  - the terminal boxes tile [1/4, 1] for each n and each sign;
  - every discarded box is provably non-admissible;
  - every terminal box has, for every list, a certificate on a box containing it.

  **This mode is the proof.** It uses no floating-point number, and how the multipliers were found plays no role. Every verification in it is an explicit test (the function `require`, which raises `CheckFailed`), not an `assert` statement, so it is also done when Python runs with `-O`; on a failure the program prints the failed test and exits with code 1.

**Arithmetic.** Real numbers are intervals with `Fraction` endpoints, rounded outwards to multiples of 2⁻⁹⁶:
- square roots via `math.isqrt`;
- π from 3.14159265358979 < π < 3.14159265358980;
- sin and cos of π/n from alternating Taylor bounds;
- complex numbers as pairs of real intervals.

Positive definiteness of every matrix in an interval box is shown by Sylvester's criterion: M₁₁ > 0, M₁₁M₂₂ − |M₁₂|² > 0 and det M > 0. Each entry is enclosed separately.

**Tests done when writing it.**
- At sample parameters for n = 10, 12, 14, the matrices 𝚽, 𝚽ᴶ, 𝐃, 𝚽₁ and 𝐃₁ agree, up to positive factors and to about 10⁻¹³, with an independent first-principles model. That model builds the group from the reflections, computes the eigenvectors of g numerically, and changes to the eigenbasis of R.
- A deliberately false list (𝚽ᴶ, −𝐃₄) cannot be certified.
- Three corrupted copies of the certificate file are rejected, with and without `python3 -O`: one with every multiplier for n = 10 set to 0 ("certificate for R1,j=2 on [20497/65536, 5125/16384] fails"), one with a terminal box removed ("boxes do not tile [1/4, 1]"), and one with a certified box marked as discarded ("box … is not provably non-admissible").

**Requirements.**
- `check`: Python 3 only (standard library).
- `search`: also numpy and scipy.

**Result of the run.** The search (run on 12 Dec 2026) took about 18 minutes on one core. On 14 Dec 2026 the list keys in the certificate file were renamed from `W2,j=…`, `W3,j=…` to `R1,j=…`, `R2,j=…`, with no other change, and the exact check was run again; it took about 4 minutes, and all checks pass. Later on 14 Dec 2026 the `assert` statements of the check mode were replaced by explicit tests, and two trivial tests were added (that the list of terminal boxes is not empty and that the last box is not degenerate); the check was run again, took about 4 minutes, and all checks pass, with the same counts as before. The full output of this last run is in `cert_W2W3_check_output.txt`.

| n | sign + : terminal boxes (discarded / certified) | certificates verified | sign − : boxes, all discarded |
|---|---|---|---|
| 10 | 105 (18 / 87) | 445 | 161 |
| 11 | 265 (21 / 244) | 1265 | 236 |
| 12 | 508 (16 / 492) | 2148 | 331 |
| 13 | 956 (18 / 938) | 3535 | 440 |
| 14 | 1110 (22 / 1088) | 4616 | 572 |

The sign − never gives an admissible parameter: every box is discarded. So the statement for "every admissible pair (±, t)" in Proposition E.6 holds, and the minus branch is in fact empty.
