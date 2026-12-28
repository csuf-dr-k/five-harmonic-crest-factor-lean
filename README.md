# Exact Crest-Factor Minimization for Five Equal-Amplitude Harmonics in Lean

| Quantity | Exact value | Decimal approximation |
| --- | --- | ---: |
| Minimum absolute peak | $m_\star/\sqrt{10}$ | 0.7410848407 |
| Minimum conventional crest factor | $2m_\star/\sqrt{10}$ | 1.4821696814 |
| Unscaled contact height | $m_\star$ | 2.343516036 |
| Mean square for every phase choice | $1/4$ | 0.25 |
| RMS for every phase choice | $1/2$ | 0.5 |

Case A uses the first five consecutive sine harmonics starting at the fundamental,
with equal amplitudes and no DC term.

For the first five consecutive sine harmonics, each with amplitude $1/\sqrt{10}$, the minimum of the maximum absolute signal over the closed unit period and all real phase quintuples is $m_\star/\sqrt{10}$. The mean square is $1/4$ and the RMS is $1/2$ for every phase choice, so the minimum conventional crest factor is $2m_\star/\sqrt{10}$. These quantities are dimensionless under this amplitude normalization.

The unscaled height $m_\star$ is the last coordinate of the unique root of the following fourteen equations in the stated open box. Use $(D,U,V)=(1+z^2,1-z^2,2z)$ and, for the third contact, $(1+w^2,w^2-1,2w)$. Starting with $(C_0,S_0)=(1,0)$, set $(C_j,S_j)=(UC_{j-1}-VS_{j-1},VC_{j-1}+US_{j-1})$. With $(c_1,s_1)=(1,0)$, set $Q=\sum_{j=1}^5(c_j S_j+s_j C_j)D^{5-j}$ and $R=\sum_{j=1}^5 j(c_j C_j-s_j S_j)D^{5-j}$. The equations are the four circles $c_j^2+s_j^2=1$ for $j=2,3,4,5$, the five $R=0$ equations at the respective contacts, and the five signed heights $Q/D^5=(m,m,-m,m,-m)$ at $(z_1,z_2,w_3,z_4,z_5)$ in the respective charts.

| Coordinate | Lower endpoint | Upper endpoint |
| --- | ---: | ---: |
| $c_2$ | 0.88421 | 0.88424 |
| $s_2$ | 0.46705 | 0.46708 |
| $c_3$ | 0.49403 | 0.49406 |
| $s_3$ | 0.86942 | 0.86945 |
| $c_4$ | 0.24772 | 0.24776 |
| $s_4$ | −0.96884 | −0.96881 |
| $c_5$ | 0.28883 | 0.28887 |
| $s_5$ | 0.95736 | 0.95739 |
| $z_1$ | 0.15283 | 0.15287 |
| $z_2$ | 2.71225 | 2.71238 |
| $w_3$ | −0.01280 | −0.01277 |
| $z_4$ | −2.58875 | −2.58864 |
| $z_5$ | −0.31904 | −0.31900 |
| $m$ | 2.34350 | 2.34354 |

All endpoints are exact rationals. Set $\theta_j=\phi_j-j\phi_1$ for $j=2,3,4,5$. The minimum is attained precisely when the relative cosine and sine pairs are $(\varepsilon c_{2\star},\varepsilon\eta s_{2\star})$, $(c_{3\star},\eta s_{3\star})$, $(\varepsilon c_{4\star},\varepsilon\eta s_{4\star})$, and $(c_{5\star},\eta s_{5\star})$, with $\varepsilon,\eta\in\{-1,1\}$ and the starred coordinates from that root.

Proof first verified in Lean at `2026-12-22T22:14:02+00:00` (UTC). The original proof snapshot is tagged `proof-v1` at commit `d6b6ac5b339d0c9f09cf5da9113838ab58508c42`.

## Lean result

```lean
CFM.Five.caseA : ∃ q,
  CFM.Five.Contact.InBox q ∧
    CFM.Five.Contact.equations q = 0 ∧
      (∀ (r : CFM.Five.Contact.Vec), CFM.Five.Contact.InBox r ∧ CFM.Five.Contact.equations r = 0 → r = q) ∧
        CFM.Five.Feasible (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) (q 13) ∧
          CFM.Five.optimalPeak = q 13 / √10 ∧
            CFM.Five.optimalCrestFactor = 2 * (q 13 / √10) ∧
              (∃ a b c d e, CFM.Five.peak a b c d e = q 13 / √10) ∧
                ∀ (a b c d e : ℝ),
                  (∃ t ∈ Set.Icc 0 1, |CFM.Five.unitWave a b c d e t| = CFM.Five.peak a b c d e) ∧
                    q 13 / √10 ≤ CFM.Five.peak a b c d e ∧
                      (CFM.Five.peak a b c d e = q 13 / √10 ↔
                          CFM.Five.Orbit q (Real.cos (b - 2 * a)) (Real.sin (b - 2 * a)) (Real.cos (c - 3 * a))
                            (Real.sin (c - 3 * a)) (Real.cos (d - 4 * a)) (Real.sin (d - 4 * a)) (Real.cos (e - 5 * a))
                            (Real.sin (e - 5 * a))) ∧
                        CFM.Five.rms a b c d e = 1 / 2 ∧ CFM.Five.crestFactor a b c d e = 2 * CFM.Five.peak a b c d e
```

Transitive axioms: Classical.choice, Quot.sound, propext.

The exact source and dependency pins are listed in `SHA256SUMS` and `lake-manifest.json`.

## Reproduce

On Linux, install Git, Bash, Python 3.11 or later, and [Elan](https://lean-lang.org/install/manual/).
Clone this repository, check out the commit you want to verify, and run `bash verify.sh` from the repository root.
The verifier fetches the pinned dependencies and the official Mathlib cache,
recreates any generated certificates, builds the required libraries, and compares
the elaborated statements and transitive axioms with the recorded results.
Lake builds the `MathResearch` library as part of verification.
The main declaration is in `Research/Claim/Main.lean`.
The dependency report, axiom audit, and `verification-receipt.json` are written under `verification-run/`.

Allow at least 15 GiB for Lean, Mathlib and a fresh package checkout. The first run
requires an internet connection for the pinned downloads.

See the [optional certificate regeneration instructions](Research/Claim/REPLICATION.md).

## Citation and license

Use `CITATION.cff` for attribution. See `LICENSE` for reuse terms.

The source credits lemmas adapted from the [two-harmonic Lean proof](https://github.com/csuf-dr-k/two-harmonic-crest-factor-lean/blob/c08c67e5033821650e32a1687db20511fa218a65/Research/Claim/Main.lean) by Keaton Coletti and Pawel Kalczynski (Apache-2.0).

## Prior numerical results

Ojarand, Min, and Annus reported a numerical crest-factor estimate for five equal-amplitude consecutive harmonics in Table 2. This repository gives the exact global minimum and a Lean-verified description of every minimizing phase vector. [Ojarand, Min, and Annus (2014), Table 2](https://doi.org/10.1088/0967-3334/35/6/1019).

## References

- Periodic signals with minimal power fluctuations. https://doi.org/10.1121/1.401678
- Crest factor optimization of the multisine waveform for bioimpedance spectroscopy. https://doi.org/10.1088/0967-3334/35/6/1019
- Crest-factor minimization using nonlinear Chebyshev approximation methods. https://doi.org/10.1109/19.119778
- Improved crest factor minimization of multisine excitation signals using nonlinear optimization. https://doi.org/10.1016/j.automatica.2022.110654
