# Uniform Pointwise Fourier Decay for Supercritical Tilted 3-Adic Syracuse Measures

Syed Abdur Rehman Ali · [ORCID 0009-0004-6611-2918](https://orcid.org/0009-0004-6611-2918)

Archived on Zenodo · [DOI 10.5281/zenodo.24605430](https://doi.org/10.5281/zenodo.24605430)

For independent positive geometric exponents of mean $\alpha>\log_2 3$, the depth-$d$ Syracuse law satisfies

$$
\max_{3\nmid\xi}|\widehat\mu_d(\xi)|\le 2d^{-\gamma}
\qquad(d\ge1)
$$

for some $\gamma>0$. The proof combines a two-step pairing at a stopping scale with a valuation-overshoot estimate. It applies to the contracting positive-tilt window and to the classical geometric endpoint $\alpha=2$.

| Mean $\alpha$ | Certified $\gamma$ | Base cutoff | Induction multiplier upper bound |
|---:|---:|---:|---:|
| 2.00 | 0.000944150 | 1048576 | 0.999968 |
| 1.85 | 0.000885533 | 1048576 | 0.999950 |
| 1.77 | 0.000823384 | 1048576 | 0.999955 |
| 1.65 | 0.000636015 | 524288 | 0.999998 |

## Verify

Use Python 3.9+ with `mpmath` installed (`python -m pip install mpmath`). From the repository root, run

```sh
python verify/verify_theorem.py
```

The script recomputes the interval inequalities from exact rational parameters and runs independent finite arithmetic controls. It requires no network access once the dependency is installed. The paper proves the structural and stopping-time lemmas and explains why the certified checks apply at every depth above the cutoff.

### Lean 4 formalization

A complete, `sorry`-free Lean 4 (`v4.37.0-rc1` + Mathlib4) formalization of Theorem 1 lives in [`lean/`](lean/). To build and verify it:

```sh
cd lean
lake exe cache get
lake build SyracuseFourier.MainTheorem
```

`SyracuseFourier.main_theorem` depends only on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Repository map

| Path | Contents |
|---|---|
| [paper/main.pdf](paper/main.pdf) | Research note and proof |
| [paper/main.tex](paper/main.tex) | Self-contained LaTeX source |
| [lean/](lean/) | Lean 4 / Mathlib4 formalization of Theorem 1 (`Defs`, `Pairing`, `Escape`, `Induction`, `MainTheorem`) |
| [verify/verify_theorem.py](verify/verify_theorem.py) | Certificate verifier and finite controls |
| [verify/certificates.json](verify/certificates.json) | Rational parameters and outward bounds |
| [MILESTONE_LOG.md](MILESTONE_LOG.md) | Technical record of the barriers tested |
| [LICENSE](LICENSE) | MIT license |

To rebuild with a standard TeX Live installation, run the LaTeX command twice.

```sh
cd paper
pdflatex -halt-on-error -interaction=nonstopmode main.tex
```

## Scope

The theorem concerns primitive pointwise Fourier coefficients of an IID Syracuse law. The exponent at $\alpha=2$ is weaker than Tao's published super-polynomial estimate. Stronger decay at positive tilts, summability of the Lindley-pruned weighted shells, and convergence of densities in TV remain open here. Natural density for deterministic Collatz trajectories and the full conjecture are outside the theorem. The immediate mathematical targets are a uniform lower-tail estimate on the number of disjoint good visits and a summable bound on the pruned primitive shell.

## Acknowledgments

Prepared with help from GPT-6.2 Sol, GPT-6.2 Astra, and Gemini Neon.
