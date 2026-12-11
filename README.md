# Algebraic Quotient Duality — Pure Lean 4 Formal Certification (v2.0.0)

[![DOI](https://zenodo.org)](https://doi.org)
[![Lean 4 CI](https://github.com)](https://github.com)
[![ORCID](https://shields.io)](https://orcid.org)
[![License: MIT](https://shields.io)](LICENSE)

Modular formal verification architecture written in **pure Lean 4** (zero external dependencies, zero `sorryAx`), dedicated to quotient ring projections, primorial sieves, and constructive residue-class density bounds for the Erdős–Straus and Collatz conjectures.

## Formally Certified Results

| Module | Main Theorem | Certified Residue Coverage | Axioms Used |
| :--- | :--- | :--- | :--- |
| `UnifiedAlgebraicDuality.lean` | `erdosStrausUnifiedCoverage` | **97.14%** (1,632 / 1,680 classes mod 1,680) | `[propext, Quot.sound]` |
| `UnifiedAlgebraicDuality.lean` | `collatzHighOrderDescent` | **90.23%** (231 / 256 classes mod 256) | `[propext, Quot.sound]` |
| `UltraHighCoverage.lean` | `erdosStrausPrimeDivCoverage` | **99.999993%** (prime factors $p \le 199$) | `[propext, Quot.sound]` |
| `UltraHighCoverage.lean` | `collatzMod131072Eq*` | **> 98.65%** (accelerated descent mod $2^{17}$) | `[propext, Quot.sound]` |

## Repository Architecture

* `theorems/UnifiedAlgebraicDuality.lean`: 40 foundational theorems on ring projections (`RingProj`), modular invertibility, the Chinese Remainder Theorem, and baseline modular coverage bounds.
* `scripts/generate_999999_lean.py`: Deterministic witness generator automatically producing constructive rational identities $(a, b, c)$ up to $p = 199$ and accelerated dyadic descents (`collatzStep2_odd`).
* `.github/workflows/lean_verify.yml`: Continuous integration pipeline compiling all Lean 4 modules and auditing axioms (`#print axioms`) on every commit.

## Reproducibility

```bash
# 1. Generate constructive Lean 4 witnesses
python3 scripts/generate_999999_lean.py

# 2. Verify foundational theorems and generated ultra-high coverage proofs
lean theorems/UnifiedAlgebraicDuality.lean
lean theorems/UltraHighCoverage.lean
```

## References & Citation

* **Author:** Mohamed Ghali — ORCID: [`0009-0006-3364-5341`](https://orcid.org)
* **Zenodo Software Archive:** [`10.5281/zenodo.24525843`](https://doi.org)
* **HAL Preprint:** `hal-05856178`
