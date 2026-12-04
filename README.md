# The Generalized Riemann Hypothesis for parallel Hecke characters of real quadratic fields, in Lean 4

This project proves in Lean 4, taking as an explicit input the p = 2 unramified-outside-2 case of the Selmer Fitting theorem (from Dasgupta–Kakde–Silliman–Wang, Theorem 1.2, accepted at *Duke Math. J.*, arXiv:2310.16399, together with Dasgupta–Kakde, *Ann. of Math.* 2023) and twenty axioms from the published literature:

> Let K be a real quadratic field and ψ a finite-order Hecke character of K whose signs at the two real places agree.
> Then L(s, ψ) ≠ 0 for Re s > 1/2 (the pole s = 1 of the trivial character excepted), and every zero of L(s, ψ) with 0 < Re s < 1 has real part 1/2.

To our knowledge, we gave the first public proof of this result in our Zenodo preprint *From Dirichlet GRH to parallel Hecke characters of real quadratic fields* (TubbyFish Math, 28 November 2026, `doi:10.5281/zenodo.24623922`; https://tubbyfish.com/math). This repository is our Lean 4 formalization of that proof (with the three literature-input changes noted under **Layout** below). An independent proof for all totally real fields appeared the following day (AxiomMath, `erh-totally-real`).

The Lean text of `src/StatementsK.lean`, `src/MainK.lean` and `src/K`, and the documents of this repository, were written by AI models.

## Theorems

`src/StatementsK.lean` imports only Mathlib. It defines real quadratic fields, finite-order Hecke characters in ray-class form, the parallel-sign condition, the L-function, and the three statements `HeckeLNonvanishingRightOfHalf`, `HeckeLZerosOnCriticalLine` and `RealQuadraticGRH`.

`src/MainK.lean` proves

```lean
theorem realQuadraticGRH (h2 : RealQuadraticHecke.RelSha.DyadicFittingInput) :
    RealQuadraticHecke.RealQuadraticGRH
```

and the two components `heckeLFunction_ne_zero_of_half_lt_re` and `heckeLFunction_eq_zero_re`, taking the same input.

- The input `DyadicFittingInput` is the case p = 2 (unramified outside 2) of Kurihara (2025), Theorem 2.12 on the Fitting ideal of an integral Selmer module. It follows from Dasgupta, Kakde, Silliman and Wang, *The Brumer–Stark conjecture over ℤ*, Theorem 1.2 (arXiv:2310.16399, accepted at *Duke Math. J.*) combined with Dasgupta and Kakde, *Ann. of Math.* 197 (2023), Lemma A.8 and Corollary 6.2. It is passed explicitly in the type of the theorem rather than declared as an axiom.
- The twenty axioms are results from the published literature: the analytic theory of Hecke L-functions, class field theory, and six further results. `AXIOMS.md` lists each one with its source and gives the correspondence between `DyadicFittingInput` and its source.

## Build

The build needs Lean v4.35.0 (`lean-toolchain`) and Mathlib at commit 56a005855ea17e0b0958f73ec801ae140b0a1679 (`lake-manifest.json`). Run `lake exe cache get`, then `lake build`. To print the type and the axioms of the main theorem, run `lake env lean scripts/PrintAxiomsK.lean`.

A build from scratch of the 1046 files of `src` (after `lake exe cache get`) took 86 minutes of wall time and 19.2 CPU hours with 12 worker threads (`LEAN_NUM_THREADS=12`) on a 32-thread machine; the peak committed memory was 114 GB. With all 32 threads the build exceeded 150 GB of committed memory and failed, so set `LEAN_NUM_THREADS` to fit the memory available: allow about 10 GB of committed memory per thread.

## Layout

- `src/Lib`, `src/New`, `src/Main.lean`, `src/Statements.lean`: the compact edition of the Lean proof of the Generalized Riemann Hypothesis for Dirichlet L-functions, unchanged. Its own README, guide and references are in `docs/compact`. It uses only `propext`, `Classical.choice` and `Quot.sound`.
- `src/K`: the real quadratic case. It carries the argument of the compact edition over to a relative CM host over the real quadratic field.
  - `K/ClassField`, `K/Packet`, `K/Invariant.lean`, `K/Analytic.lean`: Hecke characters, the fixed packet, the selector and the analytic criterion.
  - `K/Host`, `K/Data`, `K/AuxPrimes`, `K/Scales`, `K/PrimeWindow`: the fixed field, the host family, auxiliary primes, scales and prime windows.
  - `K/Curve`, `K/Columns`, `K/Rows`, `K/Seesaw`, `K/Exchange`: frames, periods, jets, theta lifts and the exchange.
  - `K/Selmer`: the bound for the rank-zero cocycle modules and the fitted family.
  - `K/Endgame`: the determinant comparison and the main theorem.
  - `K/Imported.lean`, `K/Imported/`: the axioms.
- `paper/PAPER.md`: the manuscript of the argument. The Lean development uses other literature inputs in three places: prime windows (Thorner–Zaman and Weiss), the cocycle bound at odd primes (Kurihara's Theorem 2.12 and Deligne–Ribet), and the cocycle bound at 2 (the `DyadicFittingInput` above). The five rational-base statements assumed in the manuscript are theorems here.

## License

Apache 2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md`. The project depends on Mathlib (Apache 2.0), which it does not include.
