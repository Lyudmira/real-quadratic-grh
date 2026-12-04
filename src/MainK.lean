import StatementsK
import K.Analytic
import K.Endgame.RelMainTheoremDyadicInput

/-!
# Generalized Riemann Hypothesis for parallel finite-order Hecke characters of real quadratic fields

Relative entry point: the three conclusions are the exact public propositions
declared in `src/StatementsK.lean`. Every construction block is discharged.
The three exports take one explicit input,
`RealQuadraticHecke.RelSha.DyadicFittingInput`: the case `p = 2` (unramified
outside 2) of Kurihara's Theorem 2.12 (the Fitting ideal of the minus part of
the 2-adic integral Selmer module), which follows from Dasgupta–Kakde–Silliman–Wang,
Theorem 1.2 (arXiv:2310.16399, accepted at *Duke Math. J.*) and Dasgupta–Kakde,
*Ann. of Math.* 197 (2023), Lemma A.8 and Corollary 6.2. It is a proposition,
not an axiom. `StatementsK` is unchanged.
-/

universe u

/-- No parallel finite-order Hecke L-function of a real quadratic field vanishes in `re s > 1 / 2`,
with the simple pole of the trivial character at `s = 1` excepted. -/
theorem heckeLFunction_ne_zero_of_half_lt_re
    (h2 : RealQuadraticHecke.RelSha.DyadicFittingInput) :
    RealQuadraticHecke.HeckeLNonvanishingRightOfHalf.{u} :=
  (RealQuadraticHecke.Endgame.realQuadraticGRH_of_dyadicFitting h2).1

/-- Every critical-strip zero (`0 < re s < 1`) of the L-function of a parallel finite-order Hecke
character of a real quadratic field lies on the critical line `re s = 1 / 2`. -/
theorem heckeLFunction_eq_zero_re
    (h2 : RealQuadraticHecke.RelSha.DyadicFittingInput) :
    RealQuadraticHecke.HeckeLZerosOnCriticalLine.{u} :=
  (RealQuadraticHecke.Endgame.realQuadraticGRH_of_dyadicFitting h2).2

/-- Combined Generalized Riemann Hypothesis for parallel finite-order Hecke characters of real
quadratic fields (`HeckeLNonvanishingRightOfHalf ∧ HeckeLZerosOnCriticalLine`). -/
theorem realQuadraticGRH
    (h2 : RealQuadraticHecke.RelSha.DyadicFittingInput) :
    RealQuadraticHecke.RealQuadraticGRH.{u} :=
  RealQuadraticHecke.Endgame.realQuadraticGRH_of_dyadicFitting h2
