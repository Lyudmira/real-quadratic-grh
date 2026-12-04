import Lib.CM.FormalGroup.FormalHeight
import Lib.CM.LocalHeight.IntegralParameter
import Lib.Shimura.ComplexTheta.ThetaDimension

/-!
# The fixed constant of the CM theta functions of `K = ℚ(√-d)`

The vacuum generator of the relative host (`KParams.isJetConjugate_generator`,
`K/Curve/RelConjugateGenerator.lean`; compact `Parameters.exists_isJetConjugate_generator`) bounds
its values by `exp(C N²)` with a constant `C` built from one compactness bound of the CM curve
of `K`: the shifted theta functions `exp(−B(a,a)/2) θ(a)` of the finitely many Galois conjugates of
the CM curve are bounded on `ℂ`. That bound depends only on `d`; it is chosen here, before the
relative parameters `KParams` (`K/Data/RelData.lean`), so that the constant `P.c` of the scale
conditions of `KData` contains it (compact: `Parameters.c` contains the generator's constant,
because compact's `Data` is defined after the generator).

* `cmCurveD d`: the CM datum of lattice `Ω₀ 𝓞_K` (the same choice as `KParams.cmCurve`);
* `cmThetaNorms d p`: the norms of the shifted theta functions of the CM data whose invariant `a₁`
  is a root of `p`;
* `exists_cmBound d`, `cmBoundD d`: a polynomial `p ≠ 0` with `p(a₁) = 0` and an upper bound of
  `cmThetaNorms d p`.
-/

noncomputable section

open Polynomial Set.Notation

namespace RealQuadraticHecke

variable (d : ℕ) [PrimeSevenModEight d]

/-- A chosen CM datum whose lattice is `Ω₀ 𝓞_K` (the choice of `KParams.cmCurve`). -/
def cmCurveD : CMLattice d := (@QuadField.exists_latticeModule_eq_scaledIdeal d _ 1).choose

/-- The norms `|exp(−B(a,a)/2) θ(a)|`, `a ∈ ℂ`, of the shifted theta functions of the CM data whose
invariant `a₁` is a root of `p`. -/
abbrev cmThetaNorms (p : ℚ[X]) : Set ℝ :=
  ⋃ x : p.rootSet ℂ ↓∩ Set.range (@CMLattice.a₁ d), Set.range fun a ↦
    ‖((CMLattice.monomialDeg (1, 0)) • x.2.choose.hermitianForm).thetaShift a
      (x.2.choose.monomialSection (1, 0)) 0‖

/-- The invariant `a₁` of the CM curve is algebraic, and the shifted theta functions of the
conjugate curves are bounded. -/
lemma exists_cmBound : ∃ M : ℝ, ∃ p : ℚ[X], (p ≠ 0 ∧ aeval (cmCurveD d).a₁ p = 0) ∧
    M ∈ upperBounds (cmThetaNorms d p) :=
  (isAlgebraic_of_padic fun _ ↦ @CMLattice.norm_a₁_le_one _ _ (cmCurveD d) _ _ ⟨_⟩).elim
    fun p hp ↦ ((isCompact_iUnion fun x : p.rootSet ℂ ↓∩ Set.range (@CMLattice.a₁ d) ↦
      IsAppellHumbert.isCompact_range_norm_thetaShift
        (x.2.choose.monomialSection_mem (1, 0))).bddAbove).imp fun M hM ↦ ⟨p, hp, hM⟩

/-- The compactness bound of the CM theta functions of `K` (fixed: depends only on `d`). -/
def cmBoundD : ℝ := (exists_cmBound d).choose

lemma cmBoundD_spec : ∃ p : ℚ[X], (p ≠ 0 ∧ aeval (cmCurveD d).a₁ p = 0) ∧
    cmBoundD d ∈ upperBounds (cmThetaNorms d p) :=
  (exists_cmBound d).choose_spec

end RealQuadraticHecke
