import K.Selmer.RelShaWeightBound
import K.Selmer.RelShaPieceQuad
import K.Selmer.RelShaPieceCongr
import K.Selmer.RelShaPieceCompare
import K.Selmer.RelShaPieceDyadic

/-!
# The positive-weight bound at every coefficient prime, given the dyadic Fitting hypothesis

The three pieces at odd primes are proved. The piece at 2 follows from the
same comparison argument once the integral Selmer Fitting statement is
available at 2; that statement is the explicit hypothesis
`DyadicFittingInput` (`K/Selmer/RelShaDyadicInput.lean`).
-/

noncomputable section
open NumberField IsDiscreteValuationRing

namespace RealQuadraticHecke.RelSha

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : ThePrime 2 := @ThePrime.mk 2 ⟨Nat.prime_two⟩

variable (E : Type) [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]

/-- Piece 4 (the prime 2), given the dyadic Fitting hypothesis. -/
theorem weightDyadicPiece (h2 : DyadicFittingInput)
    (h5040 : ∃ ζ : E, IsPrimitiveRoot ζ 5040) (e : ℕ) (he : 1 ≤ e) :
    WeightDyadicPiece E e :=
  weightDyadicPiece_of_quadratic_comparison E h5040 e (weightQuadraticPiece E h5040 e he)
    (fun v w a hv hw hc hne hval n ↦
      weightComparison_of_fitting E h5040 e he 2 (integralSelmerFittingAt h2 2)
        (weightCongruencePiece E h5040 e he) v w a hv hw hc hne hval hv hw n)

/-- The simultaneous positive-weight bound at all coefficient primes, given
the dyadic Fitting hypothesis. -/
theorem exists_weightBound (h2 : DyadicFittingInput)
    (h5040 : ∃ ζ : E, IsPrimitiveRoot ζ 5040) (e : ℕ) (he : 1 ≤ e) :
    ∃ A : ℕ, A ≠ 0 ∧ Real.log (A : ℝ) ≤ weightBudget E e ∧ WeightBound E e A :=
  exists_weightBound_of_pieces E h5040 e he (weightQuadraticPiece E h5040 e he)
    (weightCongruencePiece E h5040 e he) (weightComparisonPiece E h5040 e he)
    (weightDyadicPiece E h2 h5040 e he)

end RealQuadraticHecke.RelSha
