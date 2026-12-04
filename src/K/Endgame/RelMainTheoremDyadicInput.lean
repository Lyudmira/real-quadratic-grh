import K.Endgame.RelMainTheorem
import K.Host.RelFixedPacket
import K.Selmer.RelSelmerAssembly

/-!
# The main theorem, given the dyadic Fitting hypothesis

Every construction block is discharged: the fixed field and packet, the host
family and its frames, the prime windows, and the Selmer bound at every
coefficient prime. The only remaining hypothesis is
`RelSha.DyadicFittingInput`, the case `p = 2` of Kurihara's Theorem 2.12,
which rests on the preprints arXiv:2310.16399 and arXiv:2312.09849.
-/

universe u

namespace RealQuadraticHecke.Endgame

/-- The relative inputs, given the dyadic Fitting hypothesis. -/
theorem relativeInputs_of_dyadicFitting (h2 : RelSha.DyadicFittingInput) :
    RelativeInputs.{u} :=
  relativeInputs_of_selmer (KData.selmerBound_all h2)

/-- The generalized Riemann hypothesis for parallel finite-order Hecke
characters of real quadratic fields, given the dyadic Fitting hypothesis. -/
theorem realQuadraticGRH_of_dyadicFitting (h2 : RelSha.DyadicFittingInput) :
    RealQuadraticGRH.{u} :=
  realQuadraticGRH_of_relativeInputs (relativeInputs_of_dyadicFitting h2)

end RealQuadraticHecke.Endgame
