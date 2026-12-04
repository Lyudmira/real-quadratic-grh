import K.Selmer.RelShaCommonInteger

/-! Interfaces between the parts of the Selmer block: the length bound at one positive weight,
uniform in the prime, the coefficient ring and the depth, and its logarithmic budget. -/

noncomputable section

open NumberField IsDiscreteValuationRing

namespace RealQuadraticHecke.RelSha

/-- The length bound at the weight `e` by the integer `A`, for every prime `l` (including `2`),
every coefficient ring `O` over `ℤ_l` and every depth `n`. -/
def WeightBound (E : Type) [Field E] [NumberField E] [IsCMField E] [Algebra E Ω] (e A : ℕ) :
    Prop :=
  ∀ (l : ℕ) [ThePrime l] (O : Type) [CommRing O] [PadicIntegerRing O l] (n : ℕ),
    Module.length O (shaOdd l E O e n) ≤ addVal O (A : O)

/-- The logarithmic budget at the weight `e`:
`100 [E:ℚ] (e + 1) (1 + log (4 [E:ℚ] (e + 2)) + log (2 |disc E|))`. -/
def weightBudget (E : Type) [Field E] [NumberField E] (e : ℕ) : ℝ :=
  100 * Module.finrank ℚ E * (e + 1) *
    (1 + Real.log (4 * Module.finrank ℚ E * (e + 2)) + Real.log (2 * |(discr E : ℝ)|))

end RealQuadraticHecke.RelSha
