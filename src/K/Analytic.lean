import K.Imported

/-!
# Analytic closing step

This file contains the formal deduction of the critical-line statement from right-half-plane
nonvanishing and the classical functional equation (`math/PAPER-readable.md` §13;
`math/PAPER-working.md` §T.1). It is independent of the geometric and Selmer constructions that
establish the right-half-plane estimate.
-/

noncomputable section

open Complex

universe u

namespace RealQuadraticHecke

open FiniteOrderHeckeCharacter

/-- Right-half-plane nonvanishing, applied also to the contragredient character, and the Hecke
functional equation put every critical-strip zero on `re s = 1/2`. -/
theorem zerosOnCriticalLine_of_nonvanishing
    (h : HeckeLNonvanishingRightOfHalf.{u}) :
    HeckeLZerosOnCriticalLine.{u} := by
  intro K _ _ hK ψ hψ s hs0 hs1 hzero
  by_contra hhalf
  have hslt : s.re < 1 / 2 := by
    by_contra hnlt
    have hgt : 1 / 2 < s.re := lt_of_le_of_ne (le_of_not_gt hnlt) (Ne.symm hhalf)
    exact (h K hK ψ hψ s hgt (Or.inr (by
      intro hs
      have h1 : s.re = (1 : ℂ).re := congrArg Complex.re hs
      simp only [one_re] at h1
      linarith))) hzero
  have hreflect : ψ.dual.LFunction (1 - s) = 0 :=
    Imported.heckeLFunction_zero_reflection ψ s hs0 hs1 hzero
  have hre : 1 / 2 < (1 - s).re := by
    rw [sub_re, one_re]
    linarith
  have hparallel : ψ.dual.HasParallelInfinityType :=
    hasParallelInfinityType_dual hψ
  have hpole : (1 - s : ℂ) ≠ 1 := by
    intro heq
    have h1 : (1 - s).re = (1 : ℂ).re := congrArg Complex.re heq
    rw [sub_re, one_re] at h1
    linarith
  exact (h K hK ψ.dual hparallel (1 - s) hre (Or.inr hpole)) hreflect

/-- Packaging of the two public conclusions once the main nonvanishing theorem is available. -/
theorem realQuadraticGRH_of_nonvanishing
    (h : HeckeLNonvanishingRightOfHalf.{u}) : RealQuadraticGRH.{u} :=
  ⟨h, zerosOnCriticalLine_of_nonvanishing h⟩

end RealQuadraticHecke
