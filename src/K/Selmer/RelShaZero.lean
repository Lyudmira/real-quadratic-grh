import Lib.Cyclotomic.OddSha.OddShaBound

namespace RealQuadraticHecke.RelSha

open Function Ideal NeZero IsCyclotomicExtension.Rat IsDedekindDomain.HeightOneSpectrum
open Nat DirichletCharacter Finset IsDiscreteValuationRing MulAut NumberField Pointwise

attribute [local simp] smul_sum classNumber_ne_zero cycInv mul_assoc smul_smul smul_sub tateTwist

/-- In weight zero, the local conditions defining `shaOdd` impose everywhere
unramifiedness. The class number bound requires no abelian or cyclotomic
hypothesis on the CM field. -/
theorem length_shaOdd_zero_le_classNumber (E : Type) [Field E] [NumberField E]
    [IsCMField E] [Algebra E Ω] (l : ℕ) [ThePrime l] (O : Type)
    [CommRing O] [PadicIntegerRing O l] (n : ℕ) :
    Module.length O (shaOdd l E O 0 n) ≤ addVal O (classNumber E : O) := by
  choose _ _ _ _ _ d R using exists_detecting_points_hom Gal(Ω/E) ∅ 0 (by simp [iInf_of_isEmpty])
  refine .trans (And.elim (length_le_of_detecting_points (.funUnique ..)) (forall₂_and.1 fun z h ↦
    R ?_ ?_ ?_ ?_)) (addVal_le_iff_dvd.2 (d.trans (by simp)).natCast) <;> simp [shaOdd,
    mem_selmerModule_iff, shaLocalSet, inertiaAbove, placesDividing] at h <;> grind
    [FinPlace.isPlaceOver_placeOver, IsPlaceOver.valuation_natCast_lt_one_iff]

end RealQuadraticHecke.RelSha
