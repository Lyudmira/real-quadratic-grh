import New.Seesaw.BesselGeneric
import K.Filling.RelFillingData
import K.Seesaw.RelGoodDatumExists

/-!
# Generic Bessel periods of the filling (port of compact `New/Seesaw/BesselGeneric.lean`)

Change from compact: the column counts on the places are `κΦ`. The generic lemmas of the compact
file (`Filling.Fits.poincare_bessel_normal_form`, `Filling.Fits.isGeneric_poincare`, ...) are used by
import.
-/

seal Finset.univ Finset.sum Finset.prod

namespace RealQuadraticHecke

variable {P : KParams} (D : KData P)

/-- The filling data of D fit the space Y₀ with its lattice, in the sense of `Filling.Fits`. -/
lemma KData.filling_fits : D.filling.Fits _ D.paramW D.κΦ (D.gradingY 0) (scalarFin _
  (D.latticeScale 0))⁻¹ := ⟨(D.exists_besselSystem · |>.choose_spec), rfl, D.isCuspKernel_paramW.1,
  ((D.exists_spaceY 0).choose_spec.2 D.nat_le_of_hasLogBound).2.imp fun _ ⟨b, e⟩ ↦ ⟨(b ⟨·, ·⟩),
  Unitary.toUnits (D.latticeScale 0),
  Units.ext (e ▸ congrArg (· * _) (show gradedLatticeBasis D.shape.besselIndexEquiv _ _ _ = _ by
  rw [Units.val_mul, Units.val_smul, val_toBesselH_apply_coe, ← map_inv]
  simp [← Matrix.ext_iff, Shape.besselIndexEquiv, filling, gradedLatticeBasis, besselLatticeBasis,
    Matrix.diagonal_apply, Units.smul_def, scalarFin, ← Unitary.star_eq_inv]
  and_intros <;> grind [Unitary.mem_iff]))⟩, (commute_scalarFin · |>.inv_left)⟩

/-- The isomorphism that translates a column on X₀ by the central element `KData.latticeScale` 0,
then takes its values at the class representatives in the coordinates of
`Filling.Fits.columnCoords`. -/
noncomputable def KData.columnCoords :=
  .ofBijective _ (D.centralRep.apply_bijective (D.latticeScale 0)) ≪≫ₗ D.filling_fits.columnCoords

/-- For s in 𝖦, the linear map y ↦ |𝖦|·e₀(sy) from the forms `KData.principalForms` on Y₀ to the
image of the good idempotent e₀. -/
noncomputable abbrev KData.goodProjTranslate s := (Nat.card D.G : ℂ) •
    ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀).rangeRestrict ∘ₗ D.principalRep _ s
