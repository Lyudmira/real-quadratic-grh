import K.Curve.RelConjugateGenerator
import New.Curve.IntegralVacuum

/-!
# Integrally scaled vacuum and standard data (port of compact `New/Curve/IntegralVacuum.lean`)

The generic `isAdmissibleComb_name` of the compact file is used by import. The host-dependent part,
for frames of constants `Cfr, Qfr` (`KHost.HasFrames`): `KHost.vacuumScale` (compact
`Parameters.vacuumScale`; the scale is that of `KParams.exists_isJetConjugate_generator` when the host
has such frames, and `1` otherwise), `KHost.intVacuum`, `KHost.integralAfter`,
`KHost.standardData`, `KHost.kappa₀_ne_zero`, `KHost.intVacuum_finVec_eq_prod`,
`KHost.norm_intVacuum_le` and `KHost.norm_intVacuum_le_one` (with the hypothesis
`H.HasFrames Cfr Qfr`; the constant of the first is the uniform `C` of the generator),
`KHost.norm_dataInner_le`, `KHost.exists_intVacuum_ne_zero` (compact names).
-/
noncomputable section

open Ideal Fintype Int Modulus NumberField

namespace RealQuadraticHecke

namespace KHost

variable {P : KParams} {S c A : ℕ} [NeZero A] (H : KHost P S c A) (Cfr Qfr : ℕ)

/-- The scaling factor `κ₀` of the vacuum (compact `Parameters.vacuumScale`): the number `c` of
`KParams.exists_isJetConjugate_generator` for the standard space of rank one, when the host has
frames of constants `Cfr, Qfr` (`KHost.HasFrames`); `1` otherwise. The frame constants are fixed
for the host family, so the bounds below are uniform in the level. -/
def vacuumScale : ℂ :=
  if h : H.HasFrames Cfr Qfr then
    ((P.isJetConjugate_generator Cfr Qfr H h).choose_spec (stdSpace H.E Unit)).1.choose
  else 1

variable {n : Type} [Fintype n] {ε : n → ℤˣ} (V : Space H.E n ε)

/-- The scaled vacuum `θ° = κ₀^n · vac` of `V` (compact `Parameters.intVacuum`). -/
def intVacuum := H.vacuumScale Cfr Qfr ^ card n • V.vacElem

omit [Fintype n] in
/-- The finite adelic vectors `x` with `δ x_i` integral at every finite place satisfying `S'`
(compact `Parameters.integralAfter`). -/
def integralAfter (δ : 𝓞 (QuadField P.d)) (S' : FinPlace H.E → Prop) :
    AddSubgroup (n → 𝔸f H.E) := by
  use! {x | ∀ i w, S' w → Valued.v (evalAt w (algebraMap (QuadField P.d) H.E δ * x i)) ≤ 1} <;>
    simp_all [-map_mul, mul_add, Valued.v.map_add_le]

/-- The standard data at `p` (compact `Parameters.standardData`): the least `ι⁻¹𝔬`-submodule of
`𝒮(V)` containing `θ°` and stable under the translations `ϱ(αx)`, `δx` integral above `p`. -/
def standardData {p} [Fact p.Prime] [PadicPlace p] (δ : 𝓞 (QuadField P.d)) :=
  Submodule.span embValRing {V.finHeisOp x (H.intVacuum Cfr Qfr V) | x ∈
    H.integralAfter (n := n) δ (↑p ∈ ·.1)}

/-- `κ₀ ≠ 0` (compact `Parameters.kappa₀_ne_zero`). -/
@[simp] lemma kappa₀_ne_zero : H.vacuumScale Cfr Qfr ≠ 0 := by
  unfold vacuumScale
  split_ifs with h
  · exact ((P.isJetConjugate_generator Cfr Qfr H h).choose_spec
      (stdSpace H.E Unit)).1.choose_spec.1
  · exact one_ne_zero

variable {V} [V.IsStd]

/-- (compact `Parameters.intVacuum_finVec_eq_prod`) -/
lemma intVacuum_finVec_eq_prod {x} : H.intVacuum Cfr Qfr V (finVec x) = ∏ i,
    H.vacuumScale Cfr Qfr * (stdSpace H.E Unit).vacElem (finVec fun _ ↦ x i) := by
  simp [intVacuum, Space.vacElem_apply_eq_prod_lineTheta, Space.IsStd.signs_eq_one V,
    Space.IsStd.point_eq_one, finVec, signedSpace, Space.vecAtPoint]

/-- `|σ(κ₀^{|n|} vac(x))| ≤ exp(C N²)^{|n|}`, `C = jetConstN Cfr Qfr` the uniform constant of
`KParams.isJetConjugate_generator` (compact `Parameters.norm_intVacuum_le`). -/
lemma norm_intVacuum_le (hF : H.HasFrames Cfr Qfr) {x} (σ : ℂ ≃ₐ[QuadField P.d] ℂ) :
    ‖σ (H.intVacuum Cfr Qfr V (finVec x))‖ ≤
      .exp (P.jetConstN Cfr Qfr * P.Ns S c A ^ 2) ^ card n := by
  grw [intVacuum_finVec_eq_prod, map_prod, norm_prod, vacuumScale, dite_cond_eq_true (eq_true hF),
    ((P.isJetConjugate_generator Cfr Qfr H hF).choose_spec _).1.choose_spec.2.2]
  simp

/-- `|ι(κ₀^{|n|} vac(x))|_p ≤ 1` (compact `Parameters.norm_intVacuum_le_one`). -/
lemma norm_intVacuum_le_one (hF : H.HasFrames Cfr Qfr) {x p} [Fact p.Prime] [PadicPlace p] :
    ‖ιₚ (H.intVacuum Cfr Qfr V (finVec x))‖ ≤ 1 := by
  have h := ((P.isJetConjugate_generator Cfr Qfr H hF).choose_spec
      (stdSpace H.E Unit)).1.choose_spec.2.1
  grw [intVacuum_finVec_eq_prod, map_prod, norm_prod, Finset.prod_le_one₀]
  · exact fun _ _ ↦ norm_nonneg _
  · intro i _
    simp only [vacuumScale, hF, ↓reduceDIte]
    exact h p _

open algebraMap in
/-- (compact `Parameters.norm_dataInner_le`) -/
lemma norm_dataInner_le {f M} (h : ∀ x, ‖f (finVec x)‖ ≤ M) : ‖V.dataInner f f‖ ≤
    M ^ 2 := V.dataInner_eq_quotMean .. ▸ norm_quotMean_le _ (isClosed_property (.piMap fun _ ↦
  denseRange_Φ.prodMap denseRange_id) (by apply isClosed_le <;> fun_prop) fun p ↦ by
  grw [← h (finCoord fun i ↦ (0, (-p i).1 + (p i).2)), ← V.apply_vecAtPoint_add _ (-p · |>.1)]
  simp [Space.vecAtPoint, Space.IsStd.point_eq_one, finVec.eq_unfold, Pi.add_def, Prod.add_def, sq,
    Pi.zero_def])

/-- (compact `Parameters.exists_intVacuum_ne_zero`) -/
lemma exists_intVacuum_ne_zero : ∃ x, H.intVacuum Cfr Qfr V (finVec x) ≠ 0 := by
  simpa [intVacuum] using (H.norm_dataInner_le (V := V) (f := V.vacElem) (M := 0)).mt

end KHost

end RealQuadraticHecke
