import New.Exchange.CharacterLiftNorm
import K.Seesaw.RelGradingsOfY
import K.Selmer.RelFitTwists
import K.Exchange.RelGridModuli

/-!
# Norm of the adjoint lift from W_j (port of the datum part of compact
New/Exchange/CharacterLiftNorm.lean)

The Rallis term, the eigensystems of the lifts, adjointness, injectivity and the Gram form of the
adjoint lift θ_j^* for the relative datum KData; the generic lemmas of the compact file
(AuxPair.adjoint_theta_eq_formLift, AuxPair.lift_auxDatum_eq_lift_modDatum,
AuxPair.levelIndicator_support_and_normSq, AuxPair.gramFactor, the LValueData lemmas) are used
by import.
-/

seal Finset.univ Finset.sum Finset.prod

namespace RealQuadraticHecke

open Fin AutChar Finset Fint Fintype Function Matrix AuxPair LevelPlaces Space Sum

seal algFormCoeff

seal petersson

variable {E r n} [Field E] [CMType E] [Fintype n] [Fintype r] [WeilData E] (O : AuxPair E r n)
  {P : KParams} (D : KData P) (ϑ : D.TameChar) {s} {j : D.LiftIndex}

/-- The term ρ(γ)⟨y', R(γ)y⟩ (`cosetTerm`, rank n' = r + t, character μ_j⁰ϑυ^{⌊n'/2⌋}, γ modulo
elements integral off 𝔪𝔪̄) divided by #(O_E/𝔪)^{n'r}, for 𝔪 = MQ. -/
noncomputable abbrev KData.rallisTerm j (V : Space _ _ s) (y' y : D.principalForms V) γ :=
  cosetTerm (card (D.Y 1)) (D.auxPair ϑ j).b (D.𝔪 ϑ 1).places.conjClosureᶜ y'.1 y γ / card
  (D.Y 1 × D.RowIndex → (D.𝔪 ϑ 1).ResRing)

/-- For each eigensystem p there is a family F such that, for every form y on Y₀ of eigensystem
p and every split w with w, w̄ not among the chosen places over g, the lift ιy for the
trivial twist has eigensystem F_w at w. -/
lemma KData.exists_isSphericalWith_iota p : ∃ F : _ → _, ∀ y ∈ D.eigenPart _ p,
  ∀ w (h : D.IsSplitOffLevel w), IsSphericalWith (rightRegular ..) h.1 (F w) (D.ι .one y).1 := by
  simp [ι, isSphericalWith_toAlgForm_iff, -Subtype.forall]
  rw [← val_last D.m]
  induction' last _ using
    induction with i ih; exact ⟨_, fun _ h _ ↦ D.isSphericalWith_of_mem_eigenPart _ h⟩
  refine ⟨_, fun y a w h ↦
    (isSphericalWith_formLift card_sum ?_ ?_ h.1 ((projOn_integrated ..).trans (congrArg _
    (projOn_name_vacElem _ ?_))) (D.isArrow_datumY _ i.2).1 (ih.choose_spec y a w h)).smul⟩
  any_goals apply HasWeight.charUnramifiedAt <;> apply (auxPair ..).tame_eq_one
  all_goals simp_all [places_levelModulus, IsSplitOffLevel, auxPair, levelPlaces]; tauto

/-- Adjointness for 1 ≤ j ≤ m: the class sum inner product of θ_j^* y with a form Ξ on V_j
equals the Petersson product on W_j of y with the theta lift θΞ for the pair (W_j, V_j). -/
lemma KData.inner_auxLift y Ξ : inner ℂ (D.auxLift ϑ j y) Ξ = (D.spaceW j).petersson y ((D.auxPair ϑ
  j).θ Ξ) := (exists_theta_to_principalForms ..).choose_spec j.2 Ξ ▸ LinearMap.adjoint_inner_left ..

/-- For 1 ≤ j ≤ m there is A ≠ 0 such that, for every tame ϑ, θ_j^* is injective on forms of
principal level g on W_j, and ⟨θ_j^* y', θ_j^* y⟩ = A·δ·∑_γ R_j(y', y, γ) for such forms,
δ = `AuxPair.gramFactor`, R_j = `KData.rallisTerm`.

How the norm of a theta lift depends on twists. -/
lemma KData.auxLift_injective_and_hasSum_inner : ∃ A ≠ 0, ∀ ϑ, Injective (D.auxLift ϑ j) ∧ ∀ x y,
  HasSum (A * (D.auxPair ϑ j).gramFactor * D.rallisTerm ϑ j _ x y ·)
  (inner ℂ (D.auxLift ϑ j x) (D.auxLift ϑ j y)) := by
  obtain ⟨C, hC, H⟩ := rallis_inner_product_euler (S :=
    D.spaceW j) (D.fitsParams_auxPair .one j).isEdge (by grind [card_rowIndex, card_V])
  use C * card (WeylIndex (D.Y 1) (D.auxPair .one j).κ), mul_ne_zero hC NeZero.out, fun ϑ ↦ ?_
  let O := D.auxPair ϑ j
  obtain ⟨A, f, c⟩ := ((D.fitsParams_auxPair ..).isEdge.isArrow O.a O.b O.auxDatum.2).1,
    O.levelIndicator_support_and_normSq
  have U y := (congrArg _ (O.adjoint_theta_eq_formLift (D.fitsParams_auxPair ϑ j)
    (D.inner_auxLift ϑ y))).trans ((ofAlgForm_toAlgForm
    ..).trans (congrArg _ (A.eq_formLift_of_coe_eq _ (A.coe_formLift _ ▸
    O.lift_auxDatum_eq_lift_modDatum _ (A y.1).1 (mem_levelSpace_formRep_iff.1 y.2)))))
  replace H (y : D.principalForms _) := H O.a O.b (isSharp_modDatum (stdSpace ..) _
    (.inr (by apply nonempty_modulus_places)) _ f (O.tame_eq_one · <|
    places_levelModulus.ge.mt ·) (by simp [↓c, prod_eq_zero_iff])) _ (mem_levelSpace_formRep_iff.1
    y.2 · ∘ by simp [O.ker_reductionK₀_eq, levelOf, funext_iff]; tauto)
  use .of_ker _ fun y z ↦ Subtype.ext ((H y).1 (Subtype.ext (U y ▸ z ▸ map_zero _))), fun x y ↦ ?_
  rw [LevelForm.inner_eq_petersson (stdSpace ..) O.isHCParam_paramV, U, U]
  exact (((H y).2 _).mul_left _).congr_fun fun _ ↦ by push_cast [gramFactor, c]; ring!

/-- Let 1 ≤ j ≤ m, w split, w, w̄ off the chosen places above g and Q, y on W_j of eigensystem
p, with Hecke polynomial P at w. Then θ_j^*y is spherical at w, eigenvalue ∏_{l<n−r}(1 −
q^{l+r/2}χ_W(w)X)·P(q^{(n−r)/2}χ_Wχ_V⁻¹(w)X); r, n ranks of W_j, V_j. -/
lemma KData.lifts_auxLift {p y} (hy : y ∈ D.eigenPart _ p) : (D.auxPair ϑ j).Lifts (D.auxLift ϑ j y)
  (p ⟨·, ·⟩) := fun w hw hS ↦ adjoint_theta_eq_formLift _ (D.fitsParams_auxPair ϑ j)
  (D.inner_auxLift ϑ y) ▸ (isSphericalWith_toAlgForm_iff ..).2 (isSphericalWith_formLift (by
    simp [AuxPair.rankDiff]) (HasWeight.charUnramifiedAt rfl rfl) (by grind
  [HasWeight.charUnramifiedAt, tame_eq_one]) hw (by simp_all [auxDatum, projOn_name_vacElem,
  places_levelModulus]) ((D.fitsParams_auxPair ϑ j).isEdge.isArrow _ _ (auxDatum _).2).1
  (D.isSphericalWith_of_mem_eigenPart _ hy ⟨hw, by simp_all [auxPair, levelPlaces]⟩))

/-- For 1 ≤ j ≤ m, the lift θ_j^* from W_j to V_j is injective on forms of parameter ς and
principal level g. -/
lemma KData.auxLift_injective : Injective (D.auxLift ϑ j) :=
  (D.auxLift_injective_and_hasSum_inner.choose_spec.2 ϑ).1

/-- For 1 ≤ j ≤ m, θ_j^* is equivariant for the product of the GL_r(𝔽_w) over the chosen w above
g: it intertwines `KData.principalRep` on forms on W_j with `AuxPair.formAction` on forms on V_j. -/
lemma KData.auxLift_principalRep s y : D.auxLift ϑ j (D.principalRep _ s y) =
  (D.auxPair ϑ j).formAction s (D.auxLift ϑ j y) := ext_inner_right ℂ
  (((formAction _).apply_bijective s).2.forall.2 fun Ξ ↦ by
  rw [inner_auxLift, ← funext (theta_mul_eq_theta_formAction _ _ (reduceFamily_liftResidue s) Ξ),
    ← (exists_theta_to_principalForms ..).choose_spec j.2]; exact
    (inner_formRep ..).trans ((innerAt_formAction ..).trans
    ((exists_theta_to_principalForms ..).choose.adjoint_inner_left ..)).symm)

end RealQuadraticHecke
