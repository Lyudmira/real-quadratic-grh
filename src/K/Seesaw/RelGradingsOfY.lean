import New.Seesaw.GradingsOfY
import K.Exchange.RelAlgebraicPartDefs

/-!
# Levels, data, the indefinite chain of lifts and the gradings of `Y_k` (port of compact
`New/Seesaw/GradingsOfY.lean`)

For the relative datum `KData`: the inclusions `Y_j ↪ Y_{j+1}`, the levels `𝒥_j`, the finite data
`Υ_j`, the theta kernels and lifts of the chain on the spaces `Y_j`, the chain `ι`, its equivariance,
its restriction to the level forms, the gradings of `Y_k` (constant `−(ȷ g ϖ)⁻¹`, `ϖ` the purely
imaginary generator of the different of the host, field `KHost.different_eq`), the pair
evaluations. The host-generic `blockNumber`, `card_parabolic_blockNumber` and the `LevelPlaces`
lemmas are used as they are.
-/

noncomputable section

open Fin Kf MatMul Matrix NeZero

namespace RealQuadraticHecke

namespace KData

variable {P : KParams} {D : KData P} (ϑ : D.TameChar) (j : ℕ) (s : D.G)

/-- The inclusion of `Y_j` in `Y_{j+1}` (compact `Data.inclY`). -/
abbrev inclY (j : ℕ) : D.Y j ↪ D.Y (j + 1) := .inl

lemma liftTamePart_eq_of_mem_Q (w : ϑ.Q) : D.liftTamePart ϑ j w =
    ϑ.ψ w := by simp [liftTamePart, IsChosen, D.levelNorm_mem_and_notMem_of_mem_Q ϑ]

/-- The level `𝒥_j` (compact `Data.levelY`). -/
abbrev levelY := levelOf (n := D.Y j) (D.levelPlaces ϑ).placeAt ⊥

lemma levelY_le_chosenLevel : levelY ϑ j ≤ D.chosenLevel :=
  Subgroup.map_mono fun _ e ↦ congr(($e <| .inl ·))

/-- The finite datum `Υ_j` (compact `Data.upsilonY`). -/
def upsilonY := delta% vacuumDatum (D.spaceY j) (D.spaceY _) (D.𝔪 ϑ 1)
  (Pi.single (inclMatrix _ (D.inclY j)) 1)

/-- The theta kernel of the pair `(Y_j, Y_{j+1})` (compact `Data.thetaKernelY`). -/
abbrev thetaKernelY := pairThetaKer (D.spaceY j) (D.spaceY (j + 1))
  (rankTwist (D.chainChar ϑ (j + 1)) (D.Y j)) (rankTwist (D.chainChar ϑ (j + 1)) (D.Y (j + 1)))

/-- The tame part of `μ⁰_{j+1} ϑ^{j+1}` (compact `Data.liftTame`). -/
abbrev liftTame := D.liftTamePart (.pow ϑ (j + 1)) (j + 1)

/-- (compact `Data.thetaKernelY_omega_upsilonY`) -/
lemma thetaKernelY_omega_upsilonY {k k' g g'} (e : reduceFamily _ k = g) (e' :
    reduceFamily (D.levelPlaces ϑ).placeAt k' = g') (h : ∀ x, (g' x).1.submatrix id (D.inclY j) =
    inclMatrix _ (D.inclY j) * (g x).1) : (thetaKernelY ϑ j).ω ((1, k), 1, k') (upsilonY ϑ j) =
    (∏ x, liftTame ϑ j _ (g' x).1.det / liftTame ϑ j _ (g x).1.det) • upsilonY ϑ j := by
  subst_vars; simp [upsilonY, ← modDatum_vacVector]
  rw [pairWeil_modDatum_single _ _
    ((Modulus.matrix_ext_modulusResidue (D.levelPlaces ϑ).apart.1).2 fun x ↦ ?_)]
  simp [D.hasWeight_liftChar.hasWeight_rankTwist.apply_det_eq_prod (auxPair ..).apart.1
    (AuxPair.tame_eq_one _), -_root_.mul_inv_rev]; rfl
  simp [← map_inv, map_inclMatrix]
  erw [← h, ← mul_inclMatrix]; simp [reduceFamily]

instance instNonemptyY : Nonempty (D.Y j) := .map (BlockIndex.firstBlock j) inferInstance

/-- The forms on `U(Y_j)` of type `paramY` (compact `Data.FormY`). -/
abbrev FormY := (D.spaceY j).Form (typeKernel (D.paramY j) _)

/-- The datum of lift `j + 1` (compact `Data.datumY`). -/
abbrev datumY := ((D.spaceY j).hom (D.spaceY (j + 1))).integrated
  (polyVector _ (D.gridHarmonic 0 false true j false 0 j 0 _)) (upsilonY ϑ j)

/-- (compact `Data.isArrow_datumY`) -/
lemma isArrow_datumY {j} (hj : j < D.m) : IsArrow (thetaKernelY ϑ j) (typeKernel (D.paramY j)
    _) (typeKernel (D.paramY _) _) (datumY ϑ j) ∧ IsArrow (thetaKernelY ϑ j).swap
    (star (typeKernel (D.paramY _) _)) (star (typeKernel (D.paramY j) _)) (datumY ϑ j) :=
  (D.paramsCorrespond_grid false _ _ _ _ rfl).isEdge_jointHarmonic.isArrow _ _ (upsilonY ..).2

/-- Lift `j + 1` (compact `Data.liftY`). -/
def liftY : D.FormY j →ₗ[ℂ] D.FormY (j + 1) :=
  (stdLevelIndex (levelY ϑ j) : ℂ) • formLift (thetaKernelY ϑ j) _ _ (datumY ϑ j)

/-- (compact `Data.lastResLevel`) -/
def lastResLevel : Subgroup (∀ x, GL (D.Y D.m) (ResField ((D.levelPlaces ϑ).placeAt x))) :=
  .pi .univ fun x ↦ parabolic (blockNumber _) ⊓ bif x.isLeft then ⊥ else ⊤

/-- The chain of the first `j` lifts (compact `Data.liftChainY`). -/
def liftChainY : D.principalForms (D.spaceY 0) →ₗ[ℂ] D.FormY j :=
  compUpTo (liftY ϑ) j ∘ₗ (D.principalForms _).subtype

/-- The chain of lifts `ι_μ` (compact `Data.ι`). -/
def ι := (Space.toAlgForm _ D.isHCParam_Y).1 ∘ₗ liftChainY ϑ _

/-- (compact `Data.algFormRep_iota`) -/
lemma algFormRep_iota y k g (e : reduceFamily (D.levelPlaces ϑ).placeAt k = g) (h : ∀ x, (g
    x).1.BlockTriangular (blockNumber _)) (h' : ∀ x, (g (.inl x)).1.submatrix (BlockIndex.firstBlock
    _) (BlockIndex.firstBlock _) = (s x).1) : algFormRep _ _ k.1 (ι ϑ y) = (∏ x, ∏ l : Fin _,
    liftTame ϑ l _ ((g x).1.toSquareBlock (blockNumber _) l.succ).det) •
      ι ϑ (D.principalRep _ s y) := by
  erw [← Space.toAlgForm_formRep D.isHCParam_Y, ← map_smul]; apply congrArg
  have a := @isArrow_datumY _ D ϑ; generalize D.m = j at *
  induction' j with j ih
  simpa [prod_univ_zero] using! (apply_liftResidue_eq y k (funext (Units.ext <| (e ▸ h') ·))).symm
  have b x l : ((g x).1.toBlocks₁₁.toSquareBlock (blockNumber j) l).det = _ :=
    (det_submatrix_equiv_self · ((g x).1.toSquareBlock (blockNumber _) l.castSucc)) (.trans
    (.ofInjective _ (Sum.inl_injective.comp (by simp))) (.subtypeEquivRight (by simp! [eq_comm])))
  have t x : (g x).1.toBlocks₁₁.BlockTriangular (blockNumber j) := by tauto
  have d x := by simpa [prod_univ_castSucc, ← b, ← by simpa using (t x).det_fintype] using (h
      x).det_fintype
  have u x := left_ne_zero_of_mul (d x ▸ (g _).det_ne_zero)
  have e' := reduceFamily_liftResidue (.mkOfDetNeZero _ <| u ·)
  erw [LinearMap.map_smul, (a .refl).1.formRep_formLift, pairWeil_integrated_fin,
    thetaKernelY_omega_upsilonY _ _ e' e fun x ↦ (eq_inclMatrix_mul_iff .inl).2
    (·.rec (by simp) fun _ _ _ ↦ h _ (castSucc_lt_last _)),
    ih _ _ e' t h' (a <| Nat.lt_succ_of_lt ·)]
  simp [prod_univ_castSucc, *, MulChar.apply_eq_zero_iff, smul_comm (Nat.cast _), mul_smul]; rfl

/-- (compact `Data.lastLevelChar`) -/
def lastLevelChar : lastResLevel ϑ →* ℂ := ∏ x, ∏ l : Fin _,
  (liftTame ϑ l _).1.comp (detMonoidHom.comp ((Units.coeHom
  _).comp ((blockHom _ l.succ).comp ((Pi.evalMonoidHom _ x).restrict fun _ ↦ (· x ⟨⟩ |>.1)))))

/-- `ι_μ` with values in the level forms (compact `Data.iotaAtLevel`). -/
def iotaAtLevel : D.principalForms (D.spaceY 0) →ₗ[ℂ] LevelPlaces.LevelForm _ _ (lastLevelChar
    ϑ) D.columnsYΦ (D.lastEntryΦ D.m) :=
  (ι ϑ).codRestrict _ fun y ↦ mem_levelSpace.2 fun k ↦ have h := (mem_levelOf.1 k.2).2
  by simpa [lastLevelChar] using! algFormRep_iota ϑ 1 y _ _ rfl (h · ⟨⟩ |>.1) fun x ↦
    (h (.inl x) ⟨⟩).2 ▸ submatrix_one_embedding _

/-- (compact `Data.groupLift`) -/
def groupLift :=
  liftResidue (firstBlockHom (D.levelPlaces ϑ) (@BlockIndex.firstBlock _ (Fin D.t) D.m) s)

/-- `ι_μ` commutes with `𝖦` (compact `Data.iota_principalRep`). -/
lemma iota_principalRep y : ι ϑ (D.principalRep _ s y) =
    algFormRep _ _ (groupLift ϑ s) (ι ϑ y) := by
  let g := firstBlockHom (D.levelPlaces ϑ) (@BlockIndex.firstBlock _ (Fin D.t) D.m) s
  have e {x a b} (h : blockNumber .. ≠ 0) : g x a b = ite _ 1 0 :=
    x.rec (fun _ ↦ (extendGL_spec ..).2 a (by rwa [← blockNumber_eq_zero]) b) (by tauto)
  simpa [show ∀ x l, (g x).1.toSquareBlock (blockNumber _) (.succ l) = 1 by simp_all [← ext_iff,
            toSquareBlock_def]] using! (algFormRep_iota ϑ s y _ _ (reduceFamily_liftResidue g) (by
    grind only [BlockTriangular]) fun _ ↦ (extendGL_spec ..).1).symm

variable {P : KParams} (D : KData P)

/-- The grading of `Y_k` with constant `−(ȷ g ϖ)⁻¹` (compact `Data.gradingY`). -/
def gradingY (k : ℕ) (hk : k ≤ 2 * D.ϱ + 1 := by omega) := (⟨D.indexEquivY k (by grind),
  by grind [spaceY], by simp [ne], -(WeilData.j * (D.gProd * (D.ϖ : D.E)) : D.E)⁻¹, by
    simp [ne, ne_zero_of_differentIdeal_eq_span D.host.different_eq,
      ← coe_star_ringOfIntegers, D.host.star_ϖ, D.gProd_pos.ne']⟩ : Grading (D.spaceY k) D.N _ _)

/-- The grading of `Y_m` (compact `Data.lastGrading`). -/
def lastGrading {M} (e : D.m = M) : Grading (D.spaceY M) D.N (D.InitIndex M) 0 := e ▸ by
  use .trans (.sumEmpty ..) D.lastIndexEquiv.symm,
    D.isStd_spaceY.std_induction (funext₂ ?_), ?_, 1 <;> simp [gradedGram, ne]

/-- The finite evaluation of pair `i` (compact `Data.pairEvalY`). -/
def pairEvalY (i : ℕ) := by refine if _ : i < D.ϱ then (middlePair (D.gradingY (2 * i))
  (D.gradingY (2 * i + 1)) (D.gradingY (2 * i + 2)) ?_ ?_ ?_).finEval else if _ : D.ϱ =
  i then (lastPair (D.gradingY _) (D.gradingY _) (D.lastGrading ?_) ?_ ?_
  congr($D.piN_mul_star) ?_).finEval else 0 <;> (try simp [gradingY]) <;> grind

/-- `g^{f 𝗇²}` (compact `Data.cutBound`). -/
abbrev cutBound := D.gProd ^ (D.f * D.n D.m ^ 2)

/-- (compact `Data.translatedUpsilon`) -/
def translatedUpsilon (ϑ : D.TameChar) (y : ∀ _, _) (k : ℕ) :=
  liftWeilFin (D.chainChar ϑ (k + 1)) (y k, y _) (upsilonY ϑ k)

/-- (compact `Data.evaluatedDatum`) -/
def evaluatedDatum (ϑ : D.TameChar) y (i : ℕ) :=
  D.pairEvalY i (arrowProduct (D.translatedUpsilon ϑ y _).1 (D.translatedUpsilon ϑ y _).1)

end KData

end RealQuadraticHecke
