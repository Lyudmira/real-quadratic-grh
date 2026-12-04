import New.Seesaw.PairTensorData
import K.Seesaw.RelGradingsOfY
import K.Columns.RelChainValuation
import K.Exchange.RelGridModuli

/-!
# Names for spaces, characters, levels, lifts and descents on the two grids (port of the datum part
of compact `New/Seesaw/PairTensorData.lean`)

The generic `exists_branching_pairing` is used by import. The generator of the different is the field
`KHost.ϖ` (`KHost.different_eq`; compact `Parameters.different_eq_span_varpi`).
-/

namespace RealQuadraticHecke

noncomputable section

open Matrix Finset Fintype PolyRep Space Real
variable {E n n'} [Field E] [CMType E] [Fintype n] [Fintype n'] {κ κ' e e'}

namespace KData

variable {P : KParams} {D : KData P} (ϑ : D.MFoldTwist) {z : Bool} {i j a b} (c :
  Bool) (l : ℕ) (n : Type) [Fintype n]

/-- The hermitian space at node (i, j) of grid z, offset o: for o = 0, Y_j at (0, j) in V and Y₀
⊕ ⟨1⟩ at (0, 0) in Z; for o > 0, at (0, 0) the opposite of that for o − 1; otherwise
`signedSpace`. -/
def gridSpace : ∀ o z i j, Space D.E _ (D.gridSigns z o i j)
  | 0, true, 0, 0 => ((D.spaceY 0).sum (signedSpace ..)).reindex (.refl _) D.gridSigns_zero.symm
  | 0, false, 0, j => D.spaceY j | _ + 1, _, 0, 0 => (gridSpace ..).neg | _, _, _, _ =>
    signedSpace ..

/-- The pair of kernels `kernelPair` for the parameter and signs at the node (i, j) of grid
z. -/
def gridKernel z i j := kernelPair (D.gridParam z 0 i j) (D.gridSigns z 0 i j)

/-- The forms on the unitary group of the node (a, b) of grid z whose type has the doubled
parameter −`KData.gridParam`. -/
abbrev GridForm z a b := (gridSpace ..).Form (D.gridKernel z a b true)

/-- The character μ⁰_{l+1} ϑ^{l+1} υ^⌊|n|/2⌋ if c is true, and the untwisted μ⁰_{l+1} υ^⌈|n|/2⌉
if c is false. -/
def gridChar := D.liftChar (bif c then ϑ.pow (l + 1) else .one) (l + 1) *
  WeilData.upsilonU1 ^ ((Fintype.card n + (!c).toNat) / 2)

/-- The family ω_w^{l+1} ϑ_w^{l+1} of residue field characters if c is true, ω_w^{l+1}
otherwise: the tame part of μ_{l+1}⁰ϑ^{l+1}, respectively μ_{l+1}⁰. -/
abbrev gridTamePart := D.liftTamePart (bif c then ϑ.pow (l + 1) else .one) (l + 1)

/-- The order of the general linear group over the residue ring of `KData.triangleModulus`, of the
rank of the space at node (0, n) of grid z. -/
abbrev triangleOrder z ϑ n := Fintype.card (GL (D.GridIndex z 0 n) (D.triangleModulus z ϑ).ResRing)

/-- Nodes of the two grids: triples (z, a, b), standing for the space V_{a,b} if z is false and
Z_{b,a} if z is true. -/
abbrev Node := Bool × ℕ × ℕ

/-- The basis index set `KData.GridIndex` of the grid node p = (z, i, j). -/
abbrev NodeIndex (p : Node) := D.GridIndex p.1 p.2.1 p.2.2

/-- The level at node p, inside GL over O_E/𝔟Q, 𝔟 the b₁-th power of the product of the chosen
places: trivial at (false, 0, b), else the kernel of reduction modulo 𝔟. -/
def nodeLevel p := if !p.1 ∧
  p.2.1 = 0 then ⊥ else (GeneralLinearGroup.map (n := D.NodeIndex p) (reduceToTriangle ϑ true)).ker

/-- The index of the level `KData.nodeLevel` at node (a, b) of grid z in the general linear group,
as a complex number. -/
abbrev levelIndex z a b := ((nodeLevel ϑ (z, a, b)).index : ℂ)

/-- The forms on Z_{i,0} of the type of `KData.GridForm` fixed by the principal level of
`KData.gridLevelGen`. -/
abbrev gridLevelForms i :=
  levelSpace ((gridSpace ..).formRep (D.gridKernel true 0 i true)) (principalLevel _ D.gridLevelGen)

lemma isConjKernelPair_gridKernel (h : i ≤ D.m ∧ j ≤ D.m) : IsConjKernelPair (D.gridKernel z i j) :=
  isConjKernelPair_kernelPair (d := false) (D.hasGap_gridParam · .. |>.mono
  (by grw [gapThreshold, card_gridIndex_le _ h]; simpa using D.le_of_hasLogBound))

instance gridChar_hasWeight : (gridChar ϑ c l n).HasWeight (D.gridWeight c l n)
  (gridTamePart ϑ c l) := D.hasWeight_liftChar.mul_upsilonU1_pow _

/-- Steps of the grids are edges: for a step from (i, j) to (i', j') = (i+1, j) or (i, j+1) with
i', j' ≤ m, and any family ϑ, the characters `KData.gridChar`, types `KData.gridKernel` and
polynomial `KData.gridHarmonic` satisfy `IsEdgeFamily`. -/
lemma isEdgeFamily_grid {I} (ϑ : I → _) d {c l i' j'} (e : (c, l, i', j') = bif d then (z, i, i + 1,
  j) else (!z, j, i, j + 1)) (hi : i' ≤ D.m := by omega) (hj : j' ≤ D.m := by omega) : IsEdgeFamily
  (fun x ↦ gridChar (ϑ x) c l) (D.gridKernel z i j) (D.gridKernel z i' j') d (D.gridHarmonic 0 d c
  l ..) := isEdgeFamily_of_paramsCorrespond _ _ (D.paramsCorrespond_grid _ _ _ _ _ e)

/-- For j ≤ m, the space Z_{j,j} equals the orthogonal sum of V_{j,j} and the standard line of
sign (−1)^j, with the basis relabelled by the bijection `KData.gridDiagEquiv`. -/
lemma gridSpace_diag h : D.gridSpace 0 _ j j =
  ((gridSpace ..).sum (signedSpace ..)).reindex _ (D.gridDiagEquiv_spec h) := by
  cases j; rfl
  exact signedSpace_eq_reindex _
    (Units.ext ((fromBlocks_diagonal ..).trans (by simp; congr with ⟨⟩ <;> rfl)))

/-- For every j there is a bijection of basis indices, compatible with the signs, under which
the space Z_{j+1,j} equals the space V_{j+1,j}. -/
lemma gridSpace_subdiag j : ∃ τ h, D.gridSpace 0 true j (j + 1) =
  (D.gridSpace 0 false (j + 1) j).reindex (.symm τ) h :=
  (exists_equiv_of_card_neg (by cases D.t_odd; simp_all [card_gridIndex]; lia) (by
  grind [card_neg_gridSigns])).imp fun _ ↦ (⟨·, by cases j <;> exact signedSpace_eq_reindex _ rfl⟩)

/-- The descent from node (0, b+1) to (0, b) whose datum is the indicator of the standard
inclusion modulo `KData.triangleModulus`, times the order of GL modulo `KData.triangleModulus` at (0,
b). -/
def pointDescent z b : D.GridForm z 0 (b + 1) →ₗ[ℂ] D.GridForm z 0 b := (triangleOrder z ϑ b : ℂ) •
  modDescent _ _ (gridChar ϑ (!z) b) (D.gridHarmonic 0 false (!z) b z 0 b 0 (b + 1))
  (inclusionDatum (triangleModulus z ϑ).ResRing) ..

/-- The composite of the descents `KData.pointDescent` from node (0, m) to node (0, b) of grid z; the
identity for b = m, zero for b > m. -/
def iotaPlus z b : D.GridForm z 0 D.m →ₗ[ℂ] D.GridForm z 0 b := if b < D.m then pointDescent ϑ .. ∘ₗ
  iotaPlus .. else Pi.single (M := (D.GridForm .. →ₗ[ℂ] D.GridForm z 0 ·)) _ .id b

variable {ϑ}

/-- The descent of forms from node (a, b + 1) to node (a, b) of grid z, with the indicator of
the matrix y modulo 𝔪 = `KData.gridModulus` as finite datum. -/
def descentMove (y : Matrix (D.GridIndex z a (b + 1)) (D.GridIndex z a b) (gridModulus ϑ).ResRing) :
  D.GridForm z a (b + 1) →ₗ[ℂ] D.GridForm z a b
  := modDescent _ _ (gridChar ϑ (!z) b) (D.gridHarmonic 0 false (!z) b ..) (Pi.single y 1) ..

/-- The lift of forms from node (a, b) to node (a + 1, b) of grid z, with the indicator of the
matrix y modulo 𝔪 as finite datum. -/
def liftMove (y : Matrix (D.GridIndex z (a + 1) b) (D.GridIndex z a b) (gridModulus ϑ).ResRing) :
  D.GridForm z a b →ₗ[ℂ] D.GridForm z (a + 1) b
  := modLift _ _ (gridChar ϑ z a) (D.gridHarmonic 0 true z a ..) (Pi.single y 1) ..

/-- For k in K_0, the character `KData.gridChar` at det k is the character modulo 𝔪 with local
components (ω_wϑ_w)^(l+1) if c, else ω_w^(l+1), at det(k mod 𝔪), whatever the index type n. -/
lemma gridChar_det {n'} [Fintype n'] s (k : Kf D.E n') : (gridChar ϑ c l n).1 (G.det (s := s)
    (1, k.1)) = (gridModulus ϑ).charOfTamePart (gridTamePart ϑ c l) ((gridModulus ϑ).reductionK₀
  k).1.det := (gridChar_hasWeight ..).apply_det_eq_charOfTamePart (by
  cases c <;> simp +contextual [places_modulus_eq_union, liftTamePart, TameChar.pow, ϑ.1.1.5]
  tauto) _

/-- In grid Z, and in grid V for a ≠ 0, the index of the level at node (a, b) is the order of GL
of its rank over O_E/𝔟, so it is free of ϑ. -/
lemma levelIndex_eq_untwisted (h : z ∨ a ≠ 0) : levelIndex ϑ z a b =
  Fintype.card (GL (D.GridIndex z a b) (D.gridModulus 1).ResRing) := by
  rw [levelIndex, nodeLevel, ite_eq_right (by lia), Subgroup.index_ker, MonoidHom.range_eq_top.2
    (reductionK₀_surjective.forall.2 fun _ ↦ ⟨_, Units.ext Modulus.factor_reductionK₀⟩)]; simp; rfl

variable {P : _} (D : KData P) (ϑ : D.TameChar)

lemma absNorm_piGBar : Ideal.absNorm (.span {D.piGBar}) =
  D.gProd ^ D.f := by simp [span_piGBar, prod_q_chosenPlace]

lemma v_chosenIdele w : Valued.v (D.chosenIdele.1 w) = Valued.v ((algebraMap _ (Ô _) D.piGBar).1
  w) := (Modulus.valued_generator ..).trans ((v_algebraMap_eq_intValuation _).trans
  (w.intValuation_eq_exp_neg_multiplicity D.piGBar_ne_zero)).symm

lemma valuation_shift_const_eq_ideleA_norm {k hk} w : Valued.v (((D.gradingY k hk).c : 𝔸f _) w) =
  Valued.v ((D.ideleA * star D.ideleA.1) w) :=
  have := congr($(@id (D.ideleA.1 * _ = _) (divp_mul_cancel ..) ▸ WeilData.self_dual w) *
    $(w.intValuation_eq_exp_neg_multiplicity
    (ne_zero_of_differentIdeal_eq_span D.host.different_eq)))
  eq_of_inv_mul_eq_one (by simp [gradingY, ← (congr($D.piGBar_mul_star) : _ = (D.gProd : D.E)),
    v_chosenIdele, D.host.different_eq, ← v_algebraMap_eq_intValuation,
    v_algebraMap_eq_valuation, WithZero.exp_neg, -WithZero.inv_exp] at *; grind)

lemma spansLattice_gradingY k hk : (D.gradingY k hk).SpansLattice D.ideleA D.piIdele
  (D.latticeScale k) := by grind [Grading.SpansLattice, gradingY, spaceY]

lemma chosenLevel_inf_trivialOn_le {n} [Fintype n] : D.chosenLevel ⊓ Gf.trivialOn n ϑ.Q ≤
  levelOf (D.levelPlaces ϑ).placeAt ⊥ := fun _ ⟨h, k⟩ ↦ mem_levelOf.2 ⟨_, funext (Sum.rec
  (congrFun (mem_levelOf.1 h).2) (Kf.reduceAt_eq_one_of_atPlace <| Gf.mem_trivialOn.1 k _ ·.2))⟩

end KData

/-- The pure tensor over i ≤ ϱ of τ_N (at the places dividing π) applied to the tensor of the
translated vacua `KData.translateDatum` t of lifts 2i + 1 and 2i + 2. -/
def KData.reducedVacuum {P : KParams} (D : KData P) t :=
  TensorChain.pure (D.pairTranslates (D.translateDatum t)) (D.ϱ + 1)
