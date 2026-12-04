import New.Trace.GoodIdempotent
import K.Exchange.RelCrudeModularData
import K.Exchange.RelGridParameters

/-!
# Spaces `Y_j`, `W_j`, ideles, levels, rows and auxiliary pairs (port of compact
`New/Trace/GoodIdempotent.lean`)

For the relative datum `KData`: the level places (chosen places and those of a tame character), the
moduli `𝔪`, the chosen idele, the ideles `𝔞 = α/π_g` and `π_N`, the graded spaces `Y_j` and their
frames, the spaces `W_j`, the principal and good forms, the rows and their dimension, the
auxiliary pairs, the gaps of the row parameter, the good idempotent. The host-generic
`Shape.besselIndexEquiv` is used as it is.
-/

noncomputable section

namespace RealQuadraticHecke

namespace KData

variable {P : KParams} (D : KData P) (ϑ : D.TameChar) (j : ℕ) {s : D.RowIndex → ℤˣ}
  (V : Space D.E D.RowIndex s)

/-- `m = 2ϱ + 2` (compact `Data.m_eq_two_mul_varrho_add_two`). -/
@[grind! .] lemma m_eq_two_mul_varrho_add_two : D.m = 2 * D.ϱ + 2 := by
  obtain ⟨e, he⟩ := D.m_even; have := D.le_m; unfold ϱ; omega

instance {u} : D.HasLogBound u D.ϱ (D.logX / 2 + ite u 2 (-4)) := .of_mem_Icc (D.m / 4) D.m
    (by simpa [field] using mod_cast by grind [le_m])

open Ideal

lemma levelNorm_mem_and_notMem_of_mem_Q {w} : w ∈ ϑ.Q ∨ star w ∈ ϑ.Q → ↑ϑ.levelNorm ∈ w.1 ∧
    D.piGBar ∉ w.1 ∧ ↑D.N ∉ w.1 := by
  grind [mem_of_dvd, Dvd.dvd.natCast, absNorm_mem, Finset.dvd_prod_of_mem, q_star,
    piGBar_mul_star, w.2.notMem_of_isCoprime_of_mem ϑ.7.cast, mul_mem_left, mul_mem_right]

/-- The level places: the chosen places and the places of the tame character (compact
`Data.levelPlaces`). -/
def levelPlaces := LevelPlaces.mk _ ϑ.Q D.chosen (↑) (by
  use D.isConjApart_chosen.1.sumElim (by simp) ?_ <;> grind [D.isConjApart_chosen.2, →
    levelNorm_mem_and_notMem_of_mem_Q, chosen, ϑ.6, star_star])

/-- The modulus `M^c Q` (compact `Data.𝔪`). -/
abbrev 𝔪 (c : ℕ) (b := true) := (D.levelPlaces ϑ).levelModulus c b

lemma nonempty_modulus_places {D : KData P} {ϑ : D.TameChar} {c : ℕ} {b : Bool} [NeZero c] :
    Nonempty (D.𝔪 ϑ c b).places :=
  ⟨_, mul_le_left.trans
  ((pow_le_self NeZero.out).trans (prod_places_le_iff.2 ⟨⟨0, D.chosenEquiv _ 1⟩, rfl⟩))⟩

/-- A finite idele generating `(π̄₀π̄₁)` (compact `Data.chosenIdele`). -/
def chosenIdele :=
  Modulus.generator ⟨span {D.piGBar}, by simp [D.piGBar_ne_zero], by
    simpa [IsChosen] using fun _ ↦ IsChosen.not_star D⟩

/-- `𝔞 = α/π_g` (compact `Data.ideleA`). -/
def ideleA := WeilData.α / star D.chosenIdele

/-- The principal idele of `π_N` (compact `Data.piIdele`). -/
def piIdele := principalIdele (.mk0 (D.piN : D.E) (by simp) : D.Eˣ)

lemma piIdele_spec : IsSplitSquarefree D.piPlaces D.N D.piIdele := ⟨by simp [piIdele, ← map_mul,
  ← coe_star_ringOfIntegers, piN_mul_star], (⟨by split <;> erw [v_algebraMap_eq_intValuation] <;>
  simp_all [piPlaces, intValuation_piN], D.isSplitLevel_piPlaces.star_notMem ·⟩)⟩

/-- `(a/ā)^{⌈(m−j)/2⌉}` (compact `Data.latticeScale`). -/
def latticeScale := divStar D.ideleA ^ ((D.m - j + 1) / 2)

/-- The indices of `Y_j` as `X_j` plus a string (compact `Data.indexEquivY`). -/
def indexEquivY : ∀ j < D.m, D.X j ⊕ Fin (2 * D.ϱ + 1 - j) ≃ D.Y j
  | 0, _ => D.shape.besselIndexEquiv | _ + 1, _ => Fintype.equivOfCardEq (by simp; grind [n])

/-- The graded hermitian space `Y_j` with its frame (compact `Data.exists_spaceY`). -/
lemma exists_spaceY : ∃ V : Space D.E _ (D.signsY j), (D.m ≤ j → V.IsStd) ∧ ∀ h, V.J = gradedGram
  (D.indexEquivY j h) ↑D.N ∧ ∃ k, (∀ x, intGL.map (reduceAt (D.chosen x)) k = 1) ∧ V.xFin.1 =
  gradedLatticeBasis (D.indexEquivY j h) D.ideleA D.piIdele (D.latticeScale j) * k.1.1 := if a :
  j < D.m then have (w : D.Φ) := (exists_frame_gradedGram (D.indexEquivY j a) _ D.N_prime.pos
    (D.card_neg_gridSigns .. ▸ by grind)).choose_spec.1
  (exists_orthonormal_Ô (isUnimodular_gradedLatticeBasis_gram _ D.piIdele_spec.1)).elim fun l
    h ↦ have H := (gram_mul ..).trans h.2
    ⟨⟨_, mkAdelicGL ((.mkOfMulEqOne _ _ <| (mul_assoc ..).trans <|
      this · ▸ signMatrix_mul_self _)⁻¹, (Units.mkOfMulEqOne _ _ H)⁻¹ * _),
      gram_mkAdelicGL this (gram_mul_of_gram_eq H (liftResidue ..).1.2)⟩, by lia, fun _ ↦ ⟨rfl,
      ⟨l, h.1⟩ * _, by simpa [mul_eq_one_iff_eq_inv'] using! congrFun (reduceFamily_liftResidue
      _), by apply mul_assoc⟩⟩ else ⟨_, isStd_signedSpace ∘ gridSigns_eq_one _, by lia⟩

/-- The space `Y_j` (compact `Data.spaceY`). -/
def spaceY := (D.exists_spaceY j).choose

instance isStd_spaceY : (D.spaceY D.m).IsStd := by grind [spaceY]

/-- The space `W_j` of signs `signsW j` (compact `Data.spaceW`). -/
abbrev spaceW := signedSpace D.E (D.signsW j)

/-- Forms of parameter `ς` and principal level `g` (compact `Data.principalForms`). -/
abbrev principalForms :=
  levelSpace (V.formRep (typeKernel D.paramW s)) _ (.comp 1 (levelOf.reduction D.chosen ⊥))

/-- `𝖦` acting on principal forms (compact `Data.principalRep`). -/
def principalRep : Representation ℂ D.G (D.principalForms V) := levelRep _ _ (.id _) (by simp)

/-- The good forms: the image of `e₀` (compact `Data.goodForms`). -/
def goodForms := ((D.principalRep V).asAlgebraHom D.e₀).range

/-- The rows: the good forms on `Y₀` (compact `Data.rows`). -/
abbrev rows := D.goodForms (D.spaceY 0)

/-- The dimension of the rows (compact `Data.rowDim`). -/
abbrev rowDim := Module.finrank ℂ D.rows

/-- The `j`-th auxiliary pair for `ϑ` (compact `Data.auxPair`). -/
def auxPair := AuxPair.mk (D.levelPlaces ϑ) _ (D.spaceW j) (.inl (β := Fin D.t)) (fun c ↦
  ite (D.signsW j c = 1) (D.basisNumber c) (D.r - 1 - D.basisNumber c)) (fun τ h ↦
  (D.rowParameter τ (h - 1) - D.rowParameter τ h ⊔ (D.t / 2 - D.w j τ) - 1).toNat)
  (fun τ h ↦ (D.rowParameter τ (D.r - h - 1) ⊓ (-D.w j τ - D.t / 2) - D.rowParameter τ
  (D.r - h) - 1).toNat) (D.liftChar ϑ j) _ _ D.hasWeight_liftChar (by simp_all [liftTamePart,
  levelPlaces, ϑ.5, range_chosen]) (by simp [D.t_odd.pos])

variable {s : _} [hs : ∀ v, (toHCParam s (D.paramW v)).HasGap D.h]

instance : (D.spaceW D.m).IsStd := isStd_signedSpace (funext (by simp [signsW, ← r_add]))

/-- `−w_j(τ)` is at distance at least `h₂` from the entries of the row parameter (compact
`Data.varsigma_add_w_gap`). -/
lemma varsigma_add_w_gap (τ : D.Φ) (p : ℕ) : ite (p < D.posRank j) (D.h₂ ≤
    D.rowParameter τ p + D.w j τ) (D.rowParameter τ p + D.w j τ ≤ -D.h₂) := by
  obtain _ := D.w_add_gap_le τ j,
    (D.w_add_gap_le τ · j); grind [rowParameter, (D.nat_le_of_hasLogBound : D.h ≤ D.w j τ)]

grind_pattern varsigma_add_w_gap => D.rowParameter τ p, D.w j τ

instance hasGap_signsY_paramW (v : D.Φ) :
    (@toHCParam D.RowIndex (D.signsY 0) (D.paramW v)).HasGap D.h :=
  D.hasGap_gridParam v false 0 0

instance hasGap_paramW (v : D.Φ) : (toHCParam (D.signsW j) (D.paramW v)).HasGap D.h :=
  {D.hasGap_signsY_paramW v with gap := mod_cast by have := D.varsigma_add_w_gap j v; grind [paramW, signsW]}

/-- The type kernel of `paramW` is a cusp kernel of order `h₂` (compact
`Data.isCuspKernel_paramW`). -/
lemma isCuspKernel_paramW : IsCuspKernel D.h₂ (typeKernel D.paramW s) := isCuspKernel_typeKernel
  (hs · |>.mono (by simpa [↓card_rowIndex, h, two_mul] using D.le_of_hasLogBound))

instance {V : Space D.E D.RowIndex s} : Module.Finite ℂ (D.principalForms V) :=
  V.finite_levelSpace D.isCuspKernel_paramW ⟨_, isOpen_levelOf⟩

end KData

open Finset Fint

/-- The good idempotent is a central self-adjoint idempotent (compact `Data.isCentralProj_e₀`). -/
lemma KData.isCentralProj_e₀ {P : KParams} (D : KData P) : IsCentralProj D.e₀ :=
  isCentralProj_sum_tupleIdem

/-- (compact `Data.reflectionSum_mul_e₀`) -/
lemma KData.reflectionSum_mul_e₀ {P : KParams} (D : KData P) {x} i {χ l}
    (hχ : χ ^ P.Mω D.S D.cr D.A = 1) (hl : l ≠ 0) (e : x i = reflectionSum χ l) :
    piTensorElem x * D.e₀ = 0 := by
  erw [mul_sum, sum_map,
  sum_eq_zero fun _ o ↦ piTensorElem_mul_eq_zero i (e ▸ reflectionSum_mul_labelIdem
  (((mem_filter.1 (Fintype.mem_piFinset.1 o _)).2.1 _).2 _ (charName_pow_eq_one hχ)) hl)]

end RealQuadraticHecke
