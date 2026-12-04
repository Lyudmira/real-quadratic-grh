import New.Selmer.FitTwists
import K.Exchange.RelAlgebraicPartDefs
import K.Exchange.RelLValueRatio

/-!
# Hecke algebra off the level, eigenparts, auxiliary descents, fit twist families (port of the
data-dependent part of compact `New/Selmer/FitTwists.lean`)

For the relative datum `KData`: split places off the level, the Hecke algebra away from `g`, its
eigenparts on the principal forms, the occurring labels, the residue field orders at the chosen
places (`M_ω² ∣ q − 1`), the projections to eigenparts, the auxiliary theta descents `θ_j^*`
(`auxLift`, `goodLift`), ramified and rank-one pairs, the budget `B₀`, and fit twist families
(`IsFitFamily`). The generic `AuxPair` lemmas of the compact file are used as they are.

The height bound of the inverse ratios in `IsFitFamily` is `Q^{999}` (compact `x^{999}`): the
ratios involve the level and the degree of the host, which are quasipolynomial.
-/

noncomputable section

seal Finset.univ Finset.sum Finset.prod

open Module Complex Fint LinearMap Matrix MonoidHom Submodule LevelPlaces.LevelForm ComplexOrder Gf
  Representation

namespace RealQuadraticHecke

namespace KData

variable {P : KParams} (D : KData P) {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s) {p : _}
  {y : _} {w : FinPlace D.E}

/-- `w` is split and neither `w` nor `w̄` is chosen (compact `Data.IsSplitOffLevel`). -/
def IsSplitOffLevel (w : FinPlace D.E) := w.IsSplit ∧ w ∉ (Set.range D.chosen).conjClosure

/-- The Hecke algebra away from `g` (compact `Data.heckeAlgebra`). -/
def heckeAlgebra : Subalgebra ℂ (∀ {s} (V : Space D.E D.RowIndex s), End ℂ (D.principalForms V)) where
  carrier := {p | ∃ a, ∀ s V y, asAlgebraHom
    ((V.formRep _).comp (trivialOn _ (.range D.chosen)).subtype) a y.1 = @p s V y}
  mul_mem' | ⟨a, _⟩, ⟨b, _⟩ => ⟨a * b, by simp [*]⟩
  add_mem' | ⟨a, _⟩, ⟨b, _⟩ => ⟨a + b, by simp [*]⟩
  algebraMap_mem' := (⟨· • 1, by simp⟩)

/-- `T_{w,j}` in the Hecke algebra (compact `Data.heckeOperator`). -/
def heckeOperator (x : FinPlace D.E × ℕ) : D.heckeAlgebra := if h :
  D.IsSplitOffLevel x.1 then ⟨fun _ ↦ .restrict _ fun _ m ↦ heckeSplit_mem_levelSpace h.1 x.2
  (levelSpace_anti (maxCompactAt_le_levelOf h.2) m) levelOf_le_Kf m, heckeGL ((leftRegular ℂ
  _).comp ((atSplit h.1).codRestrict _ (by grind [mem_trivialOn, atPlace_atSplit_of_ne, star_star,
  IsSplitOffLevel])))
  x.2 1, by simp [heckeSplit, heckeGL, heckeFun_sum, MonoidAlgebra.one_def]⟩ else 0

/-- The `p`-part (compact `Data.eigenPart`). -/
def eigenPart (p : _ → ℂ) := ⨅ x, ((D.heckeOperator x).1 V).eigenspace (p x)

lemma isSphericalWith_of_mem_eigenPart (hy : y ∈ D.eigenPart V p) (h : D.IsSplitOffLevel w) :
    IsSphericalWith (V.formRep _) h.1 (heckePolyEval D.RowIndex w (p ⟨w, ·⟩)) y.1 :=
  isSphericalWith_of_heckeSplit (levelSpace_anti (maxCompactAt_le_levelOf h.2) y.2)
  (by simpa [heckeOperator, h, Subtype.ext_iff] using (mem_iInf _).1 hy ⟨w, ·⟩)

/-- The occurring labels (compact `Data.occurringLabels`). -/
def occurringLabels (p : _ → ℂ) x := {c | IsPrimitiveLabel (Fintype.card D.RowIndex) c ∧ ∃ y ∈
  D.eigenPart V p, asAlgebraHom ((D.principalRep V).comp (.mulSingle _ x)) (labelIdem _ c) y ≠ 0}

/-- (compact `Data.dvd_card_resField_sub_one`) -/
lemma dvd_card_resField_sub_one x : let q := Nat.card (ResField (D.chosen x)); 3 ^ 2 ∣ q - 1 ∧
    P.Mω D.S D.cr D.A ^ 2 ∣ q - 1 ∧ P.Mω D.S D.cr D.A + 1 < q := by
  intro q
  have hq : q = D.g x.1 := (card_ResField _).trans (D.q_eq_g x.2.2.2)
  rw [hq]
  refine ⟨?_, D.dvd_g_sub_one _, D.nat_lt_of_hasLogBound⟩
  have h3 : 3 ∣ P.N₀ * P.d := ((by norm_num : 3 ∣ 18480).trans P.dvd_N₀).mul_right _
  have h9 : 3 ^ 2 ∣ P.Mω D.S D.cr D.A := by
    unfold KParams.Mω
    exact ((pow_dvd_pow_of_dvd h3 2).trans (pow_dvd_pow _ (by omega))).mul_right _
  exact h9.trans ((dvd_pow_self _ two_ne_zero).trans (D.dvd_g_sub_one x.1))

/-- One Hecke element is `1` on the `q`-part and `0` on finitely many other parts (compact
`Data.exists_hecke_proj_eigenPart`). -/
lemma exists_hecke_proj_eigenPart q (F : Finset _) : ∃ b : D.heckeAlgebra, ∀ d ∈ insert q F,
    ∀ {s} {V : Space _ _ s}, ∀ y ∈ D.eigenPart V d, b.1 V y = if d = q then y else 0 :=
  F.induction ⟨1, by simp⟩ fun e F _ ⟨b, h⟩ ↦ (forall_imp_iff_exists_imp.1 (@funext _ _ e q)).elim
  fun x m ↦
  ⟨b - (e x - q x)⁻¹ • (b * D.heckeOperator x - q x • b), fun d k _ _ y l ↦ by
    by_cases n : d ∈ insert q F <;> simp +contextual [by simpa [eigenPart] using l, h d, *]
    clear * - k n m; simp_all [← sub_smul]⟩

lemma commute_heckeAlgebra_principalRep (p : D.heckeAlgebra) x :
    Commute (p.1 V) ((D.principalRep V).asAlgebraHom x) := p.2.elim fun a h ↦ by
  ext; simp [← h, asAlgebraHom_eq_sum_support, principalRep, levelRep]
  simp [← Module.End.mul_apply,
    ((commute_supportedOn_trivialOn (liftResidue_mem_supportedOn _) _).map _).eq]

/-- The Hecke algebra on the good forms (compact `Data.heckeOnGood`). -/
def heckeOnGood : D.heckeAlgebra →* End ℂ (D.goodForms V) :=
  ⟨⟨fun p ↦ (p.1 V).restrict fun
  | _, ⟨y, rfl⟩ => ⟨_, congr($(D.commute_heckeAlgebra_principalRep V ..) y).symm⟩, rfl⟩,
    fun _ _ ↦ rfl⟩

lemma principalRep_mem_eigenPart (hy : y ∈ D.eigenPart V p) x :
    (D.principalRep V).asAlgebraHom x y ∈ D.eigenPart V p := by
  simp_all [eigenPart, ← Module.End.mul_apply, (D.commute_heckeAlgebra_principalRep V ..).eq]; aesop

variable [Module.Finite ℂ (D.principalForms V)]

lemma finite_eigenPart N : {p | N ⊓ D.eigenPart V p ≠ ⊥}.Finite := finite_ne_bot_of_iSupIndep
    (.mono (.iInf _ fun _ ↦ Module.End.eigenspaces_iSupIndep _) inf_le_right)

/-- The principal forms are the sum of their eigenparts (compact `Data.iSup_eigenPart`). -/
lemma iSup_eigenPart : ⨆ p, D.eigenPart V p = ⊤ := (_root_.map_eq_top_iff (mapIic _)).1
  (top_unique ((IsUnitary.le_span_hecke_eigenvectors (B := innerₛₗ ℂ) ⟨by simp_all,
  V.inner_formRep⟩ (p := D.IsSplitOffLevel) (by grind [IsSplitOffLevel, star_star]) (fun _ h ↦
  levelSpace_anti (maxCompactAt_le_levelOf h.2)) fun w h j ↦ by simpa [heckeOperator, h] using
  ((D.heckeOperator (w, j)).1 V · |>.2)).trans (span_le.2 fun z ⟨h, c, a⟩ ↦ ⟨⟨z, h⟩, mem_iSup_of_mem
  (∑ᶠ h, c ⟨⟨·, h⟩, ·⟩).uncurry (by aesop (add simp [eigenPart, heckeOperator])), rfl⟩)))

open Set MulChar Space Kf AuxPair

variable (ϑ : D.TameChar) (j : ℕ)

/-- For each `j` a linear map to principal forms on `W_j` that is the auxiliary theta lift for
`1 ≤ j ≤ m` (compact `Data.exists_theta_to_principalForms`). -/
lemma exists_theta_to_principalForms : ∃ L : _ →ₗ[ℂ] D.principalForms (D.spaceW j),
    j ∈ D.LiftIndex → ∀ Ξ, (L Ξ).1.1 = (D.auxPair ϑ j).θ Ξ := by_cases (fun h ↦ ⟨.codRestrict _
  ((AuxPair.θ _).codRestrict _ (theta_eq_smul_star_lift_swap _ · ▸ SMulMemClass.smul_mem _
  (by simpa using! (((D.fitsParams_auxPair ϑ ⟨j, h⟩).isEdge.isArrow _ _ (auxDatum _).2).2 ⟨_,
  (isForm_ofAlgForm (isHCParam_paramV _) _).conj⟩).2.conj))) fun Ξ ↦ mem_levelSpace_formRep_iff.2
  fun | _, ⟨k, _, rfl⟩ => by simpa using!
  theta_mul_eq_theta_formAction (s := 1) _ k ‹_› Ξ, by tauto⟩) (by simp [·])

/-- The adjoint `θ_j^*` (compact `Data.auxLift`). -/
def auxLift : D.principalForms (D.spaceW j) →ₗ[ℂ] (D.auxPair ϑ j).FormV :=
  (D.exists_theta_to_principalForms ϑ j).choose.adjoint

/-- `θ_j^*` on the good forms (compact `Data.goodLift`). -/
abbrev goodLift := D.auxLift ϑ j ∘ₗ (D.goodForms _).subtype

/-- The pair is ramified exactly at the chosen places (compact `Data.Pair.IsRamified`). -/
def Pair.IsRamified {D : KData P} (p : D.Pair) := ∀ w, p.ψ w ≠ 1 ↔ D.IsChosen w

/-- The pair is of rank one for `j` (compact `Data.Pair.IsRankOne`). -/
def Pair.IsRankOne {D : KData P} (p : D.Pair) (j : ℕ) := p.HasLiftRank (Data.RankOneIndex p.z) ∧
  p.z ∈ Set.Ioc D.m D.r ∧
  (j ∈ D.LiftIndex ∧ p.ψ = D.ω ^ (j : ℤ)) ∧ ∀ v, p.c v ≤ D.w j v ∧ D.w j v + D.r ≤ p.c v + D.t

/-- `B₀ = f a (log b)³/(m k)` (compact `Data.B₀`). -/
abbrev B₀ := D.budget / (D.m * D.k)

/-- A fit twist family (compact `Data.IsFitFamily`; the height bound of the inverse ratios is
`Q^{999}`, compact `x^{999}`). -/
structure IsFitFamily (θ : PrimePadicIso → D.MFoldTwist) : Prop where
  coprime ι : Nat.Coprime ι.1.1 (θ ι).levelNorm
  denominator_le j : ∃ γ, (∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) → T.sum γ ≤ D.B₀) ∧ ∀ ι, DenominatorLe
    ι.2 _ D.e₀ (D.goodLift ((θ ι).powTwist j) j).range (γ ι.1) ∧ ∀ p : D.Pair, ∀ H : p.IsRankOne j,
    DenominatorLe ι.2 _ (tupleIdem _ fun _ ↦
    .X - 1) (ℂ ∙ (p.lValueData H.1 ((θ ι).powTwist j)).trivialLift) (γ ι.1)
  height_le j (p : D.Pair) s : p.IsRamified → HeightLe (D.Q ^ 999) fun ι ↦
    (p.ratio ((θ ι).powTwist j) s)⁻¹

end KData

end RealQuadraticHecke
