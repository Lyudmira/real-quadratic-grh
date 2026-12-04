import New.Columns.ChainValuation
import K.Trace.RelGoodIdempotent
import K.Columns.RelJetExponentBound
import K.Rows.RelMemberKernels

/-!
# Short ramified columns, good data and the chain valuation (port of the data part of compact
`New/Columns/ChainValuation.lean`)

For the relative datum `KData`: the places above `N` are not chosen, the column level, the central
generators and the ramifying operators, the ramified columns spanned by short ones
(`span_short_ramifiedColumns`: the integer of the different is `KData.diffNat`, compact `N₁ d`), the
pair translates, admissible translations, good data (`IsGoodDatum`, total size `exp(Q^{300})`, compact
`exp(x⁶⁰)`), the chain as a sum over classes and its gauges. The generic lemmas of the compact file
(`span_isShort_eq_top`, `algFormCentralRep`, …) are used by import.
-/

seal Finset.univ Finset.sum Finset.prod

noncomputable section

open Module Finset Fintype Matrix MvPolynomial NumberField Representation Space Submodule Valued

namespace RealQuadraticHecke

namespace KData

variable {P : KParams} (D : KData P) {j : ℕ} (w : D.piPlaces)

instance hasLogUpper_diffNat : D.HasLogUpper (D.diffNat : ℝ) (2 * P.c + D.logQ) :=
  ⟨by
    have h0 : (0 : ℝ) < D.diffNat := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    rw [abs_of_pos h0, ← Real.exp_log h0]
    exact Real.exp_le_exp.2 D.log_diffNat_le⟩

lemma g_ne_N (i : Fin 2) : D.g i ≠ D.N := by
  intro h
  have h1 := (D.g_mem i).2
  have h2 := D.log_N_mem_Icc.1
  have hm : (100 : ℝ) ≤ D.m := by exact_mod_cast (show 100 ≤ D.m by have := D.le_m; omega)
  have hB := D.scale_pos.2.2.2.1
  have hlog : Real.log (D.g i) ≤ 11 * D.logB := by
    have hg0 : (0 : ℝ) < D.g i := by exact_mod_cast (D.g_prime i).pos
    calc Real.log (D.g i) ≤ Real.log (Real.exp D.logB ^ 11) := Real.log_le_log hg0 h1
      _ = 11 * D.logB := by rw [Real.log_pow, Real.log_exp]; push_cast; ring
  rw [h] at hlog
  nlinarith

lemma not_isChosen_of_N_mem {w : FinPlace D.E} (h : ↑D.N ∈ w.1) :
    ¬D.IsChosen w ∧ ¬D.IsChosen (star w) := by
  have key : ∀ w' : FinPlace D.E, ↑D.N ∈ w'.1 → ¬D.IsChosen w' := fun w' hw' hc ↦ by
    obtain ⟨i, -, hi⟩ := D.isChosen_iff.1 hc
    have h1 := D.q_eq_g hi
    have h2 := D.N_split.q_eq w' hw'
    exact D.g_ne_N i (h1.symm.trans h2)
  exact ⟨key w h, key (star w) (D.host.natCast_mem_star h)⟩

lemma mem_columnLevel {k} : k ∈ D.columnLevel j ↔ k ∈ D.chosenLevel ∧ ∀ w ∈ D.piPlaces, ∀ b,
    v (((k.atPlace w).1 - 1) (.inr ()) b) ≤ .exp (-1) :=
  and_congr_right fun h ↦ (and_iff_right (levelOf_le_Kf h)).trans ((forall₂_congr fun _ _ ↦
    sub_one_mem_span_iff_atPlace (levelOf_le_Kf h)).trans (by
      grind [mem_piPlaces, intValuation_piN]))

lemma mem_chosenLevel_of_supportedOn {S} (h : ∀ w ∈ S, ↑D.N ∈ w.1) :
    Kf .. ⊓ Gf.supportedOn (D.X j) S ≤ D.chosenLevel := (inf_supportedOn_le_principalLevel
  (D.not_isChosen_of_N_mem <| h · ·)).trans (D.principalLevel_le_chosenLevel dvd_rfl)

/-- A central generator at a place dividing `π_N` (compact `Data.exists_centralGen`). -/
lemma exists_centralGen : ∃ ν : unitary _, (ν.1 ∈ Ô _ ∧ ∀ u ≠ w.1, star u ≠ w → ν.1 u = 1) ∧ ∀ i,
    v (ν.1 w ^ i - 1) < 1 → D.N - 1 ∣ i := ((LocInt _).surjective_unitGroupToResidueFieldUnits
  |>.exists.1 (@IsCyclic.exists_ofOrder_eq_natCard (ResField w.1)ˣ _ _)).elim fun x h ↦
  ⟨divStar (locIdele w x), by
  simp +contextual [coe_divStar, ← map_inv, mem_Ô, ← card_ResField, mem_idelesUnitOff.1
    (locIdele_mem_idelesUnitOff (S := ∅) _), (v.mem_unitGroup_iff ..).1 x.2,
    ← D.isSplitLevel_piPlaces.2 w, ← Nat.card_units,
    ← h, (ne_of_mem_of_not_mem _ (D.isSplitLevel_piPlaces.star_notMem _ w.2)).symm]
  use fun i b ↦ orderOf_dvd_of_pow_eq_one (Units.ext (residue_eq_iff_valuation_sub_lt_one.2 b))⟩

/-- The chosen central generator (compact `Data.centralGen`). -/
def centralGen := (D.exists_centralGen w).choose

lemma scalarFin_centralGen_mem (n) [Fintype n] :
    scalarFin n (D.centralGen w) ∈ maxCompactAt n w := by
  have := (D.exists_centralGen w).choose_spec.1
  simp_all [mem_Kf, Units.ext_iff, centralGen]; simp_all [scalarFin, diagonal_apply, ite_mem]

/-- `U(1)(𝔸_f)` on columns (compact `Data.centralRep`). -/
def centralRep : Representation ℂ (unitary (𝔸f D.E)) D.Column := algFormCentralRep

/-- `∏_{w∈s} (1 − z_w)` (compact `Data.ramifyingOp`). -/
def ramifyingOp (s : Finset D.piPlaces) :=
  D.centralRep.asAlgebraHom (∏ w ∈ s, (1 - .of _ _ (D.centralGen w)))

/-- The ramified columns (compact `Data.ramifiedColumns`). -/
def ramifiedColumns := (D.ramifyingOp univ).range

lemma exists_eq_sub_centralGen {φ} : φ ∈ D.ramifiedColumns → ∃ ψ : D.Column, φ.1 =
    ψ.1 - algFormRep _ _ (scalarFin _ (D.centralGen w)) ψ := fun ⟨_, h⟩ ↦
  ⟨_, by simp [← h, ramifyingOp, ↓prod_eq_mul_prod_compl w]; rfl⟩

lemma sum_height_mul_kappa_le (τ : D.Φ) :
    ∑ h ∈ range (Fintype.card (D.X 0)), h * D.κΦ τ h ≤ D.a := by
  grind [sum_eq_ite 1, card_X, n, κ, κΦ]

lemma finrank_ker_one_sub_centralGen_le : finrank ℂ (1 - D.centralRep (D.centralGen w)).ker ≤
    (D.N - 1 : ℝ)⁻¹ * finrank ℂ D.Column :=
  let K := D.columnLevel 0 ⊔ .zpowers (scalarFin _ (D.centralGen w))
  have a : K ≤ _ := sup_le inf_le_left (by simp [D.mem_chosenLevel_of_supportedOn _
    (scalarFin_centralGen_mem ..), D.isSplitLevel_piPlaces.natCast_mem])
  have :=
    IsLevel.mk (a.trans levelOf_le_Kf) (Subgroup.isOpen_mono le_sup_left D.isLevel_columnLevel.2)
  (Subgroup.exists_pow_mem_of_relIndex_ne_zero (this.isCompact.relIndex_ne_zero
    D.isLevel_columnLevel.2) (Subgroup.zpowers_le.1 le_sup_right)).elim fun i ⟨o, b, e, _⟩ ↦ by
  grw [le_inv_mul_iff₀ (by simp [Fact.out, D.N_prime.one_lt]), ← Nat.cast_pred Fin.pos',
    ← finrank_map_subtype_eq,
    finrank_mono (t := levelSpace (smoothFormRep ..) K)
    (map_le_iff_le_comap.2 fun v h k ↦ by ext; simp [sup_le (c := rightStab v.1) (fun _ k ↦
    (by simpa using levelSpace_smoothFormRep_apply v.2 1 · ⟨_, k⟩)) (Subgroup.zpowers_le.2
    (congr($(sub_eq_zero.1 h).1.1 ·).symm)) k.2 _]), Nat.le_of_dvd o
    ((D.exists_centralGen w).choose_spec.2 i (by simpa [← map_pow] using!
    ((D.mem_columnLevel.1 e).2 _ w.2 (.inr ())).trans_lt (by decide))), b]
  rify [finrank_levelSpace_smoothFormRep, classAut_columnLevel_eq_bot, card_classes_eq_classSum,
    classSum_one_of_le (K := K) le_sup_left, implies_true,
    D.classAut_eq_bot_of_le_chosenLevel a (by grind [card_X, n]), mul_assoc, le_rfl]

/-- (compact `Data.ramifyingOp_finrank_comap_and_short`) -/
lemma ramifyingOp_finrank_comap_and_short (s : Finset D.piPlaces) (p : Submodule ℂ D.Column) :
    finrank ℂ (Submodule.comap (D.ramifyingOp s) p) ≤ finrank ℂ p + #s * (D.N - 1 : ℝ)⁻¹ *
    finrank ℂ D.Column ∧ ∀ B φ, IsShort B φ.1 → IsShort (4 ^ #s * B) (D.ramifyingOp s φ).1 := by
  induction' s using cons_induction with w s _ a generalizing p
  rw [(by simp [ramifyingOp] : D.ramifyingOp ∅ = 1)]; simp; rfl
  erw [card_cons, ramifyingOp, prod_cons, map_mul, map_sub, map_one, asAlgebraHom_of,
    p.comap_comp (D.ramifyingOp s)]
  use by grw [(a _).1, (by simpa [↓← finrank_eq_rank, ← Nat.cast_add] using
    (1 - D.centralRep (D.centralGen w)).lift_rank_comap_le :), Nat.cast_add,
    finrank_ker_one_sub_centralGen_le]; grind, by simpa [pow_succ', mul_assoc] using!
    ((a p).2 · · · |>.sub_translate (scalarFin_centralGen_mem ..).1)

lemma shortBasis_le : ((shortBasisConst D.E (D.X 0) D.diffNat : ℕ) : ℝ) ^
    (6 * (Fintype.card (D.X 0) * Fintype.card (InfinitePlace D.E) + ∑ _x : D.Φ, D.a)) ≤
      D.budget.exp / 4 ^ D.f := by
  haveI := D.hasLogUpper_of_le (D.n_mono (Nat.zero_le D.m))
  have hX0 : (0 : ℝ) < ((shortBasisConst D.E (D.X 0) D.diffNat : ℕ) : ℝ) := by
    have : 0 < shortBasisConst D.E (D.X 0) D.diffNat := by
      have h1 := Nat.pos_of_ne_zero (NeZero.ne D.diffNat)
      have h2 : 0 < numInfPlaces D.E * Fintype.card (D.X 0) :=
        Nat.mul_pos Fintype.card_pos Fintype.card_pos
      unfold shortBasisConst; positivity
    exact_mod_cast this
  rw [le_div_iff₀' (by positivity)]
  apply Real.le_exp_of_log_le
  rw [Real.log_mul (by positivity) (pow_pos hX0 _).ne', Real.log_pow, Real.log_pow]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, shortBasisConst, D.card_places,
    card_X, n, zero_mul, add_zero]
  push_cast
  exact D.le_of_hasLogBound

/-- The ramified columns are spanned by `exp(f a (log b)³)`-short ones (compact
`Data.span_short_ramifiedColumns`; the integer of the different is `KData.diffNat`). -/
lemma span_short_ramifiedColumns : span ℂ {φ : D.ramifiedColumns | IsShort D.budget.exp φ.1.1} =
    ⊤ := comap_injective_of_surjective (D.ramifyingOp _).surjective_rangeRestrict (eq_top_mono
  (span_le.2 fun φ h ↦ subset_span (by simpa [card_piPlaces, mul_div_cancel₀] using!
  (D.ramifyingOp_finrank_comap_and_short univ ⊥).2 _ φ h))
  (span_isShort_eq_top D.classAut_columnLevel_eq_bot D.diffNat_mem (by grw [boxes,
  sum_height_mul_kappa_le]) (B := _ / 4 ^ D.f) D.shortBasis_le))

variable {p : ℕ} [Fact p.Prime] [PadicPlace p] {ϑ : D.TameChar} {Ψ : D.Translations →₀ ℂ}

/-- The sum over `y mod N` at the places dividing `π` of the pair translates (compact
`Data.pairTranslates`). -/
def pairTranslates (v : ∀ j, (D.homX j).finitePart) (i : ℕ) :=
  translateSum _ _ D.piPlaces D.N _ (v (2 * i) ⊗ₜ v _)

/-- The tuples whose entries times `π_G` are integral away from `q` (compact
`Data.admissibleTranslations`). -/
def admissibleTranslations (q : ℕ) :=
  {t : D.Translations | ∀ k, t k ∈ translations _ q (star D.piGBar)}

/-- A good datum (compact `Data.IsGoodDatum`; total size `exp(Q^{300})`, compact `exp(x⁶⁰)`). -/
structure IsGoodDatum (ϑ : D.TameChar) (Ψ : D.Translations →₀ ℂ) extends IsAdmissibleCoeffs
    (D.admissibleTranslations (ϑ.levelNorm * D.N)) ϑ.levelNorm 1 (ϑ.Q = ∅) (.exp (D.Q ^ 300)) Ψ :
    Prop where
  joint_invariant : IsJointlyInvariant (D.liftKernel ϑ) D.m Ψ.support (Ψ · • .id) D.translateDatum
  chain_at_N φ : D.chainComb ϑ Ψ D.translateDatum _ φ = Ψ.sum fun x ↦ (· • chain₂ (D.liftKernel ϑ)
    (D.pairTranslates (projOnFinPart _ D.piPlaces <| D.translateDatum x ·)) (D.ϱ + 1) φ)

lemma notMem_piPlaces_of_ne {j : ℕ} [Fact j.Prime] (hp : j ≠ D.N) {w : FinPlace D.E}
    (hw : ↑j ∈ w.1) : ↑D.N ∉ w.1 ∧ star w ∉ D.piPlaces := by
  simp_all [(D.isSplitLevel_piPlaces.natCast_mem _).mt, Nat.prime_dvd_prime_iff_eq, Fact.out,
    w.natCast_mem_iff_dvd hw, D.N_prime]

/-- (compact `Data.mem_integralAfter`) -/
lemma mem_integralAfter {q : ℕ} {x : D.Translations} {j : ℕ} {δ : 𝓞 (QuadField P.d)}
    {S : FinPlace D.E → Prop} (hx : x ∈ D.admissibleTranslations q)
    (h : ∀ w, S w → ↑q ∉ w.1 ∧ (δ = D.piG ∨ ¬D.IsChosen (star w))) :
    x j ∈ D.host.integralAfter δ S := fun i w a ↦ (hx j i w (h w a).1).trans' (by
  cases (h w a).2 <;> simp_all [IsChosen, w.valuation_eq_one_iff_notMem.2]
  rfl; exact mul_le_of_le_one_left' (w.valuation_le_one (algebraMap _ _ δ)))

lemma projOn_translateDatum {x : D.Translations} {j : ℕ} {S}
    (h : x j ∈ D.host.integralAfter 1 (· ∈ Set.conjClosure S)) :
    projOn _ S (D.translateDatum x j).1 = (D.translateDatum x j).1 := by
  simp_all [translateDatum, projOn_finHeisOp, KHost.intVacuum, mem_integralBox, idem_mul_mem_Ô,
    KHost.integralAfter]

/-- The chain is a plain sum (compact `Data.exists_chain_eq_sum`). -/
lemma exists_chain_eq_sum {Φ} (H : IsJointlyInvariant (D.liftKernel ϑ) D.m Ψ.support (Ψ · • .id) Φ)
    (N : ∀ _, _ → _ → ℝ) {r} (hr : ∀ j, 0 ≤ r j) (hs : ∀ x ∈ Ψ.support, ∀ j < D.m, ∀ g h v,
    N _ h ((D.liftKernel ϑ j).jetMatrix ((D.liftKernel ϑ j).ω (g, h) (Φ x j)) v) ≤ r j * N j g v)
    {φ : D.Column} {B} (hB : ∀ g, N 0 g (φ.1.1 g) ≤ B) (g) :
    ∃ β : Fin (∏ j ∈ range D.m, .card (StdClasses (D.columnLevel j))) → _ →ₗ[ℂ] _,
    (∀ i, ∀ x ∈ Ψ.support, N _ g (β i (TensorChain.pure (Φ x) _)) ≤ (range D.m).prod r * B) ∧
    ∑ i, ∑ x ∈ Ψ.support, Ψ x • β i (TensorChain.pure (Φ x) D.m) =
      (D.chainComb ϑ Ψ Φ D.m φ).1 g := by
  simpa [Finsupp.sum, ↓Set.mem_nsmul_iff_sum, Set.image, Classical.skolem, forall_and,
    ← _root_.funext_iff] using!
  (H.sum_chain_mem_nsmul _ (fun j h ↦ D.classAut_eq_bot_of_le_chosenLevel
  inf_le_left (by grind [card_X, D.n_mono h.le])) φ.2 (fun j ↦ (N j · · ≤ (range j).prod r * B))
  (by intros; grw [hs, prod_range_succ_comm, mul_assoc] <;> bound) (by simpa) (Set.mapsTo_image ..))

variable {D} in
lemma IsGoodDatum.translateDatum_mem_standardData (H : D.IsGoodDatum ϑ Ψ)
    (hQ : p.Coprime ϑ.levelNorm) (hp : p ≠ D.N) {x} (hx : x ∈ Ψ.support) (j : ℕ)
    {δ : 𝓞 (QuadField P.d)} (h : δ = D.piG ∨ ¬p ∣ D.gProd) :
    (D.translateDatum x j).1 ∈ D.host.standardData P.Cfr P.Qfr _ δ := subset_span ⟨_,
  D.mem_integralAfter (H.support_subset x hx) fun w _ ↦ by
    simp_all [← piGBar_mul_star, IsChosen, ← w.natCast_mem_iff_dvd, w.2.mul_mem_iff_mem_or_mem,
      D.notMem_piPlaces_of_ne hp, or_and_left, -Nat.cast_prod,
      w.2.notMem_of_isCoprime_of_mem hQ.cast], rfl⟩

variable {D} in
/-- (compact `Data.IsGoodDatum.gaugeLe_chain`) -/
lemma IsGoodDatum.gaugeLe_chain (H : D.IsGoodDatum ϑ Ψ) (hQ : p.Coprime ϑ.levelNorm)
    (t : ∀ _, End ℂ _) (ht : ∀ᵉ (j) (x ∈ Ψ.support) (a : D.columnLevel j) (b ∈ D.columnLevel _),
    (D.liftKernel ϑ j).ω (a, b) (t j (D.translateDatum x j)) = t j ((D.liftKernel ϑ j).ω (a,
    b) (D.translateDatum x j))) (d : ∀ j, Gf D.E (D.X j)) {r : ℕ → ℝ} (h : ∀ᵉ (x ∈ Ψ.support) (j < D.m),
    t j (D.translateDatum x j) ∈ (D.liftKernel ϑ j).raisesE (d j) (d (j + 1)) (p ^ r j))
    {φ : D.Column} (hφ : GaugeLe (d 0) 1 φ.1) : GaugeLe (d D.m) (p ^ ∑ j ∈ .range D.m,
    r j) (D.chainComb ϑ Ψ (fun x j ↦ t j (D.translateDatum x j)) D.m φ) := (D.exists_chain_eq_sum
  (by simpa +contextual [*] using H.joint_invariant · · <| · ∘ₗ TensorChain.map ..)
  (fun j g ↦ weylGauge _ (D.lastEntryΦ j) (g * d j)) (by simp) h hφ · |>.rec fun _ b ↦ b.2 ▸ by
    repeat grw [weylGauge_sum_le]; bound; intros
    grw [weylGauge_smul, b.1, ← one_nsmul (Ψ _), nsmul_eq_mul, H.integral _ _ hQ] <;>
      simp [Real.rpow_nonneg, Real.rpow_sum_of_pos, NeZero.pos, *])

lemma norm_star_piG_le_one : ‖ιₚ (star (D.piG : ℂ))‖ ≤ 1 :=
  norm_le_one_of_isIntegral (ιₚ.comp (starRingEnd _)) D.piG.2.algebraMap

end KData

end RealQuadraticHecke