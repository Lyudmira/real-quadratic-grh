import New.Rows.MemberKernels
import K.Columns.RelJetExponentBound
import K.Curve.RelConjugatesOfJets
import K.Columns.RelSizeEstimates

/-!
# Crude denominators and conjugate bounds for theta jets (port of the host part of compact
`New/Rows/MemberKernels.lean`)

* `KParams.exists_algEquiv_norm_eq` (compact `Parameters.exists_algEquiv_norm_eq`, `K = ℚ(√-d)`);
* `KHost.norm_jet_le_of_isAdmissibleComb` (compact `Parameters.norm_jet_le_of_isAdmissibleComb`): the
  conjugates of jets of an admissible combination of translated vacua; the integer `M` with `γ ∣ M`,
  `f ≤ M`, `N ≤ M` replaces compact's `N₁` (`KHost.exists_semilinear_isJetConjugate`), the constant is
  `KParams.cJet` (compact `P.c`), the frames are `P.Cfr, P.Qfr` (hypothesis `HasFrames`);
* `KData.exists_modKernel_integral_bound` (compact `exists_modKernel_integral_bound`), with the integer
  `KData.jetM = γ_N N f`.

The generic lemmas of the compact file are used by import.
-/

seal Finset.univ Finset.sum Finset.prod

noncomputable section

open scoped NumberField
open NumberField.InfinitePlace RingHom ComplexConjugate Finset Fintype MatMul Matrix MeasureTheory
  MvPolynomial NeZero Space Real

namespace RealQuadraticHecke

lemma KParams.exists_algEquiv_norm_eq (P : KParams) (σ : ℂ ≃+* ℂ) :
    ∃ σ' : ℂ ≃ₐ[QuadField P.d] ℂ, ∀ z, ‖σ z‖ = ‖σ' z‖ :=
  (mk_eq_iff.1 (by subsingleton) : .domRestrict σ (QuadField P.d) = _ ∨ _).elim
    (⟨.ofRingEquiv <| RingHom.congr_fun ·, by tauto⟩)
    (⟨{ σ.trans starRingAut with commutes' := RingHom.congr_fun · }, by simp⟩)

namespace KHost

variable {P : KParams} {S c A : ℕ} [NeZero A] (H : KHost P S c A) (Cfr Qfr : ℕ)

/-- Crude bounds for `σ`-conjugates of jets of `ω(g,h) f`, `f` an admissible combination of
translated vacua of size `B` (compact `Parameters.norm_jet_le_of_isAdmissibleComb`; the integer `M`
with `γ ∣ M`, `f ≤ M`, `N ≤ M` in place of `N₁`, constant `cJet`). -/
lemma norm_jet_le_of_isAdmissibleComb (hFr : H.HasFrames Cfr Qfr) {Mγ : ℕ}
    (hMγ : H.γ ∣ (Mγ : 𝓞 H.E)) (hfM : numInfPlaces H.E ≤ Mγ) (hNM : P.Ns S c A ≤ Mγ)
    {n n'} [Fintype n] [Fintype n'] {ea eb a b ψ ψ'}
    [AutChar.HasWeight a ea ψ] [hb : AutChar.HasWeight b eb ψ'] {B f} (HA :
    IsAdmissibleComb (finHeisOp _ · (H.intVacuum Cfr Qfr _)) .univ 0 0 True B f) {σ : ℂ ≃+* ℂ}
    {c} g h : let u := log (‖σ c‖ ^ 2 / H.bigOmega)
    let M L w := B * exp (P.cJet Cfr Qfr * (Mγ * card (n' × n) + 1) ^ 2 +
      card (H.Φ × n' × n) * log (2 * L + 2) + w)
    let F := jetSeries _ (c * H.jetScale)
      (pairWeil (stdSpace H.E n) (stdSpace _ n') a b ((1, g), 1, h) f)
    (∀ Q (L : ℕ) w {A}, 0 ≤ A → (∀ z R, ∑ i, ‖σ (z i)‖ ^ 2 ≤ exp u * (2 * L + 2) * R →
      ‖σ (eval z Q)‖ ≤ A * exp (w + L * R)) → ‖σ (jet ℂ Q F)‖ ≤ M L w * A) ∧
    ∀ (L : ℕ+) {κ e}, IsLiftWeight n n' κ eb e → ∀ ξ, √(weylNormSq (σ ∘ (schurJet κ F *ᵥ ξ))) ≤
      M L ((∑ τ, ∑ i ∈ Finset.range (card n),
      (diagramWeight (rankAt n') κ (τ, i) / L + log (diagramWeight (rankAt n') κ (τ, i)).factorial +
      diagramWeight (rankAt n') κ (τ, i) * u)) / 2) * √(weylNormSq (σ ∘ ξ)) := by
  obtain ⟨⟨r, hr, ⟨⟩⟩, υ, hA⟩ := HA, P.exists_algEquiv_norm_eq σ
  intro u; refine .symm ⟨fun L _ _ U ξ ↦ sqrt_weylNormSq_le_of_dual _ fun y k ↦ ?_, ?H⟩
  choose ρ i j using by simpa using weylNormSq_schur_le U.1
  grw [dotProduct_schurJet_mulVec, ?H]; simp; introv m
  grw [eval_schurCoeffPoly U, k, funext (f := σ ∘ _) (σ.toRingHom.map_mulVec _ _), ← schur_map U.1,
    j, sqrt_mul (by positivity), pow_le_exp_log_factorial_add _ _ (u + (↑L)⁻¹)]
  simp [← exp_sum, ← exp_half, sum_prod_type, ← sum_div, ↓← sum_mul] at *
  grw (transparency := default) [mul_comm, exp_add, ← add_one_le_exp _⁻¹, i, m]; congr! 2; field
  simp_intro Q L w A hY HQ [↓hA, -card_prod, Finsupp.sum, ω_ϱ, mulVec_finVec, finHeisOp, smul_smul,
    ↓pairWeil_apply, AutChar.HasWeight.norm_map_eq_one, _root_.funext_iff]
  choose t _ _ Λ _ _ l₁ _ l₃ _ using
    H.exists_semilinear_isJetConjugate Cfr Qfr hFr hMγ hfM hNM
      ((stdSpace H.E n).hom (stdSpace _ n')) disjoint_bot_left υ
  grw [← hr.3 ⟨⟩ υ, Finsupp.sum, sum_mul, sum_mul, norm_sum_le, add_right_comm]; gcongr
  erw [G.onHom_fin, norm_mul, (?_ : Q.bind₁ _ = bind₁ _ (Q.aeval (c • X))),
    ← jet_jetSeries_eq_theta, map_jet
    υ.toRingHom, l₁, jet_rename (Equiv.prodCongr _ 1).toEmbedding ((renameEquiv ..).right_inv _),
    jet_jetSeries_eq_theta, theta_integrated, integral_smul_measure, exp_add, exp_nat_mul]
  grw [norm_smul, norm_integral_le_of_norm_le
    (.const_mul (.of_integral_ne_zero ((HasGaussianIntegral.integral_exp_eq (t :=
    (2 * L + 2)⁻¹) (by bound)).trans_ne (by positivity))) (A * exp _)) (.of_forall fun y ↦ ?_)]
  simp (disch := positivity) [↓HasGaussianIntegral.integral_exp_eq, -card_prod, mul_pow,
    field, stdLattice.semichar, ↓integral_const_mul, exp_log]
  grw [polyVector_apply, norm_mul₃_le, l₃, (HQ (c • υ.symm ∘ (t • star y) ∘
    (H.placePerm _).prodCongr 1) ((∑ i, ‖y i‖ ^ 2) / (2 * L + 2)) (by
    grw [← le_exp_log]; simp [mul_pow, ← mul_sum, field, *,
    -Equiv.prodCongr_apply, Equiv.sum_comp _ (‖y ·‖ ^ 2)])).trans_eq' (congrArg _ ?_)]
  simp [realVac, star_dot_self_eq_sum, mul_assoc, sq, ← exp_add]; congr! 2; field
  any_goals rw [Q.as_sum]; simp [monomial_eq, ← C_mul', mul_assoc, holCoord_eq]
  repeat apply_rules [rho_finVec_mem_finitePart, omega_mem_finitePart, Submodule.smul_mem,
    vacElem_mem_finitePart]

end KHost

namespace KData

variable {P : KParams} (D : KData P)

/-- The integer `γ_N N f` (`γ ∣ γ_N`, `γ_N ≤ C_rd N`): a multiple of the relative different that
exceeds the degree and the conductor (compact: `N₁`). -/
def jetM : ℕ := D.γNat * D.N₁ * D.f

lemma γ_dvd_jetM : D.host.γ ∣ (D.jetM : 𝓞 D.E) := by
  rw [jetM, Nat.cast_mul, Nat.cast_mul, mul_assoc]
  exact D.γ_dvd_γNat.mul_right _

lemma f_le_jetM : numInfPlaces D.E ≤ D.jetM := by
  have h1 := D.γNat_pos
  have h2 := D.N₁_pos
  rw [show numInfPlaces D.E = D.f from D.card_places, jetM]
  exact Nat.le_mul_of_pos_left _ (Nat.mul_pos h1 h2)

lemma N_le_jetM : P.Ns D.S D.cr D.A ≤ D.jetM := by
  have h1 := D.γNat_pos
  have h3 : 0 < D.f := Fintype.card_pos
  rw [jetM, mul_comm D.γNat, mul_assoc]
  exact Nat.le_mul_of_pos_right _ (Nat.mul_pos h1 h3)

lemma jetM_le : (D.jetM : ℝ) ≤ P.c * D.N₁ * D.N₁ * D.f := by
  have h1 : (D.γNat : ℝ) ≤ P.c * D.N₁ :=
    D.γNat_le.trans (by gcongr; exact P.Crd_le_c)
  rw [jetM]
  push_cast
  gcongr

instance hasLogUpper_jetM :
    D.HasLogUpper (D.jetM : ℝ) (Real.log D.logB + D.logQ + D.logQ + Real.log D.f) :=
  D.hasLogUpper_of_le_of_nonneg D.jetM_le

lemma bigOmega_host : D.host.bigOmega = D.bigOmega := by
  rw [KHost.bigOmega, bigOmega, D.exp_logRootDisc]

variable {L N : Type} [Fintype L] [Fintype N]

/-- For each `d` some `c ≠ 0` serves all kernels `θ` of definite pairs with `Q` homogeneous of
degree `d`, `q g² ∈ 𝔪`, `Ψ` integral off `q`: `c θ` is `p`-integral for `p ∤ q`; for `q = 1`, ranks
`≤ 40 k`, `d ≤ g`, `|σ(c θ)| ≤ exp(x₁) M B` (compact `exists_modKernel_integral_bound`; the frames
`P.Cfr, P.Qfr` of the host give the conjugate bound). -/
lemma exists_modKernel_integral_bound (hFr : D.host.HasFrames P.Cfr P.Qfr) (d : ℕ) :
    ∃ c ≠ 0, ∀ {a b ea eb ψ ψ'} 𝔪 q Ψ,
    a.HasWeight ea ψ → b.HasWeight eb ψ' → ↑(q * D.gProd ^ 2) ∈ 𝔪.ideal →
    (∀ x, Ψ x ∈ integralAway q) → ∀ Q g h, (∀ c ≠ (0 : ℂ), Q.aeval (c • MvPolynomial.X ·) = c ^ d • Q) →
    let v := c * modKernelI (stdSpace D.E L) a b 𝔪 Ψ Q (1, g) h; (∀ p [Fact p.Prime] [PadicPlace p],
    p.Coprime q → g ∈ integralAbove L p → h ∈ integralAbove N p → Q ∈ (MvPolynomial.map
    embValRing.subtype).range → ‖ιₚ v‖ ≤ 1) ∧ (card L ≤ 40 * D.k → card N ≤ 40 * D.k →
    d ≤ D.gProd → q = 1 → ∀ (σ : ℂ ≃+* ℂ) (M : ℕ) B, (∀ (σ : ℂ ≃+* ℂ) x, ‖σ (Ψ x)‖ ≤ M) →
    (∀ z, (∀ i, ‖σ (z i)‖ ≤ D.gProd ^ 4) → ‖σ (Q.eval z)‖ ≤ B) → ‖σ v‖ ≤ exp D.x₁ * M * B) := by
  repeat constructor
  swap; introv ha hb hk hΨ hQ v; rw [← (?_ : _ = v)]
  use fun p _ _ hp hg hh ⟨_, k⟩ ↦ D.host.norm_jet_jetSeries_le_one P.Cfr P.Qfr hFr ?_
    (D.host.pairWeil_mem_standardData P.Cfr P.Qfr ha hb
      (D.host.smul_vacuumDatum_mem_standardData P.Cfr P.Qfr hk hΨ hp) hg hh) k
  rintro l n hd rfl σ M B hM hB; have := (norm_nonneg _).trans (hB 0 (by simp))
  grw [map_smul, map_smul, map_smul, smul_eq_mul, map_mul, norm_mul,
    (D.host.norm_jet_le_of_isAdmissibleComb P.Cfr P.Qfr hFr D.γ_dvd_jetM D.f_le_jetM D.N_le_jetM
    (D.host.isAdmissibleComb_vacuumDatum P.Cfr P.Qfr M hM) g h).1 Q d 0 this fun z R e ↦ by
    simpa [exp_nat_mul, field, mul_comm B, ↓hQ] using (
    comp_aeval_apply (σ.symm (exp R)⁻¹ • MvPolynomial.X ·) (aeval z) Q ▸ hB _ fun i ↦ le_of_sq_le_sq (by
      simp [field]; grw [(single_le_sum (by simp) (mem_univ i)).trans e, mul_comm]; gcongr
      nlinarith [add_one_le_exp R]; grw [hd]
      rw [Real.exp_log (div_pos (pow_pos (norm_pos_iff.2 (by
        simp [D.gProd_pos.ne', P.d_prime.ne_zero])) 2) D.host.bigOmega_pos)]
      have hΩ : D.bigOmega ≠ 0 := (D.bigOmega_host ▸ D.host.bigOmega_pos).ne'
      simpa [hΩ, D.bigOmega_host] using D.le_of_hasLogBound) (by simp) :)]
  simp [mul_right_comm _ (M : ℝ), ← mul_assoc]
  grw [@card_eq_nat_card 𝔪.ResRing, D.card_resRing_le hk (by have := D.gProd_pos; positivity),
    ← le_exp_of_log_le]
  have hg : (0 : ℝ) < D.gProd := by exact_mod_cast D.gProd_pos
  have l' : (Fintype.card L : ℝ) ≤ 40 * D.k := by exact_mod_cast l
  have n' : (Fintype.card N : ℝ) ≤ 40 * D.k := by exact_mod_cast n
  have hd' : (d : ℝ) ≤ D.gProd := by exact_mod_cast hd
  haveI := D.hasLogUpper_of_le_of_nonneg l'
  haveI := D.hasLogUpper_of_le_of_nonneg n'
  haveI := D.hasLogUpper_of_le_of_nonneg hd'
  have hcJ : P.cJet P.Cfr P.Qfr ≤ P.c := P.cJet_le_c
  have hf1 : (numInfPlaces D.E : ℝ) = D.f := by exact_mod_cast D.card_places
  have hf2 : (Fintype.card D.host.Φ : ℝ) = D.f := by exact_mod_cast D.card_places
  push_cast
  simp only [one_mul]
  rw [Real.log_mul (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hg.ne'))
    (pow_ne_zero _ (pow_ne_zero _ (pow_ne_zero _ hg.ne')))) (Real.exp_ne_zero _), Real.log_exp]
  rw [Real.log_mul (pow_ne_zero _ (pow_ne_zero _ hg.ne'))
    (pow_ne_zero _ (pow_ne_zero _ (pow_ne_zero _ hg.ne'))), Real.log_pow, Real.log_pow,
    Real.log_pow, Real.log_pow, Real.log_pow]
  push_cast
  simp only [hf1, hf2]
  grw [hcJ, hd']
  exact D.le_of_hasLogBound
  swap
  have hg0 : (D.gProd : ℂ) ≠ 0 := Nat.cast_ne_zero.2 D.gProd_pos.ne'
  have hd0 : (P.d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 P.d_prime.ne_zero
  simp [↓hQ, ne, ← pairWeil_integrated_fin, ← mul_assoc, hg0, hd0, D.host.jetScale_ne_zero]; rfl
  all_goals simp [ne, D.gProd_pos.ne']

end KData

end RealQuadraticHecke
