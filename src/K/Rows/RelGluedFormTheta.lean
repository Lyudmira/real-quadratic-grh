import New.Rows.GluedFormTheta
import K.Curve.RelFrobPacking
import K.Rows.RelMemberKernels
import K.Curve.RelFrameSections
import K.Curve.RelTightFrameExists
import K.Seesaw.RelChosen

/-!
# Some jet is no more divisible than predicted (port of compact `Data.depth_indicator_jet`,
`New/Rows/GluedFormTheta.lean`; readable §10.5, Fact B.34)

For orders `m_σ` near the nominal weights (`w(σ) ≤ m_σ ≤ w(σ) + J`, compact `x⁴²`), one nonzero `t`
with small conjugates serves every prime `p` and every `p`-adic embedding: some indicator datum
on `Hom(I₁, I₁₂)` has a scaled Taylor coefficient of degrees `m_σ` with
`|ι(κ₀¹² ∏ m_σ! a/t)| ≥ p^{−F(p)}`. Changes from compact:
* the tight frame of scalar `g₀g₁` with large multiplicities and a unit vector at `p` is the field
  `KHost.HasFrames.exists_isTightFrame` of the frame hypothesis (compact
  `Parameters.exists_isTightFrame`), for the frame constants `P.Cfr, P.Qfr`;
* the packing is `KData.exists_isFrobPacking` and the large split
  `KHost.exists_hasLargeSplit_of_pairs`, both for the conjugator `KData.frobConj p` of the
  Frobenius at the place of `ιₚ ∘ lift`;
* the conjugates of `t = g^{24f} ∏ A_σ² · θ°` are bounded through `KHost.norm_intVacuum_le`
  (constant `KParams.jetConstN`, conductor `N`) and the exponent calculus
  (`KData.log_depthScale_le`).

The generic rest of the compact file (`DividedLattice` and the glued lattices) is used by import.
-/

seal Finset.univ Finset.sum Finset.prod

noncomputable section

open Finset _root_.Nat CMLattice ComplexConjugate Fintype IsUltrametricDist Matrix Modulus
  MvPowerSeries PadicInt Real Sum

namespace RealQuadraticHecke

namespace KData

variable {P : KParams} (D : KData P)

lemma cLoss_le_b : (D.cLoss : ℝ) ≤ 61 * D.b / D.k := by
  have h1 : (D.cLoss : ℝ) < 60 * D.b / D.k + 1 := Nat.ceil_lt_add_one (by positivity)
  have h2 : (1 : ℝ) ≤ D.b / D.k := D.le_of_hasLogBound
  have h3 : 61 * D.b / D.k = 60 * D.b / D.k + D.b / D.k := by ring
  linarith

lemma depthLossInt_le (n : ℕ) (hn : (n : ℝ) ≤ 2 * D.b) :
    (D.depthLossInt n : ℝ) ≤ (3 * D.b) ^ (2 * D.cLoss) := by
  have hb : (D.cLoss : ℝ) ≤ D.b := by
    have h1 := D.cLoss_le_b
    have h2 : 61 * D.b / D.k ≤ D.b := by
      rw [div_le_iff₀ (by exact_mod_cast D.k_pos)]
      have : (61 : ℝ) ≤ D.k := D.le_of_hasLogBound
      nlinarith [exp_pos D.logB]
    linarith
  rw [depthLossInt_eq, Nat.cast_pow]
  have h1 : (n - D.cLoss + 1).ascFactorial D.cLoss ≤ (n - D.cLoss + D.cLoss) ^ D.cLoss :=
    Nat.ascFactorial_le_pow_add _ _
  have h2 : ((n - D.cLoss + D.cLoss : ℕ) : ℝ) ≤ 3 * D.b := by
    rcases le_or_gt D.cLoss n with h | h
    · rw [Nat.sub_add_cancel h]; linarith [exp_pos D.logB]
    · rw [Nat.sub_eq_zero_of_le h.le, zero_add]; linarith [exp_pos D.logB]
  have h3 : ((n - D.cLoss + 1).ascFactorial D.cLoss : ℝ) ≤ (3 * D.b) ^ D.cLoss := by
    calc ((n - D.cLoss + 1).ascFactorial D.cLoss : ℝ)
        ≤ ((n - D.cLoss + D.cLoss : ℕ) : ℝ) ^ D.cLoss := by exact_mod_cast h1
      _ ≤ (3 * D.b) ^ D.cLoss := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 _
  calc ((n - D.cLoss + 1).ascFactorial D.cLoss : ℝ) ^ 2 ≤ ((3 * D.b) ^ D.cLoss) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) h3 2
    _ = (3 * D.b) ^ (2 * D.cLoss) := by rw [← pow_mul, mul_comm D.cLoss 2]

/-- `log(g^{24f} ∏ A_σ²) + 12 C N² ≤ f m b/κ` (the conjugate bound of compact
`Data.depth_indicator_jet`). -/
lemma log_depthScale_le (m : D.Φ → ℕ) (hm : ∀ σ : D.Φ, (m σ : ℝ) ≤ 2 * D.b) :
    Real.log ((D.gProd ^ (2 * (Fintype.card D.Φ * 12)) * ∏ τ, D.depthLossInt (m τ) : ℕ) : ℝ) +
      12 * (P.jetConstN P.Cfr P.Qfr * D.N₁ ^ 2) ≤ D.f * D.m / D.k * D.b := by
  rw [D.card_places]
  have hg0 : D.gProd ≠ 0 := Nat.mul_ne_zero (D.g_prime 0).ne_zero (D.g_prime 1).ne_zero
  have hg : (0 : ℝ) < D.gProd := by exact_mod_cast Nat.pos_of_ne_zero hg0
  have hb3 : (0 : ℝ) < 3 * D.b := by positivity
  have hQ : ((D.gProd ^ (2 * (D.f * 12)) * ∏ τ, D.depthLossInt (m τ) : ℕ) : ℝ) ≤
      (D.gProd : ℝ) ^ (2 * (D.f * 12)) * ((3 * D.b) ^ (2 * D.cLoss)) ^ D.f := by
    push_cast
    gcongr
    calc ∏ τ, (D.depthLossInt (m τ) : ℝ) ≤ ∏ _τ : D.Φ, (3 * D.b) ^ (2 * D.cLoss) := by
          gcongr with τ; exact D.depthLossInt_le _ (hm τ)
      _ = ((3 * D.b) ^ (2 * D.cLoss)) ^ D.f := by
          rw [Finset.prod_const, Finset.card_univ, D.card_places]
  have hQ0 : (0 : ℝ) < ((D.gProd ^ (2 * (D.f * 12)) * ∏ τ, D.depthLossInt (m τ) : ℕ) : ℝ) := by
    have : (D.gProd ^ (2 * (D.f * 12)) * ∏ τ, D.depthLossInt (m τ) : ℕ) ≠ 0 := by
      refine mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hg.ne')) ?_
      exact Finset.prod_ne_zero_iff.2 fun τ _ ↦ by
        rw [depthLossInt_eq]; exact pow_ne_zero _ (Nat.ascFactorial_pos _ _).ne'
    exact_mod_cast Nat.pos_of_ne_zero this
  have hlog : Real.log ((D.gProd ^ (2 * (D.f * 12)) * ∏ τ, D.depthLossInt (m τ) : ℕ) : ℝ) ≤
      24 * D.f * Real.log D.gProd + 2 * D.cLoss * D.f * Real.log (3 * D.b) := by
    refine (Real.log_le_log hQ0 hQ).trans_eq ?_
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hc := D.cLoss_le_b
  have hlogb : 0 ≤ Real.log (3 * D.b) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ D.b := D.le_of_hasLogBound
    linarith)
  have hf0 : (0 : ℝ) ≤ D.f := D.f_pos.le
  have h2 : 2 * D.cLoss * D.f * Real.log (3 * D.b) ≤
      2 * (61 * D.b / D.k) * D.f * Real.log (3 * D.b) := by gcongr
  have hJ : (P.jetConstN P.Cfr P.Qfr : ℝ) ≤ P.c := by
    have := P.jetConst_le_c
    have : (0 : ℝ) ≤ 2 * P.d + 6 := by positivity
    linarith
  have h3 : 12 * ((P.jetConstN P.Cfr P.Qfr : ℝ) * D.N₁ ^ 2) ≤ 12 * (P.c * D.N₁ ^ 2) := by
    gcongr
  have key : 24 * D.f * Real.log D.gProd + 2 * (61 * D.b / D.k) * D.f * Real.log (3 * D.b) +
      12 * (P.c * D.N₁ ^ 2) ≤ D.f * D.m / D.k * D.b := D.le_of_hasLogBound
  linarith

variable {D} in
/-- The ideal norm of `π_G`: `π_G conj(π_G) = g₀ g₁` in `ℂ`. -/
lemma piG_mul_conj : (D.piG : ℂ) * conj (D.piG : ℂ) = D.gProd := by
  simpa [gProd] using congr($(D.norm_piG).val.1)

/-- **Some jet is no more divisible than predicted** (compact `Data.depth_indicator_jet`; readable
§10.5, Fact B.34). Let `w(σ) ≤ m_σ ≤ w(σ) + J`. Some `t ≠ 0` with conjugates at most
`exp(f m b/κ)` works for all moduli `(ϖ)`, `ϖ = π̄_G`, and all `ι : ℂ → ℂ_p`: some indicator datum
on `Hom(I₁, I₁₂)` has a scaled Taylor coefficient `a` of degrees `m_σ` with
`|ι(κ₀¹² ∏ m_σ! a/t)| ≥ p^{−F(p)}`. -/
lemma depth_indicator_jet (hFr : D.host.HasFrames P.Cfr P.Qfr) (m : D.Φ → ℕ)
    (hm : ∀ σ : D.Φ, D.nominalWeight σ ≤ m σ ∧ (m σ : ℝ) ≤ D.nominalWeight σ + D.J) :
    ∃ t ≠ 0, (∀ σ : ℂ ≃+* ℂ, ‖σ t‖ ≤ exp (D.f * D.m / D.k * D.b)) ∧
    ∀ 𝔪, 𝔪.ideal = .span {D.piGBar} → ∀ p [Fact p.Prime] [PadicPlace p], ∃ α x₀,
    (∀ σ, ∑ i, α (σ, i, ()) = m σ) ∧ p ^ (-D.forcedPart p) ≤
    ‖ιₚ (D.host.vacuumScale P.Cfr P.Qfr ^ 12 / t * (∏ σ, (m σ)!) * coeff α
      (Space.jetSeries _ (conj ↑D.piG * D.host.jetScale)
      (modDatum (stdSpace _ _) (stdSpace _ (Fin 12)) 𝔪 (Pi.single x₀ 1) vacVector)))‖ := by
  let V := (stdSpace D.E Unit).hom (stdSpace _ (Fin 12))
  have g0 : D.gProd ≠ 0 := Nat.mul_ne_zero (D.g_prime 0).ne_zero (D.g_prime 1).ne_zero
  obtain ⟨y, t0⟩ := D.host.exists_intVacuum_ne_zero P.Cfr P.Qfr (V := V)
  let Q := D.gProd ^ (2 * (Fintype.card D.Φ * 12)) * ∏ σ, D.depthLossInt (m σ)
  have Q0 : Q ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ g0) ?_
    exact Finset.prod_ne_zero_iff.2 fun τ _ ↦ by
      rw [depthLossInt_eq]; exact pow_ne_zero _ (Nat.ascFactorial_pos _ _).ne'
  have hm2 : ∀ σ : D.Φ, (m σ : ℝ) ≤ 2 * D.b := fun σ ↦ (hm σ).2.trans (D.nominalWeight_add_le _)
  refine ⟨Q * D.host.intVacuum P.Cfr P.Qfr V (finVec y), mul_ne_zero (by exact_mod_cast Q0) t0,
    fun σ ↦ ?_, fun 𝔪 hS p o _ ↦ ?_⟩
  · obtain ⟨σ', hσ'⟩ := P.exists_algEquiv_norm_eq σ
    rw [hσ', map_mul, norm_mul, map_natCast, Complex.norm_natCast]
    have h1 := D.host.norm_intVacuum_le P.Cfr P.Qfr hFr (V := V) (x := y) σ'
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, mul_one, one_mul] at h1
    rw [← exp_nat_mul] at h1
    have hQ0 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero Q0
    have h2 := D.log_depthScale_le m hm2
    calc (Q : ℝ) * ‖σ' (D.host.intVacuum P.Cfr P.Qfr V (finVec y))‖
        ≤ Q * exp (12 * (P.jetConstN P.Cfr P.Qfr * P.Ns D.S D.cr D.A ^ 2)) := by
          gcongr; push_cast at h1 ⊢; exact h1
      _ = exp (Real.log Q + 12 * (P.jetConstN P.Cfr P.Qfr * D.N₁ ^ 2)) := by
          rw [exp_add, exp_log hQ0]
      _ ≤ exp (D.f * D.m / D.k * D.b) := exp_le_exp.2 h2
  obtain ⟨a, rfl⟩ : ∃ a : _ × _ →₀ _, (a ⟨·, ()⟩) = m := ⟨Finsupp.equivFunOnFinite.2 (m ·.1), rfl⟩
  have hdeg : (a.degree : ℝ) ≤ D.f * (2 * D.b) := by
    rw [Finsupp.degree_eq_sum, Nat.cast_sum, Fintype.sum_prod_type]
    calc ∑ x : D.Φ, ∑ y : Unit, ((a (x, y) : ℕ) : ℝ) ≤ ∑ _x : D.Φ, 2 * D.b :=
          Finset.sum_le_sum fun x _ ↦ by simpa using hm2 x
      _ = D.f * (2 * D.b) := by
          rw [Finset.sum_const, Finset.card_univ, D.card_places, nsmul_eq_mul]
  have hR : P.Cfr * D.N₁ ^ 18 * (a.degree * 3 + 1) ≤ D.gProd := by
    have hCfr : P.Cfr + 1 ≤ P.jetConstN P.Cfr P.Qfr := by
      unfold KParams.jetConstN
      calc P.Cfr + 1 = 1 * (P.Cfr + 1) * 1 * 1 := by ring
        _ ≤ _ := by gcongr <;> omega
    have hCfr' : (P.Cfr : ℝ) ≤ P.c := by
      have := P.jetConst_le_c
      have : ((P.Cfr + 1 : ℕ) : ℝ) ≤ P.jetConstN P.Cfr P.Qfr := by exact_mod_cast hCfr
      push_cast at this
      have : (0 : ℝ) ≤ 2 * P.d + 6 := by positivity
      linarith
    have e1 : ((P.Cfr * D.N₁ ^ 18 * (a.degree * 3 + 1) : ℕ) : ℝ) ≤
        P.c * D.N₁ ^ 18 * (D.f * (2 * D.b) * 3 + 1) := by
      push_cast
      have hc0 : 0 ≤ P.c := by linarith [P.c_ge.1]
      gcongr
    have e2 : P.c * D.N₁ ^ 18 * (D.f * (2 * D.b) * 3 + 1) ≤ D.gProd := D.le_of_hasLogBound
    exact_mod_cast e1.trans e2
  obtain ⟨q, hp1, J, _, w, c, hw, hc, i, h⟩ := o.1.pos, o.1.one_lt,
    hFr.exists_isTightFrame hR p
  set S := D.host.periodFactor
  let μ i := fun (x, ()) ↦ ιₚ (S * conj (Φ x (w i)))
  let Θ := ∏ i, (taylorVia ιₚ P.cmCurve.θ).subst (linearSeries (μ i)) ^ c i
  choose e he hN' using exists_monomial_max_norm_coeff (P.cmCurve.multiPhiRing μ) rfl Θ
  let Φ α :=
    (∏ i, (taylorVia ιₚ P.cmCurve.translatedWpDeriv).subst (linearSeries (μ i)) ^ e α i) * Θ
  let N α := ‖coeff α (Φ α)‖₊
  have hΘ H h : IsCarriedBy N 1 (H * Θ) := (⟨![·], by simpa using! hN' _ _ h⟩)
  have r : IsCarriedBy N 5 Θ⁻¹
  obtain ⟨⟨_, _, H⟩, j, hj⟩ := P.cmCurve.exists_log_theta, isClosed_property denseRange_natCast
    (isCompact_range (f := (∑ b, · b ^ 2)) (by fun_prop)).isClosed (·.sum_four_squares.elim
    fun a ⟨b, c, d, e⟩ ↦ ⟨![(a : ℤ_[p]), b, c, d], by simp [← e]⟩) (-1 + -1)
  have r b {k H} (h : IsCarriedBy N k H) := h.mul (H' := Θ.rescale fun _ ↦ (j b).1 • 1)
    (hΘ 1 (by simp) · |>.mono (by simp; grw [norm_le_one]; simp))
  have ⟨u, v, k⟩ := P.cmCurve.isSeriesGenerator_translatedWpDeriv.exists_mul_eq_one (SetLike.coe_mem
    (∏ b, ⟨_, (H.2.2.2.2.2 ((j b).1 • 1, (j
    b).1 ^ 2 • 1) (denseRange_natCast.induction_on (j b) (isClosed_closure.preimage (by fun_prop))
    (subset_closure ⟨·, by simp [sq, Algebra.smul_def]⟩))).2.1⟩)) (by simp [*])
  convert r 3 (r 2
    (r 1 (r 0 (hΘ _ (SetLike.coe_mem (∏ i, ⟨_, subst_mem_multiPhiRing _ v i⟩ ^ c i))))))
  refine .mp ?_ congr(∏ i, PowerSeries.substAlgHom (a := linearSeries (μ i)) (by simp) $k ^ c i)
  simp [*, Θ, MvPowerSeries.inv_eq_iff_mul_eq_one, expSubst_add, rescale_subst, add_smul,
    ← sum_smul, mul_pow, ← expSubst_sum, by simpa using congr(($hj).1)]; ring
  have h6 := by simpa [mul_assoc, Θ] using (hΘ · · |>.mul r)
  choose f k l using katz_divisibility_limit P.cmCurve
  have hC a := by simpa [norm_natCast_eq_inv_pow_padicValNat, ← rpow_natCast, ← rpow_mul, q,
    ← rpow_sum_of_pos] using ((h6 _ (subst_mem_multiPhiRing _ (k _) i) a).mono
    (by simp [μ, -map_mul, h]; grw [← norm_mul, ← l]) :)
  obtain ⟨α, hα, H⟩ : HasLargeSplit N 12 a (p ^ (-D.forcedPart p - ∑ x,
    ↑(padicValNat p (D.depthLossInt (a x))) + ∑ x, ↑(padicValNat p (a x)!)))
  · by_cases l : chiK P.d p = 1
    · convert ((hC a).mul (hC 0)).mono _ <;> simp [forcedPart, localAsk, nonsplitWeight, *,
        Finset.sum_nonneg]
    have hχg : ∀ i, chiK P.d (D.g i) = 1 := fun i ↦ by
      have h' : D.g i ≡ 1 [MOD P.d] := Nat.ModEq.of_mul_left _ (D.g_modEq_one i)
      have : ((D.g i : ℕ) : ZMod P.d) = ((1 : ℕ) : ZMod P.d) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).2 h'
      rw [show (chiK P.d (D.g i) : ℤ) = chiK P.d ((D.g i : ℕ) : ZMod P.d) from rfl, this]
      simp
    have k i := (coprime_primes o.1 (D.g_prime i)).2 (fun e ↦ l (e ▸ hχg i))
    have hpA := D.not_dvd_N₀_mul_A o.1 l
    have s1 := (@KHost.norm_iota_periodFactor_eq_one P D.S D.cr D.A _ D.host p _ · hpA)
    obtain ⟨i, y, A, h4⟩ := D.exists_isFrobPacking hm l
    obtain ⟨b, e, τ, t, u, z, G⟩ := D.host.exists_hasLargeSplit_of_pairs l hpA (D.frobConj p)
      (D.isFrobConj l) A (by simpa using hΘ 1) (by simp [Θ]) r ⟨_, _, _, _, 1, S, 0,
        hw.repeat_vectors, by
      simpa [Θ, μ, S, *, prod_prod_type, Fintype.prod_sigma] using .mul_right (k 0) (k 1)⟩
    obtain ⟨⟨a, rfl⟩, ⟨h, rfl, h4⟩ | h4⟩ := exists_add_of_le e, h4
    obtain ⟨F, H⟩ : ∃ F : P.cmCurve.multiPhiRing μ,
      IsLowestTerm 1 F a (ιₚ (conj S * S * D.gProd) ^ a.degree) := a.toMultiset_toFinsupp ▸
      a.toMultiset.induction_on ⟨1, by simp [IsLowestTerm]⟩ fun (x, _) _ ⟨F, v⟩ ↦ by
      simp_rw [← Multiset.singleton_add, map_add, pow_add]
      refine ⟨⟨_, ∑ i, .C (c i * ⟨_, @KHost.norm_periodFactor_mul_conj_le_one _ _ _ _ _ D.host p
        _ ⟨ιₚ.comp conj⟩ _ (hw.1 i) x⟩) * .X i, RingHom.comp_apply ..⟩ * F,
        .mul (fun d hd ↦ ?_) v⟩
      simp [Finsupp.weight_apply, le_succ_iff, Finsupp.sum_eq_one_iff, map_mul, -map_natCast,
        ↓substAlgHom_X, coeff_monomial, mul_assoc, @eq_comm _ d] at hd ⊢
      obtain rfl | ⟨y, _, ⟨⟩⟩ := hd.imp_left d.degree_eq_zero_iff.1 <;> simp [Finsupp.single_apply]
      simpa [μ, mul_sum, mul_assoc, mul_left_comm (ιₚ S), apply_ite ιₚ, cast_comm,
        apply_ite factorial, Finsupp.single_left_inj] using congr(ιₚ (conj S * S * $(hw.2 _ y)))
    apply (G.mul (h6 _ F.2 _)).mono
    simp [H a, gProd, (k _).norm_natCast_eq_one, show ‖ιₚ (conj _)‖ = 1 from s1 ⟨.comp ..⟩, *, S,
      nonsplitWeight, sq,
      ← sum_mul, sum_prod_type, field, mul_self_sub_one, ← cast_sum] at h4 ⊢; linarith
    apply (G.mul (hC a)).mono
    have v {x n} (h : n ≤ (b + a) x) := @padicValNat_factorial_mem_Icc p _ n (D.b₂ * 2) (by
      grw [h, pow_mul, ← Nat.lt_pow_self hp1, ← @cast_le ℝ, (hm _).2]
      use D.le_of_hasLogBound)
    grw [(v le_rfl).2, ← (v le_add_self).1, ← (v (t _)).1] <;> simp [← rpow_add, ← cast_sum, ← z,
      hp1, q, ← mul_sum, div_eq_inv_mul, Finsupp.degree_eq_sum, sum_prod_type] at h4 ⊢ <;> linarith
  let γ := Finsupp.equivFunOnFinite.2 fun (s, i, ()) ↦ α i (s, ())
  set L := V.jetSeries _
  have he b i : e (α b) i * 3 ≤ c i
  grw [Finsupp.le_degree, he, ← hc, ← hα, map_sum, ← single_le_sum] <;> simp
  obtain ⟨F, -, hF, hA, K, u, k, hx, hK, hs⟩ := D.host.exists_finitePart_of_isTightFrame V D.piG
    g0 piG_mul_conj hw (fun (i, b, _) ↦ (_, 0, e (α b) i))
    (Nat.sub_add_cancel <| he _ ·.1) P.omega₀_mem_cmCurve_lattice
    (by simp [QuadField.area_eq_of_eq_scaledIdeal P.latticeModule_cmCurve, g0])
  obtain ⟨x, -, E⟩ := (by simpa only [(exists_heis_vacElem_eq_sum_modDatum _ _ hS (hx
    _)).choose_spec, sum_smul, map_sum, V, map_smul, map_mul, mul_sum, ← sum_product',
    Space.rho_finVec, LinearMap.comp_apply, ← coeff_map, smul_eq_mul] using congr(ιₚ (V.θ (V.ϱ
    (finVec y) $(hs (coeff γ ∘ₗ L))))) : _) ▸ exists_norm_finsetSum_le ..
  use γ, x.2, by simp [γ, ← hα]
  have hpi : conj (D.piG : ℂ) ≠ 0 := fun h0 ↦ by
    have := piG_mul_conj (D := D)
    rw [h0, mul_zero] at this
    exact g0 (by exact_mod_cast this.symm)
  rw [(by simpa using (hF 0).2 :), show _ * _ = S by simp [KHost.jetScale, field, hpi],
    (?_ : MvPowerSeries.map ιₚ _ = ∏ b, rename (·.1, b, ()) (Φ (α b))),
    (?_ : coeff _ _ = ∏ b, coeff _ (Φ (α b)))] at E
  simp [Q, N, KHost.intVacuum, prod_prod_type, rpow_add, rpow_sub, q, rpow_sum_of_pos,
    prod_eq_zero_iff] at Q0 E H t0 ⊢
  grw [hA, norm_natCast_le_one, ← H] at E
  simp [field, *, norm_natCast_eq_inv_pow_padicValNat] at E ⊢; linarith
  simp [coeff_prod, coeff_rename, prod_univ_sum]
  rw [sum_comm' (t' := {α}) (s' := fun β ↦ {∑ b, .single b ((β b).mapDomain (·.1, b, ()))})] <;>
    simp [Finsupp.ext_iff, ite_and, Finsupp.mapDomain, Finsupp.sum_fintype, Finsupp.single_apply,
      sum_prod_type, @eq_comm _ (ite ..)]
  clear * -; aesop
  simp (disch := fun_prop) [Φ, Θ, taylorAtZero_congr _ (monomialSection_eq _ _), taylorVia]
  simp [μ, rename_eq_subst, subst_comp_subst_apply, he, subst_mul, PowerSeries.subst, map_subst,
    subst_pow, ← prod_mul_distrib, prod_prod_type_right, PowerSeries.map]
  simp [← rename_eq_subst, linearSeries, sum_prod_type, mul_comm (_ ^ c _), smul_eq_C_mul]

end KData

end RealQuadraticHecke
