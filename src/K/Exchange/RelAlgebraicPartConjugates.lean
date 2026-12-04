import New.Exchange.AlgebraicPartConjugates
import K.Exchange.RelTriangleLevelExponent

/-!
# Galois conjugates of the lift of a pair (port of compact `New/Exchange/AlgebraicPartConjugates.lean`)

Changes from compact: the semilinear conjugation of jets is that of the host
(`KHost.exists_semilinear_isJetConjugate`, with the frames of the host and the integer `jetM`), the
automorphisms are those of `ℂ` over `ℚ(√-d)`, and the period and jet scales are those of the host.
-/

namespace RealQuadraticHecke

open Finset G LValueData Matrix KParams Prod Real Space

set_option maxHeartbeats 16000000 in
/-- Galois action on Ξ. Given n, places S with Q empty and σ ∈ Aut(ℂ/K), there are t, l ≠ 0, u with
|t| = Ω^{−1/2} such that, if |n| = 2m, X is on S and μ = σ∘X.μ at finite points, σ(per^D
Ξ(h)_i) = t^D·l·(μυ^m)(u)·(σΔ(h)/Δ(h))·Ξ′(h)_{i′}; D = ∑ dg, Ξ′ the lift for μ, places permuted by
σ; Ξ = `LValueData.trivialLift`, per = `KHost.jetScale`, dg = `jetDeg`, σΔ/Δ =
`multiplierRatio` σ. -/
lemma KData.map_trivialLift {P : KParams} (D : KData P) (hFr : D.host.HasFrames P.Cfr P.Qfr) n
    [Fintype n] (S : LevelPlaces D.E) (hψ : IsEmpty S.TwistIndex) (σ : ℂ ≃ₐ[QuadField P.d] ℂ) :
    ∃ t l u, ‖t‖ = (√D.host.bigOmega)⁻¹ ∧ l ≠ 0 ∧ ∀ {X :
  LValueData _ n} {e μ ψ m} is unr, X.1 = S → let Y := (LValueData.mk X.1 (X.jetDeg <|
    e.symm ·) μ ψ is X.one_lt_card unr); Fintype.card n = 2 * m → D.host.placePerm σ = e → (∀ u, u.1.1 =
    1 → μ.1 u = σ (X.μ.1 u)) → ∀ h i, σ ((D.host.jetScale ^ (∑ τ, X.jetDeg τ) • X.trivialLift) h i) =
    (t ^ ∑ τ, X.jetDeg τ) * (l * Y.auxPair.b.1 u) * multiplierRatio σ (onHom (s :=
    X.auxPair.signs) (s' := 1) (1, 1, h)).2 * Y.trivialLift h (i <| e.symm ·) := by
  choose t l z L T hl h1 _ using D.host.exists_semilinear_isJetConjugate P.Cfr P.Qfr hFr
    D.γ_dvd_jetM D.f_le_jetM D.N_le_jetM ((stdSpace _ Unit).hom
    (stdSpace _ n)) (R := S.places) (by grind [S.7.2]) σ
  exact ⟨t, l, _, by simpa using congr(√$T), hl, by
  introv a Y hm he hb; subst a; simp [↓Y.trivialLift_eq_stdClassSum_translate (scalarFin _ z⁻¹),
    trivialLift, apply_eq_evalForm, classSum, mul_sum,
    map_rat_smul, -MonoidHom.coe_range]; congr! 2 with g
  have := congr((schurJet
    _ $((he ▸ h1) _ (pairWeilFinite _ _ 1 X.auxPair.b (g.out, h) X.auxPair.auxDatum).2) *ᵥ 1) i)
  rw [(_ : L _ = (_ : ℂ) • _), (_ : ∀ F, schurJet _ (.rename _ F) =
    (schurJet Y.auxPair.κ F).submatrix (e.piCongrLeft' _) (e.piCongrLeft' _)),
    submatrix_mulVec_equiv, schurJet_jetSeries_eq_smul Y.isLiftWeight] at this
  with_unfolding_all simpa [↓← apply_eq_evalForm, kernelForm, kernelValue, entrywise, ← map_schurJet
                       X.isLiftWeight, AuxPair.κ, mul_sum, mixedWeight, Y, X.one_lt_card, boxes,
    schurJet_jetSeries_eq_smul X.isLiftWeight D.host.jetScale, mul_assoc (_ ^ _), Equiv.sum_comp]
  intro; ext; apply jet_rename (Equiv.prodCongr _ 1).toEmbedding
  rw [map_schur Y.isLiftWeight.1, schur_apply_eq_prod X.isLiftWeight.1, ← e.symm.prod_comp,
    schur_apply_eq_prod Y.isLiftWeight.1]; simp; rfl
  simp_rw [pairWeilFinite_apply_apply_coe, pairWeil_apply]
  rw [show G.onHom ((_, _ * _), _) = _ by simpa using ((map_mul _ ((1, _), 1, h) _).trans
      congr(_ * $(onHom_scalarFin z⁻¹ 1))), onHom_fin, ← fst_mul_snd (_, _)]
  simp only [map_smulₛₗ, snd_mul, ← one_mk_mul_one_mk, mul_apply_eq_comp, *, omega_mem_finitePart,
    smul_smul,
    AuxPair.auxDatum, places_levelModulus, liftFn_eq_residueDatum, isSchwartzBruhat_residueDatum _
    X.apart.2, name_mem_finitePart _ _ vacElem_mem_finitePart, pairChar_apply, map_mul]
  congr 1
  -- multiplierRatio_sq for the unfolded ratio (compact rewrites it with erw, whose defeq search is
  -- very slow for the relative host)
  have hsq {n' : Type} [Fintype n'] (g : Gf D.E n') :
      ((σ : ℂ →+* ℂ) (finMultiplier g) / finMultiplier g) ^ 2 = _ :=
    multiplierRatio_sq (σ : ℂ →+* ℂ) g
  rw [multiplierRatio, finMultiplier_onHom_left, map_pow, ← div_pow, hm, pow_mul, hsq, detFin]
  try rw [map_inv _ (1, _)]
  have hd : G.det (s := 1) (1, (Quotient.out g)⁻¹) = (G.det (s := 1) (1, Quotient.out g))⁻¹ := by
    rw [← map_inv]; congr 1 <;> simp
  simp [rankTwist, *, funext_iff, mul_pow, field]
  congr with; simp [univ_eq_empty, residueDatum, AuxPair.resDetDatum, apply_ite σ]⟩

set_option maxHeartbeats 16000000 in
/-- For σ in Aut(ℂ/K) and fixed n, one c serves all pairs (ν, z) with |n| = 2z ≥ 4: untwisted,
log|σ(‖Ξ‖²)| = c + r + ∑_τ (log λ_τ! − λ_τ log(Ω/g)), λ_τ = c_τ − z, with r ≥ −4f, and r ≤
4f if all λ_τ = 0. -/
lemma KData.Pair.log_norm_map_norm_sq_trivialLift {P : KParams} (D : KData P)
    (hFr : D.host.HasFrames P.Cfr P.Qfr) n [Fintype n] (σ : ℂ ≃ₐ[QuadField P.d] ℂ) :
    ∃ c, ∀ (p : D.Pair) (H : p.HasLiftRank n), ∃ r : ℝ, -(4 * D.f) ≤ r ∧ (p.IsFlat n →
  r ≤ 4 * D.f) ∧ log ‖σ (‖trivialLift H .one‖ ^ 2)‖ = c + r + ∑ τ, D.jetSize (p.c τ - p.z) := by
  choose t c z _ _ J using D.map_trivialLift hFr n (D.levelPlaces .one) ⟨nofun⟩
  constructor; intro p H
  set X := lValueData H .one with hX
  choose ν hν hb using X.hasWeight.exists_conj (σ := σ) (D.host.placePerm_spec σ)
  let Y := LValueData.mk X.1 _ ν _ hν X.6 (by clear * -; simp_all [X.7])
  obtain ⟨C, h⟩ := Y.inner_trivialLift_self_eq_L H.1.symm H.2
  set ℓ := ν⁻¹.L ..
  have : ℓ ≠ 0 ∧ _ :=
    abs_log_norm_eulerProd_le hν.inv.isHeckeOfType.norm_heckeCoeff_le le_rfl (mod_cast H.2)
  simp [finrank_eq_two_mul_card_infinitePlace, abs_le, -Set.Sum.elim_range] at this C
  use log (Fintype.card (WeylIndex n Y.auxPair.κ)) +
    log ‖ℓ‖, by grw [← log_natCast_nonneg]; linarith!,
    fun d ↦ by grw [Fintype.card_le_one_iff.2 fun _ _ ↦ linearIndependent_nablaBasis
    (R := ℂ).injective (by simp [nablaBasis_eq_one, Y, X, d])]; simp; linarith!
  have hpi : ‖star (D.piG : ℂ)‖ ^ 2 = D.gProd := D.norm_map_star_piG_sq (RingEquiv.refl ℂ)
  erw [trivialLift]
  rw [← hX, mul_pow, ← mul_assoc, mul_smul, norm_smul, norm_mul, norm_pow (star _), Complex.ofReal_mul,
    mul_pow]
  erw [← inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ((D.host.jetScale ^ ∑ τ, (p.c τ - p.z)) • X.trivialLift)]
  rw [← Complex.ofReal_pow, mul_pow, pow_right_comm, hpi, map_mul]
  erw [LevelPlaces.map_inner_self_eq σ _ (J σ hν Y.7 rfl H.1 rfl hb) (J {(starRingAut * σ.toRingEquiv *
    starRingAut :) with commutes' x := by simpa using congr(star $(σ.4 (star x)))} hν _ rfl
    H.1 congr(.mulLeft (.mk $(by ext; simp [← map_star_complex, D.host.placePerm_spec])))
    (by simp [← Circle.coe_inv_eq_conj, ← hb · ·])) (by simp [multiplierRatio, div_mul_div_comm,
    finMultiplier_ne_zero, ← map_finMultiplier_mul_conj σ])]
  rw [h]
  try rw [prod_coe_sort]
  try rw [hookNumber_eq_prod_factorial]
  try rw [← Equiv.prod_comp (D.host.placePerm σ)]
  have hq1 : ∀ a, (-1 : ℂ) + (((D.levelPlaces TameChar.one).chosenPlace a).q : ℂ) ≠ 0 := fun a h ↦ by
    have h1 := ((D.levelPlaces TameChar.one).chosenPlace a).one_lt_q
    have h2 : (((D.levelPlaces TameChar.one).chosenPlace a).q : ℂ) = 1 := by linear_combination h
    exact h1.ne' (by exact_mod_cast h2)
  have hq0 : ∏ x, (((D.levelPlaces TameChar.one).twistPlace x).q : ℝ) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun x _ ↦ by
      exact_mod_cast (zero_lt_one.trans ((D.levelPlaces TameChar.one).twistPlace x).one_lt_q).ne'
  simp +instances [jetSize, log_mul, log_div, log_prod, *, X, Y, D.bigOmega_host,
    (by rw [← D.bigOmega_host]; exact D.host.bigOmega_pos : 0 < D.bigOmega), D.gProd_pos, D.gProd_pos.ne',
    fun x ↦ ((D.levelPlaces TameChar.one).chosenPlace x).isPrime.ne_top,
    fun x ↦ ((D.levelPlaces TameChar.one).twistPlace x).isPrime.ne_top,
    fun x ↦ ((D.levelPlaces TameChar.one).chosenPlace x).ne_bot,
    fun x ↦ ((D.levelPlaces TameChar.one).twistPlace x).ne_bot, NeZero.pos, log_sqrt,
    le_of_lt, prod_ne_zero_iff, ne_of_gt, ← sum_mul, -Fintype.card_pi, -H, ← sub_eq_iff_eq_add,
    twist_one_spec]
  ring; rfl
