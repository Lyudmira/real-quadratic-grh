import K.Curve.RelPeriod

/-!
# Period identities of the host (port of the host-dependent rest of compact
`New/Curve/TightFrameExists.lean`)

The trace pairing (`CMHost.coe_trace_eq_sum`, `KHost.herm_mem_quadInt`) and the frame interface
`KHost.HasFrames` are in `K/Curve/RelPeriod.lean`. This file has the prime-adic period identities of
readable §5.6 (5.21)–(5.23) and §10.3 (10.8)–(10.11):
* `KHost.galois_γ_dvd`, `KHost.associated_galois_γ`: `σ(γ) ~ γ` for `σ ∈ Gal(E/K)` — the relative
  different `𝔇_{E/K} = (γ)` is Galois-stable (the trace is Galois-invariant). Compact uses instead
  that `σ(P'(ζ)) = P'(σζ)` generates the same different (`Parameters.valuation_map_relDifferentGen`);
* `KHost.adeleExtension_α` (compact `Parameters.adeleExtension_alpha`): the component of `α` along
  `φ : E → ℂ_p` is `φ(γ)⁻¹` if the place of `φ` divides the half selector `c_N`, else `1`;
* `KHost.norm_adeleExtension_α_eq`: the `f` prime-adic factors of `χ_fin(α)` (Fact B.7) have equal
  norms — the valuations of `α` are `Gal(E/K)`-invariant, since `c_N ∈ K` and `(γ)` is invariant
  (readable (10.11): "the invariance of the valuations of `α_N` makes the `f` prime-adic factors of
  (10.9) equal in absolute value");
* `KHost.norm_iota_periodFactor`, `KHost.norm_periodFactor_mul_conj_le_one`,
  `KHost.norm_iota_periodFactor_eq_one` (compact names). The last has the hypothesis `p ∤ N₀ A`
  (`γ` divides an integer supported on `N₀ A`, field `KHost.γ_dvd`) in place of compact's `p ∤ N₁`.

Compact `Parameters.isTightFrame_zeta_pow` and `Parameters.exists_isTightFrame` have no counterpart
here: for the relative host the powers of `ζ` are no tight frame, and the frames come from the
interface `KHost.HasFrames` (readable §10.1–10.2). Compact
`Parameters.exists_cyclotomic_different_factor` is generic.
-/
noncomputable section

open NumberField ComplexConjugate IsDedekindDomain
open scoped nonZeroDivisors

namespace RealQuadraticHecke

namespace KHost

variable {P : KParams} {S c A : ℕ} [NeZero A] (H : KHost P S c A)

omit [NeZero A] in
lemma coe_galK_smul (g : H.E ≃ₐ[QuadField P.d] H.E) (y : 𝓞 H.E) :
    ((g • y : 𝓞 H.E) : H.E) = g (y : H.E) := rfl

/-- The images of `γ` under `Gal(E/K)` divide `γ`: the relative different is Galois-stable. -/
lemma galois_γ_dvd (g : H.E ≃ₐ[QuadField P.d] H.E) : g • H.γ ∣ H.γ := by
  set K := QuadField P.d
  have hγ0 : (H.γ : H.E) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 H.γ_ne_zero
  have hgγ0 : g • H.γ ≠ 0 := by
    intro h
    have h' : ((g • H.γ : 𝓞 H.E) : H.E) = 0 := by rw [h]; rfl
    rw [coe_galK_smul, map_eq_zero] at h'
    exact hγ0 h'
  have hI : Ideal.span {g • H.γ} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact hgγ0
  have hI' : Ideal.span {H.γ} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact H.γ_ne_zero
  have hle := (differentialIdeal_le_iff (A := 𝓞 K) (K := K) (L := H.E) hI').1
    (le_of_eq H.differentK_eq)
  have key : differentIdeal (𝓞 K) (𝓞 H.E) ≤ Ideal.span {g • H.γ} := by
    rw [differentialIdeal_le_iff (A := 𝓞 K) (K := K) (L := H.E) hI]
    rintro _ ⟨z, hz, rfl⟩
    have hz' : z ∈ (((Ideal.span {g • H.γ} : Ideal (𝓞 H.E)) :
        FractionalIdeal (𝓞 H.E)⁰ H.E)⁻¹ : FractionalIdeal (𝓞 H.E)⁰ H.E) := hz
    clear hz
    rw [FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_inv,
      FractionalIdeal.mem_spanSingleton] at hz'
    have hz := hz'
    obtain ⟨b, rfl⟩ := hz
    have hmem : g.symm (b • ((g • H.γ : 𝓞 H.E) : H.E)⁻¹) ∈ (((Ideal.span {H.γ} : Ideal (𝓞 H.E)) :
        FractionalIdeal (𝓞 H.E)⁰ H.E)⁻¹ : FractionalIdeal (𝓞 H.E)⁰ H.E) := by
      rw [FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_inv,
        FractionalIdeal.mem_spanSingleton]
      refine ⟨g⁻¹ • b, ?_⟩
      change ((g⁻¹ • b : 𝓞 H.E) : H.E) * (H.γ : H.E)⁻¹ =
        g.symm ((b : H.E) * (((g • H.γ : 𝓞 H.E) : H.E))⁻¹)
      rw [coe_galK_smul, coe_galK_smul, map_mul, map_inv₀, AlgEquiv.symm_apply_apply]
      rfl
    have htr := hle (Submodule.mem_map_of_mem (p := Submodule.restrictScalars (𝓞 K)
      (((((Ideal.span {H.γ} : Ideal (𝓞 H.E)) : FractionalIdeal (𝓞 H.E)⁰ H.E)⁻¹ :
        FractionalIdeal (𝓞 H.E)⁰ H.E) : Submodule (𝓞 H.E) H.E)))
      (f := (Algebra.trace K H.E).restrictScalars (𝓞 K)) hmem)
    simpa [Algebra.trace_eq_of_algEquiv] using htr
  rw [H.differentK_eq, Ideal.span_singleton_le_span_singleton] at key
  exact key

/-- `γ` and its images under `Gal(E/K)` are associated: the relative different is Galois-stable
(readable (5.21), (10.8)). -/
lemma associated_galois_γ (g : H.E ≃ₐ[QuadField P.d] H.E) : Associated (g • H.γ) H.γ := by
  refine associated_of_dvd_dvd (H.galois_γ_dvd g) ?_
  have h := map_dvd (MulSemiringAction.toRingHom _ (𝓞 H.E) g) (H.galois_γ_dvd g⁻¹)
  simpa [MulSemiringAction.toRingHom_apply, smul_inv_smul] using h

variable {p : ℕ} [Fact p.Prime]

omit [NeZero A] in
/-- Units of `𝓞_E` have norm one under every embedding into `ℂ_p`. -/
lemma norm_map_of_isUnit (φ : H.E →+* ℂ_[p]) {u : 𝓞 H.E} (hu : IsUnit u) :
    ‖φ (u : H.E)‖ = 1 := by
  set ψ : 𝓞 H.E →+* ℂ_[p] := φ.comp (algebraMap (𝓞 H.E) H.E)
  have hψ : ∀ x : 𝓞 H.E, ψ x = φ (x : H.E) := fun _ ↦ rfl
  obtain ⟨v, rfl⟩ := hu
  have h1 : ‖ψ v‖ ≤ 1 := norm_ringOfIntegers_le φ _
  have h2 : ‖ψ ↑v⁻¹‖ ≤ 1 := norm_ringOfIntegers_le φ _
  have h3 : ‖ψ v‖ * ‖ψ ↑v⁻¹‖ = 1 := by
    rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
  rw [← hψ]
  exact le_antisymm h1 (by nlinarith [norm_nonneg (ψ v), norm_nonneg (ψ ↑v⁻¹)])

omit [NeZero A] in
lemma norm_map_eq_of_associated (φ : H.E →+* ℂ_[p]) {a b : 𝓞 H.E} (h : Associated a b) :
    ‖φ (a : H.E)‖ = ‖φ (b : H.E)‖ := by
  obtain ⟨u, rfl⟩ := h
  set ψ : 𝓞 H.E →+* ℂ_[p] := φ.comp (algebraMap (𝓞 H.E) H.E)
  change ‖ψ a‖ = ‖ψ (a * u)‖
  rw [map_mul, norm_mul, (show ‖ψ u‖ = 1 from H.norm_map_of_isUnit φ u.isUnit), mul_one]

/-- For `φ : E → ℂ_p`, the component of the idele `α` at the place induced by `φ`, read through
`φ`, is `1/φ(γ)` if that place divides the half selector `c_N`, and `1` otherwise (compact
`Parameters.adeleExtension_alpha`, with `c₀ = (1 + √-d)/2` and `P'(ζ)`). -/
lemma adeleExtension_α (φ : H.E →+* ℂ_[p]) : adeleExtension φ H.α.1 =
    if H.cNInE ∈ (placeOfEmb φ).1 then (φ (H.γ : H.E))⁻¹ else 1 := by
  have hidem : adeleExtension φ (idem H.cNPlaces) =
      if H.cNInE ∈ (placeOfEmb φ).1 then 1 else 0 := by
    unfold adeleExtension
    rw [RingHom.comp_apply, evalAt_apply]
    split_ifs with h
    · rw [idem_of_mem (show placeOfEmb φ ∈ H.cNPlaces from h), map_one]
    · rw [idem_of_notMem (show placeOfEmb φ ∉ H.cNPlaces from h), map_zero]
  rw [H.α_val, map_add, map_mul, map_sub, map_one, adeleExtension_algebraMap, map_inv₀, hidem]
  split_ifs <;> simp

omit [NeZero A] in
lemma weightEmbedding_apply (ι : ℂ →+* ℂ_[p]) (v : H.Φ) (x : H.E) :
    weightEmbedding ι v x = ι (conj (Φ v x)) := by
  simp only [weightEmbedding, RingHom.comp_apply, starRingEnd_apply]
  rw [map_star_complex]

omit [NeZero A] in
/-- `ι ∘ conj ∘ Φ_v = (ι ∘ conj ∘ Φ_1) ∘ σ_v`. -/
lemma weightEmbedding_galOfPlace (ι : ℂ →+* ℂ_[p]) (v : H.Φ) (x : H.E) :
    weightEmbedding ι v x = weightEmbedding ι 1 (H.galOfPlace v x) := by
  rw [H.weightEmbedding_apply, H.weightEmbedding_apply, ← CMHost.phi_mul, one_mul]

omit [NeZero A] in
lemma galOfPlace_cNInE (v : H.Φ) : H.galOfPlace v (H.cNInE : H.E) = H.cNInE := by
  change H.galOfPlace v (algebraMap (QuadField P.d) H.E (H.cN : QuadField P.d)) =
    algebraMap (QuadField P.d) H.E (H.cN : QuadField P.d)
  exact AlgEquiv.commutes _ _

/-- The valuations of `α` are invariant under `Gal(E/K)`: the `p`-adic norms of the components of
`α` at the embeddings `ι ∘ Φ_v ∘ conj` do not depend on `v` (readable (10.11): the selection by
`c_N ∈ K` and the different `𝔇_{E/K} = (γ)` are invariant). -/
lemma norm_adeleExtension_α_eq (ι : ℂ →+* ℂ_[p]) (v : H.Φ) :
    ‖adeleExtension (weightEmbedding ι v) H.α.1‖ =
      ‖adeleExtension (weightEmbedding ι 1) H.α.1‖ := by
  rw [H.adeleExtension_α, H.adeleExtension_α]
  have hc : H.cNInE ∈ (placeOfEmb (weightEmbedding ι v)).1 ↔
      H.cNInE ∈ (placeOfEmb (weightEmbedding ι 1)).1 := by
    rw [mem_placeOfEmb, mem_placeOfEmb, H.weightEmbedding_galOfPlace ι v, H.galOfPlace_cNInE]
  have hγ : ‖weightEmbedding ι v (H.γ : H.E)‖ = ‖weightEmbedding ι 1 (H.γ : H.E)‖ := by
    rw [H.weightEmbedding_galOfPlace ι v, ← coe_galK_smul]
    exact H.norm_map_eq_of_associated _ (H.associated_galois_γ _)
  by_cases h1 : H.cNInE ∈ (placeOfEmb (weightEmbedding ι 1)).1
  · simp only [hc.2 h1, h1, ↓reduceIte, norm_inv, hγ]
  · have h2 : H.cNInE ∉ (placeOfEmb (weightEmbedding ι v)).1 := fun h ↦ h1 (hc.1 h)
    simp only [h1, h2, ↓reduceIte]

variable [PadicPlace p]

/-- For every ring map `ι : ℂ → ℂ_p` and every place `τ`, `|ι(s₁)|` is the inverse of the absolute
value of the component of the idele `α` along the embedding `x ↦ ι(τ(x̄))` (compact
`Parameters.norm_iota_periodFactor`; readable (10.11)). -/
lemma norm_iota_periodFactor (τ : H.Φ) :
    ‖ιₚ H.periodFactor‖ = ‖adeleExtension (weightEmbedding ιₚ τ) H.α.1‖⁻¹ := by
  set f := Fintype.card H.Φ
  have hf : f ≠ 0 := Fintype.card_ne_zero
  have hu : ‖ιₚ P.cmCurve.chowla_selberg.choose‖ = 1 :=
    P.cmCurve.chowla_selberg.choose_spec.1 p
  have hvac : ιₚ H.vacuumRoot ^ f = ιₚ ((chiFin H.α)⁻¹) := by
    rw [← map_pow, vacuumRoot]
    congr 1
    exact Complex.cpow_nat_inv_pow _ hf
  have hprod : ‖ιₚ (chiFin H.α)‖ = ‖adeleExtension (weightEmbedding ιₚ τ) H.α.1‖ ^ f := by
    rw [WeilData.norm_map_chiFin, Finset.prod_congr rfl (fun v _ ↦
      (H.norm_adeleExtension_α_eq ιₚ v).trans (H.norm_adeleExtension_α_eq ιₚ τ).symm),
      Finset.prod_const, Finset.card_univ]
  rw [← pow_left_inj₀ (norm_nonneg _) (inv_nonneg.2 (norm_nonneg _)) hf, ← norm_pow,
    periodFactor, map_div₀, div_pow, hvac, norm_div, norm_pow, hu, one_pow, div_one, map_inv₀,
    norm_inv, hprod, inv_pow]

/-- `|ι(s₁ · conj Φ_τ(y))| ≤ 1` for `y` in the half-codifferent lattice `E ∩ αÔ` (compact
`Parameters.norm_periodFactor_mul_conj_le_one`). -/
lemma norm_periodFactor_mul_conj_le_one {y : H.E} (h : finiteImage (E := H.E) id y ∈ Ô H.E)
    (τ : H.Φ) : ‖ιₚ (H.periodFactor * conj (Φ τ y))‖ ≤ 1 := by
  have h1 := norm_adeleExtension_le_one (weightEmbedding ιₚ τ) h
  rw [H.finiteImage_apply, map_mul, adeleExtension_algebraMap, norm_mul, map_units_inv,
    norm_inv] at h1
  rw [map_mul, norm_mul, H.norm_iota_periodFactor τ, ← H.weightEmbedding_apply]
  exact h1

/-- At a prime `p ∤ N₀ A` (prime to the support of `γ`), `|ι(s₁)| = 1` (compact
`Parameters.norm_iota_periodFactor_eq_one`, hypothesis `p ∤ N₁`: `P'(ζ) ∣ N₁`; here
`γ ∣ M` with `M` supported on `N₀ A`, field `KHost.γ_dvd`). -/
lemma norm_iota_periodFactor_eq_one (h : ¬p ∣ P.N₀ * A) : ‖ιₚ H.periodFactor‖ = 1 := by
  rw [H.norm_iota_periodFactor 1, H.adeleExtension_α]
  split_ifs with hc
  · set φ := weightEmbedding (ιₚ : ℂ →+* ℂ_[p]) (1 : H.Φ)
    set ψ : 𝓞 H.E →+* ℂ_[p] := φ.comp (algebraMap (𝓞 H.E) H.E)
    obtain ⟨M, -, hMp, k, hk⟩ := H.γ_dvd
    have hpM : p.Coprime M := (Nat.Prime.coprime_iff_not_dvd Fact.out).2
      (fun hd ↦ h (hMp p Fact.out hd))
    have hM1 : ‖ψ (M : 𝓞 H.E)‖ = 1 := by
      rw [map_natCast]; exact hpM.norm_natCast_eq_one _
    rw [hk, map_mul, norm_mul] at hM1
    have hk1 : ‖ψ k‖ ≤ 1 := norm_ringOfIntegers_le φ k
    have hγ1 : ‖ψ H.γ‖ ≤ 1 := norm_ringOfIntegers_le φ H.γ
    have hγ : ‖ψ H.γ‖ = 1 :=
      le_antisymm hγ1 (by nlinarith [norm_nonneg (ψ H.γ), norm_nonneg (ψ k)])
    change ‖(ψ H.γ)⁻¹‖⁻¹ = 1
    rw [norm_inv, inv_inv, hγ]
  · simp

end KHost

end RealQuadraticHecke
