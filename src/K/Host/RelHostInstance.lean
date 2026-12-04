import K.Host.RelHostAssembly

/-! Construction of the level host from the fixed field. -/

noncomputable section

open NumberField IntermediateField Polynomial

namespace RealQuadraticHecke.KFixedField

variable {P : KParams} (X : KFixedField P)
variable {S c : ℕ} {aux : Finset ℕ} [NeZero (∏ q ∈ aux, q)]

local notation "AA" => ∏ q ∈ aux, q
local notation "nA" => P.nNew S c AA

/-- A simultaneous choice of designated Frobenius components and partners. -/
lemma exists_hostFrob (hA : P.AuxAdmissible aux) :
    ∃ f : ℕ → P.G₀, (∀ p, ∃ τ : P.G₀, f p = τ * P.frob₀ p * τ⁻¹) ∧
      ∀ p : ℕ, p.Prime → chiK P.d p ≠ 1 → ¬p ∣ P.N₀ * AA →
        ∃ w : FinPlace (X.Eint nA), (p : 𝓞 (X.Eint nA)) ∈ w.1 ∧
          ∀ j : ℕ, (Odd j ∨ p = P.d) → ∃ ρ : X.Eint nA ≃ₐ[QuadField P.d] X.Eint nA,
            (∀ x : 𝓞 (X.Eint nA), ρ • star x - x ^ p ^ j ∈ w.1) ∧
            X.galEquiv hA ρ = P.cM S c AA * (P.frobC S c AA p, f p) ^ j := by
  classical
  have h (p : ℕ) : ∃ a : P.G₀, (∃ τ : P.G₀, a = τ * P.frob₀ p * τ⁻¹) ∧
      (p.Prime → chiK P.d p ≠ 1 → ¬p ∣ P.N₀ * AA →
        ∃ w : FinPlace (X.Eint nA), (p : 𝓞 (X.Eint nA)) ∈ w.1 ∧
          ∀ j : ℕ, (Odd j ∨ p = P.d) → ∃ ρ : X.Eint nA ≃ₐ[QuadField P.d] X.Eint nA,
            (∀ x : 𝓞 (X.Eint nA), ρ • star x - x ^ p ^ j ∈ w.1) ∧
            X.galEquiv hA ρ = P.cM S c AA * (P.frobC S c AA p, a) ^ j) := by
    by_cases hp : p.Prime ∧ chiK P.d p ≠ 1 ∧ ¬p ∣ P.N₀ * AA
    · obtain ⟨w, F, hw, hF, hT⟩ := X.exists_frob_data (S := S) (c := c) hA hp.1 hp.2.1 hp.2.2
      obtain ⟨τ, hτ⟩ := X.resM_frob S c aux hp.1
        (not_dvd_nNew S c aux hp.1 hp.2.2) (not_dvd_Npr aux hp.2.2) w hw F hF
      refine ⟨(X.resM S c aux F).2, ⟨τ, congrArg Prod.snd hτ⟩, fun _ _ _ ↦ ⟨w, hw, ?_⟩⟩
      intro j hj
      obtain ⟨ρ, hρ, hρ'⟩ := hT j hj
      exact ⟨ρ, hρ, by rw [hρ', hτ]⟩
    · exact ⟨P.frob₀ p, ⟨1, by simp⟩, fun h1 h2 h3 ↦ (hp ⟨h1, h2, h3⟩).elim⟩
  exact ⟨fun p ↦ (h p).choose, fun p ↦ (h p).choose_spec.1, fun p ↦ (h p).choose_spec.2⟩

/-- The host of an admissible level, with its chosen half selector. -/
def host (hA : P.AuxAdmissible aux) : KHost P S c AA := by
  classical
  let hn := P.coprime_nNew (S := S) (c := c) hA
  let hc := P.exists_cN aux hA
  let hf := X.exists_hostFrob (S := S) (c := c) hA
  refine {
    E := X.Eint nA
    galEquiv := X.galEquiv hA
    ζ := X.ζN hA
    isPrimitiveRoot_ζ := X.isPrimitiveRoot_ζN hA
    exists_pow_eq := X.exists_pow_eq' hA
    irreducible_cyclotomic := Host.irreducible_cyclotomic_quad P.d _ (Ns_coprime_d hA)
    galEquiv_fst := X.galEquiv_fst hA
    galEquiv_snd := X.galEquiv_snd hA
    ϖ := X.ϖE
    star_ϖ := X.star_ϖE (nA_odd (S := S) (c := c) hA)
    different_eq := X.differentIdeal_eq_ϖE hn
    varpi_le := X.varpi_le'
    le_varpi := X.le_varpi'
    rootDiscr_le := X.rootDiscr_Eint_le hA
    γ := X.γE
    differentK_eq := X.differentK_eq_γE hn
    associated_star_γ := by rw [X.star_γE (nA_odd (S := S) (c := c) hA)]
    γ_dvd := ⟨nA * X.M₀, Nat.mul_pos (NeZero.pos _) X.M₀_pos, fun _ ↦ X.nA_primes, X.γE_dvd⟩
    γ_dvd_le := ⟨nA * X.M₀, Nat.mul_pos (NeZero.pos _) X.M₀_pos, X.nA_mul_M₀_le, X.γE_dvd⟩
    cN := hc.choose
    cN_add_star := hc.choose_spec.1
    cN_norm := ⟨hc.choose_spec.2.choose, hc.choose_spec.2.choose_spec.1,
      hc.choose_spec.2.choose_spec.2.1⟩
    resM := X.resM S c aux
    resM_restrictScalars := fun _ ↦ rfl
    resM_conj := X.resM_complexConj
    frob_spec := fun p hp hpN w hw F hF ↦ X.resM_frob S c aux hp
      (not_dvd_nNew S c aux hp (not_dvd_N₀_A aux hpN))
      (not_dvd_Npr aux (not_dvd_N₀_A aux hpN)) w hw F hF
    frobH := hf.choose
    frobH_conj := hf.choose_spec.1
    frobH_spec := hf.choose_spec.2 }

end RealQuadraticHecke.KFixedField
