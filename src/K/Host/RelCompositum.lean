import K.Host.RelCyclo

/-!
# Composita of subfields of `ℂ` with coprime discriminants
-/

noncomputable section

open NumberField IntermediateField

namespace RealQuadraticHecke.Host

/-- A finite-dimensional subfield of `ℂ` is a number field. -/
lemma numberField_of_fd (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F] : NumberField F :=
  { to_finiteDimensional := inferInstance }

/-- Two finite-dimensional subfields of `ℂ` with coprime discriminants, the second one Galois, are
linearly disjoint (Mathlib `linearDisjoint_of_isGalois_isCoprime_discr`, inside the compositum). -/
lemma linearDisjoint_of_isCoprime_discr (F₁ F₂ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F₁]
    [FiniteDimensional ℚ F₂] [IsGalois ℚ F₂]
    (hc : IsCoprime (@discr F₁ _ (numberField_of_fd F₁)) (@discr F₂ _ (numberField_of_fd F₂))) :
    F₂.LinearDisjoint F₁ := by
  have := numberField_of_fd F₁
  have := numberField_of_fd F₂
  let Z : IntermediateField ℚ ℂ := F₁ ⊔ F₂
  have : NumberField Z := numberField_of_fd Z
  let A : IntermediateField ℚ Z := restrict (le_sup_right : F₂ ≤ Z)
  let B : IntermediateField ℚ Z := restrict (le_sup_left : F₁ ≤ Z)
  have : IsGalois ℚ A := IsGalois.of_algEquiv (restrictAlgEquiv (le_sup_right : F₂ ≤ Z))
  have hA : discr A = discr F₂ := (discr_eq_discr_of_algEquiv _ (restrictAlgEquiv _)).symm
  have hB : discr B = discr F₁ := (discr_eq_discr_of_algEquiv _ (restrictAlgEquiv _)).symm
  have h := linearDisjoint_of_isGalois_isCoprime_discr Z A B (by rw [hA, hB]; exact hc.symm)
  have hA' : IntermediateField.map Z.val A = F₂ := lift_restrict le_sup_right
  have hB' : IntermediateField.map Z.val B = F₁ := lift_restrict le_sup_left
  have := LinearDisjoint.map h Z.val
  rwa [hA', hB'] at this

/-- The degree of a compositum of linearly disjoint subfields. -/
lemma finrank_sup_of_isCoprime_discr (F₁ F₂ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F₁]
    [FiniteDimensional ℚ F₂] [IsGalois ℚ F₂]
    (hc : IsCoprime (@discr F₁ _ (numberField_of_fd F₁)) (@discr F₂ _ (numberField_of_fd F₂))) :
    Module.finrank ℚ ↥(F₁ ⊔ F₂) = Module.finrank ℚ F₁ * Module.finrank ℚ F₂ := by
  have h := (linearDisjoint_of_isCoprime_discr F₁ F₂ hc).finrank_sup
  rw [sup_comm, mul_comm] at h
  exact h

/-- Coprimality of discriminants from disjoint prime supports. -/
lemma isCoprime_of_prime_dvd {a b : ℤ} {m n : ℕ} (hmn : m.Coprime n)
    (ha : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a → p ∣ m) (hb : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ b → p ∣ n) :
    IsCoprime a b := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra h
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd h
  have h1 : (p : ℤ) ∣ a := (Int.natCast_dvd_natCast.2 hpg).trans (Int.gcd_dvd_left a b)
  have h2 : (p : ℤ) ∣ b := (Int.natCast_dvd_natCast.2 hpg).trans (Int.gcd_dvd_right a b)
  exact hp.not_dvd_one (Nat.Coprime.gcd_eq_one hmn ▸ Nat.dvd_gcd (ha p hp h1) (hb p hp h2))

end RealQuadraticHecke.Host
