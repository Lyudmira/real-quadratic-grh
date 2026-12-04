import K.Host.RelFrameCycloIntegral

noncomputable section
open Finset NumberField

namespace RealQuadraticHecke.KFixedField

variable {P : KParams} (X : KFixedField P)
variable {S c : ℕ} {aux : Finset ℕ} [NeZero (∏ q ∈ aux, q)]
variable (hA : P.AuxAdmissible aux)

local notation "AA" => ∏ q ∈ aux, q
local notation "nA" => P.nNew S c AA
local notation "H" => X.host (S := S) (c := c) hA

/-- The selector and the quadratic coefficient can be chosen simultaneously with
the required size and coprimality properties. -/
lemma exists_cycloVector_data : ∃ a z e : ℕ,
    (H).cN * star (H).cN = a ∧
    a ≤ P.d * (P.N₀ * AA) ^ 2 ∧ z < nA ∧
    a * z ^ 2 + z + 1 = nA * e ∧ nA ∣ a ^ nA ∧
    (nA).Coprime (∑ l : (nA).primeFactors, Host.cycloScalarTerm nA a z e l (Host.framePrimeM nA l)) := by
  obtain ⟨a, ha, hdvd, hle, _⟩ := X.host_selector_spec (S := S) (c := c) hA
  have hs : ∀ p ∈ (nA).primeFactors, p ∣ a := by
    intro p hp
    exact hdvd p (Nat.prime_of_mem_primeFactors hp)
      (X.nA_primes (S := S) (c := c) (aux := aux) (Nat.prime_of_mem_primeFactors hp)
        (dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hp) _))
  have hpow : nA ∣ a ^ nA := by
    by_cases h : a = 0
    · simp [h, NeZero.ne nA]
    · apply (Nat.dvd_pow_self_iff (NeZero.ne nA) h).2
      intro p hp
      exact Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primeFactors hp, hs p hp, h⟩
  obtain ⟨z, hz, e, he⟩ := Host.exists_cycloCoeff hpow
  exact ⟨a, z, e, ha, hle, hz, he, hpow,
    Host.coprime_cycloScalar (Host.framePrimeM nA) hs Host.dvd_framePrimeM_iff⟩

end RealQuadraticHecke.KFixedField
