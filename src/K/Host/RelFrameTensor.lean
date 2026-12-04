import K.Host.RelFrameProduct

/-! Tensoring a fixed partial frame with either cyclotomic partial frame. -/

noncomputable section
open NumberField IntermediateField Finset ComplexConjugate

namespace RealQuadraticHecke.KFixedField

variable {P : KParams} (X : KFixedField P)
variable {S c : ℕ} {aux : Finset ℕ} [NeZero (∏ q ∈ aux, q)]
variable (hA : P.AuxAdmissible aux)

local notation "AA" => ∏ q ∈ aux, q
local notation "nA" => P.nNew S c AA
local notation "H" => X.host (S := S) (c := c) hA

lemma tensor_frame {I J : Type} [Fintype I] [Fintype J]
    (u : I → X.L) (v : J → (H).E) (Q C k : ℕ)
    (hu : ∀ i, IsIntegral ℤ ((X.γ₀ : X.L) * u i))
    (hu' : ∀ i, IsIntegral ℤ (inclusion X.K_le (QuadField.c₀ P.d : QuadField P.d) ^ k * u i))
    (hv : ∀ j, IsIntegral ℤ (((X.cycloDelta (S := S) (c := c) hA : 𝓞 (H).E) : (H).E) * v j))
    (hv' : ∀ j, IsIntegral ℤ (((H).cNInE : (H).E) ^ nA * v j))
    (hG : ∀ φ ψ : X.L →+* ℂ,
      (∀ x : QuadField P.d, φ (inclusion X.K_le x) = (x : ℂ)) →
      (∀ x : QuadField P.d, ψ (inclusion X.K_le x) = (x : ℂ)) →
      ∑ i, φ (u i) * conj (ψ (u i)) = if φ = ψ then (Q : ℂ) else 0)
    (hG' : ∀ σ τ : (H).Φ, frameGram v 1 σ τ =
      if X.cycloKey hA σ = X.cycloKey hA τ then (C : ℂ) else 0) :
    IsTightFrame (fun ij : I × J ↦ X.fixedVector hA (u ij.1) * v ij.2) 1 (Q * C) := by
  classical
  have h := isTightFrame_prod_of_keys (X.fixedKey hA) (X.cycloKey hA)
    (X.keys_injective hA) (fun i ↦ X.fixedVector hA (u i)) v 1 1 Q C
    (fun σ τ ↦ by
      simp only [frameGram, Pi.one_apply, Nat.cast_one, one_mul]
      exact hG (X.fixedKey hA σ) (X.fixedKey hA τ)
        (X.fixedKey_commutes hA σ) (X.fixedKey_commutes hA τ)) hG'
    (fun i j ↦ X.product_mem hA (hu i) (hu' i) (hv j) (hv' j))
  have hm : (fun _ : I × J ↦ (1 : ℕ)) = 1 := rfl
  simpa only [Pi.one_apply, one_mul, hm] using h

lemma tensor_root_frame {I : Type} [Fintype I] (u : I → X.L) (Q k : ℕ)
    (hu : ∀ i, IsIntegral ℤ ((X.γ₀ : X.L) * u i))
    (hu' : ∀ i, IsIntegral ℤ (inclusion X.K_le (QuadField.c₀ P.d : QuadField P.d) ^ k * u i))
    (hG : ∀ φ ψ : X.L →+* ℂ,
      (∀ x : QuadField P.d, φ (inclusion X.K_le x) = (x : ℂ)) →
      (∀ x : QuadField P.d, ψ (inclusion X.K_le x) = (x : ℂ)) →
      ∑ i, φ (u i) * conj (ψ (u i)) = if φ = ψ then (Q : ℂ) else 0) :
    IsTightFrame (fun ij : I × Fin nA ↦ X.fixedVector (S := S) (c := c) hA (u ij.1) * X.newRoot hA ^ ij.2.val) 1 (Q * nA) := by
  apply X.tensor_frame hA u _ Q nA k hu hu' _ _ hG (X.newRoot_gram hA)
  · intro j
    exact (RingOfIntegers.isIntegral_coe _).mul (X.newRoot_pow_isIntegral hA j.val)
  · intro j
    exact ((RingOfIntegers.isIntegral_coe (H).cNInE).pow nA).mul (X.newRoot_pow_isIntegral hA j.val)

end RealQuadraticHecke.KFixedField
