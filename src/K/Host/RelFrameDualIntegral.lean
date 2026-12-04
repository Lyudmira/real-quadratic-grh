import K.Host.RelFrameCompleteIntegral

noncomputable section
open Algebra NumberField FractionalIdeal nonZeroDivisors

namespace RealQuadraticHecke.Host

variable (M : Type) [Field M] [NumberField M]

/-- Multiplication by an element of the different clears the integral trace-dual basis. -/
lemma traceDual_integral_mul (g : 𝓞 M) (hg : g ∈ differentIdeal ℤ (𝓞 M))
    (i : Module.Free.ChooseBasisIndex ℤ (𝓞 M)) :
    IsIntegral ℤ ((g : M) * (integralBasis M).traceDual i) := by
  classical
  let D : FractionalIdeal (𝓞 M)⁰ M := ↑(differentIdeal ℤ (𝓞 M))
  let B := FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 M)⁰ M)
  have hD : D = B⁻¹ := coeIdeal_differentIdeal ℤ ℚ M (𝓞 M)
  have hg' : (g : M) ∈ D := by
    exact FractionalIdeal.mem_coeIdeal_of_mem _ hg
  have hb : (integralBasis M).traceDual i ∈ B := by
    change (integralBasis M).traceDual i ∈ (B : Submodule (𝓞 M) M)
    rw [show (B : Submodule (𝓞 M) M) = Submodule.traceDual ℤ ℚ 1 from FractionalIdeal.coe_dual_one ℤ ℚ M (𝓞 M)]
    have he := Submodule.traceDual_span_of_basis ℤ (1 : Submodule (𝓞 M) M) (integralBasis M)
      (by ext x; change x ∈ (1 : Submodule (𝓞 M) M) ↔ _; rw [Submodule.one_eq_range]; exact (mem_span_integralBasis M).symm)
    change (integralBasis M).traceDual i ∈ (Submodule.traceDual ℤ ℚ (1 : Submodule (𝓞 M) M)).restrictScalars ℤ
    rw [he]
    exact Submodule.subset_span ⟨i,rfl⟩
  have h := FractionalIdeal.mul_mem_mul hg' hb
  have hB : B ≠ 0 := FractionalIdeal.dual_ne_zero _ _ one_ne_zero
  rw [hD, inv_mul_cancel₀ hB] at h
  obtain ⟨x,hx⟩ := (FractionalIdeal.mem_one_iff _).mp h
  rw [← hx]
  exact x.2

end RealQuadraticHecke.Host
