import K.Host.RelFrameRelativeEmb

noncomputable section
open Algebra NumberField IntermediateField Finset ComplexConjugate

namespace RealQuadraticHecke.Host

variable (d : ℕ) [PrimeSevenModEight d]
variable (M : IntermediateField ℚ ℂ) [NumberField M] [IsGalois ℚ M]

local notation "L" => fixedQuad d M
local notation "f" => AlgHom.toRingHom (inclusion (le_sup_left : M ≤ L))
local notation "k" => AlgHom.toRingHom (inclusion (le_sup_right : QuadField d ≤ L))

lemma fixed_cross_gram (hcentral : ∀ g : M ≃ₐ[ℚ] M,
    conjQ.restrictNormal M * g = g * conjQ.restrictNormal M)
    (a : QuadField d) (ha : (a : ℂ) + conj (a : ℂ) = 1)
    (σ τ : L →+* ℂ) (hσ : ∀ x : QuadField d, σ (k x) = (x : ℂ))
    (hτ : ∀ x : QuadField d, τ (k x) = (x : ℂ)) :
    ∑ i, (σ (f (integralBasis M i)) *
      conj (τ (k a * f (conjQ.restrictNormal M ((integralBasis M).traceDual i)))) +
      σ (k a * f (conjQ.restrictNormal M ((integralBasis M).traceDual i))) *
      conj (τ (f (integralBasis M i)))) = if σ = τ then 1 else 0 := by
  classical
  let s := (σ.comp f).toRatAlgHom
  let t := (τ.comp f).toRatAlgHom
  have he : s = t ↔ σ = τ := by
    constructor
    · intro h
      apply relative_restriction_injective d M hσ hτ
      exact congrArg AlgHom.toRingHom h
    · intro h; subst τ; rfl
  have hc (x : M) : σ (f (conjQ.restrictNormal M x)) = conj (σ (f x)) :=
    embedding_conj_of_central M hcentral s x
  have hc' (x : M) : τ (f (conjQ.restrictNormal M x)) = conj (τ (f x)) :=
    embedding_conj_of_central M hcentral t x
  simp only [map_mul, hσ, hτ, hc, hc', Complex.conj_conj, sum_add_distrib]
  have h1 := traceDual_embedding_sum (integralBasis M) s t
  have h2 := traceDual_embedding_sum (integralBasis M) t s
  change (∑ i, σ (f (integralBasis M i)) * τ (f ((integralBasis M).traceDual i))) = _ at h1
  change (∑ i, τ (f (integralBasis M i)) * σ (f ((integralBasis M).traceDual i))) = _ at h2
  have h1' : (∑ i, σ (f (integralBasis M i)) * (conj (a : ℂ) * τ (f ((integralBasis M).traceDual i)))) =
      conj (a : ℂ) * (if σ = τ then 1 else 0) := by
    have h1'' : (∑ i, σ (f (integralBasis M i)) * τ (f ((integralBasis M).traceDual i))) =
        (if σ = τ then (1 : ℂ) else 0) := by simpa only [he] using h1
    rw [← h1'']
    rw [mul_sum]
    apply sum_congr rfl; intro i _; ring
  have h2' : (∑ i, ((a : ℂ) * conj (σ (f ((integralBasis M).traceDual i)))) * conj (τ (f (integralBasis M i)))) =
      (a : ℂ) * (if σ = τ then 1 else 0) := by
    have h2'' : (∑ i, τ (f (integralBasis M i)) * σ (f ((integralBasis M).traceDual i))) =
        (if σ = τ then (1 : ℂ) else 0) := by
      by_cases h : σ = τ
      · have h' := (he.mpr h).symm
        simpa only [if_pos h, if_pos h'] using h2
      · have h' : t ≠ s := fun hh ↦ h (he.mp hh.symm)
        simpa only [if_neg h, if_neg h'] using h2
    have hh : (∑ i, conj (τ (f (integralBasis M i))) * conj (σ (f ((integralBasis M).traceDual i)))) =
        (if σ = τ then (1 : ℂ) else 0) := by
      simp only [← map_mul, ← map_sum, h2'']; split_ifs <;> simp
    rw [← hh, mul_sum]
    apply sum_congr rfl; intro i _; ring
  rw [h1',h2']
  split_ifs <;> simp_all [add_comm]

end RealQuadraticHecke.Host
