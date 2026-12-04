import K.Host.RelFrameCompletionTools
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-! Rational orthogonal coordinates for the completion of fixed frames. -/

noncomputable section
open Algebra Finset ComplexConjugate

namespace RealQuadraticHecke.Host

variable {L : Type} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]

/-- A rational basis whose complex embedding matrix is tight with positive rational
weights. Conjugation is required to commute with every embedding. -/
lemma exists_weighted_basis (c : L ≃ₐ[ℚ] L)
    (hc : ∀ (σ : L →ₐ[ℚ] ℂ) x, σ (c x) = conj (σ x)) :
    ∃ (b : Module.Basis (Fin (Module.finrank ℚ L)) ℚ L)
      (w : Fin (Module.finrank ℚ L) → ℚ), (∀ i, 0 < w i) ∧
      ∀ σ τ : L →ₐ[ℚ] ℂ,
        ∑ i, (w i : ℂ) * σ (b i) * conj (τ (b i)) = if σ = τ then 1 else 0 := by
  classical
  let B : LinearMap.BilinForm ℚ L := (traceForm ℚ L).compRight c.toLinearMap
  have hB (x y : L) : B x y = trace ℚ L (x * c y) := rfl
  have hs : LinearMap.IsSymm B := by
    constructor
    intro x y
    change B x y = B y x
    apply (algebraMap ℚ ℂ).injective
    rw [hB,hB,trace_eq_sum_embeddings,trace_eq_sum_embeddings]
    have h : (∑ σ : L →ₐ[ℚ] ℂ, σ (x * c y)) = conj (∑ σ : L →ₐ[ℚ] ℂ, σ (y * c x)) := by
      rw [map_sum]
      apply sum_congr rfl
      intro σ _
      simp only [map_mul,hc,Complex.conj_conj]
      ring
    rw [h,← trace_eq_sum_embeddings]
    simp
  obtain ⟨b,hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis (K := ℚ) (V := L) (B := B) hs
  let q := fun i ↦ B (b i) (b i)
  have hq (i) : 0 < q i := by
    have ht : (q i : ℂ) = ∑ σ : L →ₐ[ℚ] ℂ, σ (b i) * conj (σ (b i)) := by
      change algebraMap ℚ ℂ (trace ℚ L (b i * c (b i))) = _
      rw [trace_eq_sum_embeddings]
      apply sum_congr rfl
      intro σ _; rw [map_mul,hc]
    have hcard : 0 < Fintype.card (L →ₐ[ℚ] ℂ) := by rw [AlgHom.card]; exact Module.finrank_pos
    letI : Nonempty (L →ₐ[ℚ] ℂ) := Fintype.card_pos_iff.mp hcard
    have hreal := congrArg Complex.re ht
    simp only [Complex.ratCast_re, Complex.mul_conj, Complex.re_sum, Complex.ofReal_re] at hreal
    have hpos : 0 < ∑ σ : L →ₐ[ℚ] ℂ, Complex.normSq (σ (b i)) := by
      apply Finset.sum_pos (fun σ _ ↦ Complex.normSq_pos.mpr ((map_ne_zero σ).2 (b.ne_zero i)))
      exact univ_nonempty
    exact_mod_cast (show 0 < (q i : ℝ) by rw [hreal]; exact hpos)
  have hd : (b.traceDual : Fin (Module.finrank ℚ L) → L) = fun i ↦ (q i)⁻¹ • c (b i) := by
    rw [Module.Basis.traceDual_eq_iff]
    intro i j
    rw [traceForm_apply, smul_mul_assoc, map_smul, mul_comm (c (b i))]
    change (q i)⁻¹ * B (b j) (b i) = _
    by_cases h : j = i
    · subst j; simp [q, (hq i).ne']
    · rw [hb h, mul_zero, if_neg h]
  refine ⟨b,fun i ↦ (q i)⁻¹,fun i ↦ inv_pos.mpr (hq i),fun σ τ ↦ ?_⟩
  have h := traceDual_embedding_sum b σ τ
  rw [hd] at h
  rw [← h]
  apply sum_congr rfl
  intro i _
  simp [Algebra.smul_def,hc]
  ring

end RealQuadraticHecke.Host
