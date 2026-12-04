import K.Host.RelFrameFixedData

/-! Embedding orthogonality for trace-dual bases. -/

noncomputable section
open Algebra Matrix Finset

namespace RealQuadraticHecke.Host

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L] [Algebra K ℂ]

lemma traceDual_embedding_sum {I : Type} [Fintype I] (b : Module.Basis I K L)
    (σ τ : L →ₐ[K] ℂ) :
    ∑ i, σ (b i) * τ (b.traceDual i) = if σ = τ then (1 : ℂ) else 0 := by
  classical
  let A : Matrix I (L →ₐ[K] ℂ) ℂ := fun i σ ↦ σ (b i)
  let B : Matrix (L →ₐ[K] ℂ) I ℂ := fun σ i ↦ σ (b.traceDual i)
  have hAB : A * B = 1 := by
    ext i j
    change (∑ σ : L →ₐ[K] ℂ, σ (b i) * σ (b.traceDual j)) = _
    simp only [← map_mul]
    rw [← trace_eq_sum_embeddings, b.trace_mul_traceDual]
    split_ifs <;> simp_all [Matrix.one_apply]
  have hcard : Fintype.card I = Fintype.card (L →ₐ[K] ℂ) := by
    rw [AlgHom.card, Module.finrank_eq_card_basis b]
  have hBA : B * A = 1 := (Matrix.mul_eq_one_comm_of_card_eq I (L →ₐ[K] ℂ) ℂ hcard).1 hAB
  have h := congrArg (fun C : Matrix (L →ₐ[K] ℂ) (L →ₐ[K] ℂ) ℂ ↦ C τ σ) hBA
  change (B * A) τ σ = (1 : Matrix (L →ₐ[K] ℂ) (L →ₐ[K] ℂ) ℂ) τ σ at h
  rw [Matrix.mul_apply] at h
  simpa [A,B,mul_comm,eq_comm] using h

end RealQuadraticHecke.Host
