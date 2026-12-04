import K.Host.RelFrameFixedHalf

noncomputable section
open Finset ComplexConjugate

namespace RealQuadraticHecke.Host

variable {L : Type} [Field L] {I J A : Type} [Fintype I] [Fintype J] [Fintype A]

/-- Merge designated pairs in two copies of a frame, leaving the other entries
unchanged. A cross Gram equal to the identity gives an odd increment. -/
lemma merge_dual_gram (e f : I → L) (r : A → L) (v : J → L)
    (σ τ : L →+* ℂ) (Q : ℕ) (b : L) (N : ℕ)
    (hb : σ b * conj (τ b) = N)
    (h : (∑ i, σ (e i) * conj (τ (e i))) + (∑ i, σ (f i) * conj (τ (f i))) +
      (∑ i, σ (r i) * conj (τ (r i))) + (∑ i, σ (v i) * conj (τ (v i))) = if σ = τ then (Q : ℂ) else 0)
    (hc : ∑ i, (σ (e i) * conj (τ (b * f i)) + σ (b * f i) * conj (τ (e i))) = if σ = τ then 1 else 0) :
    (∑ i, σ (e i + b * f i) * conj (τ (e i + b * f i))) +
      (∑ i, σ (f i) * conj (τ (f i))) + (∑ i, σ (b * e i) * conj (τ (b * e i))) +
      (∑ i, σ (r i) * conj (τ (r i))) + (∑ i, σ (b * r i) * conj (τ (b * r i))) +
      (∑ i, σ (v i) * conj (τ (v i))) + (∑ i, σ (b * v i) * conj (τ (b * v i))) =
      if σ = τ then (1 + (1 + (N : ℂ)) * Q) else 0 := by
  classical
  have hscale {T : Type} [Fintype T] (x : T → L) :
      (∑ i, σ (b * x i) * conj (τ (b * x i))) = (N : ℂ) * ∑ i, σ (x i) * conj (τ (x i)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [map_mul]
    rw [← hb]
    ring
  have hmerge : (∑ i, σ (e i + b * f i) * conj (τ (e i + b * f i))) =
      (∑ i, σ (e i) * conj (τ (e i))) + (N : ℂ) * (∑ i, σ (f i) * conj (τ (f i))) +
      (∑ i, (σ (e i) * conj (τ (b * f i)) + σ (b * f i) * conj (τ (e i)))) := by
    rw [← hscale f, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [map_add]
    ring
  rw [hmerge, hscale e, hscale r, hscale v, hc]
  split_ifs at h ⊢ <;> linear_combination (1 + (N : ℂ)) * h

end RealQuadraticHecke.Host
