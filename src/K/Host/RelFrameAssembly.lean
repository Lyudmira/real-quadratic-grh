import K.Host.RelFrameTools

/-!
# Tensor products and scalar assembly of the relative tight frames

The relative and cyclotomic factors give partial Gram matrices, each diagonal on its
own restriction of the embeddings. Their tensor product is diagonal on the host.
The two pairs of coprime scalars are combined in two stages, as in readable (10.6).
-/

noncomputable section

open NumberField ComplexConjugate

namespace RealQuadraticHecke

section Assembly

variable {E : Type} [Field E] [CMType E] [WeilData E]

/-- The product of partial frames is a frame if the two restrictions together distinguish
the embeddings. Membership in the half lattice is checked on the actual products. -/
lemma isTightFrame_prod_of_keys {I J U V : Type} [Fintype I] [Fintype J]
    [DecidableEq U] [DecidableEq V] (u : InfinitePlace E → U) (v : InfinitePlace E → V)
    (hinj : Function.Injective (fun σ ↦ (u σ, v σ)))
    (a : I → E) (b : J → E) (m : I → ℕ) (n : J → ℕ) (A B : ℕ)
    (ha : ∀ σ τ, frameGram a m σ τ = if u σ = u τ then (A : ℂ) else 0)
    (hb : ∀ σ τ, frameGram b n σ τ = if v σ = v τ then (B : ℂ) else 0)
    (hint : ∀ i j, finiteImage (fun x : I × J ↦ a x.1 * b x.2) (i,j) ∈ Ô E) :
    IsTightFrame (fun x : I × J ↦ a x.1 * b x.2) (fun x ↦ m x.1 * n x.2) (A * B) := by
  classical
  rw [isTightFrame_iff]
  refine ⟨fun x ↦ hint x.1 x.2, fun σ τ ↦ ?_⟩
  rw [frameGram_prod, ha, hb]
  by_cases h : σ = τ
  · subst τ; simp
  · rw [if_neg h]
    by_cases hu : u σ = u τ
    · have hv : v σ ≠ v τ := fun e ↦ h (hinj (Prod.ext hu e))
      simp [hu, hv]
    · simp [hu]

/-- Scaling all multiplicities scales the Gram scalar by the same integer. -/
lemma isTightFrame_scale {I : Type} [Fintype I] {a : I → E} {m : I → ℕ} {A : ℕ}
    (h : IsTightFrame a m A) (k : ℕ) :
    IsTightFrame a (fun i ↦ k * m i) (k * A) := by
  classical
  rw [isTightFrame_iff] at h ⊢
  refine ⟨h.1, fun σ τ ↦ ?_⟩
  rw [frameGram_mul_left, h.2]
  split <;> simp

/-- The disjoint union adds scalars and keeps each vector of either frame. -/
lemma isTightFrame_union {I J : Type} [Fintype I] [Fintype J]
    {a : I → E} {b : J → E} {m : I → ℕ} {n : J → ℕ} {A B : ℕ}
    (ha : IsTightFrame a m A) (hb : IsTightFrame b n B) :
    IsTightFrame (Sum.elim a b) (Sum.elim m n) (A + B) := by
  classical
  rw [isTightFrame_iff] at ha hb ⊢
  refine ⟨fun i ↦ ?_, fun σ τ ↦ ?_⟩
  · cases i with
    | inl i => exact ha.1 i
    | inr j => exact hb.1 j
  · rw [frameGram_sum, ha.2, hb.2]
    split <;> simp

/-- Two coprime pairs of scalars yield four product scalars. Each coefficient can be made
at least `R`. The intermediate scalars are large enough to apply the second coprime identity. -/
lemma exists_four_scalar_coefficients {a b n C R M : ℕ}
    (hab : a.Coprime b) (hnC : n.Coprime C)
    (hM : a * b + (a + b) * (n * C + (n + C) * R) ≤ M) :
    ∃ x y z t : ℕ, R ≤ x ∧ R ≤ y ∧ R ≤ z ∧ R ≤ t ∧
      x * (a * n) + y * (a * C) + (z * (b * n) + t * (b * C)) = M := by
  obtain ⟨A, B, hA, hB, hAB⟩ := Nat.exists_mul_add_mul_eq_of_coprime hab hM
  obtain ⟨x, y, hx, hy, hxy⟩ := Nat.exists_mul_add_mul_eq_of_coprime hnC hA
  obtain ⟨z, t, hz, ht, hzt⟩ := Nat.exists_mul_add_mul_eq_of_coprime hnC hB
  refine ⟨x, y, z, t, hx, hy, hz, ht, ?_⟩
  calc
    _ = a * (n * x + C * y) + b * (n * z + C * t) := by ring
    _ = M := by rw [hxy, hzt, hAB]

end Assembly

end RealQuadraticHecke
