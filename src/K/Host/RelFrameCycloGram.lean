import K.Host.RelFrameAssembly

/-! Finite geometric-sum identities for the cyclotomic frames in readable (10.3).
The identities depend only on the images of the primitive root and on the common
quadratic coefficient, so they apply to partial Gram matrices in a compositum. -/

noncomputable section

open Finset ComplexConjugate NumberField

namespace RealQuadraticHecke.Host

lemma root_mul_conj {n : ℕ} {z : ℂ} (hn : n ≠ 0) (hz : IsPrimitiveRoot z n) :
    z * conj z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz.norm'_eq_one hn]
  norm_num

/-- Geometric sum on two images of a primitive root. -/
lemma root_gram {n : ℕ} {x y : ℂ} (hn : n ≠ 0)
    (hx : IsPrimitiveRoot x n) (hy : IsPrimitiveRoot y n) :
    ∑ j : Fin n, x ^ j.val * conj (y ^ j.val) = if x = y then (n : ℂ) else 0 := by
  classical
  simp only [map_pow, ← mul_pow]
  by_cases he : x = y
  · rw [if_pos he, he, root_mul_conj hn hy]
    simp
  · rw [if_neg he, Fin.sum_univ_eq_sum_range, geom_sum_eq (x := x * conj y) ?_ n]
    · simp [mul_pow, hx.pow_eq_one, ← map_pow, hy.pow_eq_one]
    · intro h
      apply he
      calc x = x * (conj y * y) := by rw [mul_comm (conj y) y, root_mul_conj hn hy, mul_one]
           _ = y := by rw [← mul_assoc, h, one_mul]

/-- An affine product summed over two zero-sum families. -/
private lemma affine_gram {p : ℕ} (a b : Fin p → ℂ)
    (ha : ∑ i, a i = 0) (hb : ∑ i, b i = 0) (u v c d : ℂ) :
    ∑ i, (u * a i + c) * (v * b i + d) =
      u * v * (∑ i, a i * b i) + (p : ℂ) * c * d := by
  calc
    _ = ∑ i, (u * v * (a i * b i) + u * d * a i + c * v * b i + c * d) := by
      apply sum_congr rfl; intro i _; ring
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum, ha, hb, mul_zero, add_zero, sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- Inner two geometric sums of (10.3). The indicator is the column `k = 0`.
The arguments `a` and `b` are the powers of the prime-order root in the two embeddings. -/
lemma cyclo_inner_gram {p : ℕ} [NeZero p] (a b : Fin p → ℂ)
    (ha : ∑ i, a i = 0) (hb : ∑ i, b i = 0) (t s : ℂ) :
    ∑ k : Fin p, ∑ i : Fin p,
      ((if k = 0 then a i else 0) + t * (a i - a k)) *
      ((if k = 0 then b i else 0) + s * (b i - b k)) =
      (1 + t + s + 2 * (p : ℂ) * t * s) * ∑ i, a i * b i := by
  classical
  let D := ∑ i, a i * b i
  have hk (k : Fin p) : ∑ i : Fin p,
      ((if k = 0 then a i else 0) + t * (a i - a k)) *
      ((if k = 0 then b i else 0) + s * (b i - b k)) =
      (if k = 0 then 1 + t + s else 0) * D + t * s * D + (p : ℂ) * t * s * (a k * b k) := by
    by_cases h : k = 0
    · simp only [if_pos h]
      calc
        _ = ∑ i, (((1 + t) * a i + -(t * a k)) * ((1 + s) * b i + -(s * b k))) := by
          apply sum_congr rfl; intro i _; ring
        _ = _ := by rw [affine_gram a b ha hb]; change _ = (1 + t + s) * D + _ + _; ring
    · simp only [if_neg h, zero_add, zero_mul]
      calc
        _ = ∑ i, ((t * a i + -(t * a k)) * (s * b i + -(s * b k))) := by
          apply sum_congr rfl; intro i _; ring
        _ = _ := by rw [affine_gram a b ha hb]; change _ = _; ring
  simp_rw [hk]
  simp only [sum_add_distrib, ← sum_mul, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, sum_ite_eq', mem_univ, if_true]
  change _ = _ * D
  ring

end RealQuadraticHecke.Host
