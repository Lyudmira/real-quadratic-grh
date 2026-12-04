import K.Host.RelFrameCycloLocal

/-! The full geometric-sum calculation for a prime block of (10.3). -/

noncomputable section

open Finset ComplexConjugate

namespace RealQuadraticHecke.Host

lemma root_gram_split {p r : ℕ} (x y : ℂ) :
    (∑ j : Fin r, x ^ j.val * conj (y ^ j.val)) *
      (∑ i : Fin p, (x ^ r) ^ i.val * conj ((y ^ r) ^ i.val)) =
      ∑ j : Fin (p * r), x ^ j.val * conj (y ^ j.val) := by
  classical
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type (fun ji : Fin r × Fin p ↦
    (x ^ ji.1.val * conj (y ^ ji.1.val)) * ((x ^ r) ^ ji.2.val * conj ((y ^ r) ^ ji.2.val)))]
  refine Fintype.sum_equiv ((Equiv.prodComm (Fin r) (Fin p)).trans finProdFinEquiv) _ _ ?_
  rintro ⟨j, i⟩
  change _ = x ^ (j.val + r * i.val) * conj (y ^ (j.val + r * i.val))
  rw [pow_add, pow_add, pow_mul, pow_mul, map_mul]
  ring

lemma primitive_root_sum_zero {p : ℕ} {x : ℂ} (hp : p.Prime) (hx : IsPrimitiveRoot x p) :
    ∑ i : Fin p, x ^ i.val = 0 := by
  rw [Fin.sum_univ_eq_sum_range]
  exact hx.geom_sum_eq_zero hp.one_lt

/-- The sum of the prime block is `n(1+t+s+2pts)` on the diagonal and zero off it. -/
lemma cyclo_block_gram {p r : ℕ} [NeZero p] {x y : ℂ}
    (hp : p.Prime) (hr : r ≠ 0) (hx : IsPrimitiveRoot x (p * r))
    (hy : IsPrimitiveRoot y (p * r)) (t s : ℂ) :
    ∑ j : Fin r, ∑ k : Fin p, ∑ i : Fin p,
      (x ^ j.val * ((if k = 0 then (x ^ r) ^ i.val else 0) +
        t * ((x ^ r) ^ i.val - (x ^ r) ^ k.val))) *
      (conj (y ^ j.val) * ((if k = 0 then conj ((y ^ r) ^ i.val) else 0) +
        s * (conj ((y ^ r) ^ i.val) - conj ((y ^ r) ^ k.val)))) =
      (1 + t + s + 2 * (p : ℂ) * t * s) *
        (if x = y then ((p * r : ℕ) : ℂ) else 0) := by
  classical
  have hn : p * r ≠ 0 := Nat.mul_ne_zero hp.ne_zero hr
  have hx' : IsPrimitiveRoot (x ^ r) p := hx.pow (Nat.pos_of_ne_zero hn) (Nat.mul_comm _ _)
  have hy' : IsPrimitiveRoot (y ^ r) p := hy.pow (Nat.pos_of_ne_zero hn) (Nat.mul_comm _ _)
  have hsy : ∑ i : Fin p, conj ((y ^ r) ^ i.val) = 0 := by
    rw [← map_sum, primitive_root_sum_zero hp hy', map_zero]
  calc
    _ = ∑ j : Fin r, (x ^ j.val * conj (y ^ j.val)) * (∑ k : Fin p, ∑ i : Fin p,
        ((if k = 0 then (x ^ r) ^ i.val else 0) + t * ((x ^ r) ^ i.val - (x ^ r) ^ k.val)) *
        ((if k = 0 then conj ((y ^ r) ^ i.val) else 0) +
          s * (conj ((y ^ r) ^ i.val) - conj ((y ^ r) ^ k.val)))) := by
      apply sum_congr rfl; intro j _
      simp only [mul_sum]
      apply sum_congr rfl; intro k _
      apply sum_congr rfl; intro i _
      ring
    _ = (1 + t + s + 2 * (p : ℂ) * t * s) *
        ((∑ j : Fin r, x ^ j.val * conj (y ^ j.val)) *
          (∑ i : Fin p, (x ^ r) ^ i.val * conj ((y ^ r) ^ i.val))) := by
      rw [cyclo_inner_gram _ _ (primitive_root_sum_zero hp hx') hsy]
      rw [← sum_mul]
      ring
    _ = _ := by rw [root_gram_split, root_gram hn hx hy]

end RealQuadraticHecke.Host
