import K.Host.RelFrameCycloFactor

/-! Denominator cancellation for the vectors (10.3). -/

noncomputable section

namespace RealQuadraticHecke.Host

section Ring

variable {R : Type*} [CommRing R]

/-- The quadratic coefficient and its conjugate have rational sum and product. -/
lemma cyclo_beta_identities {c c' : R} {a z e n : ℕ}
    (hcc : c + c' = 1) (hprod : c * c' = a)
    (he : a * z ^ 2 + z + 1 = n * e) :
    (c' + (a : R) * z) + (c + (a : R) * z) = 1 + 2 * (a : R) * z ∧
    (c' + (a : R) * z) * (c + (a : R) * z) = (a : R) * n * e := by
  have he' : (a : R) * (z : R) ^ 2 + z + 1 = (n : R) * e := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one] using congrArg (fun k : ℕ ↦ (k : R)) he
  constructor
  · linear_combination hcc
  · linear_combination hprod + (a : R) * z * hcc + (a : R) * he'

/-- Multiplication by a power of the unselected unit `c` clears the denominator of β.
This avoids constructing localizations at each prime. -/
lemma dvd_cyclo_beta {c c' : R} {a z e n : ℕ}
    (hcc : c + c' = 1) (hprod : c * c' = a)
    (he : a * z ^ 2 + z + 1 = n * e) (hpow : n ∣ a ^ n) :
    (n : R) ∣ c ^ n * (c' + (a : R) * z) := by
  let β := c' + (a : R) * z
  have hβ : β * (c - (-((a : R) * z))) = (a : R) * n * e := by
    rw [sub_neg_eq_add]
    exact (cyclo_beta_identities hcc hprod he).2
  have h1 : (n : R) ∣ β * (c ^ n - (-((a : R) * z)) ^ n) := by
    obtain ⟨w, hw⟩ := sub_dvd_pow_sub_pow c (-((a : R) * z)) n
    refine ⟨(a : R) * e * w, ?_⟩
    rw [hw, ← mul_assoc, hβ]
    ring
  have h2 : (n : R) ∣ β * (-((a : R) * z)) ^ n := by
    obtain ⟨k, hk⟩ := hpow
    have hk' : (a : R) ^ n = (n : R) * k := by
      simpa only [Nat.cast_pow, Nat.cast_mul] using congrArg (fun j : ℕ ↦ (j : R)) hk
    refine ⟨β * ((-1 : R) ^ n * (k : R) * (z : R) ^ n), ?_⟩
    rw [show -((a : R) * z) = (-1 : R) * a * z by ring, mul_pow, mul_pow, hk']
    ring
  have h := dvd_add h1 h2
  convert h using 1 <;> ring

/-- In the chosen different, all differences of powers have the same denominator cancellation. -/
lemma dvd_cyclo_difference {δ ω V : R} {n M : ℕ}
    (hf : δ * (ω - 1) * (M : R) = (n : R) * V) (i k : ℕ) :
    (n : R) ∣ δ * ((M : R) * (ω ^ i - ω ^ k)) := by
  obtain ⟨g, hg⟩ := (sub_one_dvd_pow_sub_one ω i).sub (sub_one_dvd_pow_sub_one ω k)
  have hg' : ω ^ i - ω ^ k = (ω - 1) * g := by linear_combination hg
  refine ⟨V * g, ?_⟩
  rw [hg']
  linear_combination g * hf

end Ring

end RealQuadraticHecke.Host
