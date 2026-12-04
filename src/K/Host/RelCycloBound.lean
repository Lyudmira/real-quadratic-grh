import K.Host.RelCycloDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Size of the balanced cyclotomic generator (readable (5.18))

For a primitive `p`-th root of unity `ω ∈ ℂ`, `4/p ≤ |1 − ω| ≤ 2`; hence if
`z ∏_{p ∣ n} (1 − ω_p) = n u` with `|u| = 1`, then `n / 2^{ω(n)} ≤ |z| ≤ n²`.
-/

noncomputable section

open Real

namespace RealQuadraticHecke

namespace Host

lemma norm_one_sub_le_two {ω : ℂ} (h : ‖ω‖ = 1) : ‖1 - ω‖ ≤ 2 := by
  calc ‖1 - ω‖ ≤ ‖(1 : ℂ)‖ + ‖ω‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_one, h]; norm_num

lemma four_div_le_norm_one_sub {ω : ℂ} {p : ℕ} (hp : p.Prime) (hω : IsPrimitiveRoot ω p) :
    4 / p ≤ ‖1 - ω‖ := by
  obtain ⟨i, hip, hcop, rfl⟩ := (Complex.isPrimitiveRoot_iff _ p hp.ne_zero).1 hω
  have hi0 : 0 < i := by
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h
      rw [Nat.coprime_zero_left] at hcop
      exact absurd hcop hp.ne_one
    · exact h
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  set t : ℝ := π * i / p with ht
  have harg : 2 * (π : ℂ) * Complex.I * ((i : ℂ) / p) = Complex.I * ((2 * t : ℝ) : ℂ) := by
    rw [ht]; push_cast; ring
  rw [norm_sub_rev, harg, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * t / 2 = t by ring]
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi0
  have hip' : (i : ℝ) + 1 ≤ p := by exact_mod_cast hip
  have ht1 : π / p ≤ t := by
    rw [ht]; gcongr; exact le_mul_of_one_le_right pi_pos.le hi1
  have hpp : 0 < π / p := div_pos pi_pos hp0
  have ht2 : t ≤ π - π / p := by
    have : π * i / p + π / p ≤ π := by
      rw [← add_div, div_le_iff₀ hp0]
      nlinarith [pi_pos]
    rw [ht]; linarith
  have hsin : 2 / p ≤ sin t := by
    by_cases h : t ≤ π / 2
    · have := mul_le_sin (by linarith [div_pos pi_pos hp0]) h
      calc 2 / (p : ℝ) = 2 / π * (π / p) := by field_simp
        _ ≤ 2 / π * t := by gcongr
        _ ≤ sin t := this
    · push_neg at h
      have := mul_le_sin (x := π - t) (by linarith) (by linarith)
      rw [sin_pi_sub] at this
      calc 2 / (p : ℝ) = 2 / π * (π / p) := by field_simp
        _ ≤ 2 / π * (π - t) := by gcongr; linarith
        _ ≤ sin t := this
  have hs0 : 0 ≤ sin t := le_trans (by positivity) hsin
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h42 : (4 : ℝ) / p = 2 * (2 / p) := by ring
  linarith

/-- The product of the prime factors of `n` is at most `n`. -/
lemma prod_primeFactors_le (n : ℕ) (hn : n ≠ 0) : ∏ p ∈ n.primeFactors, p ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)

lemma two_pow_card_primeFactors_le (n : ℕ) (hn : n ≠ 0) : 2 ^ n.primeFactors.card ≤ n := by
  calc 2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ n.primeFactors, p :=
        Finset.prod_le_prod fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ n := prod_primeFactors_le n hn

/-- **Size of the balanced generator** (readable (5.18)). -/
theorem norm_bounds_of_mul_prod {n : ℕ} (hn : n ≠ 0) {z u : ℂ} {ω : ℕ → ℂ} (hu : ‖u‖ = 1)
    (hω : ∀ p ∈ n.primeFactors, IsPrimitiveRoot (ω p) p)
    (h : z * ∏ p ∈ n.primeFactors, (1 - ω p) = n * u) :
    (n : ℝ) / 2 ^ n.primeFactors.card ≤ ‖z‖ ∧ ‖z‖ ≤ (n : ℝ) ^ 2 := by
  have hnorm := congrArg (‖·‖) h
  simp only [norm_mul, norm_prod, hu, mul_one, Complex.norm_natCast] at hnorm
  set Pr := ∏ p ∈ n.primeFactors, ‖1 - ω p‖ with hPr
  have hup : Pr ≤ 2 ^ n.primeFactors.card := by
    rw [hPr, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun p hp ↦
      norm_one_sub_le_two ((hω p hp).norm'_eq_one (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have hlow : (1 : ℝ) / n ≤ Pr := by
    have h1 : ∏ p ∈ n.primeFactors, (1 / (p : ℝ)) ≤ Pr :=
      Finset.prod_le_prod₀ (fun p hp ↦ by
          have := (Nat.prime_of_mem_primeFactors hp).pos; positivity) fun p hp ↦ by
        have hp' := Nat.prime_of_mem_primeFactors hp
        have := four_div_le_norm_one_sub hp' (hω p hp)
        have : (1 : ℝ) / p ≤ 4 / p := by gcongr; norm_num
        linarith
    have h2 : (1 : ℝ) / n ≤ ∏ p ∈ n.primeFactors, (1 / (p : ℝ)) := by
      rw [Finset.prod_div_distrib, Finset.prod_const_one]
      have hle : (∏ p ∈ n.primeFactors, (p : ℝ)) ≤ n := by
        rw [← Nat.cast_prod]; exact_mod_cast prod_primeFactors_le n hn
      have hpos : (0 : ℝ) < ∏ p ∈ n.primeFactors, (p : ℝ) :=
        Finset.prod_pos fun p hp ↦ by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
      exact one_div_le_one_div_of_le hpos hle
    linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hPrpos : 0 < Pr := lt_of_lt_of_le (by positivity) hlow
  have hz : ‖z‖ = n / Pr := by rw [eq_div_iff hPrpos.ne']; exact hnorm
  constructor
  · rw [hz]
    exact div_le_div_of_nonneg_left hn0.le hPrpos hup
  · rw [hz, div_le_iff₀ hPrpos]
    calc (n : ℝ) = n ^ 2 * (1 / n) := by field_simp
      _ ≤ n ^ 2 * Pr := by gcongr

end Host

end RealQuadraticHecke
