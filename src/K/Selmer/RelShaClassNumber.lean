import Lib.ClassField.HeckeL.EulerProduct
import Lib.General.NumberTheory.ClassNumberBound

/-!
# Logarithmic class number estimate for the relative Selmer integer

Minkowski representatives and the absolutely convergent Euler product at 2
give a bound linear in the degree and in the logarithm of the discriminant.
This avoids the degree factor on the logarithm of the discriminant in the
crude class number bound used for finite detectors.
-/

noncomputable section

open NumberField Module Ideal Finset
open scoped nonZeroDivisors

namespace RealQuadraticHecke.RelSha

/-- `log h_E ≤ 4 [E:ℚ] + log |disc E|`, by counting Minkowski representatives
with the absolutely convergent ideal series at 2. -/
theorem log_classNumber_le (E : Type) [Field E] [NumberField E] :
    Real.log (classNumber E : ℝ) ≤ 4 * finrank ℚ E + Real.log |(discr E : ℝ)| := by
  classical
  let d := finrank ℚ E
  let Δ : ℝ := |(discr E : ℝ)|
  have hΔ : 0 < Δ := abs_pos.mpr (by exact_mod_cast discr_ne_zero E)
  let B : ℝ := 2 ^ d * Real.sqrt Δ
  have hB : 0 < B := mul_pos (by positivity) (Real.sqrt_pos.2 hΔ)
  choose I hI hN using fun C : ClassGroup (𝓞 E) ↦ exists_ideal_in_class_of_norm_le C
  have hN' (C : ClassGroup (𝓞 E)) : (absNorm (I C : Ideal (𝓞 E)) : ℝ) ≤ B := by
    have hr : InfinitePlace.nrComplexPlaces E ≤ d := by
      have := InfinitePlace.card_add_two_mul_card_eq_rank E
      dsimp [d]
      omega
    have ha : (4 / Real.pi : ℝ) ^ InfinitePlace.nrComplexPlaces E ≤ (2 : ℝ) ^ d :=
      (pow_le_pow_left₀ (by positivity) (by rw [div_le_iff₀ Real.pi_pos]; linarith [Real.two_le_pi]) _).trans
        (pow_le_pow_right₀ (by norm_num) hr)
    have hb : (d.factorial : ℝ) / (d : ℝ) ^ d ≤ 1 := by
      apply div_le_one_of_le₀ _ (by positivity)
      exact_mod_cast Nat.factorial_le_pow d
    refine (hN C).trans ?_
    change (4 / Real.pi) ^ InfinitePlace.nrComplexPlaces E *
      ((d.factorial : ℝ) / (d : ℝ) ^ d * Real.sqrt Δ) ≤ B
    calc
      _ ≤ (4 / Real.pi) ^ InfinitePlace.nrComplexPlaces E * (1 * Real.sqrt Δ) := by
        gcongr
      _ ≤ B := by simp only [one_mul, B]; gcongr
  let j : ClassGroup (𝓞 E) → Ideal (𝓞 E) := fun C ↦ I C
  have hj : Function.Injective j := fun C C' h ↦ by
    have h' : I C = I C' := Subtype.ext h
    rw [← hI C, ← hI C', h']
  let f : Ideal (𝓞 E) → ℝ := fun J ↦ (J.absNorm : ℝ) ^ (-(2 : ℝ))
  have hs : Summable f := summable_absNorm_rpow (K := E) (by norm_num : (1 : ℝ) < 2)
  have hf (J : Ideal (𝓞 E)) : 0 ≤ f J := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hlower : (classNumber E : ℝ) * B ^ (-(2 : ℝ)) ≤ ∑' J, f J := calc
    _ = ∑ C : ClassGroup (𝓞 E), B ^ (-(2 : ℝ)) := by simp [classNumber]
    _ ≤ ∑ C : ClassGroup (𝓞 E), f (j C) := sum_le_sum fun C _ ↦
      Real.rpow_le_rpow_of_nonpos (by exact_mod_cast absNorm_pos_of_nonZeroDivisors (I C))
        (hN' C) (by norm_num)
    _ = ∑ J ∈ univ.image j, f J := (sum_image hj.injOn).symm
    _ ≤ _ := hs.sum_le_tsum _ fun J _ ↦ hf J
  have heuler : eulerProd (fun _ : FinPlace E ↦ 1) 2 = ((∑' J, f J : ℝ) : ℂ) := by
    have h := hasSum_eulerProd (K := E) (s := 2) (1 : Ideal (𝓞 E) →* ℂ)
      (by simp) (by norm_num)
    rw [Complex.ofReal_tsum]
    refine h.tsum_eq.symm.trans (tsum_congr fun J ↦ ?_)
    simp [f, Complex.cpow_neg]
  have hz := (abs_log_norm_eulerProd_le (K := E) (a := fun _ ↦ 1) (s := 2)
    (σ := 2) (by simp) le_rfl le_rfl).2
  rw [heuler, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg hf)] at hz
  have hupper : Real.log (∑' J, f J) ≤ 2 * (d : ℝ) := by
    have := le_abs_self (Real.log (∑' J, f J))
    simpa [d] using this.trans hz
  have hh : 0 < (classNumber E : ℝ) := by exact_mod_cast classNumber_pos E
  have h := Real.log_le_log (mul_pos hh (Real.rpow_pos_of_pos hB _)) hlower
  rw [Real.log_mul hh.ne' (Real.rpow_pos_of_pos hB _).ne', Real.log_rpow hB] at h
  have hlogB : Real.log B = (d : ℝ) * Real.log 2 + Real.log Δ / 2 := by
    change Real.log ((2 : ℝ) ^ d * Real.sqrt Δ) = _
    rw [Real.log_mul (by positivity) (Real.sqrt_pos.2 hΔ).ne', Real.log_pow,
      Real.log_sqrt hΔ.le]
  rw [hlogB] at h
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hd : (d : ℝ) * Real.log 2 ≤ d := by nlinarith [mul_nonneg (Nat.cast_nonneg d) (sub_nonneg.mpr h2)]
  change Real.log (classNumber E : ℝ) ≤ 4 * (d : ℝ) + Real.log Δ
  linarith

end RealQuadraticHecke.RelSha
