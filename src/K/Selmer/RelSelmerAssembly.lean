import K.Selmer.RelRibetElement
import K.Selmer.RelShaWeightAll
import K.Data.RelWeil

/-!
# Uniform Selmer integer for the relative host

The positive-weight estimates and the class number are combined by
`RelSha.exists_common_integer_of_positive_weights`. Only the elementary
logarithmic budget and the host's primitive root remain to be supplied.
-/

noncomputable section

open NumberField Finset IsDiscreteValuationRing

namespace RealQuadraticHecke

namespace RelSha

/-- The sum of the positive-weight budgets, including the class-number
contribution, fits inside the budget of the relative Selmer bound. -/
theorem commonBudget_le (E : Type) [Field E] [NumberField E] (t : ℕ)
    (ht : 0 < t) :
    4 * Module.finrank ℚ E + Real.log |(discr E : ℝ)| +
      ∑ e ∈ Ioo 0 t, weightBudget E e ≤
    1000 * Module.finrank ℚ E * t ^ 2 *
      (1 + Real.log (4 * Module.finrank ℚ E * (t + 1)) +
        Real.log (2 * |(discr E : ℝ)|)) := by
  let d : ℝ := Module.finrank ℚ E
  let T : ℝ := t
  let Δ : ℝ := |(discr E : ℝ)|
  let L : ℝ := 1 + Real.log (4 * d * (T + 1)) + Real.log (2 * Δ)
  have hd : 1 ≤ d := by
    change (1 : ℝ) ≤ (Module.finrank ℚ E : ℝ)
    exact_mod_cast (show 1 ≤ Module.finrank ℚ E from Module.finrank_pos)
  have hT : 1 ≤ T := by
    change (1 : ℝ) ≤ (t : ℝ)
    exact_mod_cast (show 1 ≤ t from ht)
  have hΔ : 1 ≤ Δ := by
    dsimp [Δ]
    rw [← Int.cast_abs]
    exact Int.cast_one_le_of_pos (abs_pos.mpr (discr_ne_zero E))
  have hd0 : 0 ≤ d := by linarith
  have hdpos : 0 < d := by linarith
  have hT0 : 0 ≤ T := by linarith
  have hΔ0 : 0 < Δ := by linarith
  have hlog₁ : 0 ≤ Real.log (4 * d * (T + 1)) := by
    apply Real.log_nonneg
    have h : 1 ≤ d * (T + 1) :=
      one_le_mul_of_one_le_of_one_le hd (by linarith)
    linarith
  have hlog₂ : 0 ≤ Real.log (2 * Δ) := Real.log_nonneg (by linarith)
  have hL : 1 ≤ L := by dsimp [L]; linarith
  have hL0 : 0 ≤ L := by linarith
  have hlogΔ : Real.log Δ ≤ L := by
    have h := Real.log_le_log hΔ0 (show Δ ≤ 2 * Δ by linarith)
    dsimp [L]
    linarith
  have hterm (e : ℕ) (he : e ∈ Ioo 0 t) :
      weightBudget E e ≤ 100 * d * T * L := by
    have he' := (mem_Ioo.mp he).2
    have heT : (e : ℝ) + 1 ≤ T := by
      have h : e + 1 ≤ t := by omega
      change (e : ℝ) + 1 ≤ (t : ℝ)
      exact_mod_cast h
    have harg : 4 * d * ((e : ℝ) + 2) ≤ 4 * d * (T + 1) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    have hlog := Real.log_le_log
      (show 0 < 4 * d * ((e : ℝ) + 2) by positivity) harg
    change 100 * d * ((e : ℝ) + 1) *
      (1 + Real.log (4 * d * ((e : ℝ) + 2)) + Real.log (2 * Δ)) ≤ _
    calc
      _ ≤ 100 * d * ((e : ℝ) + 1) * L := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        dsimp [L]
        linarith
      _ ≤ 100 * d * T * L := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left heT (by positivity)) hL0
  have hcard : ((Ioo 0 t).card : ℝ) ≤ T := by
    have hsub : Ioo 0 t ⊆ range t := by
      intro e he
      exact mem_range.mpr (mem_Ioo.mp he).2
    have h := card_le_card hsub
    rw [card_range] at h
    change ((Ioo 0 t).card : ℝ) ≤ (t : ℝ)
    exact_mod_cast h
  have hsum : (∑ e ∈ Ioo 0 t, weightBudget E e) ≤ 100 * d * T ^ 2 * L := by
    calc
      _ ≤ ∑ _e ∈ Ioo 0 t, (100 * d * T * L) := sum_le_sum hterm
      _ = ((Ioo 0 t).card : ℝ) * (100 * d * T * L) := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ T * (100 * d * T * L) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by ring
  have hT2 : 1 ≤ T ^ 2 := by nlinarith [sq_nonneg (T - 1)]
  have hTL : 1 ≤ T ^ 2 * L := by
    exact one_le_mul_of_one_le_of_one_le hT2 hL
  have hdT : 1 ≤ d * T ^ 2 := one_le_mul_of_one_le_of_one_le hd hT2
  have hdB : d ≤ d * T ^ 2 * L := by
    rw [mul_assoc]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hTL hd0
  have hLB : L ≤ d * T ^ 2 * L := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hdT hL0
  have hB0 : 0 ≤ d * T ^ 2 * L := by positivity
  change 4 * d + Real.log Δ + (∑ e ∈ Ioo 0 t, weightBudget E e) ≤
    1000 * d * T ^ 2 * L
  nlinarith only [hsum, hlogΔ, hdB, hLB, hB0]

end RelSha

/-- The uniform integer of the relative Selmer bound, simultaneously for all
coefficient primes, coefficient rings, weights below `t`, and depths. The
case of the prime 2 uses the explicit hypothesis `RelSha.DyadicFittingInput`. -/
theorem KData.selmerBound_all (h2 : RelSha.DyadicFittingInput) :
    ∀ (P : KParams) (D : KData P), D.SelmerBound := by
  intro P D
  have h5040 : ∃ ζ : D.E, IsPrimitiveRoot ζ 5040 :=
    D.host.instStablyUnram.exists_primitive_root
  obtain ⟨X, hX0, hXlog, hXlen⟩ :=
    RelSha.exists_common_integer_of_positive_weights D.E D.t
      (RelSha.weightBudget D.E) (fun e he ↦ by
        have he1 : 1 ≤ e := (mem_Ioo.mp he).1
        obtain ⟨A, hA0, hAlog, hA⟩ := RelSha.exists_weightBound D.E h2 h5040 e he1
        exact ⟨A, hA0, hAlog, hA⟩)
  refine ⟨X, hX0, hXlog.trans (RelSha.commonBudget_le D.E D.t D.t_odd.pos), ?_⟩
  intro l _ O _ _ _ e he n
  exact hXlen l O e he n

end RealQuadraticHecke
