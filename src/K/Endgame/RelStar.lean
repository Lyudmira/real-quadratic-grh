import K.Data.RelMagnitudes

/-!
# Crude bounds and the relative star inequality

Ports, for the relative datum `KData`:
* compact `Data.abs_mainHeight_add_remainder_le` (`New/Endgame/ShortAndEnough.lean:74`): **Fact F3**,
  `KData.abs_mainHeight_add_remainder_le`;
* compact `star_inequality` (`New/Main.lean:121`), verbatim, as `KData.star_inequality_of_longShort`.

The compact proof of `star_inequality` uses Facts F1 (`Data.exists_family_covolumeSq_le`) and F2
(`Data.integral_forms_long`) only through the following numerical consequence, recorded here as the
proposition `KData.LongShort`: there are a dimension `D = rowDim > 0`, a length `n` with
`(1 - 4/b²) D ≤ n ≤ D` and an index bound `δ ≤ 5 D log(1 + b²) 𝓑` such that
`D (h_main − 3 L) ≤ n (h_main − m rem + L) + 2δ`, `L = log b · 𝓑`. (Given F1 for a family `y` with
`exp V`, `V = n (h_main − m rem + L)`, F2 applied to the same family gives exactly this, with
`n ≤ D` from linear independence: `LinearIndependent.fintype_card_le_finrank`.) F1 and F2 for the
actual rows of the relative host are not yet proved; `KData.LongShort` is the interface they will
fill.
-/

noncomputable section

open Real Set Finset

namespace RealQuadraticHecke

namespace KData

variable {P : KParams} (D : KData P)

/-! ### The packet weight is at most `2ν` -/

lemma w₁_nonneg (n : ℕ) : 0 ≤ P.w₁ n := Packet.packetPrimePowerWeight_nonneg _ _ _ n

lemma w₁_le {n : ℕ} (hn : 1 ≤ n) : P.w₁ n ≤ 2 * n := by
  have h := Packet.packetPrimePowerWeight_le_two_mul_log P.S₀ P.d (fun _ ↦ (1 : PUnit.{1})) hn
  have hlog : Real.log n ≤ n := Real.log_le_self (Nat.cast_nonneg n)
  exact h.trans (by linarith)

/-- `|Ask(y, σ)| ≤ a · 2|y|` (compact: `|λ(ν)| ≤ 2ν bounds the asks`). -/
lemma abs_primeSum_le (y : ℝ) (σ : D.Γ) : |D.primeSum y σ| ≤ D.a * (2 * |y|) := by
  unfold primeSum
  calc |∑ ν ∈ Finset.Icc 1 D.a, P.w₁ ν * max (y / ν - D.nominalWeight (D.T ν * σ)) 0|
      ≤ ∑ ν ∈ Finset.Icc 1 D.a, |P.w₁ ν * max (y / ν - D.nominalWeight (D.T ν * σ)) 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ν ∈ Finset.Icc 1 D.a, 2 * |y| := Finset.sum_le_sum fun ν hν ↦ by
        have hν1 : 1 ≤ ν := (Finset.mem_Icc.1 hν).1
        have hνpos : (0 : ℝ) < ν := by exact_mod_cast hν1
        have hw := D.nominalWeight_nonneg (D.T ν * σ)
        have h0 : 0 ≤ max (y / ν - D.nominalWeight (D.T ν * σ)) 0 := le_max_right _ _
        have h1 : max (y / ν - D.nominalWeight (D.T ν * σ)) 0 ≤ |y| / ν := by
          apply max_le
          · have : y / ν ≤ |y| / ν := div_le_div_of_nonneg_right (le_abs_self y) hνpos.le
            linarith
          · positivity
        rw [abs_mul, abs_of_nonneg (w₁_nonneg _), abs_of_nonneg h0]
        calc P.w₁ ν * max (y / ν - D.nominalWeight (D.T ν * σ)) 0
            ≤ (2 * ν) * (|y| / ν) := mul_le_mul (w₁_le hν1) h1 h0 (by positivity)
          _ = 2 * |y| := by field_simp
    _ = D.a * (2 * |y|) := by simp

instance hasLogUpper_primeSum {σ : D.Γ} {y l : ℝ} [h : D.HasLogUpper (D.a * (2 * y)) l] :
    D.HasLogUpper (D.primeSum y σ) l := ⟨by
  have h1 : |(D.a : ℝ) * (2 * y)| ≤ exp l := h.1
  have h2 : |(D.a : ℝ) * (2 * y)| = D.a * (2 * |y|) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_two]
  exact (D.abs_primeSum_le y σ).trans (h2 ▸ h1)⟩

/-! ### The period scale -/

lemma gProd_mem : (D.gProd : ℝ) ∈ Icc (exp D.logB ^ 20) (exp D.logB ^ 22) := by
  obtain ⟨h0l, h0u⟩ := D.g_mem 0
  obtain ⟨h1l, h1u⟩ := D.g_mem 1
  simp only [gProd, Nat.cast_mul]
  constructor
  · calc exp D.logB ^ 20 = exp D.logB ^ 10 * exp D.logB ^ 10 := by ring
      _ ≤ _ := mul_le_mul h0l h1l (by positivity) (by positivity)
  · calc _ ≤ exp D.logB ^ 11 * exp D.logB ^ 11 := mul_le_mul h0u h1u (by positivity) (by positivity)
      _ = _ := by ring

lemma log_gProd_mem : Real.log D.gProd ∈ Icc (20 * D.logB) (22 * D.logB) := by
  have h := D.gProd_mem
  have hpos : 0 < exp D.logB ^ 20 := by positivity
  have h1 := Real.log_le_log hpos h.1
  have h2 := Real.log_le_log (hpos.trans_le h.1) h.2
  rw [Real.log_pow, Real.log_exp] at h1 h2
  push_cast at h1 h2
  exact ⟨h1, h2⟩

lemma log_bigOmega : Real.log D.bigOmega = P.ℓ + Real.log (2 * π) - D.logRootDisc := by
  unfold bigOmega
  rw [Real.log_mul (exp_pos _).ne' (by positivity), Real.log_exp,
    Real.log_div (by positivity) (exp_pos _).ne', Real.log_exp]
  ring

lemma abs_log_bigOmega_div_gProd_le : |Real.log (D.bigOmega / D.gProd)| ≤ 23 * D.logB := by
  have hΩ : 0 < D.bigOmega := by unfold bigOmega; positivity
  have hg : (0 : ℝ) < D.gProd := lt_of_lt_of_le (by positivity) D.gProd_mem.1
  rw [Real.log_div hΩ.ne' hg.ne', D.log_bigOmega]
  have hpi : Real.log (2 * π) ≤ 7 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * π by positivity)
    linarith [Real.pi_le_four]
  have hpi0 : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by linarith [Real.two_le_pi])
  have hℓ : |P.ℓ| ≤ P.c := P.c_ge.2.2.2.2.2
  obtain ⟨s1, s2, s3, s4, -⟩ := D.scale
  have hc := P.c_ge.1
  have hR := D.logRootDisc_mem
  have hgl := D.log_gProd_mem
  have hlogB := Real.log_le_sub_one_of_pos D.scale_pos.2.2.2.1
  rw [abs_le] at hℓ ⊢
  obtain ⟨hR0, hR1⟩ := hR
  obtain ⟨hg0, hg1⟩ := hgl
  constructor <;> linarith

instance hasLogUpper_log_bigOmega_div_gProd :
    D.HasLogUpper (D.bigOmega / D.gProd).log (D.logB.log + 5) := ⟨by
  show |Real.log (D.bigOmega / D.gProd)| ≤ exp (Real.log D.logB + 5)
  have hB := D.scale_pos.2.2.2.1
  rw [exp_add, exp_log hB]
  have h5 : (23 : ℝ) ≤ exp 5 := by
    have h1 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
    have : exp 5 = exp 1 ^ 5 := by rw [← exp_nat_mul]; norm_num
    rw [this]
    nlinarith [pow_le_pow_left₀ (by norm_num) h1 5]
  calc _ ≤ 23 * D.logB := D.abs_log_bigOmega_div_gProd_le
    _ ≤ _ := by nlinarith⟩

/-- **Fact F3** (compact `Data.abs_mainHeight_add_remainder_le`,
`New/Endgame/ShortAndEnough.lean:74`): crude bound |h_main| + m·|rem| ≤ b² Q⁹⁹ (compact: b² x⁹⁹; here  ≤ e^c Q). -/
theorem abs_mainHeight_add_remainder_le : |D.mainHeight| + D.m * |D.remainder| ≤
    D.b ^ 2 * D.Q ^ 99 := by
  have := D.hasLogUpper_of_abs_le (P.c_ge.2.2.2.2.2 : |P.ℓ| ≤ P.c)
  simpa [mainHeight, dirCost, remainder, mainAsk, jetSize] using D.le_of_hasLogBound

/-! ### The relative star inequality -/

/-- The numerical content of Facts F1 and F2 used by the star inequality (see the module
docstring): a dimension `D > 0`, a length `(1 - 4/b²) D ≤ n ≤ D`, an index `δ ≤ 5 D log(1+b²) 𝓑`
with `D (h_main − 3L) ≤ n (h_main − m rem + L) + 2δ`. -/
def LongShort : Prop :=
  ∃ (rowDim n : ℕ) (δ : ℝ), 0 < rowDim ∧ (1 - 4 / D.b ^ 2) * rowDim ≤ n ∧ n ≤ rowDim ∧
    δ ≤ 5 * rowDim * Real.log (1 + D.b ^ 2) * D.budget ∧
    rowDim * (D.mainHeight - 3 * (D.logB * D.budget)) ≤
      n * (D.mainHeight - D.m * D.remainder + D.logB * D.budget) + 2 * δ

/-- The relative star inequality (compact `star_inequality`, `New/Main.lean:121`, verbatim after
the extraction of the family): m·rem ≤ (log b)²·𝓑. -/
theorem star_inequality_of_longShort (H : D.LongShort) :
    D.m * D.remainder ≤ D.logB ^ 2 * D.budget := by
  obtain ⟨rowDim, n, δ, hD, big, hn, index, long⟩ := H
  have d0 : (0 : ℝ) < rowDim := mod_cast hD
  have hn' : (n : ℝ) ≤ rowDim := by exact_mod_cast hn
  -- `d` is the dimension, `L = f a log⁴ b` the unit of error, `exp h` the bound per form
  set d := (rowDim : ℝ)
  set L := D.logB * D.budget
  set h := D.mainHeight - D.m * D.remainder + L with def_h
  have hL : 0 < L := by
    have := D.scale_pos.2.2.2.1
    have := D.a_pos
    have := D.f_pos
    positivity
  have crude : -h ≤ D.b ^ 2 * D.Q ^ 99 := by
    have hc := D.abs_mainHeight_add_remainder_le
    have h1 : -D.mainHeight ≤ |D.mainHeight| := neg_le_abs _
    have h2 : D.m * D.remainder ≤ D.m * |D.remainder| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)
    rw [def_h]
    linarith
  have hb2 : 0 < D.b ^ 2 := by positivity
  have both : d * (D.mainHeight - 3 * L) ≤ d * (D.mainHeight - D.m * D.remainder + L + 4 *
      D.Q ^ 99 + 10 * Real.log (1 + D.b ^ 2) * D.budget) := calc
    _ ≤ d * h + (d - n) * -h + 2 * δ := long.trans_eq (by ring)
    -- the missing dimensions are a share `4 / b²`, and the index is small
    _ ≤ d * h + 4 / D.b ^ 2 * d * (D.b ^ 2 * D.Q ^ 99) + 2 *
        (5 * d * Real.log (1 + D.b ^ 2) * D.budget) := by
      have hdn : d - n ≤ 4 / D.b ^ 2 * d := by linarith
      have hdn0 : 0 ≤ d - n := sub_nonneg.2 hn'
      have e1 : (d - n) * -h ≤ (4 / D.b ^ 2 * d) * (D.b ^ 2 * D.Q ^ 99) :=
        (mul_le_mul_of_nonneg_left crude hdn0).trans
          (mul_le_mul_of_nonneg_right hdn (by positivity))
      have e2 : 2 * δ ≤ 2 * (5 * d * Real.log (1 + D.b ^ 2) * D.budget) := by linarith
      linarith
    _ = _ := by rw [def_h]; field_simp; ring
  -- divide by `d`; `h_main` cancels
  calc D.m * D.remainder ≤ 4 * L + 4 * D.Q ^ 99 + 10 * Real.log (1 + D.b ^ 2) * D.budget := by
        linarith [le_of_mul_le_mul_left both d0]
    _ ≤ _ := D.le_of_hasLogBound

end KData

end RealQuadraticHecke
