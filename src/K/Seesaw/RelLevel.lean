import K.Endgame.RelStar

/-!
# The level prime and the height per row (port of compact `New/Seesaw/IndexTypes.lean:131–167`,
`New/Columns/SizeEstimates.lean:20`, `New/Endgame/ShortAndEnough.lean:48`)

Choice of the level prime. The level is a prime `N ≡ 1 mod M_ω²`, found in a short window, whose
logarithm is within `√(log b)` of `λ = m·w̄ + (m − 1)·log(g·rd/2π) − (15/2) log b`. This makes the
level pay the excesses of the lifts' size over their expected divisibility, so the height per row is
the main amount minus the prime sum, up to the budget (compact `Data.heightPerRow_le`).

Ported for `KData`:
* `KData.logLevelTarget`, `logLevelTarget_mem_Icc` (compact `Data.logLevelTarget`, `:131–141`);
* `KData.N`, `N_prime`, `N_modEq_one`, `log_N_mem_window`, `log_N_mem_Icc` (compact `Data.N`,
  `:143–162`), with the window field `KData.exists_prime_window`;
* `KData.heightPerRow` (compact `Data.heightPerRow`, `New/Columns/SizeEstimates.lean:20`);
* `KData.heightPerRow_le` (compact `Data.heightPerRow_le`, `New/Endgame/ShortAndEnough.lean:48`),
  one of the three inputs of Fact F1 (`EndgameFacts.lean` §2).
The period scale is `Ω = e^ℓ 2π / rd(E_s)` (`KData.bigOmega`), `rd(E_s)` the root discriminant of
the host of the datum.
-/

noncomputable section

open Real Set Finset Stirling

namespace RealQuadraticHecke

namespace KData

variable {P : KParams} (D : KData P)

/-! ### Elementary bounds -/

lemma m_ge : (10000 : ℝ) ≤ D.m := by exact_mod_cast D.le_m

lemma m_le_a : (D.m : ℝ) ≤ D.a := by
  have h : D.m ≤ D.a := D.nat_le_of_hasLogBound
  exact_mod_cast h

lemma one_le_a : (1 : ℝ) ≤ D.a := le_trans (by linarith [D.m_ge]) D.m_le_a

lemma logB_ge : (1e12 : ℝ) ≤ D.logB := by
  obtain ⟨s1, -, -, -, -⟩ := D.scale
  have hc := P.c_ge.1
  have h1 : (64e12 : ℝ) ≤ Real.log D.logB := by linarith
  have h2 := Real.add_one_le_exp (Real.log D.logB)
  rw [Real.exp_log D.scale_pos.2.2.2.1] at h2
  linarith

/-- The nominal weights lie in `[1, b²]`: `0 ≤ log w(σ) ≤ 2 log b`. -/
lemma log_nominalWeight_mem (σ : D.Γ) :
    Real.log (D.nominalWeight σ) ∈ Icc 0 (2 * D.logB) := by
  have hl : exp (D.logB - D.logX₁) ≤ D.nominalWeight σ :=
    (inferInstance : D.HasLogBound false (D.nominalWeight σ) (D.logB + ite false 1 (-D.logX₁))).1
  have hu : |D.nominalWeight σ| ≤ exp (D.logB + 1) :=
    (inferInstance : D.HasLogBound true (D.nominalWeight σ) (D.logB + ite true 1 (-D.logX₁))).1
  have hpos := D.nominalWeight_pos σ
  rw [abs_of_pos hpos] at hu
  have h1 := Real.log_le_log (exp_pos _) hl
  have h2 := Real.log_le_log hpos hu
  rw [Real.log_exp] at h1 h2
  obtain ⟨-, -, -, -, -, hX₁B⟩ := D.scale_pos
  have hB := D.logB_ge
  obtain ⟨-, -, -, s4, -⟩ := D.scale
  have hX₁ := D.scale_pos.2.2.1
  constructor <;> nlinarith

/-- The mean `w̄` of `log w(σ)` over the places lies in `[0, 2 log b]`. -/
lemma meanLogWeight_mem : (∑ σ, Real.log (D.nominalWeight σ)) / D.f ∈ Icc 0 (2 * D.logB) := by
  have hf := D.f_pos
  have hcard : (Finset.univ : Finset D.Γ).card = D.f := Finset.card_univ.trans D.card_Γ
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun σ _ ↦ (D.log_nominalWeight_mem σ).1) hf.le
  · rw [div_le_iff₀ hf]
    calc ∑ σ, Real.log (D.nominalWeight σ) ≤ ∑ _σ : D.Γ, 2 * D.logB :=
          Finset.sum_le_sum fun σ _ ↦ (D.log_nominalWeight_mem σ).2
      _ = 2 * D.logB * D.f := by rw [Finset.sum_const, hcard, nsmul_eq_mul]; ring

/-- `G = log(g·rd/2π) ∈ [2 log b, 27 log b]` (compact: `b² ≤ g rd/(2π) ≤ b²⁷`). -/
lemma logLevelG_mem : Real.log (D.gProd * D.rootDisc / (2 * π)) ∈ Icc (2 * D.logB) (27 * D.logB) := by
  have hg := D.log_gProd_mem
  have hR := D.logRootDisc_mem
  have hgpos : (0 : ℝ) < D.gProd := lt_of_lt_of_le (by positivity) D.gProd_mem.1
  have hrd := D.rootDisc_pos
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul hgpos.ne' hrd.ne']
  have hpi : Real.log (2 * π) ≤ 7 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * π by positivity)
    linarith [Real.pi_le_four]
  have hpi0 : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by linarith [Real.two_le_pi])
  have hlr : Real.log D.rootDisc = D.logRootDisc := rfl
  rw [hlr]
  obtain ⟨s1, s2, s3, s4, -⟩ := D.scale
  have hlB := Real.log_le_sub_one_of_pos D.scale_pos.2.2.2.1
  have hc0 := P.c_ge.1
  have hB := D.logB_ge
  have hX := D.scale_pos.2.1
  have hX₁ := D.scale_pos.2.2.1
  obtain ⟨hg1, hg2⟩ := hg
  obtain ⟨hR1, hR2⟩ := hR
  constructor <;> nlinarith

/-! ### The level prime -/

/-- The real number λ = m·(mean of log w(v)) + (m − 1) log(g·rd_E/2π) − (15/2) log b, with
w = `KData.nominalWeight`, g = g₀g₁ (compact `Data.logLevelTarget`). -/
def logLevelTarget : ℝ := D.m * ((∑ v, Real.log (D.nominalWeight v)) / D.f) +
  (D.m - 1) * Real.log (D.gProd * D.rootDisc / (2 * π)) - 15 / 2 * D.logB

/-- `m log b ≤ λ ≤ 29 m log b` (compact `Data.logLevelTarget_mem_Icc`). -/
lemma logLevelTarget_mem_Icc :
    D.logLevelTarget ∈ Icc (D.m * D.logB) (29 * D.m * D.logB) := by
  obtain ⟨hw1, hw2⟩ := D.meanLogWeight_mem
  obtain ⟨hG1, hG2⟩ := D.logLevelG_mem
  have hm := D.m_ge
  have hB := D.logB_ge
  unfold logLevelTarget
  set w := (∑ σ, Real.log (D.nominalWeight σ)) / D.f
  set G := Real.log (D.gProd * D.rootDisc / (2 * π))
  constructor <;> nlinarith

/-- The window of the level: `[m log b, 29 m log b] ⊆ [100 log b, x¹¹]`. -/
lemma logLevelTarget_mem_window :
    D.logLevelTarget ∈ Icc (100 * D.logB) (exp (11 * D.logX)) := by
  obtain ⟨h1, h2⟩ := D.logLevelTarget_mem_Icc
  have hm := D.m_ge
  have hB := D.logB_ge
  refine ⟨by nlinarith, h2.trans ?_⟩
  have hmu : (D.m : ℝ) ≤ 2 * exp (D.logX / 2) := D.m_mem.2
  obtain ⟨-, s2, -, -, -⟩ := D.scale
  have hX := D.scale_pos.2.1
  have hlogB : D.logB ≤ exp (D.logX / 100) := by
    rw [← Real.exp_log D.scale_pos.2.2.2.1]
    exact exp_le_exp.2 (by linarith)
  have h58 : (58 : ℝ) ≤ exp (D.logX) := by
    have := Real.add_one_le_exp D.logX
    have hX' : (1e14 : ℝ) ≤ D.logX := by
      obtain ⟨s1, -, -, -, -⟩ := D.scale
      have hc := P.c_ge.1
      have := D.scale_pos.1
      nlinarith
    linarith
  calc 29 * (D.m : ℝ) * D.logB ≤ 29 * (2 * exp (D.logX / 2)) * exp (D.logX / 100) := by
        gcongr
    _ = 58 * exp (D.logX / 2 + D.logX / 100) := by rw [exp_add]; ring
    _ ≤ exp D.logX * exp (D.logX / 2 + D.logX / 100) :=
        mul_le_mul_of_nonneg_right h58 (exp_pos _).le
    _ = exp (D.logX + (D.logX / 2 + D.logX / 100)) := (exp_add _ _).symm
    _ ≤ exp (11 * D.logX) := exp_le_exp.2 (by linarith)

/-- The level: a chosen prime N ≡ 1 mod M_ω² with log N ∈ [λ, λ + √(log b)], λ =
`KData.logLevelTarget` (compact `Data.N`). -/
def N : ℕ := (D.exists_prime_window _ D.logLevelTarget_mem_window).choose

/-- The level N of the datum is a prime number. -/
lemma N_prime : D.N.Prime := (D.exists_prime_window _ D.logLevelTarget_mem_window).choose_spec.1

lemma N_modEq_one : D.N ≡ 1 [MOD P.Mω D.S D.cr D.A ^ 2] :=
  (D.exists_prime_window _ D.logLevelTarget_mem_window).choose_spec.2.1

/-- The level N satisfies λ ≤ log N ≤ λ + √(log b) (compact `Data.log_N_mem_window`).

Choice of the level prime. -/
lemma log_N_mem_window :
    Real.log D.N ∈ Icc D.logLevelTarget (D.logLevelTarget + √D.logB) :=
  (D.exists_prime_window _ D.logLevelTarget_mem_window).choose_spec.2.2.1

/-- The level `N` splits completely in the host (readable §7.6). -/
lemma N_split : D.host.SplitsAt D.N :=
  (D.exists_prime_window _ D.logLevelTarget_mem_window).choose_spec.2.2.2

/-- The level N satisfies m log b ≤ log N ≤ 30 m log b (compact `Data.log_N_mem_Icc`). -/
lemma log_N_mem_Icc : Real.log D.N ∈ Icc (D.m * D.logB) (30 * D.m * D.logB) := by
  obtain ⟨h1, h2⟩ := D.log_N_mem_window
  obtain ⟨l1, l2⟩ := D.logLevelTarget_mem_Icc
  have hB := D.logB_ge
  have hm := D.m_ge
  have hs : √D.logB ≤ D.logB := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  constructor <;> nlinarith

instance : Fact D.N.Prime := ⟨D.N_prime⟩

/-- `log N` on the logarithmic scale (compact: the instance after `Data.log_N_mem_Icc`). -/
instance {u} : D.HasLogBound u (Real.log D.N) (D.logX / 2 + D.logB.log + ite u 32 0) :=
  .of_mem_Icc _ _ D.log_N_mem_Icc

instance : D.HasLogLower D.N (101 * D.logB) :=
  ⟨(Real.le_log_iff_exp_le (by exact_mod_cast D.N_prime.pos)).1 D.le_of_hasLogBound⟩

/-! ### The height per row -/

/-- The number m(∑_τ (st(a) − Ask(a, τ)) + kU) − |𝒯|·a·log N, τ over the set 𝒯 of tops; see
`KData.jetSize`, `KData.primeSum`, U = `KData.dirCost` (compact `Data.heightPerRow`,
`New/Columns/SizeEstimates.lean:20`). -/
def heightPerRow : ℝ := D.m * (∑ τ ∈ D.tops,
  (D.jetSize D.a - D.primeSum D.a τ) + D.k * D.dirCost) - #D.tops * D.a * Real.log D.N

/-- Stirling: log a! ≤ a log a − a + (1 + (log a)/2). -/
lemma log_factorial_le (n : ℕ) (hn : 1 ≤ n) :
    Real.log n.factorial ≤ n * Real.log n - n + (1 + Real.log n / 2) := by
  have S := log_stirlingSeq'_antitone (Nat.zero_le (n - 1))
  have hn' : n - 1 + 1 = n := Nat.sub_add_cancel hn
  simp only [Function.comp_apply, Nat.succ_eq_add_one, zero_add, hn'] at S
  have h1 : Real.log (stirlingSeq 1) = 1 - Real.log 2 / 2 := by
    rw [stirlingSeq_one, Real.log_div (exp_pos 1).ne' (by positivity), Real.log_exp,
      Real.log_sqrt (by norm_num)]
  rw [h1, log_stirlingSeq_formula] at S
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.log_mul (by norm_num) hnpos.ne', Real.log_div hnpos.ne' (exp_pos 1).ne',
    Real.log_exp] at S
  linarith

/-- The height per row h₀ = `KData.heightPerRow` is at most h_main − m·rem + 𝓑, with
h_main = `KData.mainHeight` and rem = `KData.remainder` (compact `Data.heightPerRow_le`,
`New/Endgame/ShortAndEnough.lean:48`).

Choice of the level prime. -/
theorem heightPerRow_le : D.heightPerRow ≤ D.mainHeight - D.m * D.remainder + D.budget := by
  set w := (∑ τ, (D.nominalWeight τ).log) / D.f with hw
  set G := (D.gProd * D.rootDisc / (2 * π)).log with hG
  have ha1 := D.one_le_a
  have hapos : (0 : ℝ) < D.a := by linarith
  have stirling := log_factorial_le D.a (by exact_mod_cast ha1)
  -- `log (Ω / g) = ℓ − G`
  have hgpos : (0 : ℝ) < D.gProd := lt_of_lt_of_le (by positivity) D.gProd_mem.1
  have hΩ : 0 < D.bigOmega := by unfold bigOmega; positivity
  have hlogΩg : Real.log (D.bigOmega / D.gProd) = P.ℓ - G := by
    rw [Real.log_div hΩ.ne' hgpos.ne', D.log_bigOmega, hG,
      Real.log_div (mul_pos hgpos D.rootDisc_pos).ne' (by positivity),
      Real.log_mul hgpos.ne' D.rootDisc_pos.ne']
    have : Real.log D.rootDisc = D.logRootDisc := rfl
    rw [this]; ring
  have excess : D.jetSize D.a - D.mainAsk ≤ D.a * (w + G) + (1 + Real.log D.a / 2) := by
    rw [jetSize, mainAsk, hlogΩg, ← hw]
    linarith
  -- the level pays the excess: λ ≤ log N
  have level : D.m * (w + G) - (G + 15 / 2 * D.logB) ≤ Real.log D.N := by
    have := D.log_N_mem_window.1
    unfold logLevelTarget at this
    rw [← hw, ← hG] at this
    linarith
  have hsplit : D.heightPerRow = D.mainHeight - D.m * D.remainder + #D.tops *
      (D.m * (D.jetSize D.a - D.mainAsk) - D.a * Real.log D.N) := by
    simp only [heightPerRow, mainHeight, remainder, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul]
    ring
  have hm0 : (0 : ℝ) ≤ D.m := Nat.cast_nonneg _
  have htops0 : (0 : ℝ) ≤ #D.tops := Nat.cast_nonneg _
  have hstep : D.m * (D.jetSize D.a - D.mainAsk) - D.a * Real.log D.N ≤
      D.m * (1 + Real.log D.a / 2) + D.a * (G + 15 / 2 * D.logB) := by
    have e1 := mul_le_mul_of_nonneg_left excess hm0
    have e2 := mul_le_mul_of_nonneg_left level hapos.le
    nlinarith
  -- the error is within the budget `f a log³ b`
  have hG2 := D.logLevelG_mem.2
  have hB := D.logB_ge
  have hloga : Real.log D.a ≤ D.a := Real.log_le_self hapos.le
  have hma := D.m_le_a
  have hbudget : D.m * (1 + Real.log D.a / 2) + D.a * (G + 15 / 2 * D.logB) ≤ D.a * D.logB ^ 3 := by
    have h2 : D.a * (G + 15 / 2 * D.logB) ≤ D.a * (35 * D.logB) :=
      mul_le_mul_of_nonneg_left (by linarith) hapos.le
    -- `a ≤ x b` up to `N₁`, so `2a ≤ log³ b · a` is not enough; use `m ≤ 2 x^{1/2} ≤ log b`
    have hm2 : (D.m : ℝ) * (1 + Real.log D.a / 2) ≤ D.a * D.logB := by
      have hlogaB : Real.log D.a ≤ D.logB + D.logX + 1 := by
        have hu := (inferInstance : D.HasLogBound true (D.a : ℝ) (D.logB + D.logX + ite true 1 0)).1
        rw [abs_of_pos hapos] at hu
        have := Real.log_le_log hapos hu
        rw [Real.log_exp] at this
        simpa using this
      have hmB : (D.m : ℝ) ≤ 2 * exp (D.logX / 2) := D.m_mem.2
      have hmx : (D.m : ℝ) * (1 + Real.log D.a / 2) ≤ D.a * D.logB := by
        have hx₁B := D.scale_pos.2.2.2.2.2
        have hXX₁ := D.scale_pos.2.2.2.2.1
        have hX := D.scale_pos.2.1
        -- `m (1 + log a / 2) ≤ m (log b) ≤ a log b`
        obtain ⟨-, -, s3, s4, -⟩ := D.scale
        have hlog : 1 + Real.log D.a / 2 ≤ D.logB := by nlinarith
        calc (D.m : ℝ) * (1 + Real.log D.a / 2) ≤ D.m * D.logB :=
              mul_le_mul_of_nonneg_left hlog hm0
          _ ≤ D.a * D.logB := mul_le_mul_of_nonneg_right hma (by linarith)
      exact hmx
    have hsq : (36 : ℝ) ≤ D.logB ^ 2 := by nlinarith
    have hB3 : 36 * D.logB ≤ D.logB ^ 3 := by
      calc 36 * D.logB ≤ D.logB ^ 2 * D.logB := mul_le_mul_of_nonneg_right hsq (by linarith)
        _ = D.logB ^ 3 := by ring
    calc D.m * (1 + Real.log D.a / 2) + D.a * (G + 15 / 2 * D.logB)
        ≤ D.a * D.logB + D.a * (35 * D.logB) := add_le_add hm2 h2
      _ = D.a * (36 * D.logB) := by ring
      _ ≤ D.a * D.logB ^ 3 := mul_le_mul_of_nonneg_left hB3 hapos.le
  have htops_f : (#D.tops : ℝ) ≤ D.f := by
    rw [D.card_tops, D.f_eq]
    have : (1 : ℝ) ≤ Fintype.card P.G₀ := by exact_mod_cast Fintype.card_pos
    have h0 : (0 : ℝ) ≤ Fintype.card D.C := Nat.cast_nonneg _
    nlinarith
  rw [hsplit]
  have hfin : (#D.tops : ℝ) * (D.m * (D.jetSize D.a - D.mainAsk) - D.a * Real.log D.N) ≤
      D.budget := by
    have hB3 : 0 ≤ D.a * D.logB ^ 3 := by positivity
    calc (#D.tops : ℝ) * (D.m * (D.jetSize D.a - D.mainAsk) - D.a * Real.log D.N)
        ≤ #D.tops * (D.a * D.logB ^ 3) :=
          mul_le_mul_of_nonneg_left (hstep.trans hbudget) htops0
      _ ≤ D.f * (D.a * D.logB ^ 3) := mul_le_mul_of_nonneg_right htops_f hB3
      _ = D.budget := by simp only [budget]; ring
  linarith

end KData

end RealQuadraticHecke
