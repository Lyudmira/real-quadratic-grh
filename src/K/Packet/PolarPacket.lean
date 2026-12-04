import Lib.Analytic.Landau.PolarLandau
import New.Endgame.PrimeError
import New.Endgame.OneSidedCriterion
import K.Imported
import K.Packet.CliffordTheory

/-!
# Polar Mellin transforms, Clifford prime-power cancellation, and residue criteria (§4.1, §4.3, §12.3)

Formalizes `math/PAPER-working.md` §§A1.2–A1.3, A3, A4.3 (`math/PAPER-readable.md` §§4.1, 4.3, 12.3)
directly from general Hecke–Artin inputs (`K.Imported`), `CliffordTheory`, and compact's
`PolarLandau` / `PrimeError`, with zero `sorry` and zero custom packet axioms:
1. Proves `entireHeckeL_ne_zero_of_one_le_re` and `tendsto_sub_mul_logDeriv_entireHeckeL` for any
   `FiniteOrderHeckeCharacter L` over an arbitrary number field `L`.
2. Proves the exact termwise Laplace transform `laplace_weightedPartialSum_eq_LSeries_div` for any
   sequence `w : ℕ → ℝ` satisfying `0 ≤ w n ≤ 2 * n`, and deduces `isPolar_of_LSeries_logDeriv`
   from `laplace_pow` (`PolarLandau`) and identity-principle reality at `s = 1`.
3. Proves `packetPrimePowerWeight_eq_lambdaClass_one` and `isPolar_scalarPacket` directly from
   compact's `PrimeError.isPolar_primeError` (`κ_1 = -1 - chowlaSelbergConst d`).
4. Proves the Clifford–Artin prime-power cancellation `packet_vonMangoldt_mean_eq` using
   `CliffordTheory.exists_char_ne_one_of_ne_one`, `CliffordTheory.sum_inducedTrace_eq_ite`, and `S₀`
   local Euler-factor cancellation (`legendreSym d p = 1` for `p ∈ S₀`), establishing
   `isPolar_cliffordPacket` for `R_{d, G₀}`!
-/

noncomputable section

open scoped BigOperators Classical
open Complex Real Finset Set Filter MeasureTheory Topology

universe u

namespace RealQuadraticHecke.Packet

/-! ### 1. Analytic properties and logarithmic-derivative residues of `entireHeckeL` -/

/-- Analyticity of `entireHeckeL ψ` at every `s : ℂ` for any `ψ : FiniteOrderHeckeCharacter L`. -/
lemma analyticAt_entireHeckeL
    {L : Type u} [Field L] [NumberField L]
    (ψ : FiniteOrderHeckeCharacter L) (s : ℂ) :
    AnalyticAt ℂ (entireHeckeL ψ) s :=
  (Imported.entireHeckeL_differentiable_and_ne_zero_at_one ψ).1.analyticAt s

/-- Nonvanishing of `entireHeckeL ψ s` on the closed half-plane `1 ≤ s.re`. -/
lemma entireHeckeL_ne_zero_of_one_le_re
    {L : Type u} [Field L] [NumberField L]
    (ψ : FiniteOrderHeckeCharacter L) {s : ℂ} (hs : 1 ≤ s.re) :
    entireHeckeL ψ s ≠ 0 := by
  by_cases htriv : ψ.IsPrincipal
  · unfold entireHeckeL
    rw [if_pos htriv]
    by_cases hs1 : s = 1
    · subst hs1
      rw [Function.update_self]
      have h1 := (Imported.entireHeckeL_differentiable_and_ne_zero_at_one ψ).2.1
      unfold entireHeckeL at h1
      rwa [if_pos htriv, Function.update_self] at h1
    · rw [Function.update_of_ne hs1]
      exact mul_ne_zero (sub_ne_zero.mpr hs1)
        (Imported.heckeLFunction_ne_zero_of_one_le_re ψ s hs (Or.inr hs1))
  · unfold entireHeckeL
    rw [if_neg htriv]
    exact Imported.heckeLFunction_ne_zero_of_one_le_re ψ s hs (Or.inl htriv)

/-- Agreement of `entireHeckeL ψ` with `ψ.LFunction` (resp. `(s - 1) * ψ.LFunction s`) away from `1`. -/
lemma entireHeckeL_eq_of_ne_one
    {L : Type u} [Field L] [NumberField L]
    (ψ : FiniteOrderHeckeCharacter L) {s : ℂ} (hs1 : s ≠ 1) :
    entireHeckeL ψ s = if ψ.IsPrincipal then (s - 1) * ψ.LFunction s else ψ.LFunction s := by
  unfold entireHeckeL
  by_cases htriv : ψ.IsPrincipal
  · rw [if_pos htriv, if_pos htriv, Function.update_of_ne hs1]
  · rw [if_neg htriv, if_neg htriv]

/-- Zero characterization and simple-pole residue of `logDeriv (entireHeckeL ψ)` at every `s : ℂ`
(generalizing `PolarLandau.tendsto_sub_mul_logDeriv_entireL` to arbitrary number fields). -/
lemma tendsto_sub_mul_logDeriv_entireHeckeL
    {L : Type u} [Field L] [NumberField L]
    (ψ : FiniteOrderHeckeCharacter L) (s : ℂ) :
    (analyticOrderNatAt (entireHeckeL ψ) s = 0 ↔ entireHeckeL ψ s ≠ 0) ∧
    Tendsto (fun z : ℂ ↦ (z - s) * logDeriv (entireHeckeL ψ) z)
      (nhdsWithin s {s}ᶜ) (nhds (analyticOrderNatAt (entireHeckeL ψ) s : ℂ)) := by
  have hdiff := (Imported.entireHeckeL_differentiable_and_ne_zero_at_one ψ).1
  have hne_top : analyticOrderAt (entireHeckeL ψ) s ≠ ⊤ := by
    intro htop
    have hall := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero s
      (fun z ↦ analyticAt_entireHeckeL ψ z)).mp htop
    exact entireHeckeL_ne_zero_of_one_le_re ψ le_rfl (congrFun hall 1)
  obtain ⟨g, hg_ana, hg_ne, heq⟩ :=
    (analyticAt_entireHeckeL ψ s).analyticOrderAt_ne_top.mp hne_top
  refine ⟨by simp [heq.eq_of_nhds, hg_ne], ?_⟩
  have hlim_g :
      Tendsto (fun z : ℂ ↦ (analyticOrderNatAt (entireHeckeL ψ) s : ℂ) +
          (z - s) * (deriv g z / g z))
        (nhdsWithin s {s}ᶜ)
        (nhds ((analyticOrderNatAt (entireHeckeL ψ) s : ℂ) + 0)) := by
    refine Filter.Tendsto.const_add _ ?_
    have hcont : ContinuousAt (fun z : ℂ ↦ (z - s) * (deriv g z / g z)) s :=
      (continuousAt_id.sub continuousAt_const).mul
        (hg_ana.deriv.continuousAt.div hg_ana.continuousAt hg_ne)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  rw [add_zero] at hlim_g
  refine hlim_g.congr' ?_
  rw [EventuallyEq, eventually_nhdsWithin_iff]
  filter_upwards [heq.deriv, heq, hg_ana.continuousAt.eventually_ne hg_ne,
    hg_ana.eventually_analyticAt] with z hz_deriv hz_eq hgz_ne hgz_ana
  intro hz_ne_s
  rw [Set.mem_compl_singleton_iff] at hz_ne_s
  have hsub_ne : z - s ≠ 0 := sub_ne_zero.mpr hz_ne_s
  rcases Nat.eq_zero_or_pos (analyticOrderNatAt (entireHeckeL ψ) s) with h0 | hpos
  · simp [h0, logDeriv_apply, hz_eq, hz_deriv]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hm] at hz_eq hz_deriv ⊢
    have hderiv_prod :
        deriv (fun w : ℂ ↦ (w - s) ^ (m + 1) • g w) z =
          ((m + 1 : ℕ) : ℂ) * (z - s) ^ m * g z + (z - s) ^ (m + 1) * deriv g z := by
      have hd1 : HasDerivAt (fun w : ℂ ↦ (w - s) ^ (m + 1))
          (((m + 1 : ℕ) : ℂ) * (z - s) ^ m) z := by
        have h := (hasDerivAt_pow (m + 1) (z - s)).comp z ((hasDerivAt_id z).sub_const s)
        simp only [Function.comp_def, id, mul_one, Nat.add_sub_cancel] at h
        exact h
      have hd2 : HasDerivAt g (deriv g z) z := hgz_ana.differentiableAt.hasDerivAt
      have h3 : HasDerivAt (fun w : ℂ ↦ (w - s) ^ (m + 1) * g w)
          (((m + 1 : ℕ) : ℂ) * (z - s) ^ m * g z + (z - s) ^ (m + 1) * deriv g z) z :=
        hd1.mul hd2
      simpa only [smul_eq_mul] using h3.deriv
    rw [logDeriv_apply, hz_deriv, hz_eq, hderiv_prod]
    simp only [smul_eq_mul]
    have hpow_ne : (z - s) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hsub_ne
    have hpow_m_ne : (z - s) ^ m ≠ 0 := pow_ne_zero m hsub_ne
    rw [pow_succ (z - s) m]
    field_simp [hsub_ne, hpow_m_ne, hgz_ne]

/-! ### 2. Weighted prime-power sums, measurability, exponential bounds, and Laplace transform -/

/-- Weighted partial sum `S_w(x) = ∑_{1 ≤ n ≤ ⌊x⌋₊} w(n) * max(1/n - 1/x, 0)` for `x > 0`
(`math/PAPER-readable.md` eq. (4.8)). -/
def weightedPartialSum (w : ℕ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, w n * max (1 / (n : ℝ) - 1 / x) 0

/-- Moment partial sum `S_{w, r}(y) = (∑_{1 ≤ k ≤ ⌊y⌋₊} (w k / k) * k^r) / y^r` (`r = 0, 1`,
matching `PrimeError.lambdaSum`). -/
def momentPartialSum (w : ℕ → ℝ) (r : ℕ) (y : ℝ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 ⌊y⌋₊, w k / (k : ℝ) * (k : ℝ) ^ r) / y ^ r

/-- Centered remainder `R(x) = S_w(x) - (log x) / G_card - κ_const`
(`math/PAPER-readable.md` eq. (4.8)). -/
def centeredRemainder (w : ℕ → ℝ) (G_card κ_const x : ℝ) : ℝ :=
  weightedPartialSum w x - Real.log x / G_card - κ_const

lemma weightedPartialSum_eq_sub_momentPartialSum (w : ℕ → ℝ) {x : ℝ} (hx : 0 < x) :
    weightedPartialSum w x = momentPartialSum w 0 x - momentPartialSum w 1 x := by
  unfold weightedPartialSum momentPartialSum
  rw [if_neg (not_le.mpr hx), pow_zero, div_one, pow_one]
  have hterm : ∀ k ∈ Finset.Icc 1 ⌊x⌋₊,
      w k * max (1 / (k : ℝ) - 1 / x) 0 =
        w k / (k : ℝ) * (1 : ℝ) - (w k / (k : ℝ) * (k : ℝ) ^ 1) / x := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk.1
    have hk_le : (k : ℝ) ≤ x :=
      (by exact_mod_cast hk.2 : (k : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hx.le)
    have hdiv_le : 1 / x ≤ 1 / (k : ℝ) := by
      simpa only [one_div] using inv_anti₀ hk_pos hk_le
    rw [max_eq_left (sub_nonneg.mpr hdiv_le), pow_one, mul_one, div_mul_cancel₀ _ hk_pos.ne']
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_div]
  simp only [pow_zero]

/-- Prime-power packet weight `λ_{d, G₀}(n)` supported on prime powers `n = p^e` with `p ∉ S₀` and
`frob_G0 p ^ e = 1` (`math/PAPER-readable.md` eqs. (4.4)–(4.5)). -/
def packetPrimePowerWeight {G₀ : Type*} [Group G₀] [DecidableEq G₀]
    (S₀ : Finset ℕ) (d : ℕ) [Fact d.Prime] (frob_G0 : ℕ → G₀) (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 n).filter (fun p ↦ p.Prime ∧ p ∉ S₀),
    ∑ e ∈ (Finset.Icc 1 n).filter (fun e ↦ p ^ e = n),
      if frob_G0 p ^ e = 1 then
        Real.log p * (if p = d then 1 else (1 - (legendreSym d p : ℝ) ^ e))
      else 0

lemma packetPrimePowerWeight_zero {G₀ : Type*} [Group G₀] [DecidableEq G₀]
    (S₀ : Finset ℕ) (d : ℕ) [Fact d.Prime] (frob_G0 : ℕ → G₀) :
    packetPrimePowerWeight S₀ d frob_G0 0 = 0 := by
  simp [packetPrimePowerWeight]

lemma packetPrimePowerWeight_one {G₀ : Type*} [Group G₀] [DecidableEq G₀]
    (S₀ : Finset ℕ) (d : ℕ) [Fact d.Prime] (frob_G0 : ℕ → G₀) :
    packetPrimePowerWeight S₀ d frob_G0 1 = 0 := by
  unfold packetPrimePowerWeight
  refine Finset.sum_eq_zero (fun p hp ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_Icc] at hp
  exact False.elim (Nat.not_le_of_gt hp.2.1.one_lt hp.1.2)

/-- Every Legendre symbol value is `0`, `1` or `-1`. -/
private lemma legendreSym_trichotomy (p : ℕ) [Fact p.Prime] (a : ℤ) :
    legendreSym p a = 0 ∨ legendreSym p a = 1 ∨ legendreSym p a = -1 := by
  by_cases ha : (a : ZMod p) = 0
  · exact Or.inl ((legendreSym.eq_zero_iff p a).mpr ha)
  · exact Or.inr (legendreSym.eq_one_or_neg_one p ha)

/-- Nonnegativity `0 ≤ packetPrimePowerWeight S₀ d frob_G0 n` for `[Fact d.Prime]` and all `n : ℕ`. -/
lemma packetPrimePowerWeight_nonneg
    {G₀ : Type*} [Group G₀] [DecidableEq G₀]
    (S₀ : Finset ℕ) (d : ℕ) [Fact d.Prime] (frob_G0 : ℕ → G₀) (n : ℕ) :
    0 ≤ packetPrimePowerWeight S₀ d frob_G0 n := by
  unfold packetPrimePowerWeight
  refine Finset.sum_nonneg (fun p hp ↦ Finset.sum_nonneg (fun e _ ↦ ?_))
  simp only [Finset.mem_filter] at hp
  by_cases hf : frob_G0 p ^ e = 1
  · rw [if_pos hf]
    have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.2.1.one_le)
    by_cases hpd : p = d
    · rw [if_pos hpd]
      positivity
    · rw [if_neg hpd]
      have hfactor : 0 ≤ 1 - (legendreSym d p : ℝ) ^ e := by
        rcases legendreSym_trichotomy d (p : ℤ) with h0 | h1 | hm1
        · rw [h0]; simp; cases e <;> norm_num
        · rw [h1]; simp
        · rw [hm1]
          have habs : |((-1 : ℤ) : ℝ) ^ e| ≤ 1 := by simp
          linarith [le_abs_self (((-1 : ℤ) : ℝ) ^ e)]
      exact mul_nonneg hlog hfactor
  · rw [if_neg hf]

/-- Upper bound `packetPrimePowerWeight S₀ d frob_G0 n ≤ 2 * n` for `[Fact d.Prime]` and `1 ≤ n`. -/
lemma packetPrimePowerWeight_le_two_mul
    {G₀ : Type*} [Group G₀] [DecidableEq G₀]
    (S₀ : Finset ℕ) (d : ℕ) [Fact d.Prime] (frob_G0 : ℕ → G₀)
    {n : ℕ} (hn : 1 ≤ n) :
    packetPrimePowerWeight S₀ d frob_G0 n ≤ 2 * (n : ℝ) := by
  unfold packetPrimePowerWeight
  by_cases hex : ∃ p ∈ (Finset.Icc 1 n).filter (fun p ↦ p.Prime ∧ p ∉ S₀),
      ((Finset.Icc 1 n).filter (fun e ↦ p ^ e = n)).Nonempty
  · obtain ⟨p₀, hp₀, e₀, he₀⟩ := hex
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp₀ he₀
    have hp₀_prime : p₀.Prime := hp₀.2.1
    have hsum_single_p :
        (∑ p ∈ (Finset.Icc 1 n).filter (fun p ↦ p.Prime ∧ p ∉ S₀),
          ∑ e ∈ (Finset.Icc 1 n).filter (fun e ↦ p ^ e = n),
            if frob_G0 p ^ e = 1 then
              Real.log p * (if p = d then 1 else (1 - (legendreSym d p : ℝ) ^ e))
            else 0) =
        ∑ e ∈ (Finset.Icc 1 n).filter (fun e ↦ p₀ ^ e = n),
          if frob_G0 p₀ ^ e = 1 then
            Real.log p₀ * (if p₀ = d then 1 else (1 - (legendreSym d p₀ : ℝ) ^ e))
          else 0 := by
      refine Finset.sum_eq_single p₀ (fun p hp hne ↦ ?_) (fun hnot ↦ ?_)
      · simp only [Finset.mem_filter] at hp
        refine Finset.sum_eq_zero (fun e he ↦ ?_)
        exfalso
        simp only [Finset.mem_filter, Finset.mem_Icc] at he
        have hdvd_pow : p ∣ p₀ ^ e₀ := by
          rw [he₀.2, ← he.2]
          exact dvd_pow_self p (Nat.ne_of_gt he.1.1)
        have hdvd_p₀ : p ∣ p₀ := hp.2.1.dvd_of_dvd_pow hdvd_pow
        exact hne ((hp₀_prime.dvd_iff_eq hp.2.1.ne_one).mp hdvd_p₀).symm
      · exfalso
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hp₀.1, hp₀.2⟩)
    have hsum_single_e :
        (∑ e ∈ (Finset.Icc 1 n).filter (fun e ↦ p₀ ^ e = n),
          if frob_G0 p₀ ^ e = 1 then
            Real.log p₀ * (if p₀ = d then 1 else (1 - (legendreSym d p₀ : ℝ) ^ e))
          else 0) =
        if frob_G0 p₀ ^ e₀ = 1 then
          Real.log p₀ * (if p₀ = d then 1 else (1 - (legendreSym d p₀ : ℝ) ^ e₀))
        else 0 := by
      refine Finset.sum_eq_single e₀ (fun e he hne ↦ ?_) (fun hnot ↦ ?_)
      · exfalso
        simp only [Finset.mem_filter] at he
        exact hne (Nat.pow_right_injective hp₀_prime.two_le (he.2.trans he₀.2.symm))
      · exfalso
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr he₀.1, he₀.2⟩)
    rw [hsum_single_p, hsum_single_e]
    by_cases hf : frob_G0 p₀ ^ e₀ = 1
    · rw [if_pos hf]
      have hlog_le_n : Real.log (p₀ : ℝ) ≤ (n : ℝ) := by
        have hp_pos : (0 : ℝ) < (p₀ : ℝ) := Nat.cast_pos.mpr hp₀_prime.pos
        have hp_le_n : (p₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hp₀.1.2
        linarith [Real.log_le_sub_one_of_pos hp_pos]
      have hlog_nonneg : 0 ≤ Real.log (p₀ : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hp₀_prime.one_le)
      have hfac_le_2 : (if p₀ = d then (1 : ℝ) else (1 - (legendreSym d p₀ : ℝ) ^ e₀)) ≤ 2 := by
        split_ifs
        · norm_num
        · rcases legendreSym_trichotomy d (p₀ : ℤ) with h0 | h1 | hm1
          · rw [h0]; cases e₀ <;> norm_num
          · rw [h1]; simp
          · rw [hm1]
            have habs : |-(((-1 : ℤ) : ℝ) ^ e₀)| ≤ 1 := by simp
            linarith [le_abs_self (-(((-1 : ℤ) : ℝ) ^ e₀))]
      calc
        Real.log (p₀ : ℝ) * (if p₀ = d then 1 else (1 - (legendreSym d p₀ : ℝ) ^ e₀))
          ≤ Real.log (p₀ : ℝ) * 2 := mul_le_mul_of_nonneg_left hfac_le_2 hlog_nonneg
        _ ≤ (n : ℝ) * 2 := mul_le_mul_of_nonneg_right hlog_le_n (by norm_num)
        _ = 2 * (n : ℝ) := by ring
    · rw [if_neg hf]
      positivity
  · push_neg at hex
    have hzero :
        (∑ p ∈ (Finset.Icc 1 n).filter (fun p ↦ p.Prime ∧ p ∉ S₀),
          ∑ e ∈ (Finset.Icc 1 n).filter (fun e ↦ p ^ e = n),
            if frob_G0 p ^ e = 1 then
              Real.log p * (if p = d then 1 else (1 - (legendreSym d p : ℝ) ^ e))
            else 0) = 0 := by
      refine Finset.sum_eq_zero (fun p hp ↦ ?_)
      have hemp : (Finset.Icc 1 n).filter (fun e ↦ p ^ e = n) = ∅ :=
        by simpa [Finset.not_nonempty_iff_eq_empty] using hex p hp
      rw [hemp, Finset.sum_empty]
    rw [hzero]
    positivity

/-- Logarithmic upper bound `packetPrimePowerWeight S₀ d frob_G0 n ≤ 2 * log n` for `[Fact d.Prime]`
and `1 ≤ n`: the only contribution comes from `n = p ^ e`, and it is at most `2 * log p ≤ 2 * log n`. -/
lemma packetPrimePowerWeight_le_two_mul_log
    {G₀ : Type*} [Group G₀] [DecidableEq G₀]
    (S₀ : Finset ℕ) (d : ℕ) [Fact d.Prime] (frob_G0 : ℕ → G₀)
    {n : ℕ} (hn : 1 ≤ n) :
    packetPrimePowerWeight S₀ d frob_G0 n ≤ 2 * Real.log (n : ℝ) := by
  have hlogn_nonneg : 0 ≤ 2 * Real.log (n : ℝ) :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hn))
  unfold packetPrimePowerWeight
  by_cases hex : ∃ p ∈ (Finset.Icc 1 n).filter (fun p ↦ p.Prime ∧ p ∉ S₀),
      ((Finset.Icc 1 n).filter (fun e ↦ p ^ e = n)).Nonempty
  · obtain ⟨p₀, hp₀, e₀, he₀⟩ := hex
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp₀ he₀
    have hp₀_prime : p₀.Prime := hp₀.2.1
    have hsum_single_p :
        (∑ p ∈ (Finset.Icc 1 n).filter (fun p ↦ p.Prime ∧ p ∉ S₀),
          ∑ e ∈ (Finset.Icc 1 n).filter (fun e ↦ p ^ e = n),
            if frob_G0 p ^ e = 1 then
              Real.log p * (if p = d then 1 else (1 - (legendreSym d p : ℝ) ^ e))
            else 0) =
        ∑ e ∈ (Finset.Icc 1 n).filter (fun e ↦ p₀ ^ e = n),
          if frob_G0 p₀ ^ e = 1 then
            Real.log p₀ * (if p₀ = d then 1 else (1 - (legendreSym d p₀ : ℝ) ^ e))
          else 0 := by
      refine Finset.sum_eq_single p₀ (fun p hp hne ↦ ?_) (fun hnot ↦ ?_)
      · simp only [Finset.mem_filter] at hp
        refine Finset.sum_eq_zero (fun e he ↦ ?_)
        exfalso
        simp only [Finset.mem_filter, Finset.mem_Icc] at he
        have hdvd_pow : p ∣ p₀ ^ e₀ := by
          rw [he₀.2, ← he.2]
          exact dvd_pow_self p (Nat.ne_of_gt he.1.1)
        have hdvd_p₀ : p ∣ p₀ := hp.2.1.dvd_of_dvd_pow hdvd_pow
        exact hne ((hp₀_prime.dvd_iff_eq hp.2.1.ne_one).mp hdvd_p₀).symm
      · exfalso
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hp₀.1, hp₀.2⟩)
    have hsum_single_e :
        (∑ e ∈ (Finset.Icc 1 n).filter (fun e ↦ p₀ ^ e = n),
          if frob_G0 p₀ ^ e = 1 then
            Real.log p₀ * (if p₀ = d then 1 else (1 - (legendreSym d p₀ : ℝ) ^ e))
          else 0) =
        if frob_G0 p₀ ^ e₀ = 1 then
          Real.log p₀ * (if p₀ = d then 1 else (1 - (legendreSym d p₀ : ℝ) ^ e₀))
        else 0 := by
      refine Finset.sum_eq_single e₀ (fun e he hne ↦ ?_) (fun hnot ↦ ?_)
      · exfalso
        simp only [Finset.mem_filter] at he
        exact hne (Nat.pow_right_injective hp₀_prime.two_le (he.2.trans he₀.2.symm))
      · exfalso
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr he₀.1, he₀.2⟩)
    rw [hsum_single_p, hsum_single_e]
    by_cases hf : frob_G0 p₀ ^ e₀ = 1
    · rw [if_pos hf]
      have hlog_le_n : Real.log (p₀ : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hp₀_prime.pos) (by exact_mod_cast hp₀.1.2)
      have hlog_nonneg : 0 ≤ Real.log (p₀ : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hp₀_prime.one_le)
      have hfac_le_2 : (if p₀ = d then (1 : ℝ) else (1 - (legendreSym d p₀ : ℝ) ^ e₀)) ≤ 2 := by
        split_ifs
        · norm_num
        · rcases legendreSym_trichotomy d (p₀ : ℤ) with h0 | h1 | hm1
          · rw [h0]; cases e₀ <;> norm_num
          · rw [h1]; simp
          · rw [hm1]
            have habs : |-(((-1 : ℤ) : ℝ) ^ e₀)| ≤ 1 := by simp
            linarith [le_abs_self (-(((-1 : ℤ) : ℝ) ^ e₀))]
      calc
        Real.log (p₀ : ℝ) * (if p₀ = d then 1 else (1 - (legendreSym d p₀ : ℝ) ^ e₀))
          ≤ Real.log (p₀ : ℝ) * 2 := mul_le_mul_of_nonneg_left hfac_le_2 hlog_nonneg
        _ ≤ Real.log (n : ℝ) * 2 := mul_le_mul_of_nonneg_right hlog_le_n (by norm_num)
        _ = 2 * Real.log (n : ℝ) := by ring
    · rw [if_neg hf]
      exact hlogn_nonneg
  · push_neg at hex
    have hzero :
        (∑ p ∈ (Finset.Icc 1 n).filter (fun p ↦ p.Prime ∧ p ∉ S₀),
          ∑ e ∈ (Finset.Icc 1 n).filter (fun e ↦ p ^ e = n),
            if frob_G0 p ^ e = 1 then
              Real.log p * (if p = d then 1 else (1 - (legendreSym d p : ℝ) ^ e))
            else 0) = 0 := by
      refine Finset.sum_eq_zero (fun p hp ↦ ?_)
      have hemp : (Finset.Icc 1 n).filter (fun e ↦ p ^ e = n) = ∅ :=
        by simpa [Finset.not_nonempty_iff_eq_empty] using hex p hp
      rw [hemp, Finset.sum_empty]
    rw [hzero]
    exact hlogn_nonneg

/-- Measurability of `v ↦ centeredRemainder w G_card κ_const (Real.exp v)` on `ℝ`. -/
lemma measurable_centeredRemainder_exp (w : ℕ → ℝ) (G_card κ_const : ℝ) :
    Measurable (fun v : ℝ ↦ centeredRemainder w G_card κ_const (Real.exp v)) := by
  let f₀ : ℕ → ℝ := fun k ↦ ∑ n ∈ Finset.Icc 1 k, w n / (n : ℝ)
  let f₁ : ℕ → ℝ := fun k ↦ ∑ n ∈ Finset.Icc 1 k, w n
  have heq : (fun v : ℝ ↦ centeredRemainder w G_card κ_const (Real.exp v)) =
      fun v : ℝ ↦
        f₀ ⌊Real.exp v⌋₊ - f₁ ⌊Real.exp v⌋₊ / Real.exp v - v / G_card - κ_const := by
    ext v
    unfold centeredRemainder
    rw [weightedPartialSum_eq_sub_momentPartialSum w (Real.exp_pos v), Real.log_exp]
    simp [momentPartialSum, f₀, f₁]
    refine Finset.sum_congr rfl (fun k hk ↦ ?_)
    have hk0 : (k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
    exact div_mul_cancel₀ (w k) hk0
  rw [heq]
  fun_prop

lemma abs_momentPartialSum_exp_le
    {w : ℕ → ℝ} (hw_nonneg : ∀ n : ℕ, 1 ≤ n → 0 ≤ w n)
    (hw_le : ∀ n : ℕ, 1 ≤ n → w n ≤ 2 * (n : ℝ))
    (r : ℕ) (v : ℝ) :
    |momentPartialSum w r (Real.exp v)| ≤ 2 * Real.exp v := by
  unfold momentPartialSum
  have hexp_pos : 0 < Real.exp v := Real.exp_pos v
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, w k / (k : ℝ) * (k : ℝ) ^ r := by
    refine Finset.sum_nonneg (fun k hk ↦ ?_)
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    exact mul_nonneg (div_nonneg (hw_nonneg k hk1) (Nat.cast_nonneg k)) (pow_nonneg (Nat.cast_nonneg k) r)
  rw [abs_div, abs_of_nonneg hsum_nonneg, abs_of_pos (pow_pos hexp_pos r),
    div_le_iff₀ (pow_pos hexp_pos r)]
  calc
    (∑ k ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, w k / (k : ℝ) * (k : ℝ) ^ r)
      ≤ ∑ _k ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, (2 * (Real.exp v) ^ r) := by
        refine Finset.sum_le_sum (fun k hk ↦ ?_)
        rw [Finset.mem_Icc] at hk
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk.1
        have hk_le : (k : ℝ) ≤ Real.exp v :=
          (by exact_mod_cast hk.2 : (k : ℝ) ≤ (⌊Real.exp v⌋₊ : ℝ)).trans (Nat.floor_le hexp_pos.le)
        have hdiv_le : w k / (k : ℝ) ≤ 2 := (div_le_iff₀ hk_pos).mpr (hw_le k hk.1)
        exact mul_le_mul hdiv_le (pow_le_pow_left₀ hk_pos.le hk_le r)
          (pow_nonneg hk_pos.le r) (by norm_num)
    _ = ((Finset.Icc 1 ⌊Real.exp v⌋₊).card : ℝ) * (2 * (Real.exp v) ^ r) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.exp v * (2 * (Real.exp v) ^ r) := by
        have hcard : ((Finset.Icc 1 ⌊Real.exp v⌋₊).card : ℝ) ≤ Real.exp v := by
          have hc : (Finset.Icc 1 ⌊Real.exp v⌋₊).card ≤ ⌊Real.exp v⌋₊ := by
            rw [Nat.card_Icc]; omega
          exact (Nat.cast_le.mpr hc).trans (Nat.floor_le hexp_pos.le)
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 * Real.exp v * (Real.exp v) ^ r := by ring

/-- Exponential growth bound `|centeredRemainder w G_card κ_const (exp v)| ≤ (|κ_const| + 5) * exp v`
for `v ≥ 0`, `1 ≤ G_card`, and `0 ≤ w(n) ≤ 2 * n`. -/
lemma abs_centeredRemainder_exp_le
    {w : ℕ → ℝ} {G_card κ_const : ℝ}
    (hG : 1 ≤ G_card)
    (hw_nonneg : ∀ n : ℕ, 1 ≤ n → 0 ≤ w n)
    (hw_le : ∀ n : ℕ, 1 ≤ n → w n ≤ 2 * (n : ℝ))
    {v : ℝ} (hv : 0 ≤ v) :
    |centeredRemainder w G_card κ_const (Real.exp v)| ≤ (|κ_const| + 5) * Real.exp v := by
  unfold centeredRemainder
  rw [weightedPartialSum_eq_sub_momentPartialSum w (Real.exp_pos v), Real.log_exp]
  have hexp_ge1 : 1 ≤ Real.exp v := Real.one_le_exp hv
  have hv_le_exp : v ≤ Real.exp v := (lt_add_one v).le.trans (Real.add_one_le_exp v)
  have hdiv_le : |v / G_card| ≤ Real.exp v := by
    rw [abs_of_nonneg (div_nonneg hv (by linarith))]
    have : v / G_card ≤ v / 1 := by gcongr
    linarith
  have hm0 := abs_momentPartialSum_exp_le hw_nonneg hw_le 0 v
  have hm1 := abs_momentPartialSum_exp_le hw_nonneg hw_le 1 v
  have htri1 := abs_sub (momentPartialSum w 0 (Real.exp v) - momentPartialSum w 1 (Real.exp v) -
    v / G_card) κ_const
  have htri2 := abs_sub (momentPartialSum w 0 (Real.exp v) - momentPartialSum w 1 (Real.exp v))
    (v / G_card)
  have htri3 := abs_sub (momentPartialSum w 0 (Real.exp v)) (momentPartialSum w 1 (Real.exp v))
  have hκ_le : |κ_const| ≤ |κ_const| * Real.exp v :=
    le_mul_of_one_le_right (abs_nonneg κ_const) hexp_ge1
  linarith

/-- Exact Laplace transform of `weightedPartialSum w (Real.exp v)` on `re s > 2` via Fubini /
dominated convergence (`hasSum_integral_of_summable_integral_norm`) and `integral_exp_mul_complex_Ioi`:
`∫_{v > 0} S_w(e^v) e^{(1 - s)v} dv = LSeries (fun n ↦ (w n : ℂ)) s / (s * (s - 1))`. -/
theorem laplace_weightedPartialSum_eq_LSeries_div
    {w : ℕ → ℝ} (hw0 : w 0 = 0)
    (hw_nonneg : ∀ n : ℕ, 1 ≤ n → 0 ≤ w n)
    (hw_le : ∀ n : ℕ, 1 ≤ n → w n ≤ 2 * (n : ℝ))
    {s : ℂ} (hs : 2 < s.re) :
    (∫ v in Set.Ioi (0 : ℝ),
      (weightedPartialSum w (Real.exp v) : ℂ) * Complex.exp ((1 - s) * v)) =
      LSeries (fun n : ℕ ↦ (w n : ℂ)) s / (s * (s - 1)) := by
  let g_term : ℕ → ℝ → ℂ := fun n v ↦
    if n = 0 then 0
    else
      Set.indicator (Set.Ioi (Real.log (n : ℝ)))
        (fun u : ℝ ↦ (w n : ℂ) *
          (((1 / (n : ℂ)) * Complex.exp ((1 - s) * u)) - Complex.exp (-s * u))) v
  have hs_ne0 : s ≠ 0 := by
    intro h0; rw [h0, zero_re] at hs; linarith
  have hs1_ne0 : s - 1 ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [sub_re, one_re, zero_re] at hre
    linarith
  have hre1 : (1 - s).re < 0 := by simp; linarith
  have hre0 : (-s).re < 0 := by simp; linarith
  -- Step 1: Each `g_term n` is integrable on `Ioi 0` with integral `LSeries.term w s n / (s * (s - 1))`
  have hterm_int_and_eq : ∀ n : ℕ,
      IntegrableOn (g_term n) (Set.Ioi 0) ∧
      (∫ v in Set.Ioi (0 : ℝ), g_term n v) =
        LSeries.term (fun k : ℕ ↦ (w k : ℂ)) s n / (s * (s - 1)) := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0
      simp [g_term, LSeries.term]
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hn_cpx_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
      have hinter_eq : Set.Ioi (0 : ℝ) ∩ Set.Ioi (Real.log (n : ℝ)) = Set.Ioi (Real.log (n : ℝ)) := by
        rw [Set.Ioi_inter_Ioi, max_eq_right hlog_nonneg]
      have hi1 : IntegrableOn (fun u : ℝ ↦ (1 / (n : ℂ)) * Complex.exp ((1 - s) * u))
          (Set.Ioi (Real.log (n : ℝ))) :=
        (integrableOn_exp_mul_complex_Ioi hre1 (Real.log (n : ℝ))).const_mul _
      have hi2 : IntegrableOn (fun u : ℝ ↦ Complex.exp (-s * u))
          (Set.Ioi (Real.log (n : ℝ))) :=
        integrableOn_exp_mul_complex_Ioi hre0 (Real.log (n : ℝ))
      have hi_sub : IntegrableOn
          (fun u : ℝ ↦ (w n : ℂ) *
            (((1 / (n : ℂ)) * Complex.exp ((1 - s) * u)) - Complex.exp (-s * u)))
          (Set.Ioi (Real.log (n : ℝ))) := (hi1.sub hi2).const_mul _
      have hint_ind : IntegrableOn (g_term n) (Set.Ioi 0) := by
        dsimp only [g_term]
        simp only [if_neg hn0]
        exact (integrable_indicator_iff measurableSet_Ioi).mpr
          (hi_sub.mono subset_rfl Measure.restrict_le_self)
      refine ⟨hint_ind, ?_⟩
      dsimp only [g_term]
      simp only [if_neg hn0]
      rw [MeasureTheory.setIntegral_indicator measurableSet_Ioi, hinter_eq,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_sub hi1 hi2,
        MeasureTheory.integral_const_mul,
        integral_exp_mul_complex_Ioi hre1 (Real.log (n : ℝ)),
        integral_exp_mul_complex_Ioi hre0 (Real.log (n : ℝ))]
      have hexp1 : (1 / (n : ℂ)) * Complex.exp ((1 - s) * (Real.log (n : ℝ) : ℂ)) =
          (n : ℂ) ^ (-s) := by
        rw [sub_mul, one_mul, Complex.exp_sub, Complex.ofReal_log hn_pos.le, Complex.ofReal_natCast,
          Complex.exp_log hn_cpx_ne, Complex.cpow_def_of_ne_zero hn_cpx_ne,
          show Complex.log (n : ℂ) * -s = -(s * Complex.log (n : ℂ)) by ring, Complex.exp_neg]
        field_simp [hn_cpx_ne]
      have hexp0 : Complex.exp (-s * (Real.log (n : ℝ) : ℂ)) = (n : ℂ) ^ (-s) := by
        rw [Complex.ofReal_log hn_pos.le, Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero hn_cpx_ne,
          mul_comm]
      have h1s_ne : (1 - s : ℂ) ≠ 0 := by
        intro h; apply hs1_ne0; linear_combination -h
      have hns_ne : (-s : ℂ) ≠ 0 := neg_ne_zero.mpr hs_ne0
      have hrew_diff :
          (1 / (n : ℂ)) * (-Complex.exp ((1 - s) * (Real.log (n : ℝ) : ℂ)) / (1 - s)) -
            (-Complex.exp (-s * (Real.log (n : ℝ) : ℂ)) / (-s)) =
          (n : ℂ) ^ (-s) / (s * (s - 1)) := by
        have hpart1 :
            (1 / (n : ℂ)) * (-Complex.exp ((1 - s) * (Real.log (n : ℝ) : ℂ)) / (1 - s)) =
              ((1 / (n : ℂ)) * Complex.exp ((1 - s) * (Real.log (n : ℝ) : ℂ))) / (s - 1) := by
          field_simp [h1s_ne, hs1_ne0, hn_cpx_ne]
          ring
        have hpart2 :
            -Complex.exp (-s * (Real.log (n : ℝ) : ℂ)) / (-s) =
              Complex.exp (-s * (Real.log (n : ℝ) : ℂ)) / s := by
          field_simp [hns_ne, hs_ne0]
        rw [hpart1, hpart2, hexp1, hexp0]
        field_simp [hs_ne0, hs1_ne0]
        ring
      rw [hrew_diff, LSeries.term_of_ne_zero hn0, Complex.cpow_neg]
      ring
  -- Step 2: Summability of `∫_{Ioi 0} ‖g_term n v‖ dv` over `n : ℕ`
  have hsum_norm : Summable (fun n : ℕ ↦ ∫ v in Set.Ioi (0 : ℝ), ‖g_term n v‖) := by
    have hdom_summable : Summable (fun n : ℕ ↦ (4 : ℝ) * (n : ℝ) ^ (1 - s.re)) :=
      (Real.summable_nat_rpow.mpr (by linarith : 1 - s.re < -1)).mul_left 4
    refine Summable.of_nonneg_of_le (fun n ↦ MeasureTheory.setIntegral_nonneg measurableSet_Ioi
      (fun _ _ ↦ norm_nonneg _)) (fun n ↦ ?_) hdom_summable
    by_cases hn0 : n = 0
    · subst hn0
      have hexp_ne : 1 - s.re ≠ 0 := by linarith
      simp [g_term, Real.zero_rpow hexp_ne]
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
      have hinter_eq : Set.Ioi (0 : ℝ) ∩ Set.Ioi (Real.log (n : ℝ)) = Set.Ioi (Real.log (n : ℝ)) := by
        rw [Set.Ioi_inter_Ioi, max_eq_right hlog_nonneg]
      have hnorm_ind : (fun v : ℝ ↦ ‖g_term n v‖) =
          Set.indicator (Set.Ioi (Real.log (n : ℝ)))
            (fun u : ℝ ↦ ‖(w n : ℂ) *
              (((1 / (n : ℂ)) * Complex.exp ((1 - s) * u)) - Complex.exp (-s * u))‖) := by
        ext v
        dsimp only [g_term]
        rw [if_neg hn0, norm_indicator_eq_indicator_norm]
      rw [hnorm_ind, MeasureTheory.setIntegral_indicator measurableSet_Ioi, hinter_eq]
      have hmaj_int : IntegrableOn
          (fun u : ℝ ↦ 2 * Real.exp ((1 - s.re) * u) + 2 * (n : ℝ) * Real.exp (-s.re * u))
          (Set.Ioi (Real.log (n : ℝ))) :=
        ((integrableOn_exp_mul_Ioi (by linarith : 1 - s.re < 0) _).const_mul 2).add
          ((integrableOn_exp_mul_Ioi (by linarith : -s.re < 0) _).const_mul (2 * (n : ℝ)))
      have hpwise : ∀ u ∈ Set.Ioi (Real.log (n : ℝ)),
          ‖(w n : ℂ) * (((1 / (n : ℂ)) * Complex.exp ((1 - s) * u)) - Complex.exp (-s * u))‖ ≤
            2 * Real.exp ((1 - s.re) * u) + 2 * (n : ℝ) * Real.exp (-s.re * u) := by
        intro u _
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nonneg n hn1)]
        have htri := norm_sub_le ((1 / (n : ℂ)) * Complex.exp ((1 - s) * u)) (Complex.exp (-s * u))
        have hn1_norm : ‖(1 / (n : ℂ)) * Complex.exp ((1 - s) * u)‖ =
            (1 / (n : ℝ)) * Real.exp ((1 - s.re) * u) := by
          rw [norm_mul, Complex.norm_exp]
          simp [abs_of_pos hn_pos, sub_re]
        have hn0_norm : ‖Complex.exp (-s * u)‖ = Real.exp (-s.re * u) := by
          rw [Complex.norm_exp]
          simp
        rw [hn1_norm, hn0_norm] at htri
        have hw_mul := mul_le_mul (hw_le n hn1) htri (norm_nonneg _) (by positivity)
        have hrhs : (2 * (n : ℝ)) *
            ((1 / (n : ℝ)) * Real.exp ((1 - s.re) * u) + Real.exp (-s.re * u)) =
            2 * Real.exp ((1 - s.re) * u) + 2 * (n : ℝ) * Real.exp (-s.re * u) := by
          field_simp [hn_pos.ne']
        linarith
      have hint_norm : IntegrableOn
          (fun u : ℝ ↦ ‖(w n : ℂ) *
            (((1 / (n : ℂ)) * Complex.exp ((1 - s) * u)) - Complex.exp (-s * u))‖)
          (Set.Ioi (Real.log (n : ℝ))) := by
        have h_ind : IntegrableOn (fun v : ℝ ↦ ‖g_term n v‖) (Set.Ioi 0) :=
          (hterm_int_and_eq n).1.norm
        have h_ind2 : IntegrableOn
            (Set.indicator (Set.Ioi (Real.log (n : ℝ)))
              (fun u : ℝ ↦ ‖(w n : ℂ) *
                (((1 / (n : ℂ)) * Complex.exp ((1 - s) * u)) - Complex.exp (-s * u))‖))
            (Set.Ioi 0) := by
          rw [← hnorm_ind]
          exact h_ind
        have h_sub := h_ind2.mono_set (show Set.Ioi (Real.log (n : ℝ)) ⊆ Set.Ioi 0 by
          intro x hx; exact lt_of_le_of_lt hlog_nonneg hx)
        exact h_sub.congr_fun (fun u hu ↦ Set.indicator_of_mem hu _) measurableSet_Ioi
      refine (MeasureTheory.setIntegral_mono_on hint_norm hmaj_int measurableSet_Ioi hpwise).trans ?_
      rw [MeasureTheory.integral_add
          ((integrableOn_exp_mul_Ioi (by linarith) _).const_mul 2)
          ((integrableOn_exp_mul_Ioi (by linarith) _).const_mul (2 * (n : ℝ))),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        integral_exp_mul_Ioi (by linarith : 1 - s.re < 0) (Real.log (n : ℝ)),
        integral_exp_mul_Ioi (by linarith : -s.re < 0) (Real.log (n : ℝ))]
      have hrpow1 : Real.exp ((1 - s.re) * Real.log (n : ℝ)) = (n : ℝ) ^ (1 - s.re) := by
        rw [Real.rpow_def_of_pos hn_pos, mul_comm]
      have hrpow2 : (n : ℝ) * Real.exp (-s.re * Real.log (n : ℝ)) = (n : ℝ) ^ (1 - s.re) := by
        rw [Real.rpow_def_of_pos hn_pos,
          show Real.log (n : ℝ) * (1 - s.re) = Real.log (n : ℝ) + -s.re * Real.log (n : ℝ) by ring,
          Real.exp_add, Real.exp_log hn_pos]
      have hd1 : -Real.exp ((1 - s.re) * Real.log (n : ℝ)) / (1 - s.re) ≤ (n : ℝ) ^ (1 - s.re) := by
        rw [hrpow1, div_le_iff_of_neg (by linarith : 1 - s.re < 0)]
        nlinarith [Real.rpow_pos_of_pos hn_pos (1 - s.re)]
      have hd2 : 2 * (n : ℝ) * (-Real.exp (-s.re * Real.log (n : ℝ)) / (-s.re)) ≤
          2 * (n : ℝ) ^ (1 - s.re) := by
        have hrew : 2 * (n : ℝ) * (-Real.exp (-s.re * Real.log (n : ℝ)) / (-s.re)) =
            2 * ((n : ℝ) * Real.exp (-s.re * Real.log (n : ℝ))) / s.re := by ring
        rw [hrew, hrpow2, div_le_iff₀ (by linarith : 0 < s.re)]
        nlinarith [Real.rpow_pos_of_pos hn_pos (1 - s.re)]
      linarith
  -- Step 3: Pointwise a.e. equality on `Ioi 0` (`v ∉ Real.log '' ℕ` or check at boundary `v = log n` where term = 0!)
  have hpwise_sum : ∀ v ∈ Set.Ioi (0 : ℝ),
      HasSum (fun n : ℕ ↦ g_term n v)
        ((weightedPartialSum w (Real.exp v) : ℂ) * Complex.exp ((1 - s) * v)) := by
    intro v hv
    rw [Set.mem_Ioi] at hv
    have hexp_pos : 0 < Real.exp v := Real.exp_pos v
    have hzero_out : ∀ n ∉ Finset.Icc 1 ⌊Real.exp v⌋₊, g_term n v = 0 := by
      intro n hnot
      by_cases hn0 : n = 0
      · simp [g_term, hn0]
      · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
        have hn_gt : ⌊Real.exp v⌋₊ < n := by
          rw [Finset.mem_Icc] at hnot
          omega
        have hexp_lt : Real.exp v < (n : ℝ) := Nat.lt_of_floor_lt hn_gt
        have hv_lt_log : v < Real.log (n : ℝ) :=
          (Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hn1)).mpr hexp_lt
        dsimp only [g_term]
        rw [if_neg hn0, Set.indicator_of_notMem
          (show v ∉ Set.Ioi (Real.log (n : ℝ)) from not_lt.mpr hv_lt_log.le)]
    have hfin_eq :
        (∑ n ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, g_term n v) =
          (weightedPartialSum w (Real.exp v) : ℂ) * Complex.exp ((1 - s) * v) := by
      unfold weightedPartialSum
      rw [if_neg (not_le.mpr hexp_pos), Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun n hn ↦ ?_)
      rw [Finset.mem_Icc] at hn
      have hn0 : n ≠ 0 := Nat.ne_of_gt hn.1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn.1
      have hn_le_exp : (n : ℝ) ≤ Real.exp v :=
        (by exact_mod_cast hn.2 : (n : ℝ) ≤ (⌊Real.exp v⌋₊ : ℝ)).trans (Nat.floor_le hexp_pos.le)
      have hlog_le_v : Real.log (n : ℝ) ≤ v := (Real.log_le_iff_le_exp hn_pos).mpr hn_le_exp
      dsimp only [g_term]
      rw [if_neg hn0]
      rcases lt_or_eq_of_le hlog_le_v with hlt | heq_v
      · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hlt)]
        have hdiv_le : 1 / Real.exp v ≤ 1 / (n : ℝ) := by
          simpa only [one_div] using inv_anti₀ hn_pos hn_le_exp
        rw [max_eq_left (sub_nonneg.mpr hdiv_le)]
        push_cast
        have hexp_split : (Complex.exp (v : ℂ))⁻¹ * Complex.exp ((1 - s) * v) =
            Complex.exp (-s * v) := by
          rw [← Complex.exp_neg, ← Complex.exp_add]
          congr 1
          ring
        calc
          (w n : ℂ) * ((1 / (n : ℂ)) * Complex.exp ((1 - s) * v) - Complex.exp (-s * v))
            = (w n : ℂ) * ((1 / (n : ℂ)) * Complex.exp ((1 - s) * v) -
                (Complex.exp (v : ℂ))⁻¹ * Complex.exp ((1 - s) * v)) := by rw [hexp_split]
          _ = (w n : ℂ) * (1 / (n : ℂ) - 1 / Complex.exp (v : ℂ)) * Complex.exp ((1 - s) * v) := by
              ring
      · subst heq_v
        rw [Set.indicator_of_notMem
            (by simp : Real.log (n : ℝ) ∉ Set.Ioi (Real.log (n : ℝ))),
          Real.exp_log hn_pos, sub_self, max_self]
        simp
    rw [← hfin_eq]
    exact hasSum_sum_of_ne_finset_zero hzero_out
  -- Step 4: Conclude via `hasSum_integral_of_summable_integral_norm`
  have hFubini := MeasureTheory.hasSum_integral_of_summable_integral_norm
    (μ := MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)))
    (fun n ↦ (hterm_int_and_eq n).1) hsum_norm
  have hint_sum_eq :
      (∫ v in Set.Ioi (0 : ℝ), ∑' n : ℕ, g_term n v) =
        ∫ v in Set.Ioi (0 : ℝ),
          (weightedPartialSum w (Real.exp v) : ℂ) * Complex.exp ((1 - s) * v) :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
      (fun v hv ↦ (hpwise_sum v hv).tsum_eq)
  rw [← hint_sum_eq, ← hFubini.tsum_eq]
  have htsum_terms :
      (∑' n : ℕ, ∫ v in Set.Ioi (0 : ℝ), g_term n v) =
        ∑' n : ℕ, LSeries.term (fun k : ℕ ↦ (w k : ℂ)) s n / (s * (s - 1)) :=
    tsum_congr (fun n ↦ (hterm_int_and_eq n).2)
  rw [htsum_terms, tsum_div_const]
  rfl

/-- **General `IsPolar` assembly from an L-series logarithmic-derivative identity**:
Given `w : ℕ → ℝ` (`w 0 = 0`, `0 ≤ w n ≤ 2 * n`), `1 ≤ G_card`, and a meromorphic function `Q : ℂ → ℂ`
analytic on `{s | 1 ≤ s.re}` such that `LSeries w s = Q s + s / (G_card * (s - 1))` for `2 < s.re`
and `(z - ρ) * Q z → R_Q ρ` for `0 < ρ.re`, the centered remainder
`v ↦ centeredRemainder w G_card (Q 1).re (exp v)` satisfies `IsPolar` with residue
`ρ ↦ if 1 ≤ ρ.re then 0 else -R_Q ρ / (ρ * (1 - ρ))`! -/
theorem isPolar_of_LSeries_eq_add_pole
    {w : ℕ → ℝ} {G_card : ℝ} {Q R_Q : ℂ → ℂ}
    (hw0 : w 0 = 0)
    (hG : 1 ≤ G_card)
    (hw_nonneg : ∀ n : ℕ, 1 ≤ n → 0 ≤ w n)
    (hw_le : ∀ n : ℕ, 1 ≤ n → w n ≤ 2 * (n : ℝ))
    (hQ_mero : Meromorphic Q)
    (hQ_ana : AnalyticOnNhd ℂ Q {s : ℂ | 1 ≤ s.re})
    (hLSeries : ∀ s : ℂ, 2 < s.re →
      LSeries (fun n : ℕ ↦ (w n : ℂ)) s = Q s + s / ((G_card : ℂ) * (s - 1)))
    (hQ_res : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 →
      Tendsto (fun z : ℂ ↦ (z - ρ) * Q z) (nhdsWithin ρ {ρ}ᶜ) (nhds (R_Q ρ))) :
    let κ : ℝ := (Q 1).re
    IsPolar (fun v : ℝ ↦ centeredRemainder w G_card κ (Real.exp v))
      (fun ρ : ℂ ↦ if 1 ≤ ρ.re then 0 else -R_Q ρ / (ρ * (1 - ρ))) := by
  intro κ
  have hG_ne : (G_card : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  let A_fn : ℂ → ℂ := fun s ↦ Q s / s - (κ : ℂ)
  have hA_ana : AnalyticOnNhd ℂ A_fn {s : ℂ | 1 ≤ s.re} := by
    intro s hs
    have hs_ne0 : s ≠ 0 := by
      intro h0; rw [h0] at hs; norm_num at hs
    exact ((hQ_ana s hs).div analyticAt_id hs_ne0).sub analyticAt_const
  let Φ : ℂ → ℂ := fun s ↦ if s = 1 then deriv A_fn 1 else A_fn s / (s - 1)
  -- Step 1: Laplace integral identity on `2 < s.re`
  have hlap : ∀ s : ℂ, 2 < s.re →
      Φ s = ∫ v in Set.Ioi (0 : ℝ),
        (centeredRemainder w G_card κ (Real.exp v) : ℂ) * Complex.exp ((1 - s) * v) := by
    intro s hs
    have hs_ne1 : s ≠ 1 := by
      intro h1; rw [h1, one_re] at hs; linarith
    have hs_ne0 : s ≠ 0 := by
      intro h0; rw [h0, zero_re] at hs; linarith
    have hs1_ne0 : s - 1 ≠ 0 := sub_ne_zero.mpr hs_ne1
    have hre_neg : (-(s - 1)).re < 0 := by simp; linarith
    have hpow0 := laplace_pow hre_neg 0
    have hpow1 := laplace_pow hre_neg 1
    have hint_w : IntegrableOn
        (fun v : ℝ ↦ (weightedPartialSum w (Real.exp v) : ℂ) * Complex.exp ((1 - s) * v))
        (Set.Ioi 0) := by
      have hmeas_w : Measurable (fun v : ℝ ↦ weightedPartialSum w (Real.exp v)) := by
        have hm := measurable_centeredRemainder_exp w 1 0
        have heq_w : (fun v : ℝ ↦ weightedPartialSum w (Real.exp v)) =
            fun v : ℝ ↦ centeredRemainder w 1 0 (Real.exp v) + v := by
          ext v; unfold centeredRemainder; rw [Real.log_exp]; ring
        rw [heq_w]
        exact hm.add measurable_id
      have habs_w : ∀ v ≥ 0, |weightedPartialSum w (Real.exp v)| ≤ 4 * Real.exp v := by
        intro v _
        rw [weightedPartialSum_eq_sub_momentPartialSum w (Real.exp_pos v)]
        linarith [abs_sub (momentPartialSum w 0 (Real.exp v)) (momentPartialSum w 1 (Real.exp v)),
          abs_momentPartialSum_exp_le hw_nonneg hw_le 0 v,
          abs_momentPartialSum_exp_le hw_nonneg hw_le 1 v]
      exact integrableOn_laplace_of_abs_le hmeas_w habs_w hs
    have hint_v : IntegrableOn
        (fun v : ℝ ↦ ((v / G_card : ℝ) : ℂ) * Complex.exp ((1 - s) * v))
        (Set.Ioi 0) := by
      have h1 : IntegrableOn (fun v : ℝ ↦ (v : ℂ) ^ 1 * Complex.exp (-(s - 1) * v)) (Set.Ioi 0) :=
        Integrable.of_integral_ne_zero (hpow1.trans_ne (div_ne_zero (by simp) (pow_ne_zero _ hs1_ne0)))
      have heq_v : (fun v : ℝ ↦ ((v / G_card : ℝ) : ℂ) * Complex.exp ((1 - s) * v)) =
          fun v : ℝ ↦ ((G_card : ℂ))⁻¹ * ((v : ℂ) ^ 1 * Complex.exp (-(s - 1) * v)) := by
        ext v; push_cast; ring_nf
      rw [heq_v]
      exact h1.const_mul _
    have hint_k : IntegrableOn
        (fun v : ℝ ↦ (κ : ℂ) * Complex.exp ((1 - s) * v)) (Set.Ioi 0) := by
      have heq_k : (fun v : ℝ ↦ (κ : ℂ) * Complex.exp ((1 - s) * v)) =
          fun v : ℝ ↦ (κ : ℂ) * Complex.exp ((1 - s) * v) := rfl
      exact (integrableOn_exp_mul_complex_Ioi (by simp; linarith) 0).const_mul _
    have hsplit_fn :
        (fun v : ℝ ↦ (centeredRemainder w G_card κ (Real.exp v) : ℂ) * Complex.exp ((1 - s) * v)) =
          fun v : ℝ ↦
            ((weightedPartialSum w (Real.exp v) : ℂ) * Complex.exp ((1 - s) * v) -
              ((v / G_card : ℝ) : ℂ) * Complex.exp ((1 - s) * v)) -
            (κ : ℂ) * Complex.exp ((1 - s) * v) := by
      ext v
      unfold centeredRemainder
      rw [Real.log_exp]
      push_cast
      ring
    have hI1 :
        (∫ v in Set.Ioi (0 : ℝ),
          (((weightedPartialSum w (Real.exp v) : ℂ) * Complex.exp ((1 - s) * v) -
              ((v / G_card : ℝ) : ℂ) * Complex.exp ((1 - s) * v)) -
            (κ : ℂ) * Complex.exp ((1 - s) * v))) =
          (∫ v in Set.Ioi (0 : ℝ),
            ((weightedPartialSum w (Real.exp v) : ℂ) * Complex.exp ((1 - s) * v) -
              ((v / G_card : ℝ) : ℂ) * Complex.exp ((1 - s) * v))) -
          ∫ v in Set.Ioi (0 : ℝ), (κ : ℂ) * Complex.exp ((1 - s) * v) :=
      MeasureTheory.integral_sub (hint_w.sub hint_v) hint_k
    have hI2 :
        (∫ v in Set.Ioi (0 : ℝ),
            ((weightedPartialSum w (Real.exp v) : ℂ) * Complex.exp ((1 - s) * v) -
              ((v / G_card : ℝ) : ℂ) * Complex.exp ((1 - s) * v))) =
          (∫ v in Set.Ioi (0 : ℝ),
            (weightedPartialSum w (Real.exp v) : ℂ) * Complex.exp ((1 - s) * v)) -
          ∫ v in Set.Ioi (0 : ℝ), ((v / G_card : ℝ) : ℂ) * Complex.exp ((1 - s) * v) :=
      MeasureTheory.integral_sub hint_w hint_v
    rw [hsplit_fn, hI1, hI2,
      laplace_weightedPartialSum_eq_LSeries_div hw0 hw_nonneg hw_le hs, hLSeries s hs]
    have hv_val :
        (∫ v in Set.Ioi (0 : ℝ), ((v / G_card : ℝ) : ℂ) * Complex.exp ((1 - s) * v)) =
          1 / ((G_card : ℂ) * (s - 1) ^ 2) := by
      have heq_v : (fun v : ℝ ↦ ((v / G_card : ℝ) : ℂ) * Complex.exp ((1 - s) * v)) =
          fun v : ℝ ↦ ((G_card : ℂ))⁻¹ * ((v : ℂ) ^ 1 * Complex.exp (-(s - 1) * v)) := by
        ext v; push_cast; ring_nf
      rw [heq_v, MeasureTheory.integral_const_mul, hpow1]
      simp only [Nat.factorial_one, Nat.cast_one]
      field_simp [hG_ne, hs1_ne0]
    have hk_val :
        (∫ v in Set.Ioi (0 : ℝ), (κ : ℂ) * Complex.exp ((1 - s) * v)) =
          (κ : ℂ) / (s - 1) := by
      rw [MeasureTheory.integral_const_mul,
        integral_exp_mul_complex_Ioi (by simp; linarith : (1 - s).re < 0) 0]
      have h1s_ne : (1 - s : ℂ) ≠ 0 := by
        intro h; apply hs1_ne0; linear_combination -h
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      field_simp [h1s_ne, hs1_ne0]
      ring
    rw [hv_val, hk_val]
    dsimp only [Φ, A_fn]
    rw [if_neg hs_ne1]
    field_simp [hs_ne0, hs1_ne0, hG_ne]
    ring
  -- Step 2: `Q(1)` is real (`(Q 1).im = 0`) because `A_fn x` is real for `x > 2`, hence `A_fn 1 = 0`!
  have hA1_zero : A_fn 1 = 0 := by
    have him_ev : (fun x : ℝ ↦ (A_fn (x : ℂ)).im) =ᶠ[nhds (3 : ℝ)] 0 := by
      filter_upwards [lt_mem_nhds (by norm_num : (2 : ℝ) < 3)] with x hx
      have hx_re : 2 < ((x : ℂ)).re := by simp [hx]
      have hx_ne1 : (x : ℂ) ≠ 1 := by
        intro h1; have := congrArg Complex.re h1; simp at this; linarith
      have hlap_x := hlap (x : ℂ) hx_re
      dsimp only [Φ] at hlap_x
      rw [if_neg hx_ne1] at hlap_x
      have heq_mul : A_fn (x : ℂ) =
          (((x - 1 : ℝ) : ℂ)) *
            ∫ v in Set.Ioi (0 : ℝ),
              ((centeredRemainder w G_card κ (Real.exp v) * Real.exp ((1 - x) * v) : ℝ) : ℂ) := by
        have hx1_ne : (x : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hx_ne1
        have h1 := (div_eq_iff hx1_ne).mp hlap_x
        rw [h1, mul_comm]
        congr 1
        · push_cast; rfl
        · refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun v _ ↦ ?_)
          rw [Complex.ofReal_mul, Complex.ofReal_exp]
          push_cast
          rfl
      rw [heq_mul, integral_complex_ofReal, ← Complex.ofReal_mul, Complex.ofReal_im]
      rfl
    have hA_real_ana : AnalyticOnNhd ℝ (fun x : ℝ ↦ (A_fn (x : ℂ)).im) (Set.Ici 1) :=
      (hA_ana.mono (by rintro _ ⟨x, hx, rfl⟩; simpa using hx)).im_ofReal
    have him_1 : (A_fn 1).im = 0 := by
      have hzero_on := hA_real_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_Ici (by norm_num : (3 : ℝ) ∈ Set.Ici 1) him_ev (Set.mem_Ici.mpr le_rfl : (1 : ℝ) ∈ Set.Ici 1)
      simpa using hzero_on
    apply Complex.ext
    · dsimp [A_fn, κ]
      simp
    · simpa using him_1
  -- Step 3: Analyticity of `(s - 1) * Φ s = A_fn s` on `{s | 1 ≤ s.re}` and meromorphicity of `Φ`
  have hmul_Φ_eq : (fun s : ℂ ↦ (s - 1) * Φ s) = A_fn := by
    ext s
    by_cases hs1 : s = 1
    · subst hs1
      simp [hA1_zero]
    · dsimp only [Φ]
      rw [if_neg hs1, mul_div_cancel₀ _ (sub_ne_zero.mpr hs1)]
  have hΦ_dslope : Φ = dslope A_fn 1 := by
    ext s
    by_cases hs1 : s = 1
    · subst hs1
      simp [Φ, dslope_same]
    · simp [Φ, hs1, dslope_of_ne _ hs1, slope_def_field, hA1_zero]
  have hΦ_ana_at_1 : AnalyticAt ℂ Φ 1 := by
    rw [hΦ_dslope]
    obtain ⟨r_b, hr_pos, hball⟩ := (hA_ana 1 (by simp)).exists_ball_analyticOnNhd
    have hdiff_dslope : DifferentiableOn ℂ (dslope A_fn 1) (Metric.ball 1 r_b) :=
      (differentiableOn_dslope (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos))).mpr
        hball.differentiableOn
    exact (hdiff_dslope.analyticOnNhd Metric.isOpen_ball) 1 (Metric.mem_ball_self hr_pos)
  have hΦ_mero : Meromorphic Φ := by
    intro z
    by_cases hz1 : z = 1
    · subst hz1
      exact hΦ_ana_at_1.meromorphicAt
    · have hmero_div : MeromorphicAt (fun w : ℂ ↦ A_fn w / (w - 1)) z :=
        (((hQ_mero z).div analyticAt_id.meromorphicAt).sub analyticAt_const.meromorphicAt).div
          ((analyticAt_id.sub analyticAt_const).meromorphicAt)
      refine hmero_div.congr ?_
      rw [EventuallyEq, eventually_nhdsWithin_iff]
      filter_upwards [isOpen_ne.mem_nhds hz1] with w hw _
      dsimp only [Φ]
      rw [if_neg hw]
  -- Step 4: Residue limit `(z - ρ) * Φ z → if 1 ≤ ρ.re then 0 else -R_Q ρ / (ρ * (1 - ρ))`
  have hΦ_res : ∀ ρ : ℂ, 0 < ρ.re →
      Tendsto (fun z : ℂ ↦ (z - ρ) * Φ z) (nhdsWithin ρ {ρ}ᶜ)
        (nhds (if 1 ≤ ρ.re then 0 else -R_Q ρ / (ρ * (1 - ρ)))) := by
    intro ρ hρ0
    by_cases hρ1 : 1 ≤ ρ.re
    · rw [if_pos hρ1]
      have hΦ_ana_ρ : AnalyticAt ℂ Φ ρ := by
        by_cases heq1 : ρ = 1
        · subst heq1; exact hΦ_ana_at_1
        · have hne1 : ρ - 1 ≠ 0 := sub_ne_zero.mpr heq1
          have hana_div : AnalyticAt ℂ (fun w : ℂ ↦ A_fn w / (w - 1)) ρ :=
            (hA_ana ρ hρ1).div (analyticAt_id.sub analyticAt_const) hne1
          refine hana_div.congr ?_
          filter_upwards [isOpen_ne.mem_nhds heq1] with w hw
          dsimp only [Φ]
          rw [if_neg hw]
      have hcont : ContinuousAt (fun z : ℂ ↦ (z - ρ) * Φ z) ρ :=
        (continuousAt_id.sub continuousAt_const).mul hΦ_ana_ρ.continuousAt
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · rw [if_neg hρ1]
      have hρ_lt1 : ρ.re < 1 := lt_of_not_ge hρ1
      have hρ_ne1 : ρ ≠ 1 := by
        intro h1; rw [h1, one_re] at hρ_lt1; linarith
      have hρ_ne0 : ρ ≠ 0 := by
        intro h0; rw [h0, zero_re] at hρ0; linarith
      have hlim_Q := hQ_res ρ hρ0 hρ_lt1
      have hlim_id : Tendsto (fun z : ℂ ↦ z * (z - 1)) (nhdsWithin ρ {ρ}ᶜ)
          (nhds (ρ * (ρ - 1))) :=
        tendsto_inf_left (continuousAt_id.mul (continuousAt_id.sub continuousAt_const)).tendsto
      have hlim_sub : Tendsto (fun z : ℂ ↦ (z - ρ) * ((κ : ℂ) / (z - 1))) (nhdsWithin ρ {ρ}ᶜ)
          (nhds 0) := by
        have hc : ContinuousAt (fun z : ℂ ↦ (z - ρ) * ((κ : ℂ) / (z - 1))) ρ :=
          (continuousAt_id.sub continuousAt_const).mul
            (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
              (sub_ne_zero.mpr hρ_ne1))
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hlim_comb :
          Tendsto (fun z : ℂ ↦ ((z - ρ) * Q z) / (z * (z - 1)) - (z - ρ) * ((κ : ℂ) / (z - 1)))
            (nhdsWithin ρ {ρ}ᶜ)
            (nhds (R_Q ρ / (ρ * (ρ - 1)) - 0)) :=
        (hlim_Q.div hlim_id (mul_ne_zero hρ_ne0 (sub_ne_zero.mpr hρ_ne1))).sub hlim_sub
      have hval_eq : R_Q ρ / (ρ * (ρ - 1)) - 0 = -R_Q ρ / (ρ * (1 - ρ)) := by
        have h1_ne : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ_ne1.symm
        have h2_ne : ρ - 1 ≠ 0 := sub_ne_zero.mpr hρ_ne1
        field_simp [hρ_ne0, h1_ne, h2_ne]
        ring
      rw [hval_eq] at hlim_comb
      refine hlim_comb.congr' ?_
      rw [EventuallyEq, eventually_nhdsWithin_iff]
      filter_upwards [isOpen_ne.mem_nhds hρ_ne1, isOpen_ne.mem_nhds hρ_ne0] with z hz1 hz0 _
      dsimp only [Φ, A_fn]
      rw [if_neg hz1]
      have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
      field_simp [hz0, hz1']
  exact ⟨measurable_centeredRemainder_exp w G_card κ,
    |κ| + 5, Φ, hΦ_mero,
    fun v hv ↦ abs_centeredRemainder_exp_le hG hw_nonneg hw_le hv,
    hlap, hmul_Φ_eq.symm ▸ hA_ana, hΦ_res⟩

/-! ### 3. Scalar remainder `R_{d, 1}` via compact's `PrimeError.isPolar_primeError` -/

/-- Exact agreement `packetPrimePowerWeight S₀ d (fun _ ↦ 1) n = lambdaClass d 1 n` when every
bad prime `p ∈ S₀` satisfies `p ≠ d` and `legendreSym d p = 1` (`math/PAPER-readable.md` §4.1). -/
theorem packetPrimePowerWeight_eq_lambdaClass_one
    (S₀ : Finset ℕ) (d : ℕ) [Fact d.Prime]
    (hS₀ : ∀ p ∈ S₀, p ≠ d ∧ legendreSym d (p : ℤ) = 1) (n : ℕ) :
    packetPrimePowerWeight S₀ d (fun _ ↦ (1 : PUnit)) n = lambdaClass d 1 n := by
  by_cases hn2 : n < 2
  · interval_cases n
    · rw [packetPrimePowerWeight_zero]
      simp [lambdaClass]
    · rw [packetPrimePowerWeight_one]
      simp [lambdaClass]
  · have hn_ge2 : 2 ≤ n := le_of_not_gt hn2
    by_cases hpp : IsPrimePow n
    · obtain ⟨p₀, e₀, hp₀_nat, he₀_pos, rfl⟩ := hpp
      have hp₀ : p₀.Prime := hp₀_nat.nat_prime
      have hlam : lambdaClass d 1 (p₀ ^ e₀) =
          Real.log (p₀ : ℝ) * (if p₀ = d then 1 else (1 - (legendreSym d (p₀ : ℤ) : ℝ) ^ e₀)) := by
        unfold lambdaClass
        have hres : @ArithmeticFunction.vonMangoldt.residueClass 1 1 (p₀ ^ e₀) =
            ArithmeticFunction.vonMangoldt (p₀ ^ e₀) :=
          Set.indicator_of_mem (by simp only [Set.mem_setOf_eq]; exact Subsingleton.elim _ _) _
        rw [hres, ArithmeticFunction.vonMangoldt_apply_pow he₀_pos.ne',
          ArithmeticFunction.vonMangoldt_apply_prime hp₀, Nat.cast_pow, map_pow, chiK_eq_legendreSym]
        by_cases hpd : p₀ = d
        · subst hpd
          have hl0 : legendreSym p₀ (p₀ : ℤ) = 0 := (legendreSym.eq_zero_iff p₀ _).mpr (by simp)
          rw [if_pos rfl, hl0, zero_pow he₀_pos.ne', Int.cast_zero, sub_zero]
        · rw [if_neg hpd]
          push_cast
          rfl
      rw [hlam]
      by_cases hpS : p₀ ∈ S₀
      · obtain ⟨hpd_ne, hleg1⟩ := hS₀ p₀ hpS
        rw [if_neg hpd_ne, hleg1]
        simp only [Int.cast_one, one_pow, sub_self, mul_zero]
        unfold packetPrimePowerWeight
        refine Finset.sum_eq_zero (fun p hp ↦ ?_)
        simp only [Finset.mem_filter] at hp
        refine Finset.sum_eq_zero (fun e he ↦ ?_)
        exfalso
        simp only [Finset.mem_filter, Finset.mem_Icc] at he
        have hdvd : p ∣ p₀ ^ e₀ := by
          rw [← he.2]
          exact dvd_pow_self p (Nat.one_le_iff_ne_zero.mp he.1.1)
        have hp_eq : p = p₀ :=
          ((hp₀.dvd_iff_eq hp.2.1.ne_one).mp (hp.2.1.dvd_of_dvd_pow hdvd)).symm
        exact hp.2.2 (hp_eq ▸ hpS)
      · unfold packetPrimePowerWeight
        have hp₀_le : p₀ ≤ p₀ ^ e₀ := Nat.le_self_pow he₀_pos.ne' p₀
        have he₀_le : e₀ ≤ p₀ ^ e₀ := le_of_lt (Nat.lt_pow_self hp₀.one_lt)
        have hsum_p :
            (∑ p ∈ (Finset.Icc 1 (p₀ ^ e₀)).filter (fun p ↦ p.Prime ∧ p ∉ S₀),
              ∑ e ∈ (Finset.Icc 1 (p₀ ^ e₀)).filter (fun e ↦ p ^ e = p₀ ^ e₀),
                if (1 : PUnit) ^ e = 1 then
                  Real.log p * (if p = d then 1 else (1 - (legendreSym d p : ℝ) ^ e))
                else 0) =
            ∑ e ∈ (Finset.Icc 1 (p₀ ^ e₀)).filter (fun e ↦ p₀ ^ e = p₀ ^ e₀),
              Real.log p₀ * (if p₀ = d then 1 else (1 - (legendreSym d p₀ : ℝ) ^ e)) := by
          refine (Finset.sum_eq_single p₀ (fun p hp hne ↦ ?_) (fun hnot ↦ ?_)).trans ?_
          · simp only [Finset.mem_filter] at hp
            refine Finset.sum_eq_zero (fun e he ↦ ?_)
            exfalso
            simp only [Finset.mem_filter, Finset.mem_Icc] at he
            have hdvd : p ∣ p₀ ^ e₀ := by
              rw [← he.2]; exact dvd_pow_self p (Nat.one_le_iff_ne_zero.mp he.1.1)
            exact hne ((hp₀.dvd_iff_eq hp.2.1.ne_one).mp (hp.2.1.dvd_of_dvd_pow hdvd)).symm
          · exfalso
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp₀.one_le, hp₀_le⟩, hp₀, hpS⟩)
          · simp
        rw [hsum_p]
        refine Finset.sum_eq_single e₀ (fun e he hne ↦ ?_) (fun hnot ↦ ?_)
        · exfalso
          simp only [Finset.mem_filter] at he
          exact hne (Nat.pow_right_injective hp₀.two_le he.2)
        · exfalso
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨he₀_pos, he₀_le⟩, rfl⟩)
    · have hlam0 : lambdaClass d 1 n = 0 := by
        unfold lambdaClass
        have hvm0 : ArithmeticFunction.vonMangoldt n = 0 :=
          ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp
        have hres0 : @ArithmeticFunction.vonMangoldt.residueClass 1 1 n = 0 := by
          rw [show @ArithmeticFunction.vonMangoldt.residueClass 1 1 n =
              ArithmeticFunction.vonMangoldt n from Set.indicator_of_mem (by simp only [Set.mem_setOf_eq]; exact Subsingleton.elim _ _) _,
            hvm0]
        simp [hres0]
      rw [hlam0]
      unfold packetPrimePowerWeight
      refine Finset.sum_eq_zero (fun p hp ↦ Finset.sum_eq_zero (fun e he ↦ ?_))
      exfalso
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp he
      exact hpp ⟨p, e, hp.2.1.prime, he.1.1, he.2⟩

/-- **`IsPolar` for the scalar packet remainder `R_{d, 1}` (`κ_1 = -1 - chowlaSelbergConst d`)**:
Proved directly from compact's `PrimeError.isPolar_primeError` (`New.Endgame.PrimeError`). -/
theorem isPolar_scalarPacket
    (S₀ : Finset ℕ) {d : ℕ} [Fact d.Prime]
    (hd8 : d % 8 = 7)
    (hS₀ : ∀ p ∈ S₀, p ≠ d ∧ legendreSym d (p : ℤ) = 1) :
    let w_1 := packetPrimePowerWeight S₀ d (fun _ ↦ (1 : PUnit))
    let κ_1 : ℝ := -1 - chowlaSelbergConst d
    ∃ res_1 : ℂ → ℂ,
      IsPolar (fun v : ℝ ↦ centeredRemainder w_1 1 κ_1 (Real.exp v)) res_1 := by
  intro w_1 κ_1
  have hpol := @isPolar_primeError d _ 1 _ hd8 (Nat.coprime_one_left d)
  have heq_fn :
      (fun v : ℝ ↦ primeError d 1 (Real.exp v)) =
        fun v : ℝ ↦ centeredRemainder w_1 1 κ_1 (Real.exp v) := by
    ext v
    have hexp_pos : 0 < Real.exp v := Real.exp_pos v
    unfold primeError centeredRemainder
    rw [weightedPartialSum_eq_sub_momentPartialSum w_1 hexp_pos, re_logDerivMean_one d]
    have hm_eq : ∀ r : ℕ, lambdaSum d 1 r (Real.exp v) = momentPartialSum w_1 r (Real.exp v) := by
      intro r
      unfold lambdaSum momentPartialSum
      congr 1
      refine Finset.sum_congr rfl (fun k _ ↦ ?_)
      rw [show w_1 k = lambdaClass d 1 k from packetPrimePowerWeight_eq_lambdaClass_one S₀ d hS₀ k]
    rw [hm_eq 0, hm_eq 1, Nat.totient_one, Nat.cast_one]
  rw [heq_fn] at hpol
  exact ⟨_, hpol⟩

/-! ### 4. Clifford–Artin prime-power cancellation and `IsPolar` for `R_{d, G₀}` -/

/-- Exactfinite-truncation sum identity (`math/PAPER-readable.md` §12.3, eq. (12.12)). -/
lemma centeredRemainder_eq_truncSum
    (w : ℕ → ℝ) (G_card κ_const : ℝ) (A : ℕ) {z : ℝ}
    (hz : 0 < z) (hzA : z ≤ (A : ℝ)) :
    centeredRemainder w G_card κ_const z =
      (∑ n ∈ Finset.Icc 1 A, w n * max ((A : ℝ) / (n : ℝ) - (A : ℝ) / z) 0) / (A : ℝ) -
        Real.log z / G_card - κ_const := by
  have hA_pos : 0 < (A : ℝ) := hz.trans_le hzA
  have hA_ne : (A : ℝ) ≠ 0 := ne_of_gt hA_pos
  have hfloor_le : ⌊z⌋₊ ≤ A := Nat.cast_le.mp ((Nat.floor_le hz.le).trans hzA)
  have hsub : Finset.Icc 1 ⌊z⌋₊ ⊆ Finset.Icc 1 A :=
    fun n hn ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2.trans hfloor_le⟩
  have hzero : ∀ n ∈ Finset.Icc 1 A, n ∉ Finset.Icc 1 ⌊z⌋₊ →
      w n * max (1 / (n : ℝ) - 1 / z) 0 = 0 := by
    intro n hn hnot
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_gt : ¬(n ≤ ⌊z⌋₊) := fun hle ↦ hnot (Finset.mem_Icc.mpr ⟨hn1, hle⟩)
    have hz_lt : z < (n : ℝ) := lt_of_not_ge ((Nat.le_floor_iff hz.le).not.mp hn_gt)
    have hdiv_le : 1 / (n : ℝ) ≤ 1 / z := by simpa only [one_div] using inv_anti₀ hz hz_lt.le
    have hmax : max (1 / (n : ℝ) - 1 / z) 0 = 0 := max_eq_right (by linarith)
    rw [hmax, mul_zero]
  have hsum_eq :
      ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, w n * max (1 / (n : ℝ) - 1 / z) 0 =
        (∑ n ∈ Finset.Icc 1 A, w n * max ((A : ℝ) / (n : ℝ) - (A : ℝ) / z) 0) / (A : ℝ) := by
    rw [Finset.sum_subset hsub hzero]
    have hterm : ∀ n ∈ Finset.Icc 1 A,
        w n * max ((A : ℝ) / (n : ℝ) - (A : ℝ) / z) 0 =
          (A : ℝ) * (w n * max (1 / (n : ℝ) - 1 / z) 0) := by
      intro n _
      have hfactor : (A : ℝ) / (n : ℝ) - (A : ℝ) / z = (A : ℝ) * (1 / (n : ℝ) - 1 / z) := by
        ring
      rw [hfactor]
      have hmax : max ((A : ℝ) * (1 / (n : ℝ) - 1 / z)) 0 =
          (A : ℝ) * max (1 / (n : ℝ) - 1 / z) 0 := by
        rw [mul_max_of_nonneg _ _ hA_pos.le, mul_zero]
      rw [hmax]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, mul_div_cancel_left₀ _ hA_ne]
  have hnot_le : ¬(z ≤ 0) := not_le.mpr hz
  unfold centeredRemainder weightedPartialSum
  rw [if_neg hnot_le, hsum_eq]

/-- Formula (4.10) for the Mellin-transform residue of the Clifford packet over `A →* ℂˣ`. -/
def cliffordPacketResidue
    {ι : Type*} [Fintype ι] (G₀_card : ℕ)
    (ordUntwisted ordTwisted : ι → ℂ → ℕ) (s : ℂ) : ℂ :=
  if 1 ≤ s.re then 0
  else
    (∑ ξ : ι, ((ordUntwisted ξ s : ℂ) - (ordTwisted ξ s : ℂ))) /
      ((G₀_card : ℂ) * s * (1 - s))

/-- Real-axis residue nonnegativity (`math/PAPER-readable.md` §12.6, eq. (12.59)). -/
lemma cliffordPacketResidue_re_nonneg_of_real_zeroFree
    {ι : Type*} [Fintype ι] {G₀_card : ℕ} (hG₀ : 0 < G₀_card)
    (ordUntwisted ordTwisted : ι → ℂ → ℕ)
    {β : ℝ} (hβ : 0 < β)
    (havoid : ∀ (u : ℝ), β < u → u < 1 → ∀ ξ : ι, ordTwisted ξ (u : ℂ) = 0) :
    ∀ u : ℝ, β < u → 0 ≤ (cliffordPacketResidue G₀_card ordUntwisted ordTwisted (u : ℂ)).re := by
  intro u hu
  unfold cliffordPacketResidue
  by_cases hu1 : 1 ≤ ((u : ℂ)).re
  · rw [if_pos hu1]
    simp only [zero_re, le_rfl]
  · rw [if_neg hu1]
    have hu_lt1 : u < 1 := by simp only [ofReal_re] at hu1; linarith
    have htwist : ∀ ξ : ι, ordTwisted ξ (u : ℂ) = 0 := havoid u hu hu_lt1
    have hnum_eq :
        (∑ ξ : ι, ((ordUntwisted ξ (u : ℂ) : ℂ) - (ordTwisted ξ (u : ℂ) : ℂ))) =
          ((∑ ξ : ι, (ordUntwisted ξ (u : ℂ) : ℝ) : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl (fun ξ _ ↦ ?_)
      rw [htwist ξ]
      simp only [Nat.cast_zero, sub_zero]
    have hden_pos : 0 < (G₀_card : ℝ) * u * (1 - u) := by
      have hGpos : (0 : ℝ) < (G₀_card : ℝ) := Nat.cast_pos.mpr hG₀
      have h1u : 0 < 1 - u := by linarith
      have hu_pos : 0 < u := hβ.trans hu
      positivity
    have hden_eq : ((G₀_card : ℂ) * (u : ℂ) * (1 - (u : ℂ))) =
        (((G₀_card : ℝ) * u * (1 - u) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hnum_eq, hden_eq, ← Complex.ofReal_div, Complex.ofReal_re]
    exact div_nonneg (Finset.sum_nonneg (fun _ _ ↦ Nat.cast_nonneg _)) hden_pos.le

/-- Putative-zero residue nonvanishing (`math/PAPER-readable.md` §12.6, eq. (12.60)). -/
lemma cliffordPacketResidue_ne_zero_of_pos_order
    {ι : Type*} [Fintype ι] {G₀_card : ℕ} (hG₀ : 0 < G₀_card)
    (ordUntwisted ordTwisted : ι → ℂ → ℕ)
    {ρ : ℂ} (hρ0 : 0 < ρ.re) (hρ1 : ρ.re < 1)
    (htwist : ∀ ξ : ι, ordTwisted ξ ρ = 0)
    (ξ₀ : ι) (hord : 0 < ordUntwisted ξ₀ ρ) :
    cliffordPacketResidue G₀_card ordUntwisted ordTwisted ρ ≠ 0 := by
  unfold cliffordPacketResidue
  rw [if_neg (not_le.mpr hρ1)]
  have hnum_nat_pos : 0 < ∑ ξ : ι, ordUntwisted ξ ρ :=
    lt_of_lt_of_le hord (Finset.single_le_sum (f := fun ξ ↦ ordUntwisted ξ ρ)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ξ₀))
  have hnum_eq :
      (∑ ξ : ι, ((ordUntwisted ξ ρ : ℂ) - (ordTwisted ξ ρ : ℂ))) =
        ((∑ ξ : ι, ordUntwisted ξ ρ : ℕ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun ξ _ ↦ ?_)
    rw [htwist ξ]; simp
  have hnum_ne : (∑ ξ : ι, ((ordUntwisted ξ ρ : ℂ) - (ordTwisted ξ ρ : ℂ))) ≠ 0 := by
    rw [hnum_eq]
    exact Nat.cast_ne_zero.mpr hnum_nat_pos.ne'
  have hG_ne : (G₀_card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hG₀.ne'
  have hρ_ne : ρ ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at hρ0; linarith
  have h1ρ_ne : (1 - ρ : ℂ) ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0; simp at this; linarith
  exact div_ne_zero hnum_ne (mul_ne_zero (mul_ne_zero hG_ne hρ_ne) h1ρ_ne)

/-- `heckeVonMangoldt ψ n = 0` whenever `n` is NOT a prime power (`¬IsPrimePow n`). -/
lemma heckeVonMangoldt_eq_zero_of_not_isPrimePow
    {L : Type u} [Field L] [NumberField L]
    (ψ : FiniteOrderHeckeCharacter L) {n : ℕ} (hn : ¬IsPrimePow n) :
    heckeVonMangoldt ψ n = 0 := by
  unfold heckeVonMangoldt
  by_cases hn2 : n < 2
  · rw [if_pos hn2]
  · rw [if_neg hn2]
    refine (tsum_congr (fun P ↦ ?_)).trans tsum_zero
    refine Finset.sum_eq_zero (fun e he ↦ ?_)
    exfalso
    simp only [Finset.mem_filter, Finset.mem_Icc] at he
    haveI : P.1.IsMaximal := P.2.2.isMaximal P.2.1
    have hnorm_pp : IsPrimePow P.1.absNorm := by
      haveI : P.1.IsPrime := P.2.2
      have hp_prime : (Ideal.under ℤ P.1).absNorm.Prime := Nat.absNorm_under_prime P.1
      exact ⟨(Ideal.under ℤ P.1).absNorm, P.1.inertiaDeg ℤ, hp_prime.prime,
        P.1.inertiaDeg_pos ℤ, Ideal.pow_inertiaDeg _ P.1⟩
    exact hn (he.2 ▸ hnorm_pp.pow (Nat.one_le_iff_ne_zero.mp he.1.1))

/-- **Clifford–Artin prime-power cancellation (`math/PAPER-readable.md` §4.1, eqs. (4.2)–(4.7))**:
Proves that averaging `heckeVonMangoldt (charOfArtin ξ) n - heckeVonMangoldt (twistChar ξ d) n`
across `ξ : A →* ℂˣ` equals `packetPrimePowerWeight S₀ d frob n` for every `n : ℕ`, and deduces
`IsPolar` for `R_{d, G₀}`! -/
theorem isPolar_cliffordPacket
    {K : Type u} [Field K] [NumberField K]
    {G₀ : Type*} [Group G₀] [Fintype G₀] [DecidableEq G₀]
    (A : Subgroup G₀) [A.Normal] [DecidablePred (· ∈ A)]
    {s₀ : G₀} (hs₀ : s₀ ∉ A)
    (hcov : ∀ g : G₀, g ∈ A ∨ s₀⁻¹ * g ∈ A)
    (hab : ∀ x y : A, x * y = y * x)
    (N_ram : ℕ) (S₀ : Finset ℕ)
    (hN_ram_S₀ : ∀ p : ℕ, p.Prime → p ∣ N_ram → p ∈ S₀)
    (frob : ℕ → G₀)
    (charOfArtin : (A →* ℂˣ) → FiniteOrderHeckeCharacter K)
    (twistChar : (A →* ℂˣ) → ℕ → FiniteOrderHeckeCharacter K)
    {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 7) (hcop_ram : N_ram.Coprime d)
    (hS₀_leg : ∀ p ∈ S₀, p ≠ d ∧ legendreSym d (p : ℤ) = 1)
    (htriv_iff : ∀ ξ : A →* ℂˣ, (charOfArtin ξ).IsPrincipal ↔ ξ = 1)
    (htwist_nontriv : ∀ ξ : A →* ℂˣ, ¬(twistChar ξ d).IsPrincipal)
    (hram_cancel : ∀ (ξ : A →* ℂˣ) (p : ℕ), p.Prime → p ∣ N_ram →
      legendreSym d (p : ℤ) = 1 → ∀ e : ℕ, 1 ≤ e →
        heckeVonMangoldt (charOfArtin ξ) (p ^ e) =
          heckeVonMangoldt (twistChar ξ d) (p ^ e))
    (hunram_trace : ∀ (ξ : A →* ℂˣ) (p : ℕ), p.Prime → ¬(p ∣ N_ram) → ∀ e : ℕ, 1 ≤ e →
      heckeVonMangoldt (charOfArtin ξ) (p ^ e) -
        heckeVonMangoldt (twistChar ξ d) (p ^ e) =
      inducedTrace A s₀ ξ (frob p ^ e) * (Real.log (p : ℝ) : ℂ) *
        (if p = d then 1 else (1 - (legendreSym d (p : ℤ) : ℂ) ^ e))) :
    letI : CommGroup A := { (inferInstance : Group A) with mul_comm := hab }
    let dualCard := Fintype.card (A →* ℂˣ)
    let G_eff : ℕ := 2 * dualCard
    let w_G0 := packetPrimePowerWeight S₀ d frob
    let ordUntwisted : (A →* ℂˣ) → ℂ → ℕ := fun ξ s ↦ analyticOrderNatAt (entireHeckeL (charOfArtin ξ)) s
    let ordTwisted : (A →* ℂˣ) → ℂ → ℕ := fun ξ s ↦ analyticOrderNatAt (entireHeckeL (twistChar ξ d)) s
    ∃ κ_G0 : ℝ,
      0 < G_eff ∧
      (∀ (ξ : A →* ℂˣ) (ρ : ℂ), 0 < ρ.re → ρ.re < 1 →
        ((charOfArtin ξ).LFunction ρ = 0 → 0 < ordUntwisted ξ ρ) ∧
        (0 < ordTwisted ξ ρ → (twistChar ξ d).LFunction ρ = 0)) ∧
      IsPolar (fun v : ℝ ↦ centeredRemainder w_G0 (G_eff : ℝ) κ_G0 (Real.exp v))
        (cliffordPacketResidue G_eff ordUntwisted ordTwisted) := by
  letI : CommGroup A := { (inferInstance : Group A) with mul_comm := hab }
  let dualCard := Fintype.card (A →* ℂˣ)
  let G_eff : ℕ := 2 * dualCard
  let w_G0 := packetPrimePowerWeight S₀ d frob
  let ordUntwisted : (A →* ℂˣ) → ℂ → ℕ := fun ξ s ↦ analyticOrderNatAt (entireHeckeL (charOfArtin ξ)) s
  let ordTwisted : (A →* ℂˣ) → ℂ → ℕ := fun ξ s ↦ analyticOrderNatAt (entireHeckeL (twistChar ξ d)) s
  have hdual_pos : 0 < dualCard := Fintype.card_pos_iff.mpr ⟨1⟩
  have hGeff_pos : 0 < G_eff := Nat.mul_pos two_pos hdual_pos
  have hGeff_ge1 : (1 : ℝ) ≤ (G_eff : ℝ) := by exact_mod_cast hGeff_pos
  have hsep : ∀ a : A, a ≠ 1 → ∃ ξ₀ : A →* ℂˣ, ξ₀ a ≠ 1 :=
    fun a ha ↦ exists_char_ne_one_of_ne_one ha
  -- Step 1: Pointwise Dirichlet-coefficient identity `∑_ξ (Λ_ξ(n) - Λ_{ξ, d}(n)) / G_eff = w_G0 n`
  have hw_coeff : ∀ n : ℕ,
      (∑ ξ : A →* ℂˣ,
        (heckeVonMangoldt (charOfArtin ξ) n - heckeVonMangoldt (twistChar ξ d) n)) /
          (G_eff : ℂ) = (w_G0 n : ℂ) := by
    intro n
    have hGeff_cast : (G_eff : ℂ) = 2 * (dualCard : ℂ) := by push_cast [G_eff]; rfl
    by_cases hpp : IsPrimePow n
    · obtain ⟨p₀, e₀, hp₀_nat, he₀_pos, rfl⟩ := hpp
      have hp₀ : p₀.Prime := hp₀_nat.nat_prime
      by_cases hpS : p₀ ∈ S₀
      · -- `p₀ ∈ S₀`: `w_G0 (p₀ ^ e₀) = 0`, and each term vanishes!
        obtain ⟨hpd_ne, hleg1⟩ := hS₀_leg p₀ hpS
        have hw_zero : w_G0 (p₀ ^ e₀) = 0 := by
          dsimp only [w_G0, packetPrimePowerWeight]
          refine Finset.sum_eq_zero (fun p hp ↦ Finset.sum_eq_zero (fun e he ↦ ?_))
          exfalso
          simp only [Finset.mem_filter, Finset.mem_Icc] at hp he
          have hdvd : p ∣ p₀ ^ e₀ := by
            rw [← he.2]; exact dvd_pow_self p (Nat.one_le_iff_ne_zero.mp he.1.1)
          have hp_eq : p = p₀ :=
            ((hp₀.dvd_iff_eq hp.2.1.ne_one).mp (hp.2.1.dvd_of_dvd_pow hdvd)).symm
          exact hp.2.2 (hp_eq ▸ hpS)
        rw [hw_zero, Complex.ofReal_zero]
        have hnum_zero :
            (∑ ξ : A →* ℂˣ,
              (heckeVonMangoldt (charOfArtin ξ) (p₀ ^ e₀) -
                heckeVonMangoldt (twistChar ξ d) (p₀ ^ e₀))) = 0 := by
          refine Finset.sum_eq_zero (fun ξ _ ↦ ?_)
          by_cases hdvd_ram : p₀ ∣ N_ram
          · exact sub_eq_zero.mpr (hram_cancel ξ p₀ hp₀ hdvd_ram hleg1 e₀ he₀_pos)
          · rw [hunram_trace ξ p₀ hp₀ hdvd_ram e₀ he₀_pos, if_neg hpd_ne, hleg1]
            simp
        rw [hnum_zero, zero_div]
      · -- `p₀ ∉ S₀`: `¬(p₀ ∣ N_ram)`, apply `hunram_trace` and `sum_inducedTrace_eq_ite`!
        have hndvd_ram : ¬(p₀ ∣ N_ram) := fun hdvd ↦ hpS (hN_ram_S₀ p₀ hp₀ hdvd)
        have hw_val :
            w_G0 (p₀ ^ e₀) =
              if frob p₀ ^ e₀ = 1 then
                Real.log (p₀ : ℝ) * (if p₀ = d then 1 else (1 - (legendreSym d p₀ : ℝ) ^ e₀))
              else 0 := by
          dsimp only [w_G0, packetPrimePowerWeight]
          have hp₀_le : p₀ ≤ p₀ ^ e₀ := Nat.le_self_pow he₀_pos.ne' p₀
          have he₀_le : e₀ ≤ p₀ ^ e₀ := le_of_lt (Nat.lt_pow_self hp₀.one_lt)
          have hsum_p :
              (∑ p ∈ (Finset.Icc 1 (p₀ ^ e₀)).filter (fun p ↦ p.Prime ∧ p ∉ S₀),
                ∑ e ∈ (Finset.Icc 1 (p₀ ^ e₀)).filter (fun e ↦ p ^ e = p₀ ^ e₀),
                  if frob p ^ e = 1 then
                    Real.log p * (if p = d then 1 else (1 - (legendreSym d p : ℝ) ^ e))
                  else 0) =
              ∑ e ∈ (Finset.Icc 1 (p₀ ^ e₀)).filter (fun e ↦ p₀ ^ e = p₀ ^ e₀),
                if frob p₀ ^ e = 1 then
                  Real.log p₀ * (if p₀ = d then 1 else (1 - (legendreSym d p₀ : ℝ) ^ e))
                else 0 := by
            refine Finset.sum_eq_single p₀ (fun p hp hne ↦ ?_) (fun hnot ↦ ?_)
            · simp only [Finset.mem_filter] at hp
              refine Finset.sum_eq_zero (fun e he ↦ ?_)
              exfalso
              simp only [Finset.mem_filter, Finset.mem_Icc] at he
              have hdvd : p ∣ p₀ ^ e₀ := by
                rw [← he.2]; exact dvd_pow_self p (Nat.one_le_iff_ne_zero.mp he.1.1)
              exact hne ((hp₀.dvd_iff_eq hp.2.1.ne_one).mp (hp.2.1.dvd_of_dvd_pow hdvd)).symm
            · exfalso
              exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp₀.one_le, hp₀_le⟩, hp₀, hpS⟩)
          rw [hsum_p]
          refine Finset.sum_eq_single e₀ (fun e he hne ↦ ?_) (fun hnot ↦ ?_)
          · exfalso
            simp only [Finset.mem_filter] at he
            exact hne (Nat.pow_right_injective hp₀.two_le he.2)
          · exfalso
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨he₀_pos, he₀_le⟩, rfl⟩)
        have hsum_tr :
            (∑ ξ : A →* ℂˣ,
              (heckeVonMangoldt (charOfArtin ξ) (p₀ ^ e₀) -
                heckeVonMangoldt (twistChar ξ d) (p₀ ^ e₀))) =
            (∑ ξ : A →* ℂˣ, inducedTrace A s₀ ξ (frob p₀ ^ e₀)) *
              ((Real.log (p₀ : ℝ) : ℂ) *
                (if p₀ = d then 1 else (1 - (legendreSym d (p₀ : ℤ) : ℂ) ^ e₀))) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun ξ _ ↦ ?_)
          rw [hunram_trace ξ p₀ hp₀ hndvd_ram e₀ he₀_pos, mul_assoc]
        rw [hsum_tr, hGeff_cast, mul_div_right_comm,
          sum_inducedTrace_eq_ite A s₀ hsep hdual_pos (frob p₀ ^ e₀), hw_val]
        by_cases hf : frob p₀ ^ e₀ = 1
        · by_cases hpd : p₀ = d
          · subst hpd
            simp [hf]
          · simp [hf, hpd]
        · simp [hf]
    · have hw_zero : w_G0 n = 0 := by
        dsimp only [w_G0, packetPrimePowerWeight]
        refine Finset.sum_eq_zero (fun p hp ↦ Finset.sum_eq_zero (fun e he ↦ ?_))
        exfalso
        simp only [Finset.mem_filter, Finset.mem_Icc] at hp he
        exact hpp ⟨p, e, hp.2.1.prime, he.1.1, he.2⟩
      rw [hw_zero, Complex.ofReal_zero]
      have hnum0 :
          (∑ ξ : A →* ℂˣ,
            (heckeVonMangoldt (charOfArtin ξ) n - heckeVonMangoldt (twistChar ξ d) n)) = 0 := by
        refine Finset.sum_eq_zero (fun ξ _ ↦ ?_)
        rw [heckeVonMangoldt_eq_zero_of_not_isPrimePow _ hpp,
          heckeVonMangoldt_eq_zero_of_not_isPrimePow _ hpp, sub_self]
      rw [hnum0, zero_div]
  -- Step 2: Define `Q_G0` and apply `isPolar_of_LSeries_eq_add_pole`
  let Q_G0 : ℂ → ℂ := fun s ↦
    ((∑ ξ : A →* ℂˣ,
      (logDeriv (entireHeckeL (twistChar ξ d)) s -
        logDeriv (entireHeckeL (charOfArtin ξ)) s)) - 1) / (G_eff : ℂ)
  let R_Q : ℂ → ℂ := fun ρ ↦
    (∑ ξ : A →* ℂˣ, ((ordTwisted ξ ρ : ℂ) - (ordUntwisted ξ ρ : ℂ))) / (G_eff : ℂ)
  have hQ_mero : Meromorphic Q_G0 := by
    intro z
    have hdiff_tw : ∀ ξ : A →* ℂˣ, Differentiable ℂ (entireHeckeL (twistChar ξ d)) :=
      fun ξ ↦ (Imported.entireHeckeL_differentiable_and_ne_zero_at_one (twistChar ξ d)).1
    have hdiff_un : ∀ ξ : A →* ℂˣ, Differentiable ℂ (entireHeckeL (charOfArtin ξ)) :=
      fun ξ ↦ (Imported.entireHeckeL_differentiable_and_ne_zero_at_one (charOfArtin ξ)).1
    dsimp only [Q_G0]
    refine ((MeromorphicAt.fun_sum (fun ξ _ ↦ ?_)).sub analyticAt_const.meromorphicAt).div
      analyticAt_const.meromorphicAt
    exact (((hdiff_tw ξ).analyticAt z).meromorphicAt.logDeriv).sub
      (((hdiff_un ξ).analyticAt z).meromorphicAt.logDeriv)
  have hQ_ana : AnalyticOnNhd ℂ Q_G0 {s : ℂ | 1 ≤ s.re} := by
    intro z hz
    dsimp only [Q_G0]
    refine ((Finset.analyticAt_fun_sum _ (fun ξ _ ↦ ?_)).sub analyticAt_const).div analyticAt_const
      (Nat.cast_ne_zero.mpr hGeff_pos.ne')
    have han_tw := analyticAt_entireHeckeL (twistChar ξ d) z
    have han_un := analyticAt_entireHeckeL (charOfArtin ξ) z
    have hne_tw := entireHeckeL_ne_zero_of_one_le_re (twistChar ξ d) hz
    have hne_un := entireHeckeL_ne_zero_of_one_le_re (charOfArtin ξ) hz
    exact (han_tw.deriv.div han_tw hne_tw).sub (han_un.deriv.div han_un hne_un)
  have hLSeries : ∀ s : ℂ, 2 < s.re →
      LSeries (fun n : ℕ ↦ (w_G0 n : ℂ)) s = Q_G0 s + s / ((G_eff : ℂ) * (s - 1)) := by
    intro s hs
    have hs1 : 1 < s.re := by linarith
    have hs_sub_ne : s - 1 ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this; linarith
    have hGeff_ne : (G_eff : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hGeff_pos.ne'
    have hsum_each : ∀ ξ : A →* ℂˣ,
        LSeriesHasSum
          (fun n : ℕ ↦ heckeVonMangoldt (charOfArtin ξ) n - heckeVonMangoldt (twistChar ξ d) n) s
          ((if ξ = 1 then (1 : ℂ) else 0) / (s - 1) +
            (logDeriv (entireHeckeL (twistChar ξ d)) s -
              logDeriv (entireHeckeL (charOfArtin ξ)) s)) := by
      intro ξ
      have h1 := Imported.heckeLFunction_LSeriesHasSum_vonMangoldt (charOfArtin ξ) hs1
      have h2 := Imported.heckeLFunction_LSeriesHasSum_vonMangoldt (twistChar ξ d) hs1
      have htriv1 : (if (charOfArtin ξ).IsPrincipal then (1 : ℂ) else 0) =
          if ξ = 1 then 1 else 0 := by
        by_cases hξ : ξ = 1
        · rw [if_pos (htriv_iff ξ |>.mpr hξ), if_pos hξ]
        · rw [if_neg (mt (htriv_iff ξ).mp hξ), if_neg hξ]
      have htriv2 : (if (twistChar ξ d).IsPrincipal then (1 : ℂ) else 0) = 0 :=
        if_neg (htwist_nontriv ξ)
      rw [htriv1] at h1
      rw [htriv2, zero_div, zero_sub] at h2
      have hsub := h1.sub h2
      convert hsub using 1
      ring
    have hsum_all := (LSeriesHasSum.sum (S := Finset.univ) (fun ξ _ ↦ hsum_each ξ)).div_const (G_eff : ℂ)
    have hcongr : HasSum (fun n ↦ LSeries.term (fun n : ℕ ↦ (w_G0 n : ℂ)) s n) _ :=
      hsum_all.congr_fun (fun n ↦ by
        by_cases hn0 : n = 0
        · simp [hn0, LSeries.term]
        · simp only [LSeries.term_of_ne_zero hn0, Finset.sum_apply]
          rw [← hw_coeff n]
          ring)
    rw [LSeries, hcongr.tsum_eq]
    have hpole_sum :
        (∑ ξ : A →* ℂˣ,
          ((if ξ = 1 then (1 : ℂ) else 0) / (s - 1) +
            (logDeriv (entireHeckeL (twistChar ξ d)) s -
              logDeriv (entireHeckeL (charOfArtin ξ)) s))) =
        1 / (s - 1) +
          ∑ ξ : A →* ℂˣ,
            (logDeriv (entireHeckeL (twistChar ξ d)) s -
              logDeriv (entireHeckeL (charOfArtin ξ)) s) := by
      rw [Finset.sum_add_distrib]
      congr 1
      rw [← Finset.sum_div, Finset.sum_ite_eq' Finset.univ 1]
      simp
    rw [hpole_sum]
    dsimp only [Q_G0]
    field_simp [hs_sub_ne, hGeff_ne]
    ring
  have hQ_res : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 →
      Tendsto (fun z : ℂ ↦ (z - ρ) * Q_G0 z) (nhdsWithin ρ {ρ}ᶜ) (nhds (R_Q ρ)) := by
    intro ρ _ _
    have hlim_sum :
        Tendsto (fun z : ℂ ↦
            ∑ ξ : A →* ℂˣ,
              ((z - ρ) * logDeriv (entireHeckeL (twistChar ξ d)) z -
                (z - ρ) * logDeriv (entireHeckeL (charOfArtin ξ)) z))
          (nhdsWithin ρ {ρ}ᶜ)
          (nhds (∑ ξ : A →* ℂˣ, ((ordTwisted ξ ρ : ℂ) - (ordUntwisted ξ ρ : ℂ)))) :=
      tendsto_finset_sum Finset.univ (fun ξ _ ↦
        (tendsto_sub_mul_logDeriv_entireHeckeL (twistChar ξ d) ρ).2.sub
          (tendsto_sub_mul_logDeriv_entireHeckeL (charOfArtin ξ) ρ).2)
    have hlim_sub1 : Tendsto (fun z : ℂ ↦ z - ρ) (nhdsWithin ρ {ρ}ᶜ) (nhds 0) := by
      have h : Tendsto (fun z : ℂ ↦ z - ρ) (nhds ρ) (nhds (ρ - ρ)) :=
        (continuous_sub_right ρ).tendsto ρ
      rw [sub_self] at h
      exact h.mono_left nhdsWithin_le_nhds
    have hcomb := (hlim_sum.sub hlim_sub1).div_const (G_eff : ℂ)
    rw [sub_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards with z
    dsimp only [Q_G0]
    simp only [← mul_sub]
    rw [← Finset.mul_sum]
    ring
  have hpol_raw := isPolar_of_LSeries_eq_add_pole
    (packetPrimePowerWeight_zero S₀ d frob)
    hGeff_ge1
    (fun n _ ↦ packetPrimePowerWeight_nonneg S₀ d frob n)
    (fun n hn ↦ packetPrimePowerWeight_le_two_mul S₀ d frob hn)
    hQ_mero hQ_ana hLSeries hQ_res
  refine ⟨(Q_G0 1).re, hGeff_pos, ?_, ?_⟩
  · intro ξ ρ hρ0 hρ1
    have hρ_ne1 : ρ ≠ 1 := fun h1 ↦ by rw [h1, one_re] at hρ1; linarith
    constructor
    · intro hzero
      have hent_zero : entireHeckeL (charOfArtin ξ) ρ = 0 := by
        rw [entireHeckeL_eq_of_ne_one (charOfArtin ξ) hρ_ne1, hzero]
        split_ifs <;> simp
      have hnot0 : ordUntwisted ξ ρ ≠ 0 :=
        mt (tendsto_sub_mul_logDeriv_entireHeckeL (charOfArtin ξ) ρ).1.mp
          (not_not.mpr hent_zero)
      exact Nat.pos_of_ne_zero hnot0
    · intro hpos
      have hent_zero : entireHeckeL (twistChar ξ d) ρ = 0 := by
        by_contra hne
        have h0 := (tendsto_sub_mul_logDeriv_entireHeckeL (twistChar ξ d) ρ).1.mpr hne
        exact hpos.ne' h0
      rwa [entireHeckeL_eq_of_ne_one (twistChar ξ d) hρ_ne1,
        if_neg (htwist_nontriv ξ)] at hent_zero
  · have hres_eq :
        (fun ρ : ℂ ↦ if 1 ≤ ρ.re then (0 : ℂ) else -R_Q ρ / (ρ * (1 - ρ))) =
          cliffordPacketResidue G_eff ordUntwisted ordTwisted := by
      ext ρ
      unfold cliffordPacketResidue
      by_cases h1 : 1 ≤ ρ.re
      · simp [h1]
      · rw [if_neg h1, if_neg h1]
        dsimp only [R_Q]
        have hneg_sum :
            -(∑ ξ : A →* ℂˣ, ((ordTwisted ξ ρ : ℂ) - (ordUntwisted ξ ρ : ℂ))) =
              ∑ ξ : A →* ℂˣ, ((ordUntwisted ξ ρ : ℂ) - (ordTwisted ξ ρ : ℂ)) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl (fun _ _ ↦ neg_sub _ _)
        rw [← hneg_sum]
        simp only [neg_div, div_div, mul_assoc]
    rwa [← hres_eq]

end RealQuadraticHecke.Packet
