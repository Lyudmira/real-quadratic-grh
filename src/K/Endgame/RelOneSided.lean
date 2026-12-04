import K.Endgame.RelStar
import K.Data.RelDataExist
import New.Endgame.OneSidedCriterion

/-!
# The one-sided bound for the relative remainder

Port of compact `eventually_primeError_le_rpow` (`New/Main.lean:149`): from the star inequality
(`KData.star_inequality_of_longShort`), Fact F4 (`KData.remainder_eq`), Fact F5 (`exists_kdata`) and
the polar window (`IsPolar.exists_window_sub_mul_le`, compact `New/Endgame/OneSidedCriterion.lean`,
field-generic), the remainder `R_{G₀}(x)` is at most `x^(8ε - 1/2)` for all large `x`.

The theorem is conditional on `LongShort` (the numerical consequence of Facts F1 and F2, see
`K/Endgame/RelStar.lean`) for the data whose host carries the tight frames — the data that
`exists_kdata` draws from `KParams.HostFamily`; `KData.longShort_of_frames_selmer`
(`K/Endgame/RelLongForms.lean`) gives it from the Selmer bound.
-/

noncomputable section

open Real Set Finset Filter

namespace RealQuadraticHecke

namespace KData

/-- Changing `log x₁` inside the window `[10⁶ log Q, (10⁶ log Q)²]` keeps the datum admissible
(compact: `{D with logX₁ := u, scale := ...}` in `eventually_primeError_le_rpow`); the exceptional
auxiliary sum only loses terms. -/
def withLogX₁ {P : KParams} (D : KData P) (u : ℝ) (hu1 : 1e6 * D.logQ ≤ u) (hu2 : u ≤ D.logX₁) :
    KData P :=
  { D with
    logX₁ := u
    scale := by
      obtain ⟨s1, s2, s3, s4, s5, s6⟩ := D.scale
      have hu0 : 0 < u := lt_of_lt_of_le (by linarith [D.logQ_pos]) hu1
      refine ⟨s1, s2, hu1, by linarith, ?_, s6⟩
      have := Real.log_le_log hu0 hu2
      linarith
    aux_bad := le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter _ (Finset.range_subset_range.2
        (Nat.ceil_mono (exp_le_exp.2 hu2))))
      (fun p _ _ ↦ div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p))) D.aux_bad }

/-- **One-sided bound** (compact `eventually_primeError_le_rpow`, `New/Main.lean:149`), conditional
on `LongShort` for every relative datum whose host carries the tight frames:
`R_{G₀}(x) ≤ x^(8ε - 1/2)` for all large `x`. -/
theorem eventually_RG_le_of_longShort (P : KParams)
    (hhost : P.HostFamily) (haux : P.AuxSupply)
    {resG res1 : ℂ → ℂ}
    (hPolG : IsPolar (fun v ↦ P.RG (exp v)) resG) (hPol1 : IsPolar (fun v ↦ P.R1 (exp v)) res1)
    (hLS : ∀ D : KData P, D.host.HasFrames P.Cfr P.Qfr → D.LongShort)
    {ε : ℝ} (e0 : 0 < ε) (e1 : ε < 1 / 100) :
    ∀ᶠ v : ℝ in atTop, P.RG (exp v) ≤ exp ((8 * ε - 1 / 2) * v) := by
  have hwin := hPolG.exists_window_sub_mul_le hPol1
  have hwin' := ((tendsto_pow_atTop two_ne_zero).const_mul_atTop
    (show (0 : ℝ) < 1e10 by norm_num)).eventually hwin
  filter_upwards [exists_kdata P hhost haux e0 e1, hwin', eventually_ge_atTop (1 : ℝ),
    eventually_mul_pow_le_exp 0 (4 * Fintype.card P.G₀) (show 0 < 2 * ε by positivity)]
    with v ⟨D, hX, hQ, hX₁, hB, hFr⟩ W hv1 hG
  simp only [pow_zero, mul_one] at hG
  have hthick := D.card_thick
  have hC1 : (1 : ℝ) ≤ Fintype.card D.C := by exact_mod_cast Fintype.card_pos
  have hBpos : 0 < D.logB := D.scale_pos.2.2.2.1
  have hT : (0 : ℝ) < #D.thick := by
    by_contra h0
    have : (#D.thick : ℝ) = 0 := le_antisymm (not_lt.1 h0) (Nat.cast_nonneg _)
    rw [this, mul_zero] at hthick
    linarith
  -- the ratio `#tops / #thick ≤ log b`
  set X := (Fintype.card D.C : ℝ) / #D.thick with hXdef
  have hXB : X ≤ D.logB := by rw [hXdef, div_le_iff₀ hT]; linarith
  have hX0 : 0 ≤ X := by positivity
  have hXexp : X ≤ exp (1e10 * v ^ 2) := by
    refine hXB.trans ?_
    rw [hB]
    exact exp_le_exp.2 (by nlinarith)
  obtain ⟨u, ⟨hu1, hu2⟩, hw⟩ := W X ⟨hX0, hXexp⟩
  have hQ' : 1e6 * D.logQ = 1e10 * v ^ 2 := by rw [hQ]; ring
  have hu2' : u ≤ D.logX₁ := by rw [hX₁, hQ']; exact hu2
  let D' := D.withLogX₁ u (by rw [hQ']; exact hu1) hu2'
  have hrem := D'.remainder_eq
  have hstar := D'.star_inequality_of_longShort (hLS D' hFr)
  have ha : (0 : ℝ) < D'.a := D'.a_pos
  have hm : (0 : ℝ) < D'.m := by
    have := D'.m_mem.1
    have := exp_pos (D'.logX / 2)
    linarith
  -- `R_{G₀}(x) − (R_{G₀}(x₁) − X R₁(x₁)) = rem / (a #thick)`
  have hD'x : D'.x = exp v := by simp [D', withLogX₁, x, hX]
  have hD'x₁ : D'.x₁ = exp u := rfl
  have hthick' : D'.thick = D.thick := rfl
  have hC' : Fintype.card D'.C = Fintype.card D.C := rfl
  rw [hD'x, hD'x₁, hthick', hC'] at hrem
  have hrem' : D'.remainder = (D.a : ℝ) * (#D.thick * (P.RG (exp v) - P.RG (exp u)) +
      Fintype.card D.C * P.R1 (exp u)) := hrem
  have hstar' : (D.m : ℝ) * D'.remainder ≤ D.logB ^ 2 * (D'.f * D.a * D.logB ^ 3) := hstar
  have hf : (D'.f : ℝ) ≤ D.logB * #D.thick * Fintype.card P.G₀ := by
    rw [D'.f_eq, hC']
    exact mul_le_mul_of_nonneg_right hthick (Nat.cast_nonneg _)
  have ha' : (0 : ℝ) < D.a := D.a_pos
  have hm' : (0 : ℝ) < D.m := hm
  have hmD : exp (v / 2) ≤ D.m := by have := D.m_mem.1; rwa [hX] at this
  have hB6 : D.logB ^ 6 = exp (6 * ε * v) := by
    rw [hB, ← exp_nat_mul]; congr 1; push_cast; ring
  clear hrem hstar hthick' hC' hD'x hD'x₁
  generalize D'.remainder = R at hstar' hrem'
  generalize (D'.f : ℝ) = F at hstar' hf
  generalize (D.a : ℝ) = A at hstar' hrem' ha'
  generalize (D.m : ℝ) = Mm at hstar' hm' hmD
  generalize (#D.thick : ℝ) = t at hrem' hf hT hXdef
  generalize (Fintype.card D.C : ℝ) = Cc at hrem' hXdef
  generalize D.logB = B at hstar' hf hB6 hBpos
  have hkey : P.RG (exp v) - (P.RG (exp u) - X * P.R1 (exp u)) = R / (A * t) := by
    rw [hXdef, hrem']
    field_simp
    ring
  have hfirst : R / (A * t) ≤ Fintype.card P.G₀ * B ^ 6 / Mm := by
    rw [div_le_div_iff₀ (by positivity) hm']
    have hG0 : (0 : ℝ) ≤ Fintype.card P.G₀ := Nat.cast_nonneg _
    have h1 : B ^ 2 * (F * A * B ^ 3) ≤ B ^ 2 * ((B * t * Fintype.card P.G₀) * A * B ^ 3) := by
      gcongr
    nlinarith  -- the scales: `m ≥ x^(1/2)`, `log b = x^ε`, `4 #G₀ ≤ x^(2ε)`
  have hterm1 : Fintype.card P.G₀ * B ^ 6 / Mm ≤ exp ((8 * ε - 1 / 2) * v) / 4 := by
    rw [hB6, div_le_iff₀ (by linarith [exp_pos (v / 2)])]
    have h1 : (Fintype.card P.G₀ : ℝ) * exp (6 * ε * v) ≤ exp (2 * ε * v) / 4 * exp (6 * ε * v) :=
      mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
    have h2 : exp (2 * ε * v) / 4 * exp (6 * ε * v) = exp ((8 * ε - 1 / 2) * v) / 4 * exp (v / 2) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← exp_add, ← exp_add]; congr 2; ring
    have h3 : exp ((8 * ε - 1 / 2) * v) / 4 * exp (v / 2) ≤ exp ((8 * ε - 1 / 2) * v) / 4 * Mm :=
      mul_le_mul_of_nonneg_left hmD (by positivity)
    linarith
  have hterm2' : exp (-(1e10 * v ^ 2)) ≤ exp (-(1e6 * v)) := exp_le_exp.2 (by nlinarith)
  have hterm2 : exp (-(1e6 * v)) ≤ exp ((8 * ε - 1 / 2) * v) / 4 := by
    have h4 : (4 : ℝ) ≤ exp 2 := by
      have := add_one_le_exp (1 : ℝ)
      have h22 : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
      nlinarith
    rw [le_div_iff₀ (by norm_num)]
    calc exp (-(1e6 * v)) * 4 ≤ exp (-(1e6 * v)) * exp 2 :=
          mul_le_mul_of_nonneg_left h4 (exp_pos _).le
      _ = exp (-(1e6 * v) + 2) := by rw [exp_add]
      _ ≤ exp ((8 * ε - 1 / 2) * v) := exp_le_exp.2 (by nlinarith)
  calc P.RG (exp v) = R / (A * t) + (P.RG (exp u) - X * P.R1 (exp u)) := by linarith
    _ ≤ Fintype.card P.G₀ * B ^ 6 / Mm + exp (-(1e6 * v)) := add_le_add hfirst (hw.trans hterm2')
    _ ≤ exp ((8 * ε - 1 / 2) * v) / 4 + exp ((8 * ε - 1 / 2) * v) / 4 := add_le_add hterm1 hterm2
    _ ≤ exp ((8 * ε - 1 / 2) * v) := by linarith [exp_pos ((8 * ε - 1 / 2) * v)]

/-! ### The interface with `Endgame.one_sided_packet_remainder_bound` -/

/-- The relative parameters built from the data that `Endgame.one_sided_packet_remainder_bound`
has: the fixed group `G₀ = Gal(M₀/ℚ)`, `M₀ = F ℚ(ζ_{N_pr})`, with its Frobenius, the bad primes,
`N₀ = N_pr q r`, the twist prime `d` and the tower primes `q, r`; the root-discriminant constant
`C_rd` of the host family; and the supply of primes split completely in `M₀` in long windows. -/
def KParams.ofData {G₀ : Type} [Group G₀] [Fintype G₀] [DecidableEq G₀]
    (S₀ : Finset ℕ) (frob_G0 : ℕ → G₀) (κ_G0 : ℝ) {N₀ q r d : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hq_odd : Odd q) (hr_odd : Odd r) (hqr : q ≠ r)
    (hN₀ : 18480 ∣ N₀) (hqN : q ∣ N₀) (hrN : r ∣ N₀) (hNd : N₀ ∣ 2 * (d + 1) ∧ ¬N₀ ∣ d + 1) (hcop : N₀.Coprime d)
    (hd : d.Prime) (hd8 : d % 8 = 7) (hd64 : 64 < d)
    (hS₀ : ∀ p ∈ S₀, p ≠ d ∧ @legendreSym d ⟨hd⟩ (p : ℤ) = 1) (Crd : ℝ) (hCrd : 1 ≤ Crd)
    (Cfr Qfr : ℕ) {Npr : ℕ} (hNpr : N₀ = Npr * q * r) (hNq : Npr.Coprime q) (hNr : Npr.Coprime r)
    (h5040 : 5040 ∣ Npr) (c₀ : G₀) (hc₀ : c₀ * c₀ = 1 ∧ c₀ ≠ 1 ∧ ∀ g : G₀, c₀ * g = g * c₀)
    (hdret : ∀ e : ℕ, frob_G0 d ^ e ≠ c₀)
    (hsupply : ∀ (D : ℕ) (δ : ℝ), 0 < δ → ∀ᶠ v : ℝ in atTop, ∀ M : ℕ, 0 < M →
      Real.log M ≤ v ^ D → ∀ U : ℝ, exp (δ * v) ≤ U → ∃ p : ℕ, p.Prime ∧ frob_G0 p = 1 ∧
        p ≡ 1 [MOD M] ∧ Real.log p ∈ Icc U (U + 1)) : KParams where
  frob₀_d_pow_ne := hdret
  G₀ := G₀
  S₀ := S₀
  S₀_split := hS₀
  frob₀ := frob_G0
  c₀ := c₀
  c₀_mul_self := hc₀.1
  c₀_ne_one := hc₀.2.1
  c₀_comm := hc₀.2.2
  N₀ := N₀
  d := d
  q := q
  rt := r
  d_prime := hd
  d_mod_eight := hd8
  lt_d := hd64
  q_prime := hq
  rt_prime := hr
  q_odd := hq_odd
  rt_odd := hr_odd
  q_ne_rt := hqr
  dvd_N₀ := hN₀
  q_dvd_N₀ := hqN
  rt_dvd_N₀ := hrN
  Npr := Npr
  N₀_eq := hNpr
  coprime_Npr_q := hNq
  coprime_Npr_rt := hNr
  dvd_5040 := h5040
  d_congr := hNd
  coprime_N₀_d := hcop
  κG := κ_G0
  Crd := Crd
  one_le_Crd := hCrd
  Cfr := Cfr
  Qfr := Qfr
  frob₀_supply := hsupply

/-- `Endgame.one_sided_packet_remainder_bound` in the form it takes once F1 and F2 are proved:
the same conclusion, from `LongShort` for the relative data of `KParams.ofData` whose host carries
the tight frames (and `G_eff = #G₀`), given the family of hosts `E_s` at every level. -/
theorem one_sided_packet_remainder_bound_of_longShort
    {G₀ : Type} [Group G₀] [Fintype G₀] [DecidableEq G₀]
    (S₀ : Finset ℕ) (frob_G0 : ℕ → G₀) (G_eff : ℕ) (hG : G_eff = Fintype.card G₀) (κ_G0 : ℝ)
    {N₀ q r d : ℕ} (hq : q.Prime) (hr : r.Prime) (hq_odd : Odd q) (hr_odd : Odd r) (hqr : q ≠ r)
    (hN₀ : 18480 ∣ N₀) (hqN : q ∣ N₀) (hrN : r ∣ N₀) (hNd : N₀ ∣ 2 * (d + 1) ∧ ¬N₀ ∣ d + 1) (hcop : N₀.Coprime d)
    (hd : d.Prime) [Fact d.Prime] (hd8 : d % 8 = 7) (hd64 : 64 < d)
    (hS₀ : ∀ p ∈ S₀, p ≠ d ∧ legendreSym d (p : ℤ) = 1)
    {res_G0 res_1 : ℂ → ℂ}
    (hPol_G0 : IsPolar (fun v ↦ Packet.centeredRemainder
      (Packet.packetPrimePowerWeight S₀ d frob_G0) (G_eff : ℝ) κ_G0 (Real.exp v)) res_G0)
    (hPol_1 : IsPolar (fun v ↦ Packet.centeredRemainder
      (Packet.packetPrimePowerWeight S₀ d (fun _ ↦ (1 : PUnit.{1}))) 1
      (-1 - chowlaSelbergConst d) (Real.exp v)) res_1)
    (Crd : ℝ) (hCrd : 1 ≤ Crd) (Cfr Qfr : ℕ)
    {Npr : ℕ} (hNpr : N₀ = Npr * q * r) (hNq : Npr.Coprime q) (hNr : Npr.Coprime r)
    (h5040 : 5040 ∣ Npr)
    (c₀ : G₀) (hc₀ : c₀ * c₀ = 1 ∧ c₀ ≠ 1 ∧ ∀ g : G₀, c₀ * g = g * c₀)
    (hdret : ∀ e : ℕ, frob_G0 d ^ e ≠ c₀)
    (hsupply : ∀ (D : ℕ) (δ : ℝ), 0 < δ → ∀ᶠ v : ℝ in atTop, ∀ M : ℕ, 0 < M →
      Real.log M ≤ v ^ D → ∀ U : ℝ, exp (δ * v) ≤ U → ∃ p : ℕ, p.Prime ∧ frob_G0 p = 1 ∧
        p ≡ 1 [MOD M] ∧ Real.log p ∈ Icc U (U + 1))
    (hhost : KParams.HostFamily (KParams.ofData S₀ frob_G0 κ_G0 hq hr hq_odd hr_odd hqr hN₀
      hqN hrN hNd hcop hd hd8 hd64 hS₀ Crd hCrd Cfr Qfr hNpr hNq hNr h5040 c₀ hc₀ hdret hsupply))
    (haux : KParams.AuxSupply (KParams.ofData S₀ frob_G0 κ_G0 hq hr hq_odd hr_odd hqr hN₀
      hqN hrN hNd hcop hd hd8 hd64 hS₀ Crd hCrd Cfr Qfr hNpr hNq hNr h5040 c₀ hc₀ hdret hsupply))
    (hLS : ∀ D : KData (KParams.ofData S₀ frob_G0 κ_G0 hq hr hq_odd hr_odd hqr hN₀ hqN hrN hNd
      hcop hd hd8 hd64 hS₀ Crd hCrd Cfr Qfr hNpr hNq hNr h5040 c₀ hc₀ hdret hsupply),
      D.host.HasFrames Cfr Qfr → D.LongShort)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / 100) :
    ∀ᶠ v : ℝ in atTop,
      Packet.centeredRemainder (Packet.packetPrimePowerWeight S₀ d frob_G0) (G_eff : ℝ) κ_G0
        (Real.exp v) ≤ Real.exp ((8 * ε - 1 / 2) * v) := by
  subst hG
  set P := KParams.ofData S₀ frob_G0 κ_G0 hq hr hq_odd hr_odd hqr hN₀ hqN hrN hNd hcop hd hd8
    hd64 hS₀ Crd hCrd Cfr Qfr hNpr hNq hNr h5040 c₀ hc₀ hdret hsupply with hP
  have hRG : ∀ y, P.RG y = Packet.centeredRemainder (Packet.packetPrimePowerWeight S₀ d frob_G0)
      (Fintype.card G₀ : ℝ) κ_G0 y := fun y ↦ rfl
  have hR1 : ∀ y, P.R1 y = Packet.centeredRemainder
      (Packet.packetPrimePowerWeight S₀ d (fun _ ↦ (1 : PUnit.{1}))) 1
      (-1 - chowlaSelbergConst d) y := fun y ↦ rfl
  have hG' : IsPolar (fun v ↦ P.RG (Real.exp v)) res_G0 := by simpa only [hRG] using hPol_G0
  have h1' : IsPolar (fun v ↦ P.R1 (Real.exp v)) res_1 := by simpa only [hR1] using hPol_1
  have := eventually_RG_le_of_longShort P hhost haux hG' h1' hLS hε_pos hε_lt
  simpa only [hRG] using this

end KData

end RealQuadraticHecke