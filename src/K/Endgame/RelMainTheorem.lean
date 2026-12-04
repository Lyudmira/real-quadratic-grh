import K.Analytic
import K.Invariant
import K.Packet.ZeroFreeSelector
import K.Host.RelFixed
import K.Endgame.RelWiring
import K.Endgame.RelLongForms
import K.AuxPrimes.RelAuxSupply

/-!
# Relative main theorem: the fixed packet, relative endgame and Landau

The fixed-field block must supply the analytic packet for `M₀' = F ℚ(ζ_{N_pr})`,
not the old packet for the full ray class field. The `BaseHostData` interface
is used only as data (`B.F` is to be `M₀'`, with `B.galEquiv` and `B.frob_isFrobenius`);
its old existence theorem is not used. The prime window, host family and Selmer
bound are separate hypotheses of the conditional main theorem.
-/

noncomputable section

open scoped BigOperators
open Complex Real Finset Set Filter Module NumberField

universe u

namespace RealQuadraticHecke.Endgame

/-- The residue class `N/2 - 1` is its own inverse when `16 ∣ N`. -/
lemma halfPeriod_isUnit {N : ℕ} (h16 : 16 ∣ N) :
    IsUnit (((N / 2 : ℕ) : ZMod N) - 1) := by
  obtain ⟨k, hk⟩ := h16
  have hN : 2 * (N / 2) = N := by omega
  have hhalf : N / 2 = 2 * (4 * k) := by omega
  have hz : (2 : ZMod N) * ((N / 2 : ℕ) : ZMod N) = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (2 * (N / 2)) N).2 (by rw [hN])
  have hc : ((N / 2 : ℕ) : ZMod N) = 2 * ((4 * k : ℕ) : ZMod N) := by
    rw [hhalf]
    push_cast; rfl
  refine isUnit_iff_exists_inv.mpr ⟨((N / 2 : ℕ) : ZMod N) - 1, ?_⟩
  calc
    (((N / 2 : ℕ) : ZMod N) - 1) * (((N / 2 : ℕ) : ZMod N) - 1) =
        1 + (2 * ((N / 2 : ℕ) : ZMod N)) * (((4 * k : ℕ) : ZMod N) - 1) := by
      rw [hc]
      ring
    _ = 1 := by rw [hz, zero_mul, add_zero]

/-- Primes in the half-period class meet the relative congruence, including its
strict clause, and the hypotheses of the quadratic-twist selector. -/
lemma admissible_prime_of_halfPeriod {N d : ℕ} (hN : 0 < N)
    (h18480 : 18480 ∣ N) (hd : d.Prime)
    (hmod : (d : ZMod N) = ((N / 2 : ℕ) : ZMod N) - 1) :
    (N ∣ 2 * (d + 1) ∧ ¬N ∣ d + 1) ∧ 64 < d ∧ d % 8 = 7 ∧ N.Coprime d := by
  have h16 : 16 ∣ N := dvd_trans (by decide : 16 ∣ 18480) h18480
  obtain ⟨k, hk⟩ := h16
  have hhalf : 2 * (N / 2) = N := by omega
  have hcast : ((d + 1 : ℕ) : ZMod N) = ((N / 2 : ℕ) : ZMod N) := by
    push_cast
    rw [hmod]
    ring
  have hdiv : N ∣ 2 * (d + 1) := by
    apply (ZMod.natCast_eq_zero_iff _ _).1
    calc
      ((2 * (d + 1) : ℕ) : ZMod N) = (2 : ZMod N) * ((d + 1 : ℕ) : ZMod N) := by
        push_cast; rfl
      _ = (2 : ZMod N) * ((N / 2 : ℕ) : ZMod N) := by rw [hcast]
      _ = ((2 * (N / 2) : ℕ) : ZMod N) := by push_cast; rfl
      _ = 0 := by rw [hhalf]; exact (ZMod.natCast_eq_zero_iff N N).2 (dvd_refl N)
  have hnot : ¬N ∣ d + 1 := by
    intro h
    have hz := (ZMod.natCast_eq_zero_iff (d + 1) N).2 h
    rw [hcast] at hz
    have hh := Nat.le_of_dvd (show 0 < N / 2 by omega)
      ((ZMod.natCast_eq_zero_iff (N / 2) N).1 hz)
    omega
  have h64 : 64 < d := by
    have hh := Nat.le_of_dvd (show 0 < 2 * (d + 1) by omega) (h18480.trans hdiv)
    omega
  have h8 : d % 8 = 7 := by
    have hh : 16 ∣ 2 * (d + 1) := dvd_trans (by decide : 16 ∣ 18480) (h18480.trans hdiv)
    omega
  have hcop : N.Coprime d := by
    refine (hd.coprime_iff_not_dvd.mpr ?_).symm
    intro h
    rcases hd.dvd_mul.mp (h.trans hdiv) with h₂ | h₁
    · have hh := Nat.le_of_dvd (by decide : 0 < 2) h₂
      omega
    · exact hd.not_dvd_one ((Nat.dvd_add_right (dvd_refl d)).mp h₁)
  exact ⟨⟨hdiv, hnot⟩, h64, h8, hcop⟩

/-- The fixed-field prime windows, for the very same Frobenius used in the packet. -/
def RelativePrimeWindow {K : Type u} [Field K] [NumberField K]
    {ψ : FiniteOrderHeckeCharacter K} (B : Host.BaseHostData K ψ) : Prop :=
  ∀ (D : ℕ) (δ : ℝ), 0 < δ → ∀ᶠ v : ℝ in atTop, ∀ M : ℕ, 0 < M →
    Real.log M ≤ v ^ D → ∀ U : ℝ, Real.exp (δ * v) ≤ U → ∃ p : ℕ,
      p.Prime ∧ B.frob p = 1 ∧ p ≡ 1 [MOD M] ∧ Real.log p ∈ Set.Icc U (U + 1)

/-- Completion of the fixed-field and parameter data after the analytic selector
chooses `d` and the polar packet gives `κ`. The witness `P` is constructed with
the packet's group, Frobenius, bad primes and constant, so no transport between
unrelated groups or remainders is needed. `KFixedField`, `HostFamily` and the
uniform Selmer bound are explicit obligations on this same `P`. -/
def RelativeHostCompletion {K : Type u} [Field K] [NumberField K]
    {ψ : FiniteOrderHeckeCharacter K} (B : Host.BaseHostData K ψ)
    (h5040 : 5040 ∣ B.N_pr) (c₀ : B.G₀)
    (hc₀ : c₀ * c₀ = 1 ∧ c₀ ≠ 1 ∧ ∀ g : B.G₀, c₀ * g = g * c₀)
    (hsupply : RelativePrimeWindow B) : Prop :=
  ∀ (q r d : ℕ) (hq : q.Prime) (hr : r.Prime) (hqodd : Odd q) (hrodd : Odd r)
    (hqr : q ≠ r) (hNq : B.N_pr.Coprime q) (hNr : B.N_pr.Coprime r),
    let N₀ := B.N_pr * q * r
    ∀ (hN₀ : 18480 ∣ N₀) (hqN : q ∣ N₀) (hrN : r ∣ N₀)
      (hNd : N₀ ∣ 2 * (d + 1) ∧ ¬N₀ ∣ d + 1) (hcop : N₀.Coprime d)
      (hd : d.Prime) (hd8 : d % 8 = 7) (hd64 : 64 < d)
      (hS : ∀ p ∈ N₀.primeFactors, p ≠ d ∧ @legendreSym d ⟨hd⟩ (p : ℤ) = 1)
      (κ : ℝ),
    ∃ (Crd : ℝ) (hCrd : 1 ≤ Crd) (Cfr Qfr : ℕ)
      (hdret : ∀ e : ℕ, B.frob d ^ e ≠ c₀),
      let P := KData.KParams.ofData N₀.primeFactors B.frob κ hq hr hqodd hrodd hqr hN₀ hqN hrN
        hNd hcop hd hd8 hd64 hS Crd hCrd Cfr Qfr rfl hNq hNr h5040 c₀ hc₀ hdret hsupply
      Nonempty (KFixedField P) ∧ P.HostFamily ∧ (∀ D : KData P, D.SelmerBound)

/-- The four construction obligations for the new main theorem. In the fixed
packet supplied here, `B.F` must represent `M₀'`; its `galEquiv`, Frobenius and
Artin character data must all be for that field. The prime window is supplied
before selecting the twist. No construction axiom is asserted by this definition. -/
def RelativeInputs : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K], IsRealQuadraticField K →
    ∀ ψ : FiniteOrderHeckeCharacter K, ψ.HasParallelInfinityType → ¬IsGaloisInvariant ψ →
      ∃ (B : Host.BaseHostData K ψ) (h5040 : 5040 ∣ B.N_pr) (c₀ : B.G₀)
        (hc₀ : c₀ * c₀ = 1 ∧ c₀ ≠ 1 ∧ ∀ g : B.G₀, c₀ * g = g * c₀)
        (hsupply : RelativePrimeWindow B), RelativeHostCompletion B h5040 c₀ hc₀ hsupply

/-- Non-invariant zero contradiction using the relative endgame, conditional only
on the fixed-field/packet, host, Selmer and prime-window construction obligations. -/
theorem contradiction_of_noninvariant_zero_of_relativeInputs
    (hinputs : RelativeInputs.{u})
    {K : Type u} [Field K] [NumberField K]
    (hK : IsRealQuadraticField K) (ψ : FiniteOrderHeckeCharacter K)
    (hpar : ψ.HasParallelInfinityType) (hninv : ¬IsGaloisInvariant ψ)
    {ρ : ℂ} (hρ_half : 1 / 2 < ρ.re) (hρ_lt1 : ρ.re < 1)
    (hzero : ψ.LFunction ρ = 0) : False := by
  classical
  obtain ⟨B, h5040, c₀, hc₀, hsupply, hcomplete⟩ := hinputs K hK ψ hpar hninv
  obtain ⟨q, r, hq_prime, hr_prime, _hN_lt_q, hq_lt_r, hq_odd, hr_odd,
    hcop_Nq, hcop_Nr, _hcop_qr⟩ := Host.exists_fresh_odd_tower_primes B.N_pr B.N_pr_pos
  let N₀ : ℕ := B.N_pr * q * r
  have hN₀_pos : 0 < N₀ := Nat.mul_pos (Nat.mul_pos B.N_pr_pos hq_prime.pos) hr_prime.pos
  letI : NeZero N₀ := ⟨hN₀_pos.ne'⟩
  have h18480_N₀ : 18480 ∣ N₀ :=
    dvd_trans B.dvd_18480_N_pr ⟨q * r, by simp [N₀, mul_assoc]⟩
  have hdvd_ram_N₀ : B.N_ram ∣ N₀ :=
    dvd_trans B.dvd_N_ram_N_pr ⟨q * r, by simp [N₀, mul_assoc]⟩
  have hqN : q ∣ N₀ := ⟨B.N_pr * r, by simp [N₀]; ring⟩
  have hrN : r ∣ N₀ := ⟨B.N_pr * q, by simp [N₀]; ring⟩
  let S₀ : Finset ℕ := N₀.primeFactors
  let ε : ℝ := min (1 / 200) ((ρ.re - 1 / 2) / 16)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε_lt : ε < 1 / 100 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let β : ℝ := 1 / 2 + 8 * ε
  have hβ_gt_half : 1 / 2 < β := by unfold β; linarith
  have hβ_pos : 0 < β := by linarith
  have hβ_lt_ρ : β < ρ.re := by
    have hle : ε ≤ (ρ.re - 1 / 2) / 16 := min_le_right _ _
    unfold β
    linarith
  let Y : ℝ := |ρ.im| + 1
  let a : ZMod N₀ := ((N₀ / 2 : ℕ) : ZMod N₀) - 1
  have ha_unit : IsUnit a := halfPeriod_isUnit (dvd_trans (by decide : 16 ∣ 18480) h18480_N₀)
  have hprog : ∀ d : ℕ, d.Prime → (d : ZMod N₀) = a → d % 8 = 7 ∧ B.N_ram.Coprime d := by
    intro d hdp hdmod
    obtain ⟨_, _, hd8, hcop_N₀⟩ := admissible_prime_of_halfPeriod hN₀_pos h18480_N₀ hdp hdmod
    exact ⟨hd8, hcop_N₀.of_dvd_left hdvd_ram_N₀⟩
  letI : CommGroup B.A₀ := { (inferInstance : Group B.A₀) with mul_comm := B.abelian_A₀ }
  have htwist_short :
      ∀ (ξ : B.A₀ →* ℂˣ) (d : ℕ) (hd : d.Prime), d % 8 = 7 → B.N_ram.Coprime d →
        haveI : Fact d.Prime := ⟨hd⟩
        (B.twistChar ξ d).IsPrimitive ∧ ¬(B.twistChar ξ d).IsPrincipal ∧
        (B.twistChar ξ d).conductor.absNorm ≤ B.condMax * d ^ 2 ∧
        (B.twistChar ξ d).HasInfinityType (fun v ↦ (B.twistType ξ v : ℕ)) ∧
        (∀ n : ℕ, 1 ≤ n →
          heckeNormCoeff (B.twistChar ξ d) n =
            heckeNormCoeff (B.charOfArtin ξ) n * (legendreSym d (n : ℤ) : ℂ) ∧
          heckeNormCoeff (B.twistChar ξ d).dual n =
            heckeNormCoeff (B.charOfArtin ξ).dual n * (legendreSym d (n : ℤ) : ℂ) ∧
          heckeMobiusCoeff (B.twistChar ξ d) n =
            heckeMobiusCoeff (B.charOfArtin ξ) n * (legendreSym d (n : ℤ) : ℂ)) := by
    intro ξ d hdp hd8 hcop
    obtain ⟨h1, h2, h3, h4, h5, _, _⟩ := B.twist_spec ξ d hdp hd8 hcop
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨d, _, hd_prime, hd_mod, hnot_bad⟩ :=
    Packet.exists_packet_quadTwist_ne_zero (Y := Y) hK B.charOfArtin B.twistChar B.twistType
      B.one_le_condMax htwist_short ha_unit hprog hβ_gt_half 64
  obtain ⟨hd_dvd, hd64, hd8, hcop_d⟩ :=
    admissible_prime_of_halfPeriod hN₀_pos h18480_N₀ hd_prime hd_mod
  have hcop_ram : B.N_ram.Coprime d := hcop_d.of_dvd_left hdvd_ram_N₀
  letI : Fact d.Prime := ⟨hd_prime⟩
  have hN_ram_S₀ : ∀ p : ℕ, p.Prime → p ∣ B.N_ram → p ∈ S₀ :=
    fun p hp hdvd ↦ Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hdvd hdvd_ram_N₀, hN₀_pos.ne'⟩
  have hS₀_leg : ∀ p ∈ S₀, p ≠ d ∧ legendreSym d (p : ℤ) = 1 := by
    intro p hpS
    obtain ⟨hp_prime, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hpS
    have hpd_ne : p ≠ d := by
      rintro rfl
      exact hd_prime.not_dvd_one ((hcop_d.gcd_eq_one ▸ Nat.dvd_gcd hp_dvd (dvd_refl p)))
    have hchi1 : @chiK d ⟨hd_prime⟩ p = 1 :=
      Host.chiK_eq_one_of_dvd_two_mul h18480_N₀ hd_prime hd_dvd.1 hp_prime hp_dvd
    have hleg1 : legendreSym d (p : ℤ) = 1 := by
      rw [← chiK_eq_legendreSym d p]
      exact hchi1
    exact ⟨hpd_ne, hleg1⟩
  obtain ⟨κ_G0, hGeff_pos, hord_iff, hPol_G0⟩ :=
    Packet.isPolar_cliffordPacket B.A₀ B.s₀_not_mem B.index_two_A₀ B.abelian_A₀
      B.N_ram S₀ hN_ram_S₀ B.frob B.charOfArtin B.twistChar hd8 hcop_ram hS₀_leg
      B.triv_charOfArtin
      (fun ξ ↦ (B.twist_spec ξ d hd_prime hd8 hcop_ram).2.1)
      (fun ξ p hp hdvd hleg e he ↦ (B.twist_spec ξ d hd_prime hd8 hcop_ram).2.2.2.2.2.1 p hp hdvd hleg e he)
      (fun ξ p hp hndvd e he ↦ (B.twist_spec ξ d hd_prime hd8 hcop_ram).2.2.2.2.2.2 p hp hndvd e he)
  obtain ⟨res_1, hPol_1⟩ := Packet.isPolar_scalarPacket.{0} S₀ hd8 hS₀_leg
  let G_eff : ℕ := 2 * Fintype.card (B.A₀ →* ℂˣ)
  have hG : G_eff = Fintype.card B.G₀ :=
    two_mul_card_dual_eq_card B.A₀ B.abelian_A₀ B.s₀ B.s₀_not_mem B.index_two_A₀
  let ordUntwisted : (B.A₀ →* ℂˣ) → ℂ → ℕ :=
    fun ξ s ↦ analyticOrderNatAt (entireHeckeL (B.charOfArtin ξ)) s
  let ordTwisted : (B.A₀ →* ℂˣ) → ℂ → ℕ :=
    fun ξ s ↦ analyticOrderNatAt (entireHeckeL (B.twistChar ξ d)) s
  let res_G0 := Packet.cliffordPacketResidue G_eff ordUntwisted ordTwisted
  have havoid_real : ∀ (u : ℝ), β < u → u < 1 → ∀ ξ : B.A₀ →* ℂˣ, ordTwisted ξ (u : ℂ) = 0 := by
    intro u hu_low hu_high ξ
    by_contra hne0
    have hpos_ord : 0 < ordTwisted ξ (u : ℂ) := Nat.pos_of_ne_zero hne0
    have htw_zero : (B.twistChar ξ d).LFunction (u : ℂ) = 0 :=
      (hord_iff ξ (u : ℂ) (by simp only [Complex.ofReal_re]; linarith)
        (by simp only [Complex.ofReal_re]; linarith)).2 hpos_ord
    exact hnot_bad ξ (u : ℂ)
      (by simp only [Complex.ofReal_re]; linarith)
      (by simp only [Complex.ofReal_re]; linarith)
      (by simp; unfold Y; positivity)
      htw_zero
  have hr_nonneg : ∀ u : ℝ, β < u → 0 ≤ (res_G0 (u : ℂ)).re :=
    Packet.cliffordPacketResidue_re_nonneg_of_real_zeroFree hGeff_pos
      ordUntwisted ordTwisted hβ_pos havoid_real
  -- Complete P only now: its κG is the polar constant just constructed.
  obtain ⟨Crd, hCrd, Cfr, Qfr, hdret, _hfixed, hhost, hselmer⟩ :=
    hcomplete q r d hq_prime hr_prime hq_odd hr_odd hq_lt_r.ne hcop_Nq hcop_Nr
      h18480_N₀ hqN hrN hd_dvd hcop_d hd_prime hd8 hd64 hS₀_leg κ_G0
  let P := KData.KParams.ofData S₀ B.frob κ_G0 hq_prime hr_prime hq_odd hr_odd hq_lt_r.ne
    h18480_N₀ hqN hrN hd_dvd hcop_d hd_prime hd8 hd64 hS₀_leg Crd hCrd Cfr Qfr
    rfl hcop_Nq hcop_Nr h5040 c₀ hc₀ hdret hsupply
  have hLS : ∀ D : KData P, D.host.HasFrames P.Cfr P.Qfr → D.LongShort :=
    KData.longShort_of_frames_selmer hselmer
  have hbound_ev := KData.one_sided_packet_remainder_bound_of_longShort S₀ B.frob G_eff hG κ_G0
    hq_prime hr_prime hq_odd hr_odd hq_lt_r.ne h18480_N₀ hqN hrN hd_dvd hcop_d hd_prime hd8 hd64
    hS₀_leg hPol_G0 hPol_1 Crd hCrd Cfr Qfr rfl hcop_Nq hcop_Nr h5040 c₀ hc₀ hdret hsupply
    hhost P.auxSupply hLS hε_pos hε_lt
  have hbound_β : ∀ᶠ v : ℝ in Filter.atTop,
      Packet.centeredRemainder (Packet.packetPrimePowerWeight S₀ d B.frob) (G_eff : ℝ) κ_G0 (Real.exp v) ≤
        Real.exp ((β - 1) * v) := by
    have hβ_sub : β - 1 = 8 * ε - 1 / 2 := by unfold β; ring
    rw [hβ_sub]
    exact hbound_ev
  have hres_zero : res_G0 ρ = 0 := hPol_G0.landau hβ_pos hr_nonneg hbound_β hβ_lt_ρ
  have havoid_ρ : ∀ ξ : B.A₀ →* ℂˣ, ordTwisted ξ ρ = 0 := by
    intro ξ
    by_contra hne0
    have htw_zero : (B.twistChar ξ d).LFunction ρ = 0 :=
      (hord_iff ξ ρ (by linarith) hρ_lt1).2 (Nat.pos_of_ne_zero hne0)
    exact hnot_bad ξ ρ hβ_lt_ρ.le hρ_lt1.le (by unfold Y; linarith) htw_zero
  have hρ_ne1 : ρ ≠ 1 := fun h1 ↦ by rw [h1, Complex.one_re] at hρ_lt1; linarith
  have hchar_zero : (B.charOfArtin B.ξ₀).LFunction ρ = 0 :=
    (B.zero_iff_charOfArtin.2 ρ (by linarith) (Or.inr hρ_ne1)).mp hzero
  have hord_ρ_pos : 0 < ordUntwisted B.ξ₀ ρ :=
    (hord_iff B.ξ₀ ρ (by linarith) hρ_lt1).1 hchar_zero
  have hres_ne_zero : res_G0 ρ ≠ 0 :=
    Packet.cliffordPacketResidue_ne_zero_of_pos_order hGeff_pos
      ordUntwisted ordTwisted (by linarith) hρ_lt1 havoid_ρ B.ξ₀ hord_ρ_pos
  exact hres_ne_zero hres_zero

/-- The first public statement from the relative construction obligations. -/
theorem heckeLNonvanishingRightOfHalf_of_relativeInputs (hinputs : RelativeInputs.{u}) :
    HeckeLNonvanishingRightOfHalf.{u} := by
  intro K _ _ hK ψ hpar s hs_half hpole hzero
  by_cases hs1 : 1 ≤ s.re
  · exact Imported.heckeLFunction_ne_zero_of_one_le_re ψ s hs1 hpole hzero
  · have hs_lt1 : s.re < 1 := lt_of_not_ge hs1
    by_cases hinv : IsGaloisInvariant ψ
    · exact nonvanishing_of_isGaloisInvariant hK ψ hpar hinv s hs_half hpole hzero
    · exact contradiction_of_noninvariant_zero_of_relativeInputs hinputs hK ψ hpar hinv hs_half hs_lt1 hzero

/-- All three public conclusions, conditional on the relative construction. -/
theorem realQuadraticGRH_of_relativeInputs (hinputs : RelativeInputs.{u}) : RealQuadraticGRH.{u} :=
  ⟨heckeLNonvanishingRightOfHalf_of_relativeInputs hinputs,
    zerosOnCriticalLine_of_nonvanishing (heckeLNonvanishingRightOfHalf_of_relativeInputs hinputs)⟩

end RealQuadraticHecke.Endgame
