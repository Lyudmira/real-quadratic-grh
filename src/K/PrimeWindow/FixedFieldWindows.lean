import K.PrimeWindow.RayWindow

/-!
# Prime windows in a fixed field (readable PAPER.md §8, Proposition 8.1)

The prime-element window follows from `RayWindow` using the relative-error
Chebotarev estimate of Thorner–Zaman, the ray class degree bound of Weiss,
and the Takagi ray class field theorem. The exceptional zero is retained in
the main term and does not require a separate Siegel bound.

The rational-prime consequences below use the positivity of the norm in a
totally complex field, the norm congruence and complete splitting in a Galois
field. `fixedField_prime_windows` is the form used by `KParams.frob₀_supply`.
-/

noncomputable section

open scoped Classical
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Metric MeasureTheory

namespace RealQuadraticHecke.PrimeWindow

open Imported

/-- Degree-one prime elements in every sufficiently large logarithmic window,
uniformly in the modulus in the Landau–Page range. -/
theorem exists_prime_element_window (L : Type*) [Field L] [NumberField L] [IsTotallyComplex L] :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ U : ℝ in Filter.atTop, ∀ q : Ideal (𝓞 L), q ≠ ⊥ →
      Real.log (Ideal.absNorm q) ≤ c * Real.sqrt U →
      ∀ α : 𝓞 L, IsCoprime (Ideal.span {α}) q →
      ∃ π : 𝓞 L, π - α ∈ q ∧ (Ideal.absNorm (Ideal.span {π})).Prime ∧
        Real.log (Ideal.absNorm (Ideal.span {π})) ∈ Set.Icc U (U + 3 / 4) :=
  exists_prime_element_window_TZ L

/-! ### Rational primes splitting completely in a fixed Galois field -/

/-- The rational prime `p` *splits completely* in `L`: every prime ideal of `𝓞 L` containing `p`
is unramified over `ℤ` and has absolute norm `p`. -/
def SplitsCompletely (L : Type*) [Field L] [NumberField L] (p : ℕ) : Prop :=
  ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime], (p : 𝓞 L) ∈ Q →
    Algebra.IsUnramifiedAt ℤ Q ∧ Ideal.absNorm Q = p

/-- **Proposition 8.1 (element form)** for a fixed totally complex Galois field `L`: for a modulus
`M` with `log M ≤ v^D` and every window with `U ≥ e^{δ v}`, there is a prime element `π ≡ 1 mod M`
of `𝓞 L` whose norm `N_{L/ℚ} π = p` is a rational prime splitting completely in `L`, with
`log p ∈ [U, U + 1]`. -/
theorem fixedField_prime_element_windows (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    [IsTotallyComplex L] (D : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ v : ℝ in Filter.atTop, ∀ M : ℕ, 0 < M → Real.log M ≤ v ^ D →
      ∀ U : ℝ, Real.exp (δ * v) ≤ U →
      ∃ (π : 𝓞 L) (p : ℕ), p.Prime ∧ π - 1 ∈ Ideal.span {(M : 𝓞 L)} ∧
        (Ideal.span {π}).IsPrime ∧ Algebra.norm ℤ π = p ∧ Ideal.absNorm (Ideal.span {π}) = p ∧
        SplitsCompletely L p ∧ p ≡ 1 [MOD M] ∧ Real.log p ∈ Set.Icc U (U + 1) := by
  set n := Module.finrank ℚ L with hn
  have hn1 : 1 ≤ n := Module.finrank_pos
  obtain ⟨c, hc, hev⟩ := exists_prime_element_window L
  obtain ⟨U₀, hU₀⟩ := Filter.eventually_atTop.mp hev
  have hexp : Filter.Tendsto (fun v : ℝ => Real.exp (δ * v)) Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp (Filter.tendsto_id.const_mul_atTop hδ)
  have hlo := (isLittleO_pow_exp_pos_mul_atTop D (show 0 < δ / 2 by positivity)).bound
    (show (0 : ℝ) < c / n from div_pos hc (by exact_mod_cast hn1))
  filter_upwards [hlo, Filter.eventually_ge_atTop (0 : ℝ),
    hexp.eventually_ge_atTop (max U₀ ((discr L).natAbs : ℝ))] with v hvlo hv0 hvd
  intro M hM hMv U hU
  have hU₀U : U₀ ≤ U := le_trans (le_max_left _ _) (hvd.trans hU)
  have hdU : ((discr L).natAbs : ℝ) ≤ U := le_trans (le_max_right _ _) (hvd.trans hU)
  have hv := hU₀ U hU₀U
  set q : Ideal (𝓞 L) := Ideal.span {(M : 𝓞 L)} with hqdef
  have hM0 : (M : 𝓞 L) ≠ 0 := by exact_mod_cast hM.ne'
  have hq : q ≠ ⊥ := by rw [hqdef, Ne, Ideal.span_singleton_eq_bot]; exact hM0
  have hqnorm : Ideal.absNorm q = M ^ n := by
    rw [hqdef, Ideal.absNorm_span_singleton]
    have : Algebra.norm ℤ (M : 𝓞 L) = (M : ℤ) ^ n := by
      rw [show (M : 𝓞 L) = algebraMap ℤ (𝓞 L) (M : ℤ) by simp, Algebra.norm_algebraMap,
        RingOfIntegers.rank]
    rw [this, Int.natAbs_pow, Int.natAbs_natCast]
  have hqv : Real.log (Ideal.absNorm q) ≤ c * Real.sqrt U := by
    rw [hqnorm, Nat.cast_pow, Real.log_pow]
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
    have h1 : v ^ D ≤ c / n * Real.exp (δ / 2 * v) := by
      have := hvlo
      rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hv0 _),
        abs_of_pos (Real.exp_pos _)] at this
    have h2 : Real.exp (δ / 2 * v) ≤ Real.sqrt U := by
      have : Real.exp (δ / 2 * v) = Real.sqrt (Real.exp (δ * v)) := by
        rw [← Real.exp_half]; ring_nf
      rw [this]; exact Real.sqrt_le_sqrt (le_trans (le_refl _) hU)
    calc (n : ℝ) * Real.log M ≤ n * (c / n * Real.exp (δ / 2 * v)) := by gcongr; linarith
      _ = c * Real.exp (δ / 2 * v) := by field_simp
      _ ≤ c * Real.sqrt U := by gcongr
  have hcop : IsCoprime (Ideal.span {(1 : 𝓞 L)}) q := by
    rw [Ideal.span_singleton_one, Ideal.isCoprime_iff_sup_eq]; exact top_sup_eq q
  obtain ⟨π, hπq, hπp, hπlog⟩ := hv q hq hqv 1 hcop
  set p := Ideal.absNorm (Ideal.span {π}) with hpdef
  have hπ0 : π ≠ 0 := by
    rintro rfl
    have h0 : p = 0 := by rw [hpdef]; simp
    exact Nat.not_prime_zero (h0 ▸ hπp)
  -- the norm is positive, hence equal to `p`
  have hnormpos : 0 < Algebra.norm ℤ π := by
    have h := norm_pos_of_isTotallyComplex (L := L) (x := (π : L)) (by exact_mod_cast hπ0)
    rw [← Algebra.coe_norm_int] at h
    exact_mod_cast h
  have hnormp : Algebra.norm ℤ π = p := by
    rw [hpdef, Ideal.absNorm_span_singleton, Int.natCast_natAbs, abs_of_pos hnormpos]
  have hpU : (Real.exp U : ℝ) ≤ p := by
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hπp.pos
    rw [← Real.exp_log hp0]; exact Real.exp_le_exp.mpr hπlog.1
  have hdisc : ¬ ((p : ℤ) ∣ discr L) := by
    intro hdvd
    have hd0 : discr L ≠ 0 := discr_ne_zero L
    have h1 : p ∣ (discr L).natAbs := by
      rw [← Int.natCast_dvd_natCast, Int.natCast_natAbs]; exact (dvd_abs _ _).mpr hdvd
    have h2 : p ≤ (discr L).natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hd0) h1
    have h3 : ((discr L).natAbs : ℝ) < p := by
      have := Real.add_one_le_exp U
      linarith [hdU]
    exact absurd (by exact_mod_cast h2 : (p : ℝ) ≤ (discr L).natAbs) (not_le.mpr h3)
  refine ⟨π, p, hπp, hπq, Ideal.isPrime_of_irreducible_absNorm hπp.prime.irreducible, hnormp,
    rfl, splits_of_absNorm_span_eq_prime hπp rfl hdisc, ?_, ⟨hπlog.1, by linarith [hπlog.2]⟩⟩
  have h := norm_int_modEq_one_of_sub_mem (L := L) (M := M) hπq
  rw [hnormp] at h
  exact Int.natCast_modEq_iff.mp (by exact_mod_cast h)

/-- **Prime windows in the fixed field** (the statement consumed by `KParams.frob₀_supply`): for a
fixed totally complex Galois number field `L`, every modulus `M` with `log M ≤ v^D` and every window
`[U, U + 1]` with `U ≥ e^{δ v}` contain a rational prime `p ≡ 1 mod M` splitting completely in
`L`. -/
theorem fixedField_prime_windows (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    [IsTotallyComplex L] :
    ∀ (D : ℕ) (δ : ℝ), 0 < δ → ∀ᶠ v : ℝ in Filter.atTop, ∀ M : ℕ, 0 < M →
      Real.log M ≤ v ^ D → ∀ U : ℝ, Real.exp (δ * v) ≤ U →
      ∃ p : ℕ, p.Prime ∧ SplitsCompletely L p ∧ p ≡ 1 [MOD M] ∧
        Real.log p ∈ Set.Icc U (U + 1) := by
  intro D δ hδ
  filter_upwards [fixedField_prime_element_windows L D δ hδ] with v hv
  intro M hM hMv U hU
  obtain ⟨π, p, hp, -, -, -, -, hsplit, hmod, hlog⟩ := hv M hM hMv U hU
  exact ⟨p, hp, hsplit, hmod, hlog⟩

end RealQuadraticHecke.PrimeWindow
