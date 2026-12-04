import K.Imported.PrimeWindow
import K.PrimeWindow.WindowCount

/-! Prime-ideal windows via the relative-error Chebotarev estimate. -/

noncomputable section
open NumberField Filter
open scoped Classical

namespace RealQuadraticHecke.PrimeWindow
open Imported

variable {K : Type*} [Field K] [NumberField K]

/-- A ray principal integral ideal has an integral generator in the ray. -/
lemma exists_generator_of_ray_fraction {I q : Ideal (𝓞 K)} {a b : 𝓞 K}
    (hb : b ≠ 0) (haq : a - 1 ∈ q) (hbq : b - 1 ∈ q)
    (h : I * Ideal.span {b} = Ideal.span {a}) :
    ∃ t : 𝓞 K, I = Ideal.span {t} ∧ t - 1 ∈ q := by
  have hle : Ideal.span {a} ≤ Ideal.span {b} := h ▸ Ideal.mul_le_right
  obtain ⟨t, ht⟩ := Ideal.span_singleton_le_span_singleton.mp hle
  have hI : I = Ideal.span {t} := by
    apply mul_right_cancel₀ (show Ideal.span {b} ≠ 0 by
      rw [Ne, Submodule.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hb)
    rw [h, Ideal.span_singleton_mul_span_singleton, ht, mul_comm b t]
  refine ⟨t, hI, ?_⟩
  have he : t - 1 = (a - 1) - t * (b - 1) := by rw [ht]; ring
  rw [he]
  exact q.sub_mem haq (q.mul_mem_left _ hbq)

/-- A prime in a prescribed ray class with a representative `α` gives a prime
element congruent to `α` (not just a generator up to units). -/
lemma exists_generator_of_ray_class {I q : Ideal (𝓞 K)} {α a b : 𝓞 K}
    (hα : α ≠ 0) (hb : b ≠ 0) (haq : a - 1 ∈ q) (hbq : b - 1 ∈ q)
    (h : I * Ideal.span {α * b} = Ideal.span {a}) :
    ∃ t : 𝓞 K, I = Ideal.span {t} ∧ t * α - 1 ∈ q := by
  obtain ⟨t, ht, hmod⟩ := exists_generator_of_ray_fraction
    (I := I * Ideal.span {α}) (q := q) hb haq hbq
    (by rw [mul_assoc, Ideal.span_singleton_mul_span_singleton]; exact h)
  have hle : Ideal.span {t} ≤ Ideal.span {α} := ht ▸ Ideal.mul_le_right
  obtain ⟨u, hu⟩ := Ideal.span_singleton_le_span_singleton.mp hle
  have hI : I = Ideal.span {u} := by
    apply mul_right_cancel₀ (show Ideal.span {α} ≠ 0 by
      rw [Ne, Submodule.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hα)
    rw [ht, Ideal.span_singleton_mul_span_singleton, hu, mul_comm α u]
  exact ⟨u, hI, by rw [mul_comm, ← hu]; exact hmod⟩

lemma primeIdealSet_finite (K : Type*) [Field K] [NumberField K] (X : ℝ) :
    (primeIdealSet K X).Finite := by
  apply (Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 K) ⌊X⌋₊).subset
  intro P hP
  exact Nat.le_floor hP.2.2

/-- At most `n (√X+1)` prime ideals of norm at most `X` have composite norm. -/
lemma composite_prime_count (s : Finset (Ideal (𝓞 K))) {X : ℝ}
    (hs : ∀ P ∈ s, P.IsPrime ∧ P ≠ ⊥ ∧ ¬ P.absNorm.Prime ∧ (P.absNorm : ℝ) ≤ X) :
    (s.card : ℝ) ≤ Module.finrank ℚ K * (Real.sqrt X + 1) := by
  set B := ⌊Real.sqrt X⌋₊
  have hcard : s.card ≤ Module.finrank ℚ K * (B + 1) := by
    have := Finset.card_le_mul_card_image_of_maps_to (s := s)
      (f := fun P => P.absNorm.minFac) (t := Finset.range (B + 1)) ?_
      (Module.finrank ℚ K) ?_
    · rwa [Finset.card_range] at this
    · intro P hP
      obtain ⟨hp, hp0, hnp, hX⟩ := hs P hP
      rw [Finset.mem_range, Nat.lt_succ_iff]
      apply Nat.le_floor
      apply Real.le_sqrt_of_sq_le
      calc (P.absNorm.minFac : ℝ) ^ 2 ≤ P.absNorm := by
            exact_mod_cast Nat.minFac_sq_le_self
              (Nat.pos_of_ne_zero (fun h => hp0 (Ideal.absNorm_eq_zero_iff.mp h))) hnp
        _ ≤ X := hX
    · intro p _
      by_cases hne : (s.filter fun P => P.absNorm.minFac = p).Nonempty
      · obtain ⟨P₀, hP₀⟩ := hne
        obtain ⟨hm, hp⟩ := Finset.mem_filter.mp hP₀
        have hp' := (minFac_absNorm_mem (hs P₀ hm).1 (hs P₀ hm).2.1).1
        rw [hp] at hp'
        have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp'
        have hbot : Ideal.span {(p : ℤ)} ≠ ⊥ := by
          rw [Ne, Ideal.span_singleton_eq_bot]; exact hpZ.ne_zero
        have : (Ideal.span {(p : ℤ)}).IsMaximal :=
          ((Ideal.span_singleton_prime hpZ.ne_zero).mpr hpZ).isMaximal hbot
        calc _ ≤ (IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K)).card := by
              apply Finset.card_le_card
              intro P hP
              obtain ⟨hm, he⟩ := Finset.mem_filter.mp hP
              have hpP := (hs P hm).1
              have hmem := (minFac_absNorm_mem hpP (hs P hm).2.1).2
              rw [he] at hmem
              rw [IsDedekindDomain.mem_primesOverFinset_iff hbot]
              exact ⟨hpP, (Ideal.liesOver_span_iff hpP.ne_top hpZ).mpr (by simpa using hmem)⟩
          _ ≤ Module.finrank ℚ K := Ideal.card_primesOverFinset_le_finrank (𝓞 K) ℚ K hbot
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le _
  calc (s.card : ℝ) ≤ Module.finrank ℚ K * (B + 1 : ℕ) := by exact_mod_cast hcard
    _ ≤ _ := by push_cast; gcongr; exact Nat.floor_le (Real.sqrt_nonneg _)

/-- The exceptional-zero main term increases by a definite relative factor in a
fixed-width logarithmic window, even if the zero is arbitrarily close to 1. -/
lemma exceptional_main_growth {X β s : ℝ} (hX : 0 < X) (hβ : 1 / 2 < β)
    (hβ' : β < 1) (hs : s = -1 ∨ s = 0 ∨ s = 1)
    (hg : 0 ≤ X - s * X ^ β / β) :
    (11 / 8 : ℝ) * (X - s * X ^ β / β) ≤
      Real.exp (3 / 4) * X - s * (Real.exp (3 / 4) * X) ^ β / β := by
  have hβ0 : 0 < β := by linarith
  have hR : (11 / 8 : ℝ) ≤ Real.exp (3 / 4) := by
    linarith [Real.add_one_le_exp (3 / 4 : ℝ)]
  have hRβ : (11 / 8 : ℝ) ≤ Real.exp (3 / 4) ^ β := by
    rw [← Real.exp_mul]
    linarith [Real.add_one_le_exp ((3 / 4 : ℝ) * β)]
  have hRβ' : Real.exp (3 / 4) ^ β ≤ Real.exp (3 / 4) := by
    rw [← Real.exp_mul]
    exact Real.exp_le_exp.mpr (by linarith)
  have hXβ : 0 ≤ X ^ β / β := by positivity
  rw [Real.mul_rpow (by positivity) hX.le]
  rcases hs with rfl | rfl | rfl
  · have h1 := mul_le_mul_of_nonneg_right hR hX.le
    have h2 := mul_le_mul_of_nonneg_right hRβ hXβ
    simp only [neg_mul, one_mul, neg_div, sub_neg_eq_add, mul_div_assoc] at *
    rw [mul_add]
    exact add_le_add h1 h2
  · simp only [zero_mul, zero_div, sub_zero]
    exact mul_le_mul_of_nonneg_right hR hX.le
  · calc _ ≤ Real.exp (3 / 4) * (X - (1 : ℝ) * X ^ β / β) :=
          mul_le_mul_of_nonneg_right hR hg
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hRβ' hXβ
        simp only [one_mul, mul_div_assoc] at *
        rw [mul_sub]
        exact sub_le_sub_left h _

/-- Uniform numerical estimates for the two endpoints. `F` is a fixed upper
bound for the base-field part of the analytic conductor, `Q` the modulus norm.
The Landau--Page range here is `log Q ≤ √U/2`. -/
lemma eventually_ray_window_parameters {F A c C b B n : ℝ}
    (hF : 2 ≤ F) (hA : 0 < A) (hc : 0 < c) (hC : 0 < C) (hb : 0 < b)
    (hB : 0 < B) (hn : 0 < n) :
    ∀ᶠ U : ℝ in atTop, ∀ Q : ℝ, 1 ≤ Q → Real.log Q ≤ Real.sqrt U / 2 →
      Q < Real.exp U ∧ 2 ≤ Real.exp U ∧
      ∀ V : ℝ, U ≤ V → V ≤ U + 3 / 4 →
        (F * Q) ^ A ≤ Real.exp V ∧
        C * (Real.exp (-(c * Real.log (Real.exp V) / Real.log (F * Q))) +
          Real.exp (-Real.sqrt (c * Real.log (Real.exp V) / n))) ≤ 1 / 10 ∧
        B * Q * (C * (Real.sqrt (Real.exp U) + Real.sqrt (Real.exp V)) +
          n * (Real.sqrt (Real.exp V) + 1) * Real.log (Real.exp V)) <
          b / 10 * Real.exp V ^ (3 / 4 : ℝ) := by
  have hF0 : 0 < F := by linarith
  set T := max 0 (Real.log (20 * C)) with hT
  have hT0 : 0 ≤ T := le_max_left _ _
  have hTlog : Real.log (20 * C) ≤ T := le_max_right _ _
  have hsmall : C * Real.exp (-T) ≤ 1 / 20 := by
    have ht : Real.exp (Real.log (20 * C)) ≤ Real.exp T := Real.exp_le_exp.mpr hTlog
    rw [Real.exp_log (by positivity)] at ht
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith
  have hev : ∀ᶠ U : ℝ in atTop,
      B * (2 * C + 2 * n) * Real.exp (3 / 8) < b / 10 * Real.exp (U / 8) := by
    have ht : Tendsto (fun U : ℝ => Real.exp (U / 8)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by norm_num))
    filter_upwards [ht.eventually_gt_atTop (B * (2 * C + 2 * n) * Real.exp (3 / 8) / (b / 10))] with U hU
    exact (div_lt_iff₀ (by positivity)).mp hU |>.trans_eq (mul_comm _ _)
  filter_upwards [eventually_ge_atTop (1024 : ℝ),
    Real.tendsto_sqrt_atTop.eventually_ge_atTop (2 * Real.log F),
    Real.tendsto_sqrt_atTop.eventually_ge_atTop A,
    Real.tendsto_sqrt_atTop.eventually_ge_atTop (T / c),
    eventually_ge_atTop (n * T ^ 2 / c), hev] with U hU hUF hUA hUT hUT' hlarge
  have hU0 : 0 ≤ U := by linarith
  have hsq : Real.sqrt U * Real.sqrt U = U := Real.mul_self_sqrt hU0
  have hsq0 := Real.sqrt_nonneg U
  have hsq16 : 16 ≤ Real.sqrt U := by
    have := Real.sqrt_le_sqrt (show (16 : ℝ) ^ 2 ≤ U by linarith)
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16)] at this
  intro Q hQ hQU
  have hQ0 : 0 < Q := by linarith
  have hlog : Real.log (F * Q) ≤ Real.sqrt U := by
    rw [Real.log_mul hF0.ne' hQ0.ne']; linarith
  have hlog0 : 0 < Real.log (F * Q) := Real.log_pos (by nlinarith)
  have hQexp : Q ≤ Real.exp (U / 16) := by
    rw [← Real.exp_log hQ0]
    apply Real.exp_le_exp.mpr
    have hs : 16 * Real.sqrt U ≤ U := by nlinarith [mul_nonneg (sub_nonneg.mpr hsq16) hsq0]
    linarith
  refine ⟨hQexp.trans_lt (Real.exp_lt_exp.mpr (by linarith)), ?_, ?_⟩
  · linarith [Real.add_one_le_exp U]
  intro V hUV hVU
  have hV0 : 0 ≤ V := hU0.trans hUV
  rw [Real.log_exp]
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.rpow_def_of_pos (mul_pos hF0 hQ0)]
    apply Real.exp_le_exp.mpr
    calc Real.log (F * Q) * A ≤ Real.sqrt U * Real.sqrt U := by gcongr
      _ = U := hsq
      _ ≤ V := hUV
  · have h1 : T ≤ c * V / Real.log (F * Q) := by
      rw [le_div_iff₀ hlog0]
      have hT' : T ≤ c * Real.sqrt U := by
        have := (div_le_iff₀ hc).mp hUT
        linarith
      calc T * Real.log (F * Q) ≤ T * Real.sqrt U := by gcongr
        _ ≤ c * U := by nlinarith [mul_le_mul_of_nonneg_right hT' hsq0]
        _ ≤ c * V := by gcongr
    have h2 : T ≤ Real.sqrt (c * V / n) := by
      apply Real.le_sqrt_of_sq_le
      rw [le_div_iff₀ hn]
      have := (div_le_iff₀ hc).mp hUT'
      nlinarith [mul_le_mul_of_nonneg_left hUV hc.le]
    have h1' := Real.exp_le_exp.mpr (neg_le_neg h1)
    have h2' := Real.exp_le_exp.mpr (neg_le_neg h2)
    nlinarith [mul_le_mul_of_nonneg_left h1' hC.le, mul_le_mul_of_nonneg_left h2' hC.le]
  · have hVlog : V ≤ Real.exp (U / 16) := by
      have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ U / 16 by linarith)
      nlinarith
    have hY : Real.sqrt (Real.exp V) = Real.exp (V / 2) := (Real.exp_half V).symm
    have hX : Real.sqrt (Real.exp U) ≤ Real.sqrt (Real.exp V) :=
      Real.sqrt_le_sqrt (Real.exp_le_exp.mpr hUV)
    have hY1 : 1 ≤ Real.sqrt (Real.exp V) := by
      rw [hY]; exact Real.one_le_exp (by linarith)
    have hYhi : Real.sqrt (Real.exp V) ≤ Real.exp (U / 2 + 3 / 8) := by
      rw [hY]; exact Real.exp_le_exp.mpr (by linarith)
    have he1 : 1 ≤ Real.exp (U / 16) := Real.one_le_exp (by linarith)
    have hbound : C * (Real.sqrt (Real.exp U) + Real.sqrt (Real.exp V)) +
        n * (Real.sqrt (Real.exp V) + 1) * V ≤
        (2 * C + 2 * n) * Real.exp (U / 16) * Real.exp (U / 2 + 3 / 8) := by
      calc _ ≤ C * (2 * Real.exp (U / 2 + 3 / 8)) +
          n * (2 * Real.exp (U / 2 + 3 / 8)) * Real.exp (U / 16) := by
            gcongr <;> linarith
        _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hC.le (Real.exp_pos (U / 2 + 3 / 8)).le) (sub_nonneg.mpr he1)]
    calc _ ≤ B * Real.exp (U / 16) *
        ((2 * C + 2 * n) * Real.exp (U / 16) * Real.exp (U / 2 + 3 / 8)) := by gcongr
      _ = (B * (2 * C + 2 * n) * Real.exp (3 / 8)) * Real.exp (5 * U / 8) := by
        rw [Real.exp_add]
        have he : Real.exp (U / 16) * Real.exp (U / 16) * Real.exp (U / 2) =
            Real.exp (5 * U / 8) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        -- regroup the exponential factors
        rw [← he]
        ring
      _ < (b / 10 * Real.exp (U / 8)) * Real.exp (5 * U / 8) :=
        mul_lt_mul_of_pos_right hlarge (Real.exp_pos _)
      _ = b / 10 * Real.exp (3 * U / 4) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ b / 10 * Real.exp V ^ (3 / 4 : ℝ) := by
        rw [← Real.exp_mul]; gcongr <;> linarith

/-- Difference of the two finite prime sums. If every degree-one prime in the
window has weight zero, only the composite-norm primes can contribute. -/
lemma theta_difference_le {w : Ideal (𝓞 K) → ℕ → ℝ} {X Y : ℝ}
    (hX : 0 < X) (hXY : X ≤ Y) (hY : 1 ≤ Y)
    (hw : ∀ P j, 0 ≤ w P j ∧ w P j ≤ 1)
    (hbad : ∀ P : Ideal (𝓞 K), P.IsPrime → P ≠ ⊥ → P.absNorm.Prime →
      X < P.absNorm → (P.absNorm : ℝ) ≤ Y → w P 1 = 0) :
    weightedPrimeTheta K w Y - weightedPrimeTheta K w X ≤
      Module.finrank ℚ K * (Real.sqrt Y + 1) * Real.log Y := by
  let s := (primeIdealSet_finite K Y).toFinset
  let t := (primeIdealSet_finite K X).toFinset
  have hsub : t ⊆ s := by
    intro P hP
    have h : P ∈ primeIdealSet K X := (Set.Finite.mem_toFinset _).mp hP
    exact (Set.Finite.mem_toFinset _).mpr ⟨h.1, h.2.1, h.2.2.trans hXY⟩
  have hmem : ∀ P ∈ s \ t, P.IsPrime ∧ P ≠ ⊥ ∧ X < P.absNorm ∧ (P.absNorm : ℝ) ≤ Y := by
    intro P hP
    obtain ⟨hs, ht⟩ := Finset.mem_sdiff.mp hP
    have h : P ∈ primeIdealSet K Y := (Set.Finite.mem_toFinset _).mp hs
    refine ⟨h.1, h.2.1, ?_, h.2.2⟩
    by_contra! hh
    exact ht ((Set.Finite.mem_toFinset _).mpr ⟨h.1, h.2.1, hh⟩)
  let f := fun P : Ideal (𝓞 K) => w P 1 * Real.log P.absNorm
  have he : weightedPrimeTheta K w Y - weightedPrimeTheta K w X = ∑ P ∈ s \ t, f P := by
    unfold weightedPrimeTheta
    rw [finsum_mem_eq_finite_toFinset_sum _ (primeIdealSet_finite K Y),
      finsum_mem_eq_finite_toFinset_sum _ (primeIdealSet_finite K X)]
    change (∑ P ∈ s, f P) - (∑ P ∈ t, f P) = _
    linarith [Finset.sum_sdiff hsub (f := f)]
  rw [he]
  let u := (s \ t).filter fun P => ¬ P.absNorm.Prime
  have hsu : ∑ P ∈ s \ t, f P = ∑ P ∈ u, f P := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro P hP hu
    have hp : P.absNorm.Prime := by
      by_contra hn
      exact hu (Finset.mem_filter.mpr ⟨hP, hn⟩)
    obtain ⟨hpP, hp0, hlo, hhi⟩ := hmem P hP
    simp [f, hbad P hpP hp0 hp hlo hhi]
  rw [hsu]
  have hu : ∀ P ∈ u, P.IsPrime ∧ P ≠ ⊥ ∧ ¬ P.absNorm.Prime ∧ (P.absNorm : ℝ) ≤ Y := by
    intro P hP
    obtain ⟨hP, hn⟩ := Finset.mem_filter.mp hP
    obtain ⟨hp, hp0, _, hhi⟩ := hmem P hP
    exact ⟨hp, hp0, hn, hhi⟩
  calc ∑ P ∈ u, f P ≤ (u.card : ℝ) * Real.log Y := by
        rw [← nsmul_eq_mul]
        apply Finset.sum_le_card_nsmul
        intro P hP
        have hN := one_le_absNorm (hu P hP).2.1
        have hlog := Real.log_le_log (by linarith) (hu P hP).2.2.2
        calc f P ≤ 1 * Real.log P.absNorm :=
              mul_le_mul_of_nonneg_right (hw P 1).2 (Real.log_nonneg hN)
          _ ≤ _ := by simpa using hlog
    _ ≤ _ := mul_le_mul_of_nonneg_right (composite_prime_count u hu) (Real.log_nonneg hY)

/-! ### From the analytic input to degree-one primes of a prescribed Artin symbol -/

theorem exists_artin_prime_window (K : Type*) [Field K] [NumberField K]
    [IsTotallyComplex K] :
    ∀ᶠ U : ℝ in atTop, ∀ (E : Type) [Field E] [NumberField E] [Algebra K E]
      [IsGalois K E] (hab : ∀ σ τ : E ≃ₐ[K] E, σ * τ = τ * σ)
      (D : ClassField.ArtinData K E), Real.log D.𝔪.absNorm ≤ Real.sqrt U / 2 →
      ∀ σ : E ≃ₐ[K] E, ∃ P : Ideal (𝓞 K), P.IsPrime ∧ P ≠ ⊥ ∧
        P.absNorm.Prime ∧ IsCoprime P D.𝔪 ∧ D.Art P = σ ∧
        Real.log P.absNorm ∈ Set.Icc U (U + 3 / 4) := by
  obtain ⟨A, c, C, b, hA, hc, hC, hb, hTZ⟩ := thorner_zaman_psi K
  obtain ⟨B, hB, hW⟩ := weiss_ray_class_degree K
  set n : ℝ := (Module.finrank ℚ K : ℝ)
  have hn : 1 ≤ n := by
    change (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ)
    exact_mod_cast (show 1 ≤ Module.finrank ℚ K from Module.finrank_pos)
  set F : ℝ := 2 * (discr K).natAbs * n ^ Module.finrank ℚ K
  have hd : (1 : ℝ) ≤ (discr K).natAbs := by exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero K)
  have hF : 2 ≤ F := by
    have hpow : 1 ≤ n ^ Module.finrank ℚ K := one_le_pow₀ hn
    dsimp [F]
    nlinarith [mul_le_mul hd hpow (by norm_num : (0 : ℝ) ≤ 1) (by linarith)]
  filter_upwards [eventually_ray_window_parameters hF hA hc hC hb hB (show 0 < n by linarith)] with U hU
  intro E _ _ _ _ hab D hmod σ
  set Q : ℝ := (D.𝔪.absNorm : ℝ)
  have hQ := one_le_absNorm D.ne_bot
  obtain ⟨hQX, hX2, hV⟩ := hU Q hQ hmod
  set X := Real.exp U
  set Y := Real.exp (U + 3 / 4)
  have hXY : X ≤ Y := Real.exp_le_exp.mpr (by linarith)
  have hY2 : 2 ≤ Y := hX2.trans hXY
  obtain ⟨hXA, hXe, -⟩ := hV U le_rfl (by linarith)
  obtain ⟨hYA, hYe, hErr⟩ := hV (U + 3 / 4) (by linarith) le_rfl
  have hscale : primeWindowScale K D.𝔪 = F * Q := rfl
  obtain ⟨w, s, β, hs, hβ, hβ', hw, hArt, hθψ, hψ⟩ := hTZ E hab D σ
  obtain ⟨hGX, hψX⟩ := hψ X (by rw [hscale]; exact hXA) hX2
  obtain ⟨hGY, hψY⟩ := hψ Y (by rw [hscale]; exact hYA) hY2
  let g := fun Z : ℝ => Z - s * Z ^ β / β
  change b * X ^ (3 / 4 : ℝ) ≤ g X at hGX
  change b * Y ^ (3 / 4 : ℝ) ≤ g Y at hGY
  have hgX : 0 ≤ g X := le_trans (by positivity) hGX
  have hgY : 0 ≤ g Y := le_trans (by positivity) hGY
  have hg : (11 / 8 : ℝ) * g X ≤ g Y := by
    have hh := exceptional_main_growth (Real.exp_pos U) hβ hβ' hs hgX
    have hy : Y = Real.exp (3 / 4) * X := by
      change Real.exp (U + 3 / 4) = Real.exp (3 / 4) * Real.exp U
      rw [Real.exp_add, mul_comm]
    rw [hy]
    exact hh
  let N : ℝ := Nat.card (E ≃ₐ[K] E)
  have hN0 : 0 ≤ N := by positivity
  have hN := hW E hab D
  have hψX' : |N * weightedPrimePsi K w X - g X| ≤ g X / 10 := by
    refine hψX.trans ?_
    rw [hscale]
    calc _ = g X * (C * (Real.exp (-(c * Real.log X / Real.log (F * Q))) +
        Real.exp (-Real.sqrt (c * Real.log X / n)))) := by dsimp [g, n]; ring
      _ ≤ _ := by have := mul_le_mul_of_nonneg_left hXe hgX; linarith
  have hψY' : |N * weightedPrimePsi K w Y - g Y| ≤ g Y / 10 := by
    refine hψY.trans ?_
    rw [hscale]
    calc _ = g Y * (C * (Real.exp (-(c * Real.log Y / Real.log (F * Q))) +
        Real.exp (-Real.sqrt (c * Real.log Y / n)))) := by dsimp [g, n]; ring
      _ ≤ _ := by have := mul_le_mul_of_nonneg_left hYe hgY; linarith
  have hψdiff : g Y / 10 ≤ N * (weightedPrimePsi K w Y - weightedPrimePsi K w X) := by
    have hx := (abs_sub_le_iff.mp hψX').1
    have hy := (abs_sub_le_iff.mp hψY').2
    linarith
  by_contra! hnone
  have hbad : ∀ P : Ideal (𝓞 K), P.IsPrime → P ≠ ⊥ → P.absNorm.Prime →
      X < P.absNorm → (P.absNorm : ℝ) ≤ Y → w P 1 = 0 := by
    intro P hP hP0 hp hlo hhi
    have hcop : IsCoprime P D.𝔪 := by
      rw [Ideal.isCoprime_iff_sup_eq]
      by_contra hne
      have hle : D.𝔪 ≤ P := by
        have he := (hP.isMaximal hP0).eq_of_le hne (le_sup_left : P ≤ P ⊔ D.𝔪)
        exact le_sup_right.trans he.symm.le
      have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
      have hh := Nat.le_of_dvd (Nat.pos_of_ne_zero (fun h => D.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))) hdvd
      have hh' : (P.absNorm : ℝ) ≤ Q := by
        change (P.absNorm : ℝ) ≤ (D.𝔪.absNorm : ℝ)
        exact_mod_cast hh
      linarith
    have hne : D.Art P ≠ σ := by
      intro he
      apply hnone P hP hP0 hp hcop he
      exact ⟨(Real.le_log_iff_exp_le (by exact_mod_cast hp.pos)).mpr hlo.le,
        (Real.log_le_iff_le_exp (by exact_mod_cast hp.pos)).mpr hhi⟩
    rw [hArt P hP hP0 hcop 1 one_pos, pow_one, if_neg hne]
  have hθ := theta_difference_le (Real.exp_pos U) hXY (by linarith) hw hbad
  have hθX := (abs_sub_le_iff.mp (hθψ X hX2)).1
  have hθY := (abs_sub_le_iff.mp (hθψ Y hY2)).2
  have hdiff : weightedPrimePsi K w Y - weightedPrimePsi K w X ≤
      C * (Real.sqrt X + Real.sqrt Y) + n * (Real.sqrt Y + 1) * Real.log Y := by
    linarith
  have hbound := mul_le_mul_of_nonneg_left hdiff hN0
  have hlogY : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
  have hn0 : 0 ≤ n := by linarith
  have hbound' := mul_le_mul_of_nonneg_right hN (show 0 ≤ C * (Real.sqrt X + Real.sqrt Y) +
      n * (Real.sqrt Y + 1) * Real.log Y by positivity)
  change B * Q * (C * (Real.sqrt X + Real.sqrt Y) +
    n * (Real.sqrt Y + 1) * Real.log Y) < b / 10 * Y ^ (3 / 4 : ℝ) at hErr
  linarith

/-! ### From ray classes to prime elements -/

theorem exists_prime_element_window_TZ (K : Type*) [Field K] [NumberField K]
    [IsTotallyComplex K] :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ U : ℝ in atTop, ∀ q : Ideal (𝓞 K), q ≠ ⊥ →
      Real.log q.absNorm ≤ c * Real.sqrt U →
      ∀ α : 𝓞 K, IsCoprime (Ideal.span {α}) q →
      ∃ π : 𝓞 K, π - α ∈ q ∧ (Ideal.absNorm (Ideal.span {π})).Prime ∧
        Real.log (Ideal.absNorm (Ideal.span {π})) ∈ Set.Icc U (U + 3 / 4) := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  filter_upwards [exists_artin_prime_window K] with U hU
  intro q hq hqU α hα
  obtain ⟨E, _, _, _, _, Art, hab, hunram, hfrob, hmul, hsurj, hker⟩ :=
    Imported.takagi_ray_class_field K q hq (∅ : Set (InfinitePlace K)) (by simp)
  let D : ClassField.ArtinData K E :=
    { 𝔪 := q
      Art := Art
      ne_bot := hq
      unram := hunram
      frob := hfrob
      mul := hmul
      surj := hsurj
      principal := fun a ha ha1 _ => (hker (Ideal.span {a})
        (ClassField.span_singleton_ne_bot ha) (ClassField.isCoprime_span_of_sub_one_mem ha1)).mpr
        ⟨a, 1, ha, one_ne_zero, ha1, by simp, by simp, by simp, by simp⟩ }
  -- Replace a zero representative (possible only for the unit ideal) by 1,
  -- and use a lift of the inverse residue class.
  have hinv : ∃ γ : 𝓞 K, γ ≠ 0 ∧ IsCoprime (Ideal.span {γ}) q ∧ α * γ - 1 ∈ q := by
    by_cases hqtop : q = ⊤
    · exact ⟨1, one_ne_zero, by simp [hqtop, Ideal.isCoprime_iff_sup_eq], by simp [hqtop]⟩
    obtain ⟨a, ha, b, hb, hab⟩ := hα.exists
    obtain ⟨γ, hγ⟩ := Ideal.mem_span_singleton'.mp ha
    have hmod : α * γ - 1 ∈ q := by
      have he : α * γ - 1 = -b := by rw [mul_comm, hγ]; linear_combination hab
      rw [he]; exact q.neg_mem hb
    have hγ0 : γ ≠ 0 := by
      intro he
      rw [he, mul_zero, zero_sub] at hmod
      have := q.neg_mem hmod
      simp only [neg_neg] at this
      exact hqtop (Ideal.eq_top_of_isUnit_mem q this isUnit_one)
    have hc := ClassField.isCoprime_span_of_sub_one_mem hmod
    rw [← Ideal.span_singleton_mul_span_singleton] at hc
    exact ⟨γ, hγ0, (IsCoprime.mul_left_iff.mp hc).2, hmod⟩
  obtain ⟨γ, hγ, hγc, hαγ⟩ := hinv
  obtain ⟨P, hP, hP0, hp, hPc, hArt, hlog⟩ :=
    hU E hab D (by change Real.log q.absNorm ≤ Real.sqrt U / 2; linarith) ((Art (Ideal.span {γ}))⁻¹)
  change IsCoprime P q at hPc
  change Art P = (Art (Ideal.span {γ}))⁻¹ at hArt
  have hker1 : Art (P * Ideal.span {γ}) = 1 := by
    rw [hmul _ _ hP0 (ClassField.span_singleton_ne_bot hγ) hPc hγc, hArt, inv_mul_cancel]
  obtain ⟨a, b, ha, hb, haq, hbq, _, _, he⟩ := (hker (P * Ideal.span {γ})
    (mul_ne_zero hP0 (ClassField.span_singleton_ne_bot hγ)) (hPc.mul_left hγc)).mp hker1
  obtain ⟨π, hπ, hπγ⟩ := exists_generator_of_ray_class hγ hb haq hbq
    (by rw [← Ideal.span_singleton_mul_span_singleton, ← mul_assoc]; exact he)
  refine ⟨π, ?_, hπ ▸ hp, hπ ▸ hlog⟩
  have hmod : (π - α) * γ ∈ q := by
    rw [sub_mul, ← sub_sub_sub_cancel_right (π * γ) (α * γ) 1]
    exact q.sub_mem hπγ hαγ
  obtain ⟨u, hu, v, hv, huv⟩ := hγc.exists
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp hu
  have h1 : (π - α) * u ∈ q := by
    rw [← hw, ← mul_assoc, mul_comm (π - α) w, mul_assoc]
    exact q.mul_mem_left _ hmod
  have h2 : (π - α) * v ∈ q := q.mul_mem_left _ hv
  have h3 := q.add_mem h1 h2
  rwa [← mul_add, huv, mul_one] at h3

end RealQuadraticHecke.PrimeWindow
