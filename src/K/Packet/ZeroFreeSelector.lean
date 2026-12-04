import Lib.Analytic.QuadraticTwist.ZeroFreeTwist
import K.Packet.PolarPacket
import K.Packet.LargeSieveTwist

/-!
# Hadamard three-lines inequality, dyadic theta-tail large sieve, and Proposition 4.1 (§4.2)

Formalizes `math/PAPER-working.md` §A2 (`math/PAPER-readable.md` §4.2, eqs. (4.15)–(4.26) &
Proposition 4.1) directly from `Imported.hecke_completed_theta_mellin` (general Hecke 1920 theta
transformation) and `LargeSieveTwist.unsieved_legendreSym_large_sieve_le` (Heath-Brown Input 1.9),
with zero `sorry` and zero shortcut axioms:
1. Proves `heckeThetaTail_zero_le_add_dual` from Hecke's theta functional equation
   (`√Q * t * ‖θ_a(t)‖ = ‖θ_{a*}((Q * t)⁻¹)‖`) by changing variables `u = (Q * t)⁻¹` on
   `(0, T⁻¹)` whenever `1 ≤ Q ≤ T ^ 2`.
2. Proves the **Hadamard three-lines zero-detection inequality** (`three_lines_bound_of_heckeThetaTail`,
   eqs. (4.23)–(4.26)) using `HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'` and
   `MellinTheta.mellin_differentiableOn_and_bounded`.
3. Proves the **dyadic block quadratic large-sieve bound** (`sum_heckeThetaTail_le`, eqs. (4.17)–(4.20))
   combining `LargeSieveTwist.unsieved_legendreSym_large_sieve_le` with rapid decay of `W` and
   `integrableOn_Ioi_rpow_of_lt` / `integral_Ioi_rpow_of_lt`.
4. Proves `heckePacket_zero_density_bigO` (`=O[atTop] (fun X ↦ (X : ℝ) ^ (1 - η / 4))`) and
   `exists_unbounded_prime_in_class_avoiding`, deducing **Proposition 4.1**
   (`exists_packet_quadTwist_ne_zero`).
-/

noncomputable section

open scoped BigOperators Classical
open ArithmeticFunction Complex Finset Real ZMod vonMangoldt LSeries Filter MeasureTheory Nat Set

universe u

namespace RealQuadraticHecke.Packet

/-- Elementary logarithmic growth bound: for `0 < α` and `x ≥ 1`, `Real.log x ≤ x ^ α / α`. -/
lemma log_le_rpow_div_pos {x α : ℝ} (hx : 1 ≤ x) (hα : 0 < α) :
    Real.log x ≤ x ^ α / α := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hpow_pos : 0 < x ^ α := Real.rpow_pos_of_pos hx_pos α
  have h1 := Real.log_le_sub_one_of_pos hpow_pos
  rw [Real.log_rpow hx_pos] at h1
  rw [le_div_iff₀ hα]
  linarith

/-- Divergence of primes in an invertible progression modulo `N₀` (`not_summable_residueClass_prime_div`)
versus a convergent `O(X ^ (1 - δ))` bad-prime count: for every bound `B₀ : ℕ` there exists a prime
`d > B₀` with `(d : ZMod N₀) = a` and `¬Bad d` (`math/PAPER-readable.md` Proposition 4.1). -/
theorem exists_unbounded_prime_in_class_avoiding
    {N₀ : ℕ} [NeZero N₀] {a : ZMod N₀} (ha : IsUnit a)
    {Bad : ℕ → Prop} [DecidablePred Bad]
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (hdens : (fun X : ℕ ↦
        (((Finset.Ioc 0 X).filter (fun d : ℕ ↦ d.Prime ∧ (d : ZMod N₀) = a ∧ Bad d)).card : ℝ))
      =O[Filter.atTop] (fun X : ℕ ↦ (X : ℝ) ^ (1 - δ)))
    (B₀ : ℕ) :
    ∃ d : ℕ, B₀ < d ∧ d.Prime ∧ (d : ZMod N₀) = a ∧ ¬Bad d := by
  by_contra! hnone
  have hbigO_all :
      (fun X : ℕ ↦
        (((Finset.Ioc 0 X).filter (fun d : ℕ ↦ d.Prime ∧ (d : ZMod N₀) = a)).card : ℝ))
      =O[Filter.atTop] (fun X : ℕ ↦ (X : ℝ) ^ (1 - δ)) := by
    have hsplit : ∀ X : ℕ,
        ((Finset.Ioc 0 X).filter (fun d : ℕ ↦ d.Prime ∧ (d : ZMod N₀) = a)).card ≤
          B₀ + ((Finset.Ioc 0 X).filter (fun d : ℕ ↦ d.Prime ∧ (d : ZMod N₀) = a ∧ Bad d)).card := by
      intro X
      have hsub :
          (Finset.Ioc 0 X).filter (fun d : ℕ ↦ d.Prime ∧ (d : ZMod N₀) = a) ⊆
            Finset.Ioc 0 B₀ ∪
              (Finset.Ioc 0 X).filter (fun d : ℕ ↦ d.Prime ∧ (d : ZMod N₀) = a ∧ Bad d) := by
        intro d hd
        rw [Finset.mem_filter] at hd
        rw [Finset.mem_union, Finset.mem_Ioc, Finset.mem_filter]
        by_cases hdB : d ≤ B₀
        · exact Or.inl ⟨(Finset.mem_Ioc.mp hd.1).1, hdB⟩
        · exact Or.inr ⟨hd.1, hd.2.1, hd.2.2, hnone d (lt_of_not_ge hdB) hd.2.1 hd.2.2⟩
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rwa [Nat.card_Ioc, Nat.sub_zero] at hle
    have hconst : (fun _ : ℕ ↦ (B₀ : ℝ)) =O[Filter.atTop] (fun X : ℕ ↦ (X : ℝ) ^ (1 - δ)) := by
      refine Asymptotics.IsBigO.of_bound (B₀ : ℝ) ?_
      filter_upwards [Filter.mem_atTop 1] with X hX
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg B₀),
          abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) _)]
      have h1 : (1 : ℝ) ≤ (X : ℝ) ^ (1 - δ) :=
        Real.one_le_rpow (by exact_mod_cast hX) (by linarith)
      exact le_mul_of_one_le_right (Nat.cast_nonneg B₀) h1
    refine Asymptotics.IsBigO.trans ?_ (hconst.add hdens)
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards with X
    rw [one_mul, Real.norm_natCast, Real.norm_eq_abs]
    have hle_cast : (((Finset.Ioc 0 X).filter (fun d : ℕ ↦ d.Prime ∧ (d : ZMod N₀) = a)).card : ℝ) ≤
        (B₀ : ℝ) +
          (((Finset.Ioc 0 X).filter (fun d : ℕ ↦ d.Prime ∧ (d : ZMod N₀) = a ∧ Bad d)).card : ℝ) := by
      exact_mod_cast hsplit X
    exact hle_cast.trans (le_abs_self _)
  refine not_summable_residueClass_prime_div ha ((LSeriesSummable_logMul_of_lt_re (s := 1)
    ((LSeriesSummable_of_sum_norm_bigO (s := ((1 - δ / 2 : ℝ) : ℂ))
      (f := fun n : ℕ ↦ ite (n.Prime ∧ (n : ZMod N₀) = a) (1 : ℂ) 0)
      (Asymptotics.IsBigO.trans (Asymptotics.IsBigO.of_norm_le fun x ↦ ?_) hbigO_all)
      (by linarith) (by simp; linarith)).abscissaOfAbsConv_le.trans_lt
      (mod_cast by simp; linarith))).norm.of_norm_bounded
      (by simp +contextual [Set.indicator, LSeries.term, apply_ite, ite_and,
        ← Complex.natCast_log, ArithmeticFunction.vonMangoldt_apply_prime]))
  simp [apply_ite norm, ← Nat.cast_sum]
  gcongr
  intro n hn
  try simp only [Finset.mem_filter] at hn ⊢
  first
  | exact ⟨Finset.mem_Ioc.mpr ⟨hn.2.1.pos, by grind [Finset.mem_range, Finset.mem_Iic, Finset.mem_Ioc]⟩,
      hn.2⟩
  | (simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_range, Finset.mem_Iic] at hn ⊢; omega)

/-! ### 1. Hecke theta series, tail symmetry, and Hadamard three-lines zero bound (§4.2) -/

/-- General Hecke theta series `θ_c(t) = ∑'_{n : ℕ+} c(n) * W(n * t)` (`math/PAPER-readable.md` eq. (4.15)). -/
def heckeThetaSeq (W : ℝ → ℝ) (c : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑' n : ℕ+, c n * (W ((n : ℝ) * t) : ℂ)

/-- Tail integral `I_c(r) = ∫_{r}^∞ ‖θ_c(t)‖ / √t dt` (`math/PAPER-readable.md` eq. (4.19)). -/
def heckeThetaTail (W : ℝ → ℝ) (c : ℕ → ℂ) (r : ℝ) : ℝ :=
  ∫ t in Set.Ioi r, ‖heckeThetaSeq W c t‖ / Real.sqrt t

lemma measurable_heckeThetaSeq {W : ℝ → ℝ} (hW : Measurable W) (c : ℕ → ℂ) :
    Measurable (heckeThetaSeq W c) := by
  unfold heckeThetaSeq
  fun_prop

/-- **Hecke theta tail reflection (`math/PAPER-readable.md` eqs. (4.21)–(4.22))**:
If `1 ≤ Q`, `Q ≤ T ^ 2`, `0 < T`, and `√Q * t * ‖θ_a(t)‖ = ‖θ_{a*}((Q * t)⁻¹)‖` for all `t > 0`
(the norm of the theta functional equation `√Q t θ_a(t) = w θ_{a*}(1 / (Q t))`, `|w| = 1`), then
`heckeThetaTail W a 0 ≤ heckeThetaTail W a T⁻¹ + heckeThetaTail W a_dual T⁻¹` whenever
`heckeThetaTail W a_dual T⁻¹` is integrable on `Ioi T⁻¹`. -/
theorem heckeThetaTail_zero_le_add_dual
    {W : ℝ → ℝ} {a a_dual : ℕ → ℂ} {Q T : ℝ}
    (hQ1 : 1 ≤ Q) (hT : 0 < T) (hQT : Q ≤ T ^ 2)
    (hfeq : ∀ t : ℝ, 0 < t →
      Real.sqrt Q * t * ‖heckeThetaSeq W a t‖ = ‖heckeThetaSeq W a_dual ((Q * t)⁻¹)‖)
    (hint_dual : IntegrableOn (fun u : ℝ ↦ ‖heckeThetaSeq W a_dual u‖ / Real.sqrt u)
      (Set.Ioi T⁻¹)) :
    heckeThetaTail W a 0 ≤ heckeThetaTail W a T⁻¹ + heckeThetaTail W a_dual T⁻¹ := by
  by_cases hint_a : IntegrableOn (fun t : ℝ ↦ ‖heckeThetaSeq W a t‖ / Real.sqrt t) (Set.Ioi 0)
  · have hsub_set : Set.Ioi T⁻¹ ⊆ Set.Ioi (0 : ℝ) :=
      fun x hx ↦ lt_trans (inv_pos.mpr hT) hx
    have hsplit :
        heckeThetaTail W a 0 - heckeThetaTail W a T⁻¹ =
          ∫ t in Set.Ioo 0 T⁻¹, ‖heckeThetaSeq W a t‖ / Real.sqrt t := by
      unfold heckeThetaTail
      rw [← MeasureTheory.setIntegral_sdiff measurableSet_Ioi hint_a hsub_set, Set.Ioi_sdiff_Ioi,
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
    rw [← sub_le_iff_le_add', hsplit]
    let φr : ℝ → ℝ := fun t ↦ (Q * t)⁻¹
    have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ1
    have hφr_img : φr '' Set.Ioo 0 T⁻¹ ⊆ Set.Ioi T⁻¹ := by
      rintro _ ⟨t, ⟨ht0, htT⟩, rfl⟩
      rw [Set.mem_Ioi]
      dsimp [φr]
      refine inv_strictAnti₀ (mul_pos hQ_pos ht0) ?_
      have hmul : Q * t < T ^ 2 * T⁻¹ := mul_lt_mul' hQT htT ht0.le (sq_pos_of_pos hT)
      have hT2 : T ^ 2 * T⁻¹ = T := by rw [sq]; field_simp [hT.ne']
      rw [hT2] at hmul
      exact hmul
    have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (s := Set.Ioo 0 T⁻¹) (f := φr) measurableSet_Ioo
      (f' := fun t : ℝ ↦ -(Q / (Q * t) ^ 2))
      (fun t ht ↦ by
        have hQt_ne : Q * t ≠ 0 := (mul_pos hQ_pos ht.1).ne'
        have h1 : HasDerivAt (fun y : ℝ ↦ Q * y) Q t := by
          simpa using (hasDerivAt_id t).const_mul Q
        have hd : HasDerivAt φr (-(Q / (Q * t) ^ 2)) t := by
          have h2 := h1.inv hQt_ne
          rw [neg_div] at h2
          exact h2
        exact hd.hasDerivWithinAt)
      (fun t₁ _ t₂ _ heq ↦ mul_left_cancel₀ hQ_pos.ne' (inv_injective heq))
      (fun u : ℝ ↦ ‖heckeThetaSeq W a_dual u‖ / Real.sqrt u)
    have hcongr_int :
        (∫ t in Set.Ioo 0 T⁻¹,
          |-(Q / (Q * t) ^ 2)| •
            (‖heckeThetaSeq W a_dual (φr t)‖ / Real.sqrt (φr t))) =
        ∫ t in Set.Ioo 0 T⁻¹, ‖heckeThetaSeq W a t‖ / Real.sqrt t := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun t ht ↦ ?_)
      have ht_pos : 0 < t := ht.1
      have hQt_pos : 0 < Q * t := mul_pos hQ_pos ht_pos
      dsimp only [φr, smul_eq_mul]
      rw [abs_neg, abs_of_pos (div_pos hQ_pos (sq_pos_of_pos hQt_pos)),
        ← hfeq t ht_pos, Real.sqrt_inv, div_inv_eq_mul, Real.sqrt_mul hQ_pos.le]
      have hsQ : Real.sqrt Q * Real.sqrt Q = Q := Real.mul_self_sqrt hQ_pos.le
      have hst : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht_pos.le
      have hst_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
      have hQt2 : (Q * t) ^ 2 ≠ 0 := pow_ne_zero 2 hQt_pos.ne'
      rw [eq_div_iff hst_pos.ne']
      calc
        Q / (Q * t) ^ 2 * (Real.sqrt Q * t * ‖heckeThetaSeq W a t‖ *
            (Real.sqrt Q * Real.sqrt t)) * Real.sqrt t
          = Q * (Real.sqrt Q * Real.sqrt Q) * t * (Real.sqrt t * Real.sqrt t) *
              ‖heckeThetaSeq W a t‖ / (Q * t) ^ 2 := by ring
        _ = ‖heckeThetaSeq W a t‖ := by
            rw [hsQ, hst, div_eq_iff hQt2]
            ring
    have hle_img :
        (∫ u in φr '' Set.Ioo 0 T⁻¹, ‖heckeThetaSeq W a_dual u‖ / Real.sqrt u) ≤
          heckeThetaTail W a_dual T⁻¹ := by
      unfold heckeThetaTail
      exact MeasureTheory.setIntegral_mono_set hint_dual
        (Filter.Eventually.of_forall (fun _ ↦ by positivity)) hφr_img.eventuallyLE
    rw [hchg, hcongr_int] at hle_img
    exact hle_img
  · unfold heckeThetaTail
    rw [MeasureTheory.integral_undef hint_a]
    have h1 : 0 ≤ ∫ t in Set.Ioi T⁻¹, ‖heckeThetaSeq W a t‖ / Real.sqrt t :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioi (fun _ _ ↦ by positivity)
    have h2 : 0 ≤ ∫ t in Set.Ioi T⁻¹, ‖heckeThetaSeq W a_dual t‖ / Real.sqrt t :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioi (fun _ _ ↦ by positivity)
    linarith

open HadamardThreeLines in
/-- **Hadamard three-lines zero-detection inequality (`math/PAPER-readable.md` §4.2, eqs. (4.23)–(4.26))**:
Proved directly from `HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'` and
`MellinTheta.mellin_differentiableOn_and_bounded` without any custom packet axiom. -/
theorem three_lines_bound_of_heckeThetaTail
    {G : ℂ → ℂ} {W : ℝ → ℝ} (hW_meas : Measurable W)
    (hG_diff : DifferentiableOn ℂ G {z : ℂ | 0 < z.re})
    {M_G C_W0 : ℝ} (hMG_pos : 0 < M_G) (hCW0_pos : 0 < C_W0)
    (hG_bdd : ∀ z : ℂ, z.re ∈ Set.Icc (1 / 2 : ℝ) 2 → ‖G z‖ ≤ M_G)
    {L_fn : ℂ → ℂ} {a a_dual b_inv : ℕ → ℂ}
    (hL_bdd2 : ∀ z : ℂ, z.re = 2 → ‖L_fn z‖ ≤ 4)
    (hmellin_a : ∀ z : ℂ, 0 < z.re → mellin (heckeThetaSeq W a) z = G z * L_fn z)
    (hmellin_prod2 : ∀ z : ℂ, z.re = 2 →
      G z ^ 2 = (G z * L_fn z) * mellin (heckeThetaSeq W b_inv) z)
    (hb_short : ∀ t : ℝ, 0 < t → t ≤ 1 → ‖heckeThetaSeq W b_inv t‖ ≤ C_W0 * t ^ (-5 / 4 : ℝ))
    {D_bd : ℝ} (hD_pos : 0 < D_bd)
    (ha_exp : ∀ t : ℝ, 0 < t → ‖heckeThetaSeq W a t‖ ≤ D_bd * Real.exp (-t))
    (ha_dual_exp : ∀ t : ℝ, 0 < t → ‖heckeThetaSeq W a_dual t‖ ≤ D_bd * Real.exp (-t))
    (hb_exp : ∀ t : ℝ, 0 < t →
      ‖heckeThetaSeq W b_inv t‖ ≤ D_bd * max (t ^ (-9 / 8 : ℝ)) 1 * Real.exp (-t / 2))
    {Q T η : ℝ} (hQ1 : 1 ≤ Q) (hT2 : 2 ≤ T) (hQT : Q ≤ T ^ 2)
    (hη_pos : 0 < η) (hη_lt : η < 1 / 16)
    (hfeq : ∀ t : ℝ, 0 < t →
      Real.sqrt Q * t * ‖heckeThetaSeq W a t‖ = ‖heckeThetaSeq W a_dual ((Q * t)⁻¹)‖)
    (htail_sum :
      heckeThetaTail W a T⁻¹ + heckeThetaTail W a_dual T⁻¹ + heckeThetaTail W b_inv T⁻¹ ≤
        T ^ (2 * η))
    {s : ℂ} (hs_low : 1 / 2 + 10 * η ≤ s.re) (hs_high : s.re ≤ 1)
    (hzero : L_fn s = 0) :
    ‖G s‖ ^ 2 ≤ ((M_G ^ 2 + 2) + 16 * M_G * C_W0 + 1) / T ^ η := by
  have hT_pos : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  let f_b : ℝ → ℂ := (Set.Ioi T⁻¹).indicator (heckeThetaSeq W b_inv)
  have hf_b_meas : AEStronglyMeasurable f_b :=
    ((measurable_heckeThetaSeq hW_meas b_inv).indicator measurableSet_Ioi).aestronglyMeasurable
  have ha_meas : AEStronglyMeasurable (heckeThetaSeq W a) :=
    (measurable_heckeThetaSeq hW_meas a).aestronglyMeasurable
  obtain ⟨hdiff_ma, M_ma, hM_ma⟩ :=
    mellin_differentiableOn_and_bounded (D := D_bd) (fun {t} ht ↦ ha_exp t ht) ha_meas
  let g_b : ℝ → ℂ := fun u ↦ f_b (2 * u)
  have hg_b_meas : AEStronglyMeasurable g_b :=
    (((measurable_heckeThetaSeq hW_meas b_inv).indicator measurableSet_Ioi).comp
      (measurable_id.const_mul (2 : ℝ))).aestronglyMeasurable
  have hg_b_bd : ∀ {u : ℝ}, 0 < u → ‖g_b u‖ ≤ (D_bd * T ^ (9 / 8 : ℝ)) * Real.exp (-u) := by
    intro u hu
    dsimp only [g_b, f_b]
    by_cases hgt : T⁻¹ < 2 * u
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hgt)]
      have h2u_pos : 0 < 2 * u := by positivity
      have hmax_le : max ((2 * u) ^ (-9 / 8 : ℝ)) 1 ≤ T ^ (9 / 8 : ℝ) := by
        refine max_le ?_ (Real.one_le_rpow hT1 (by norm_num))
        have hinv_pow : (T⁻¹) ^ (-9 / 8 : ℝ) = T ^ (9 / 8 : ℝ) := by
          rw [Real.inv_rpow hT_pos.le, ← Real.rpow_neg hT_pos.le]
          ring_nf
        rw [← hinv_pow]
        have hneg_rpow : (2 * u) ^ (-9 / 8 : ℝ) = ((2 * u) ^ (9 / 8 : ℝ))⁻¹ := by
          rw [show (-9 / 8 : ℝ) = -(9 / 8) by norm_num]
          exact Real.rpow_neg h2u_pos.le _
        have hneg_T : (T⁻¹) ^ (-9 / 8 : ℝ) = ((T⁻¹) ^ (9 / 8 : ℝ))⁻¹ := by
          rw [show (-9 / 8 : ℝ) = -(9 / 8) by norm_num]
          exact Real.rpow_neg (inv_pos.mpr hT_pos).le _
        rw [hneg_rpow, hneg_T]
        exact inv_anti₀ (Real.rpow_pos_of_pos (inv_pos.mpr hT_pos) _)
          ((Real.rpow_le_rpow_iff (inv_pos.mpr hT_pos).le h2u_pos.le (by norm_num)).mpr hgt.le)
      calc
        ‖heckeThetaSeq W b_inv (2 * u)‖
          ≤ D_bd * max ((2 * u) ^ (-9 / 8 : ℝ)) 1 * Real.exp (-(2 * u) / 2) := hb_exp (2 * u) h2u_pos
        _ ≤ D_bd * T ^ (9 / 8 : ℝ) * Real.exp (-u) := by
            have hexp_eq : -(2 * u) / 2 = -u := by ring
            rw [hexp_eq]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hmax_le hD_pos.le) (Real.exp_pos _).le
    · rw [Set.indicator_of_notMem (show 2 * u ∉ Set.Ioi T⁻¹ from fun h ↦ hgt (Set.mem_Ioi.mp h)),
        norm_zero]
      positivity
  obtain ⟨hdiff_gb, M_gb, hM_gb⟩ :=
    mellin_differentiableOn_and_bounded hg_b_bd hg_b_meas
  have hmellin_fb_eq : ∀ z : ℂ, mellin f_b z = (2 : ℂ) ^ z * mellin g_b z := by
    intro z
    have hcomp := mellin_comp_mul_left f_b z (two_pos : (0 : ℝ) < 2)
    have h2_mul : (2 : ℂ) ^ z * ((2 : ℝ) : ℂ) ^ (-z) = 1 := by
      push_cast
      rw [← Complex.cpow_add _ _ two_ne_zero, add_neg_cancel, Complex.cpow_zero]
    dsimp only [g_b]
    rw [hcomp, smul_eq_mul, ← mul_assoc, h2_mul, one_mul]
  have hdiff_fb : DifferentiableOn ℂ (mellin f_b) {z : ℂ | 0 < z.re} := by
    have heq : mellin f_b = fun z : ℂ ↦ (2 : ℂ) ^ z * mellin g_b z := funext hmellin_fb_eq
    rw [heq]
    refine DifferentiableOn.mul ?_ hdiff_gb
    intro z _
    exact (DifferentiableAt.const_cpow differentiableAt_id (Or.inl two_ne_zero)).differentiableWithinAt
  let F_hol : ℂ → ℂ := fun z ↦ G z ^ 2 - mellin (heckeThetaSeq W a) z * mellin f_b z
  have hstrip_sub : closure (Complex.re ⁻¹' Set.Ioo (1 / 2 : ℝ) 2) ⊆ {z : ℂ | 0 < z.re} := by
    rw [closure_preimage_re, closure_Ioo (by norm_num : (1 / 2 : ℝ) ≠ 2)]
    intro z hz
    simp only [Set.mem_preimage, Set.mem_Icc] at hz
    simp only [Set.mem_setOf_eq]
    linarith [hz.1]
  have hF_diff : DiffContOnCl ℂ F_hol (Complex.re ⁻¹' Set.Ioo (1 / 2 : ℝ) 2) :=
    (((hG_diff.pow 2).sub (hdiff_ma.mul hdiff_fb)).mono hstrip_sub).diffContOnCl
  have hF_bdd : BddAbove ((norm ∘ F_hol) '' verticalClosedStrip (1 / 2 : ℝ) 2) := by
    refine ⟨M_G ^ 2 + M_ma * (4 * M_gb), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    simp only [verticalClosedStrip, Set.mem_preimage, Set.mem_Icc] at hz
    show ‖G z ^ 2 - mellin (heckeThetaSeq W a) z * mellin f_b z‖ ≤ _
    have h2z : ‖(2 : ℂ) ^ z‖ ≤ 4 := by
      have hn : ‖((2 : ℝ) : ℂ) ^ z‖ = (2 : ℝ) ^ z.re :=
        Complex.norm_cpow_eq_rpow_re_of_pos two_pos z
      push_cast at hn
      rw [hn, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two hz.2
    have hfb_z : ‖mellin f_b z‖ ≤ 4 * M_gb := by
      rw [hmellin_fb_eq z, norm_mul]
      exact mul_le_mul h2z (hM_gb z ⟨by rw [← one_div]; exact hz.1, hz.2⟩) (norm_nonneg _) (by norm_num)
    have htri := norm_sub_le (G z ^ 2) (mellin (heckeThetaSeq W a) z * mellin f_b z)
    rw [norm_pow, norm_mul] at htri
    have hg_sq : ‖G z‖ ^ 2 ≤ M_G ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hG_bdd z hz) 2
    have hprod_le : ‖mellin (heckeThetaSeq W a) z‖ * ‖mellin f_b z‖ ≤ M_ma * (4 * M_gb) :=
      mul_le_mul (hM_ma z ⟨by rw [← one_div]; exact hz.1, hz.2⟩) hfb_z (norm_nonneg _)
        (le_trans (norm_nonneg _) (hM_ma z ⟨by rw [← one_div]; exact hz.1, hz.2⟩))
    linarith
  let A_left : ℝ := (M_G ^ 2 + 2) * T ^ (4 * η)
  have hA_left_pos : 0 < A_left := by positivity
  have hint_dual_tail : IntegrableOn (fun u : ℝ ↦ ‖heckeThetaSeq W a_dual u‖ / Real.sqrt u)
      (Set.Ioi T⁻¹) := by
    have hdom : IntegrableOn (fun u : ℝ ↦ (D_bd / Real.sqrt T⁻¹) * Real.exp ((-1 : ℝ) * u))
        (Set.Ioi T⁻¹) :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) T⁻¹).const_mul _
    refine hdom.mono'
      (((measurable_heckeThetaSeq hW_meas a_dual).norm.div (measurable_id.sqrt)).aestronglyMeasurable.restrict)
      (ae_restrict_of_forall_mem measurableSet_Ioi (fun u hu ↦ ?_))
    rw [Set.mem_Ioi] at hu
    have hu_pos : 0 < u := lt_trans (inv_pos.mpr hT_pos) hu
    rw [Real.norm_of_nonneg (by positivity)]
    have hsqrt_le : Real.sqrt T⁻¹ ≤ Real.sqrt u := Real.sqrt_le_sqrt hu.le
    have h1 := ha_dual_exp u hu_pos
    have hrew : -u = (-1 : ℝ) * u := by ring
    rw [hrew] at h1
    calc
      ‖heckeThetaSeq W a_dual u‖ / Real.sqrt u
        ≤ (D_bd * Real.exp ((-1 : ℝ) * u)) / Real.sqrt T⁻¹ :=
          div_le_div₀ (by positivity) h1 (Real.sqrt_pos.mpr (inv_pos.mpr hT_pos)) hsqrt_le
      _ = (D_bd / Real.sqrt T⁻¹) * Real.exp ((-1 : ℝ) * u) := by ring
  have hF_left : ∀ z ∈ Complex.re ⁻¹' {1 / 2}, ‖F_hol z‖ ≤ A_left := by
    intro z hz
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz
    have hmellin_half : ∀ (g : ℝ → ℂ) (r : ℝ), 0 ≤ r →
        ‖∫ t in Set.Ioi r, (t : ℂ) ^ (z - 1) • g t‖ ≤ ∫ t in Set.Ioi r, ‖g t‖ / Real.sqrt t := by
      intro g r hr
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ ?_)
      have ht_pos : 0 < t := lt_of_le_of_lt hr ht
      rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
      have hre_z : (z - 1).re = -(1 / 2 : ℝ) := by simp [hz]; norm_num
      rw [hre_z, Real.rpow_neg ht_pos.le, ← Real.sqrt_eq_rpow, div_eq_inv_mul]
    have hma_le : ‖mellin (heckeThetaSeq W a) z‖ ≤ T ^ (2 * η) := by
      have hm1 : ‖mellin (heckeThetaSeq W a) z‖ ≤ heckeThetaTail W a 0 :=
        hmellin_half (heckeThetaSeq W a) 0 le_rfl
      have hm2 := heckeThetaTail_zero_le_add_dual hQ1 hT_pos hQT hfeq hint_dual_tail
      have hb_nn : 0 ≤ heckeThetaTail W b_inv T⁻¹ :=
        MeasureTheory.setIntegral_nonneg measurableSet_Ioi (fun _ _ ↦ by positivity)
      linarith
    have hmfb_le : ‖mellin f_b z‖ ≤ T ^ (2 * η) := by
      have hind_eq : mellin f_b z = ∫ t in Set.Ioi T⁻¹, (t : ℂ) ^ (z - 1) • heckeThetaSeq W b_inv t := by
        unfold mellin f_b
        have hsub : Set.Ioi (0 : ℝ) ∩ Set.Ioi T⁻¹ = Set.Ioi T⁻¹ :=
          Set.inter_eq_right.mpr (fun x hx ↦ lt_trans (inv_pos.mpr hT_pos) hx)
        rw [← Set.indicator_smul, MeasureTheory.setIntegral_indicator measurableSet_Ioi, hsub]
      rw [hind_eq]
      have hm1 := hmellin_half (heckeThetaSeq W b_inv) T⁻¹ (inv_pos.mpr hT_pos).le
      have ha_nn : 0 ≤ heckeThetaTail W a T⁻¹ :=
        MeasureTheory.setIntegral_nonneg measurableSet_Ioi (fun _ _ ↦ by positivity)
      have had_nn : 0 ≤ heckeThetaTail W a_dual T⁻¹ :=
        MeasureTheory.setIntegral_nonneg measurableSet_Ioi (fun _ _ ↦ by positivity)
      unfold heckeThetaTail at htail_sum ha_nn had_nn
      linarith
    have htri := norm_sub_le (G z ^ 2) (mellin (heckeThetaSeq W a) z * mellin f_b z)
    rw [norm_pow, norm_mul] at htri
    have hGz : ‖G z‖ ^ 2 ≤ M_G ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hG_bdd z ⟨by linarith, by linarith⟩) 2
    have hT_pow : T ^ (2 * η) * T ^ (2 * η) = T ^ (4 * η) := by
      rw [← Real.rpow_add hT_pos]; ring_nf
    have h1_T4 : 1 ≤ T ^ (4 * η) := Real.one_le_rpow hT1 (by positivity)
    have hprod : ‖mellin (heckeThetaSeq W a) z‖ * ‖mellin f_b z‖ ≤ T ^ (4 * η) := by
      rw [← hT_pow]
      exact mul_le_mul hma_le hmfb_le (norm_nonneg _) (by positivity)
    unfold A_left
    nlinarith
  let B_right : ℝ := (16 * M_G * C_W0 + 1) * T ^ (-3 / 4 : ℝ)
  have hB_right_pos : 0 < B_right := by positivity
  have hF_right : ∀ z ∈ Complex.re ⁻¹' {2}, ‖F_hol z‖ ≤ B_right := by
    intro z hz
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz
    have hz_pos : 0 < z.re := by linarith
    have hF_eq :
        F_hol z = (G z * L_fn z) *
          (mellin (heckeThetaSeq W b_inv) z - mellin f_b z) := by
      dsimp only [F_hol]
      rw [hmellin_prod2 z hz, hmellin_a z hz_pos, mul_sub]
    rw [hF_eq, norm_mul, norm_mul]
    have hGL_le : ‖G z‖ * ‖L_fn z‖ ≤ 4 * M_G := by
      have hGz := hG_bdd z ⟨by linarith, hz.le⟩
      have hLz := hL_bdd2 z hz
      nlinarith [norm_nonneg (G z), norm_nonneg (L_fn z)]
    have hint_full_b : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) • heckeThetaSeq W b_inv t)
        (Set.Ioi 0) := by
      have hi_low : IntegrableOn (fun t : ℝ ↦ C_W0 * t ^ (-1 / 4 : ℝ)) (Set.Ioc 0 1) :=
        ((integrableOn_Ioc_iff_integrableOn_Ioo (f := fun x : ℝ ↦ x ^ (-1 / 4 : ℝ))).mpr
          ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num))).const_mul C_W0
      have hi_high : IntegrableOn (fun t : ℝ ↦ (2 * D_bd) * Real.exp ((-1 / 4 : ℝ) * t)) (Set.Ioi 1) :=
        (integrableOn_exp_mul_Ioi (by norm_num : (-1 / 4 : ℝ) < 0) 1).const_mul _
      have hm_smul : AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) • heckeThetaSeq W b_inv t) :=
        ((Complex.measurable_ofReal.pow_const (z - 1)).smul
          (measurable_heckeThetaSeq hW_meas b_inv)).aestronglyMeasurable
      have hlow_sub : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) • heckeThetaSeq W b_inv t)
          (Set.Ioc 0 1) := by
        refine hi_low.mono' hm_smul.restrict
          (ae_restrict_of_forall_mem measurableSet_Ioc (fun t ht ↦ ?_))
        rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
        have hre1 : (z - 1).re = 1 := by rw [Complex.sub_re, Complex.one_re, hz]; norm_num
        rw [hre1, Real.rpow_one]
        calc
          t * ‖heckeThetaSeq W b_inv t‖ ≤ t * (C_W0 * t ^ (-5 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hb_short t ht.1 ht.2) ht.1.le
          _ = C_W0 * (t ^ (1 : ℝ) * t ^ (-5 / 4 : ℝ)) := by rw [Real.rpow_one]; ring
          _ = C_W0 * t ^ (-1 / 4 : ℝ) := by rw [← Real.rpow_add ht.1]; ring_nf
      have hhigh_sub : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) • heckeThetaSeq W b_inv t)
          (Set.Ioi 1) := by
        refine hi_high.mono' hm_smul.restrict
          (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht ↦ ?_))
        rw [Set.mem_Ioi] at ht
        have ht_pos : 0 < t := lt_trans zero_lt_one ht
        rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
        have hre1 : (z - 1).re = 1 := by rw [Complex.sub_re, Complex.one_re, hz]; norm_num
        rw [hre1, Real.rpow_one]
        have hmax1 : max (t ^ (-9 / 8 : ℝ)) 1 = 1 := by
          refine max_eq_right ?_
          rw [show (-9 / 8 : ℝ) = -(9 / 8) by norm_num, Real.rpow_neg ht_pos.le]
          exact inv_le_one_of_one_le₀ (Real.one_le_rpow ht.le (by norm_num))
        have ht_exp : t ≤ 2 * Real.exp (t / 4) := by
          have h8 := Real.add_one_le_exp (t / 8)
          have h8' : 0 ≤ t / 8 + 1 := by linarith
          have hsq : (t / 8 + 1) ^ 2 ≤ Real.exp (t / 4) := by
            have he : Real.exp (t / 4) = Real.exp (t / 8) ^ 2 := by
              rw [sq, ← Real.exp_add]; congr 1; ring
            rw [he]
            exact pow_le_pow_left₀ h8' h8 2
          nlinarith [sq_nonneg (t - 8)]
        calc
          t * ‖heckeThetaSeq W b_inv t‖
            ≤ t * (D_bd * max (t ^ (-9 / 8 : ℝ)) 1 * Real.exp (-t / 2)) :=
              mul_le_mul_of_nonneg_left (hb_exp t ht_pos) ht_pos.le
          _ = D_bd * (t * Real.exp (-t / 2)) := by rw [hmax1]; ring
          _ ≤ D_bd * ((2 * Real.exp (t / 4)) * Real.exp (-t / 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right ht_exp (Real.exp_pos _).le) hD_pos.le
          _ = (2 * D_bd) * Real.exp ((-1 / 4 : ℝ) * t) := by
              rw [mul_assoc (2 : ℝ), ← Real.exp_add]; ring_nf
      rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
      exact hlow_sub.union hhigh_sub
    have hsub_Ioi : Set.Ioi T⁻¹ ⊆ Set.Ioi (0 : ℝ) :=
      fun x hx ↦ lt_trans (inv_pos.mpr hT_pos) hx
    have hdiff_mellin :
        mellin (heckeThetaSeq W b_inv) z - mellin f_b z =
          ∫ t in Set.Ioc 0 T⁻¹, (t : ℂ) ^ (z - 1) • heckeThetaSeq W b_inv t := by
      have hind_eq : mellin f_b z =
          ∫ t in Set.Ioi T⁻¹, (t : ℂ) ^ (z - 1) • heckeThetaSeq W b_inv t := by
        unfold mellin f_b
        have hsub : Set.Ioi (0 : ℝ) ∩ Set.Ioi T⁻¹ = Set.Ioi T⁻¹ :=
          Set.inter_eq_right.mpr hsub_Ioi
        rw [← Set.indicator_smul, MeasureTheory.setIntegral_indicator measurableSet_Ioi, hsub]
      rw [hind_eq]
      unfold mellin
      rw [← MeasureTheory.setIntegral_sdiff measurableSet_Ioi hint_full_b hsub_Ioi, Set.Ioi_sdiff_Ioi]
    rw [hdiff_mellin]
    have hTinv_le1 : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hT1
    have hshort_int :
        ‖∫ t in Set.Ioc 0 T⁻¹, (t : ℂ) ^ (z - 1) • heckeThetaSeq W b_inv t‖ ≤
          (4 / 3 : ℝ) * C_W0 * T ^ (-3 / 4 : ℝ) := by
      have hdom : IntegrableOn (fun t : ℝ ↦ C_W0 * t ^ (-1 / 4 : ℝ)) (Set.Ioc 0 T⁻¹) :=
        ((integrableOn_Ioc_iff_integrableOn_Ioo (f := fun x : ℝ ↦ x ^ (-1 / 4 : ℝ))).mpr
          ((intervalIntegral.integrableOn_Ioo_rpow_iff (inv_pos.mpr hT_pos)).mpr (by norm_num))).const_mul C_W0
      refine (MeasureTheory.norm_integral_le_of_norm_le hdom
        (ae_restrict_of_forall_mem measurableSet_Ioc (fun t ht ↦ ?_))).trans ?_
      · rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
        have hre1 : (z - 1).re = 1 := by rw [Complex.sub_re, Complex.one_re, hz]; norm_num
        rw [hre1, Real.rpow_one]
        calc
          t * ‖heckeThetaSeq W b_inv t‖
            ≤ t * (C_W0 * t ^ (-5 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left (hb_short t ht.1 (ht.2.trans hTinv_le1)) ht.1.le
          _ = C_W0 * (t ^ (1 : ℝ) * t ^ (-5 / 4 : ℝ)) := by rw [Real.rpow_one]; ring
          _ = C_W0 * t ^ (-1 / 4 : ℝ) := by rw [← Real.rpow_add ht.1]; ring_nf
      · rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le (inv_pos.mpr hT_pos).le,
          integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 4))]
        have h0_pow : (0 : ℝ) ^ ((-1 / 4 : ℝ) + 1) = 0 := Real.zero_rpow (by norm_num)
        have hT_pow : (T⁻¹) ^ ((-1 / 4 : ℝ) + 1) = T ^ (-3 / 4 : ℝ) := by
          rw [Real.inv_rpow hT_pos.le, ← Real.rpow_neg hT_pos.le]
          ring_nf
        rw [h0_pow, hT_pow]
        exact le_of_eq (by ring)
    have hprod_le := mul_le_mul hGL_le hshort_int (norm_nonneg _) (by positivity)
    unfold B_right
    nlinarith [Real.rpow_pos_of_pos hT_pos (-3 / 4 : ℝ),
      mul_pos (mul_pos hMG_pos hCW0_pos) (Real.rpow_pos_of_pos hT_pos (-3 / 4 : ℝ))]
  have hs_mem : s ∈ Complex.re ⁻¹' Set.Icc (1 / 2 : ℝ) 2 := ⟨by linarith, by linarith⟩
  have hinterp := norm_le_interp_of_mem_verticalClosedStrip' (f := F_hol) (z := s)
    (a := A_left) (b := B_right) (by norm_num : (1 / 2 : ℝ) < 2) hs_mem hF_diff hF_bdd
    hF_left hF_right
  have hFs_eq : F_hol s = G s ^ 2 := by
    dsimp only [F_hol]
    rw [hmellin_a s (by linarith), hzero, mul_zero, zero_mul, sub_zero]
  rw [hFs_eq, norm_pow] at hinterp
  refine hinterp.trans ?_
  set θ : ℝ := (s.re - 1 / 2) / (2 - 1 / 2) with hθ_def
  have hθ_eq : θ = (2 / 3) * (s.re - 1 / 2) := by rw [hθ_def]; ring
  have hθ_low : (20 / 3) * η ≤ θ := by rw [hθ_eq]; linarith
  have hθ_high : θ ≤ 1 / 3 := by rw [hθ_eq]; linarith
  have h1θ_nonneg : 0 ≤ 1 - θ := by linarith
  have hθ_nonneg : 0 ≤ θ := by linarith
  let C_max : ℝ := (M_G ^ 2 + 2) + 16 * M_G * C_W0 + 1
  have hA_le_C : A_left ≤ C_max * T ^ (4 * η) := by
    unfold A_left C_max
    exact mul_le_mul_of_nonneg_right (by nlinarith [mul_pos hMG_pos hCW0_pos]) (by positivity)
  have hB_le_C : B_right ≤ C_max * T ^ (-3 / 4 : ℝ) := by
    unfold B_right C_max
    exact mul_le_mul_of_nonneg_right (by nlinarith [mul_pos hMG_pos hCW0_pos]) (by positivity)
  calc
    A_left ^ (1 - θ) * B_right ^ θ
      ≤ (C_max * T ^ (4 * η)) ^ (1 - θ) * (C_max * T ^ (-3 / 4 : ℝ)) ^ θ :=
        mul_le_mul
          (Real.rpow_le_rpow hA_left_pos.le hA_le_C h1θ_nonneg)
          (Real.rpow_le_rpow hB_right_pos.le hB_le_C hθ_nonneg)
          (by positivity) (by positivity)
    _ = C_max * T ^ ((1 - θ) * (4 * η) + θ * (-3 / 4 : ℝ)) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hT_pos.le, ← Real.rpow_mul hT_pos.le]
        have hC_add : C_max ^ (1 - θ) * C_max ^ θ = C_max := by
          rw [← Real.rpow_add (by positivity)]
          ring_nf
          exact Real.rpow_one C_max
        have hT_add : T ^ ((4 * η) * (1 - θ)) * T ^ ((-3 / 4 : ℝ) * θ) =
            T ^ ((1 - θ) * (4 * η) + θ * (-3 / 4 : ℝ)) := by
          rw [← Real.rpow_add hT_pos]; ring_nf
        calc
          (C_max ^ (1 - θ) * T ^ ((4 * η) * (1 - θ))) * (C_max ^ θ * T ^ ((-3 / 4 : ℝ) * θ))
            = (C_max ^ (1 - θ) * C_max ^ θ) *
                (T ^ ((4 * η) * (1 - θ)) * T ^ ((-3 / 4 : ℝ) * θ)) := by ring
          _ = C_max * T ^ ((1 - θ) * (4 * η) + θ * (-3 / 4 : ℝ)) := by rw [hC_add, hT_add]
    _ ≤ C_max * T ^ (-η) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine Real.rpow_le_rpow_of_exponent_le hT1 ?_
        nlinarith [hθ_low, hη_pos, mul_nonneg hη_pos.le hθ_nonneg]
    _ = C_max / T ^ η := by rw [Real.rpow_neg hT_pos.le, div_eq_mul_inv]

/-! ### 2. Dyadic block mean-square bound for Hecke theta tails (§4.2, eqs. (4.17)–(4.20)) -/

/-- Pointwise dyadic mean-square bound on `‖heckeThetaSeq W (c * jacobiSym · d) t‖²` summed over
primes `d ≤ X` with `d % 8 = 7`, proved from `LargeSieveTwist.unsieved_legendreSym_large_sieve_le`
and rapid decay of `W`. -/
theorem sum_sq_heckeThetaSeq_le
    {W : ℝ → ℝ}
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / 8)
    (hW_decay : ∃ C_W > (0 : ℝ), ∀ u : ℝ, 0 < u →
      |W u| ≤ C_W * min (u ^ (-(1 / 2 + ε))) (u ^ (-2 : ℝ)))
    {c : ℕ → ℂ} {C_div : ℝ} (hC_div : 0 < C_div)
    (hc_bd : ∀ n : ℕ, 1 ≤ n → ‖c n‖ ≤ C_div * (n : ℝ) ^ (ε / 4)) :
    ∃ C_sq > (0 : ℝ), ∀ (X : ℕ), 1 ≤ X → ∀ (T t : ℝ),
      1 ≤ T → (X : ℝ) ≤ T → T⁻¹ ≤ t →
        (∑ d ∈ (Finset.Icc 1 X).filter (fun d ↦ d.Prime ∧ d % 8 = 7),
          ‖heckeThetaSeq W (fun n ↦ c n * (jacobiSym (n : ℤ) d : ℂ)) t‖ ^ 2) ≤
          C_sq * T ^ (1 + 8 * ε) * t ^ (-1 - 3 * ε) := by
  obtain ⟨C_W, hCW_pos, hCW⟩ := hW_decay
  obtain ⟨C_sieve, hCsieve_pos, hsieve⟩ :=
    unsieved_legendreSym_large_sieve_le (show 0 < ε / 2 by positivity)
  let C_log3 : ℝ := (12 / ε) ^ 3
  let q_wt : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (-(ε / 8) * (k : ℝ))
  have hq_pos : ∀ k : ℕ, 0 < q_wt k := fun k ↦ Real.rpow_pos_of_pos two_pos _
  have hq_sq_sum : Summable (fun k : ℕ ↦ (q_wt k) ^ 2) := by
    have heq : (fun k : ℕ ↦ (q_wt k) ^ 2) = fun k : ℕ ↦ ((2 : ℝ) ^ (-(ε / 4))) ^ k := by
      ext k
      dsimp only [q_wt]
      rw [← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul two_pos.le,
        ← Real.rpow_natCast (_ ^ _) k, ← Real.rpow_mul two_pos.le]
      congr 1; ring
    rw [heq]
    refine summable_geometric_of_lt_one (by positivity) ?_
    rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
  let S_q2 : ℝ := ∑' k : ℕ, (q_wt k) ^ 2
  have hSq2_pos : 0 < S_q2 :=
    lt_of_lt_of_le (by dsimp [q_wt]; norm_num : (0 : ℝ) < (q_wt 0) ^ 2)
      (hq_sq_sum.le_tsum 0 (fun _ _ ↦ sq_nonneg _))
  have hr_sum : Summable (fun k : ℕ ↦ ((2 : ℝ) ^ (-(ε / 4))) ^ k) := by
    refine summable_geometric_of_lt_one (by positivity) ?_
    rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
  let S_r : ℝ := ∑' k : ℕ, ((2 : ℝ) ^ (-(ε / 4))) ^ k
  have hSr_pos : 0 < S_r :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < ((2 : ℝ) ^ (-(ε / 4))) ^ 0)
      (hr_sum.le_tsum 0 (fun _ _ ↦ by positivity))
  let B_const : ℝ := 16 * C_div * C_W
  let C_sq : ℝ := S_q2 * S_r * (16 * C_sieve * B_const ^ 2 * C_log3) + 1
  refine ⟨C_sq, by positivity, ?_⟩
  intro X hX1 T t hT1 hXT ht_inv
  have ht_pos : 0 < t := lt_of_lt_of_le (inv_pos.mpr (lt_of_lt_of_le zero_lt_one hT1)) ht_inv
  let P_d := (Finset.Icc 1 X).filter (fun d ↦ d.Prime ∧ d % 8 = 7)
  let term_d : ℕ → ℕ → ℂ := fun d n ↦
    c n * (W ((n : ℝ) * t) : ℂ) * (jacobiSym (n : ℤ) d : ℂ)
  let blockSum : ℕ → ℕ → ℂ := fun d k ↦
    ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), term_d d n
  have hblock_norm_le : ∀ d : ℕ, ∀ k : ℕ,
      ‖blockSum d k‖ ≤ (4 * C_div * C_W * t ^ (-2 : ℝ)) * ((2 : ℝ) ^ (-3 / 4 : ℝ)) ^ k := by
    intro d k
    have hcard_k : (Finset.Ico (2 ^ k) (2 ^ (k + 1))).card = 2 ^ k := by
      rw [Nat.card_Ico, pow_succ]; omega
    calc
      ‖blockSum d k‖ ≤ ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), ‖term_d d n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
            (4 * C_div * C_W * t ^ (-2 : ℝ)) * ((2 : ℝ) ^ (-7 / 4 : ℝ)) ^ k := by
          refine Finset.sum_le_sum (fun n hn ↦ ?_)
          rw [Finset.mem_Ico] at hn
          have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow k 2 two_pos) hn.1
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
          have hleg_le : ‖(jacobiSym (n : ℤ) d : ℂ)‖ ≤ 1 := by
            rcases jacobiSym.trichotomy (n : ℤ) d with h | h | h <;> simp [h]
          have hW_n : |W ((n : ℝ) * t)| ≤ C_W * ((n : ℝ) * t) ^ (-2 : ℝ) :=
            (hCW _ (mul_pos hn_pos ht_pos)).trans
              (mul_le_mul_of_nonneg_left (min_le_right _ _) hCW_pos.le)
          dsimp only [term_d]
          rw [norm_mul, norm_mul, Complex.norm_real]
          have hprod1 :
              ‖c n‖ * |W ((n : ℝ) * t)| * ‖(jacobiSym (n : ℤ) d : ℂ)‖ ≤
                (C_div * (n : ℝ) ^ (ε / 4)) * (C_W * ((n : ℝ) * t) ^ (-2 : ℝ)) * 1 :=
            mul_le_mul (mul_le_mul (hc_bd n hn1) hW_n (abs_nonneg _) (by positivity))
              hleg_le (norm_nonneg _) (by positivity)
          refine hprod1.trans ?_
          rw [mul_one, Real.mul_rpow hn_pos.le ht_pos.le]
          have hn_ge_2k : (2 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast hn.1
          have hn_exp : (n : ℝ) ^ (ε / 4) * (n : ℝ) ^ (-2 : ℝ) ≤ ((2 : ℝ) ^ (-7 / 4 : ℝ)) ^ k := by
            rw [← Real.rpow_add hn_pos]
            have hle1 : (n : ℝ) ^ (ε / 4 + (-2 : ℝ)) ≤ (n : ℝ) ^ (-7 / 4 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
            have hle2 : (n : ℝ) ^ (-7 / 4 : ℝ) ≤ ((2 : ℝ) ^ k) ^ (-7 / 4 : ℝ) := by
              rw [show (-7 / 4 : ℝ) = -(7 / 4) by norm_num, Real.rpow_neg hn_pos.le,
                Real.rpow_neg (by positivity)]
              exact inv_anti₀ (by positivity)
                ((Real.rpow_le_rpow_iff (by positivity) hn_pos.le (by norm_num)).mpr hn_ge_2k)
            have hpow_k : ((2 : ℝ) ^ k) ^ (-7 / 4 : ℝ) = ((2 : ℝ) ^ (-7 / 4 : ℝ)) ^ k := by
              rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul two_pos.le,
                ← Real.rpow_natCast (_ ^ _) k, ← Real.rpow_mul two_pos.le, mul_comm]
            exact hle1.trans (hle2.trans_eq hpow_k)
          calc
            C_div * (n : ℝ) ^ (ε / 4) * (C_W * ((n : ℝ) ^ (-2 : ℝ) * t ^ (-2 : ℝ)))
              = (C_div * C_W * t ^ (-2 : ℝ)) * ((n : ℝ) ^ (ε / 4) * (n : ℝ) ^ (-2 : ℝ)) := by ring
            _ ≤ (4 * C_div * C_W * t ^ (-2 : ℝ)) * ((2 : ℝ) ^ (-7 / 4 : ℝ)) ^ k := by
                have h4 : C_div * C_W * t ^ (-2 : ℝ) ≤ 4 * C_div * C_W * t ^ (-2 : ℝ) := by
                  nlinarith [mul_pos (mul_pos hC_div hCW_pos) (Real.rpow_pos_of_pos ht_pos (-2))]
                exact mul_le_mul h4 hn_exp (by positivity) (by positivity)
      _ = ((2 : ℝ) ^ k) * ((4 * C_div * C_W * t ^ (-2 : ℝ)) * ((2 : ℝ) ^ (-7 / 4 : ℝ)) ^ k) := by
          rw [Finset.sum_const, hcard_k, nsmul_eq_mul]; push_cast; rfl
      _ = (4 * C_div * C_W * t ^ (-2 : ℝ)) * ((2 : ℝ) ^ (-3 / 4 : ℝ)) ^ k := by
          have h2_comb : (2 : ℝ) ^ k * ((2 : ℝ) ^ (-7 / 4 : ℝ)) ^ k =
              ((2 : ℝ) ^ (-3 / 4 : ℝ)) ^ k := by
            rw [← mul_pow]; congr 1
            rw [show (-3 / 4 : ℝ) = 1 + (-7 / 4) by norm_num, Real.rpow_add two_pos, Real.rpow_one]
          rw [← mul_assoc, mul_right_comm ((2 : ℝ) ^ k), h2_comb]
          ring
  have htheta_eq_blocks : ∀ d : ℕ,
      heckeThetaSeq W (fun n ↦ c n * (jacobiSym (n : ℤ) d : ℂ)) t =
        ∑' k : ℕ, blockSum d k := by
    intro d
    have hterm_summable : Summable (fun n : ℕ+ ↦ term_d d n) := by
      have hdom : Summable (fun n : ℕ+ ↦ (C_div * C_W * t ^ (-2 : ℝ)) * ((n : ℝ) ^ (-7 / 4 : ℝ))) := by
        have h0 : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-7 / 4 : ℝ)) :=
          Real.summable_nat_rpow.mpr (by norm_num : (-7 / 4 : ℝ) < -1)
        have h1 : Summable (fun n : ℕ+ ↦ ((n : ℕ) : ℝ) ^ (-7 / 4 : ℝ)) :=
          summable_pnat_iff_summable_nat.mpr h0
        exact h1.mul_left _
      refine Summable.of_norm_bounded hdom (fun n ↦ ?_)
      have hn1 : 1 ≤ (n : ℕ) := n.2
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hleg_le : ‖(jacobiSym ((n : ℕ) : ℤ) d : ℂ)‖ ≤ 1 := by
        rcases jacobiSym.trichotomy ((n : ℕ) : ℤ) d with h | h | h <;> simp [h]
      have hW_n : |W ((n : ℝ) * t)| ≤ C_W * ((n : ℝ) * t) ^ (-2 : ℝ) :=
        (hCW _ (mul_pos hn_pos ht_pos)).trans
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hCW_pos.le)
      dsimp only [term_d]
      rw [norm_mul, norm_mul, Complex.norm_real]
      calc
        ‖c n‖ * |W ((n : ℝ) * t)| * ‖(jacobiSym ((n : ℕ) : ℤ) d : ℂ)‖
          ≤ (C_div * (n : ℝ) ^ (ε / 4)) * (C_W * ((n : ℝ) * t) ^ (-2 : ℝ)) * 1 :=
            mul_le_mul (mul_le_mul (hc_bd n hn1) hW_n (abs_nonneg _) (by positivity))
              hleg_le (norm_nonneg _) (by positivity)
        _ = (C_div * C_W * t ^ (-2 : ℝ)) * ((n : ℝ) ^ (ε / 4 + (-2 : ℝ))) := by
            rw [Real.mul_rpow hn_pos.le ht_pos.le, Real.rpow_add hn_pos]; ring
        _ ≤ (C_div * C_W * t ^ (-2 : ℝ)) * (n : ℝ) ^ (-7 / 4 : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
    have hfib := hterm_summable.hasSum.tsum_fiberwise (fun n : ℕ+ ↦ Nat.log 2 (n : ℕ))
    unfold heckeThetaSeq
    have hcomm_term : (fun n : ℕ+ ↦ c n * (jacobiSym ((n : ℕ) : ℤ) d : ℂ) * (W ((n : ℝ) * t) : ℂ)) =
        fun n : ℕ+ ↦ term_d d n := by ext n; dsimp [term_d]; ring
    rw [hcomm_term, ← hfib.tsum_eq]
    refine tsum_congr (fun k ↦ ?_)
    let S_k := Finset.Ico (2 ^ k) (2 ^ (k + 1))
    let emb : ↥((fun n : ℕ+ ↦ Nat.log 2 (n : ℕ)) ⁻¹' {k}) ≃ {m : ℕ // m ∈ S_k} := {
      toFun := fun x ↦
        have hx : Nat.log 2 ((x.1 : ℕ+) : ℕ) = k := x.2
        ⟨(x.1 : ℕ), Finset.mem_Ico.mpr
          ⟨by have h := Nat.pow_log_le_self 2 x.1.ne_zero; rwa [hx] at h,
           by have h := Nat.lt_pow_succ_log_self one_lt_two (x.1 : ℕ); rw [hx] at h; exact h⟩⟩
      invFun := fun y ↦
        have hy := Finset.mem_Ico.mp y.2
        have hpos : 0 < y.1 := lt_of_lt_of_le (pow_pos two_pos k) hy.1
        ⟨⟨y.1, hpos⟩, show Nat.log 2 y.1 = k from
          Nat.log_eq_iff (Or.inr ⟨by decide, hpos.ne'⟩) |>.mpr hy⟩
      left_inv := fun x ↦ by ext; rfl
      right_inv := fun y ↦ by ext; rfl
    }
    exact (Equiv.tsum_eq emb (fun y : {m : ℕ // m ∈ S_k} ↦ term_d d y.1)).trans
      (by rw [tsum_fintype]; exact Finset.sum_coe_sort S_k (term_d d))
  have hcs_blocks : ∀ d : ℕ,
      ‖heckeThetaSeq W (fun n ↦ c n * (jacobiSym (n : ℤ) d : ℂ)) t‖ ^ 2 ≤
        S_q2 * ∑' k : ℕ, (q_wt k)⁻¹ ^ 2 * ‖blockSum d k‖ ^ 2 := by
    intro d
    rw [htheta_eq_blocks d]
    have hnorm_sum_block : Summable (fun k : ℕ ↦ ‖blockSum d k‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hblock_norm_le d) ?_
      refine (summable_geometric_of_lt_one (by positivity) ?_).mul_left _
      rw [← Real.rpow_zero (2 : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num)
    have hdual_summable : Summable (fun k : ℕ ↦ (q_wt k)⁻¹ ^ 2 * ‖blockSum d k‖ ^ 2) := by
      let r_dom : ℝ := (2 : ℝ) ^ (ε / 4 - 3 / 2)
      have hr_lt1 : r_dom < 1 := by
        dsimp [r_dom]; rw [← Real.rpow_zero (2 : ℝ)]
        exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
        ((summable_geometric_of_lt_one (by dsimp [r_dom]; positivity) hr_lt1).mul_left
          ((4 * C_div * C_W * t ^ (-2 : ℝ)) ^ 2))
      have hb_sq := pow_le_pow_left₀ (norm_nonneg _) (hblock_norm_le d k) 2
      refine (mul_le_mul_of_nonneg_left hb_sq (sq_nonneg (q_wt k)⁻¹)).trans_eq ?_
      dsimp only [q_wt, r_dom]
      have hq_inv_sq : ((2 : ℝ) ^ (-(ε / 8) * (k : ℝ)))⁻¹ ^ 2 = ((2 : ℝ) ^ (ε / 4)) ^ k := by
        rw [← Real.rpow_neg two_pos.le, ← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul two_pos.le,
          ← Real.rpow_natCast (_ ^ _) k, ← Real.rpow_mul two_pos.le]
        congr 1; ring
      rw [hq_inv_sq, mul_pow, mul_left_comm _ ((4 * C_div * C_W * t ^ (-2 : ℝ)) ^ 2)]
      congr 1
      rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow]
      congr 1
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-3 / 4 : ℝ)) 2, ← Real.rpow_mul two_pos.le,
        ← Real.rpow_add two_pos]
      congr 1; push_cast; ring
    have hpartial : ∀ K : ℕ,
        (∑ k ∈ Finset.range K, ‖blockSum d k‖) ^ 2 ≤
          S_q2 * ∑' k : ℕ, (q_wt k)⁻¹ ^ 2 * ‖blockSum d k‖ ^ 2 := by
      intro K
      have hrew_k : ∀ k : ℕ, ‖blockSum d k‖ = q_wt k * ((q_wt k)⁻¹ * ‖blockSum d k‖) := by
        intro k; field_simp [(hq_pos k).ne']
      calc
        (∑ k ∈ Finset.range K, ‖blockSum d k‖) ^ 2
          = (∑ k ∈ Finset.range K, q_wt k * ((q_wt k)⁻¹ * ‖blockSum d k‖)) ^ 2 := by
            congr 1; exact Finset.sum_congr rfl (fun k _ ↦ hrew_k k)
        _ ≤ (∑ k ∈ Finset.range K, (q_wt k) ^ 2) *
              (∑ k ∈ Finset.range K, ((q_wt k)⁻¹ * ‖blockSum d k‖) ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ ≤ S_q2 * ∑' k : ℕ, (q_wt k)⁻¹ ^ 2 * ‖blockSum d k‖ ^ 2 := by
            have hle1 := hq_sq_sum.sum_le_tsum (Finset.range K) (fun _ _ ↦ sq_nonneg _)
            have hle2 : (∑ k ∈ Finset.range K, ((q_wt k)⁻¹ * ‖blockSum d k‖) ^ 2) ≤
                ∑' k : ℕ, (q_wt k)⁻¹ ^ 2 * ‖blockSum d k‖ ^ 2 := by
              have heq_f : (fun k : ℕ ↦ ((q_wt k)⁻¹ * ‖blockSum d k‖) ^ 2) =
                  fun k : ℕ ↦ (q_wt k)⁻¹ ^ 2 * ‖blockSum d k‖ ^ 2 := by ext k; ring
              rw [heq_f]
              exact hdual_summable.sum_le_tsum (Finset.range K) (fun _ _ ↦ by positivity)
            exact mul_le_mul hle1 hle2 (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)) hSq2_pos.le
    have htsum_norm : ‖∑' k : ℕ, blockSum d k‖ ≤ ∑' k : ℕ, ‖blockSum d k‖ :=
      norm_tsum_le_tsum_norm hnorm_sum_block
    have hsq_lim : (∑' k : ℕ, ‖blockSum d k‖) ^ 2 ≤
        S_q2 * ∑' k : ℕ, (q_wt k)⁻¹ ^ 2 * ‖blockSum d k‖ ^ 2 :=
      le_of_tendsto' ((hnorm_sum_block.hasSum.tendsto_sum_nat).pow 2) hpartial
    exact (pow_le_pow_left₀ (norm_nonneg _) htsum_norm 2).trans hsq_lim
  have hblock_sieve : ∀ k : ℕ,
      (q_wt k)⁻¹ ^ 2 * (∑ d ∈ P_d, ‖blockSum d k‖ ^ 2) ≤
        (16 * C_sieve * B_const ^ 2 * C_log3) * T ^ (1 + 8 * ε) *
          t ^ (-1 - 3 * ε) * (((2 : ℝ) ^ (-(ε / 4))) ^ k) := by
    intro k
    let N_k : ℕ := 2 ^ (k + 1)
    have hNk_pos : 1 ≤ N_k := Nat.one_le_pow _ _ two_pos
    have hNk_real_pos : (0 : ℝ) < (N_k : ℝ) := Nat.cast_pos.mpr hNk_pos
    let u_k : ℕ → ℂ := fun n ↦
      if n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)) then c n * (W ((n : ℝ) * t) : ℂ) else 0
    have hblock_eq_uk : ∀ d : ℕ,
        blockSum d k = ∑ n ∈ Finset.Icc 1 N_k, u_k n * (jacobiSym (n : ℤ) d : ℂ) := by
      intro d
      have hsub_Ico : Finset.Ico (2 ^ k) (2 ^ (k + 1)) ⊆ Finset.Icc 1 N_k := by
        intro n hn; rw [Finset.mem_Ico] at hn
        exact Finset.mem_Icc.mpr ⟨le_trans (Nat.one_le_pow k 2 two_pos) hn.1, le_of_lt hn.2⟩
      symm
      rw [← Finset.sum_subset hsub_Ico (fun n _ hnot ↦ by simp only [u_k, if_neg hnot, zero_mul])]
      refine Finset.sum_congr rfl (fun n hn ↦ by simp only [u_k, if_pos hn, term_d])
    simp_rw [hblock_eq_uk]
    have hlog_Nk : (1 + Real.log (N_k : ℝ)) ^ 3 ≤ C_log3 * (N_k : ℝ) ^ (ε / 4) := by
      have hNk1 : (1 : ℝ) ≤ (N_k : ℝ) := by exact_mod_cast hNk_pos
      have h1 := log_le_rpow_div_pos hNk1 (show 0 < ε / 12 by positivity)
      have h1_le : 1 + Real.log (N_k : ℝ) ≤ (12 / ε) * (N_k : ℝ) ^ (ε / 12) := by
        have hr1 : 1 ≤ (N_k : ℝ) ^ (ε / 12) := Real.one_le_rpow hNk1 (by positivity)
        have hdiv_eq : (N_k : ℝ) ^ (ε / 12) / (ε / 12) = (12 / ε) * (N_k : ℝ) ^ (ε / 12) := by ring
        rw [hdiv_eq] at h1
        have h12_gt2 : (2 : ℝ) ≤ 12 / ε := by rw [le_div_iff₀ hε_pos]; linarith
        have hX_pos : 0 < (N_k : ℝ) ^ (ε / 12) := Real.rpow_pos_of_pos hNk_real_pos _
        have hlog := Real.log_le_sub_one_of_pos hX_pos
        rw [Real.log_rpow hNk_real_pos] at hlog
        have hlog' : Real.log (N_k : ℝ) ≤ (12 / ε) * ((N_k : ℝ) ^ (ε / 12) - 1) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hε_pos]; linarith
        nlinarith
      have hp3 := pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg hNk1)) h1_le 3
      refine hp3.trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast (_ ^ _) 3, ← Real.rpow_mul hNk_real_pos.le]
      dsimp [C_log3]; ring_nf
    have hq_inv_Nk : (q_wt k)⁻¹ ^ 2 ≤ (N_k : ℝ) ^ (ε / 4) := by
      dsimp only [q_wt, N_k]
      rw [← Real.rpow_neg two_pos.le, ← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul two_pos.le]
      push_cast
      rw [← Real.rpow_natCast (2 : ℝ) (k + 1), ← Real.rpow_mul two_pos.le]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      push_cast; linarith
    have hNk_le_2k : (N_k : ℝ) ^ (-(ε / 4)) ≤ ((2 : ℝ) ^ (-(ε / 4))) ^ k := by
      dsimp only [N_k]; push_cast
      rw [← Real.rpow_natCast (_ ^ _) k, ← Real.rpow_mul two_pos.le,
        ← Real.rpow_natCast (2 : ℝ) (k + 1), ← Real.rpow_mul two_pos.le]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      push_cast; linarith
    by_cases hNt : (N_k : ℝ) * t ≤ 1
    · have hNk_ge2 : (2 : ℝ) ≤ (N_k : ℝ) := by
        dsimp [N_k]; exact_mod_cast (show 2 ≤ 2 ^ (k + 1) from Nat.le_self_pow (by omega) 2)
      have ht_le1 : t ≤ 1 := by nlinarith
      have hNk_le_T : (N_k : ℝ) ≤ T := by
        have h1 : (N_k : ℝ) ≤ t⁻¹ := by rw [← one_div, le_div_iff₀ ht_pos]; exact hNt
        have h2 : t⁻¹ ≤ T := (inv_le_comm₀ ht_pos (lt_of_lt_of_le zero_lt_one hT1)).mpr ht_inv
        exact h1.trans h2
      let B_u1 : ℝ := B_const * (N_k : ℝ) ^ (-5 * ε / 4) * t ^ (-(1 / 2 + ε))
      have hu_bd1 : ∀ n : ℕ, 1 ≤ n → n ≤ N_k → ‖u_k n‖ ≤ B_u1 * (n : ℝ) ^ (ε / 2 - 1 / 2) := by
        intro n hn1 _
        dsimp only [u_k]
        by_cases hmem : n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1))
        · rw [if_pos hmem, norm_mul, Complex.norm_real]
          rw [Finset.mem_Ico] at hmem
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
          have hn_half : (N_k : ℝ) / 2 ≤ (n : ℝ) := by
            dsimp [N_k]; rw [pow_succ]; push_cast
            have hc : (2 ^ k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmem.1
            linarith
          have hWn : |W ((n : ℝ) * t)| ≤ C_W * ((n : ℝ) * t) ^ (-(1 / 2 + ε)) :=
            (hCW _ (mul_pos hn_pos ht_pos)).trans
              (mul_le_mul_of_nonneg_left (min_le_left _ _) hCW_pos.le)
          calc
            ‖c n‖ * |W ((n : ℝ) * t)|
              ≤ (C_div * (n : ℝ) ^ (ε / 4)) * (C_W * ((n : ℝ) * t) ^ (-(1 / 2 + ε))) :=
                mul_le_mul (hc_bd n hn1) hWn (abs_nonneg _) (by positivity)
            _ = C_div * C_W * t ^ (-(1 / 2 + ε)) * (n : ℝ) ^ (-5 * ε / 4) *
                  (n : ℝ) ^ (ε / 2 - 1 / 2) := by
                rw [Real.mul_rpow hn_pos.le ht_pos.le]
                have hcomb : (n : ℝ) ^ (ε / 4) * (n : ℝ) ^ (-(1 / 2 + ε)) =
                    (n : ℝ) ^ (-5 * ε / 4) * (n : ℝ) ^ (ε / 2 - 1 / 2) := by
                  rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; ring_nf
                calc
                  C_div * (n : ℝ) ^ (ε / 4) * (C_W * ((n : ℝ) ^ (-(1 / 2 + ε)) * t ^ (-(1 / 2 + ε))))
                    = C_div * C_W * t ^ (-(1 / 2 + ε)) * ((n : ℝ) ^ (ε / 4) * (n : ℝ) ^ (-(1 / 2 + ε))) := by ring
                  _ = _ := by rw [hcomb]; ring
            _ ≤ B_u1 * (n : ℝ) ^ (ε / 2 - 1 / 2) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                have hn_neg : (n : ℝ) ^ (-5 * ε / 4) ≤ 16 * (N_k : ℝ) ^ (-5 * ε / 4) := by
                  have hpos_exp : 0 < 5 * ε / 4 := by positivity
                  rw [show (-5 * ε / 4 : ℝ) = -(5 * ε / 4) by ring,
                    Real.rpow_neg hn_pos.le, Real.rpow_neg hNk_real_pos.le]
                  have hle_div := inv_anti₀ (Real.rpow_pos_of_pos (div_pos hNk_real_pos two_pos) _)
                    ((Real.rpow_le_rpow_iff (div_pos hNk_real_pos two_pos).le hn_pos.le hpos_exp).mpr hn_half)
                  rw [Real.div_rpow hNk_real_pos.le two_pos.le, inv_div] at hle_div
                  have h2_16 : (2 : ℝ) ^ (5 * ε / 4) ≤ 16 := by
                    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num]
                    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
                  calc
                    ((n : ℝ) ^ (5 * ε / 4))⁻¹ ≤ (2 : ℝ) ^ (5 * ε / 4) / (N_k : ℝ) ^ (5 * ε / 4) := hle_div
                    _ ≤ 16 / (N_k : ℝ) ^ (5 * ε / 4) := by gcongr
                    _ = 16 * ((N_k : ℝ) ^ (5 * ε / 4))⁻¹ := div_eq_mul_inv _ _
                dsimp [B_u1, B_const]
                calc
                  C_div * C_W * t ^ (-(1 / 2 + ε)) * (n : ℝ) ^ (-5 * ε / 4)
                    ≤ C_div * C_W * t ^ (-(1 / 2 + ε)) * (16 * (N_k : ℝ) ^ (-5 * ε / 4)) :=
                      mul_le_mul_of_nonneg_left hn_neg (by positivity)
                  _ = 16 * C_div * C_W * (N_k : ℝ) ^ (-5 * ε / 4) * t ^ (-(1 / 2 + ε)) := by ring
        · rw [if_neg hmem, norm_zero]; positivity
      have hs1 := hsieve X N_k B_u1 hX1 hNk_pos (by positivity) u_k hu_bd1
      refine (mul_le_mul_of_nonneg_left hs1 (sq_nonneg (q_wt k)⁻¹)).trans ?_
      have hXNk_pow : ((X : ℝ) * (N_k : ℝ)) ^ (ε / 2) ≤ T ^ ε := by
        have hprod : (X : ℝ) * (N_k : ℝ) ≤ T ^ (2 : ℕ) := by
          rw [sq]; exact mul_le_mul hXT hNk_le_T (by positivity) (by linarith)
        calc
          ((X : ℝ) * (N_k : ℝ)) ^ (ε / 2) ≤ (T ^ (2 : ℕ)) ^ (ε / 2) :=
            (Real.rpow_le_rpow_iff (by positivity) (by positivity) (by positivity)).mpr hprod
          _ = T ^ ε := by rw [← Real.rpow_natCast T 2, ← Real.rpow_mul (by linarith)]; ring_nf
      have hX_add_Nk : (X : ℝ) + (N_k : ℝ) ≤ 2 * T := by linarith
      have ht_sq : (t ^ (-(1 / 2 + ε))) ^ 2 ≤ t ^ (-1 - 3 * ε) := by
        rw [← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul ht_pos.le]
        have hinv_ge1 : 1 ≤ t⁻¹ := (one_le_inv₀ ht_pos).mpr ht_le1
        have hr1 : t ^ (-(1 / 2 + ε) * ((2 : ℕ) : ℝ)) = (t⁻¹) ^ (1 + 2 * ε) := by
          rw [Real.inv_rpow ht_pos.le, ← Real.rpow_neg ht_pos.le]; push_cast; ring_nf
        have hr2 : t ^ (-1 - 3 * ε) = (t⁻¹) ^ (1 + 3 * ε) := by
          rw [Real.inv_rpow ht_pos.le, ← Real.rpow_neg ht_pos.le]; ring_nf
        rw [hr1, hr2]
        exact Real.rpow_le_rpow_of_exponent_le hinv_ge1 (by linarith)
      have hNk_combine :
          (N_k : ℝ) ^ (ε / 4) * ((N_k : ℝ) ^ (-5 * ε / 4)) ^ 2 * (N_k : ℝ) ^ ε *
            (N_k : ℝ) ^ (ε / 4) ≤ ((2 : ℝ) ^ (-(ε / 4))) ^ k := by
        rw [← Real.rpow_natCast (_ ^ (-5 * ε / 4)) 2, ← Real.rpow_mul hNk_real_pos.le]
        repeat rw [← Real.rpow_add hNk_real_pos]
        have hexp : ε / 4 + (-5 * ε / 4) * ((2 : ℕ) : ℝ) + ε + ε / 4 ≤ -(ε / 4) := by
          push_cast; linarith
        exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hNk_pos) hexp).trans hNk_le_2k
      have hT_pow : T ^ ε * (2 * T) ≤ 2 * T ^ (1 + 8 * ε) := by
        have h1 : T ^ ε * T = T ^ (1 + ε) := by
          rw [add_comm, Real.rpow_add (by linarith), Real.rpow_one]
        have h2 : T ^ (1 + ε) ≤ T ^ (1 + 8 * ε) :=
          Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
        calc
          T ^ ε * (2 * T) = 2 * (T ^ ε * T) := by ring
          _ = 2 * T ^ (1 + ε) := by rw [h1]
          _ ≤ 2 * T ^ (1 + 8 * ε) := mul_le_mul_of_nonneg_left h2 two_pos.le
      dsimp only [B_u1]
      rw [show (2 : ℝ) * (ε / 2) = ε by ring]
      calc
        (q_wt k)⁻¹ ^ 2 *
            (C_sieve * (B_const * (N_k : ℝ) ^ (-5 * ε / 4) * t ^ (-(1 / 2 + ε))) ^ 2 *
              ((X : ℝ) * (N_k : ℝ)) ^ (ε / 2) * ((X : ℝ) + (N_k : ℝ)) *
              (N_k : ℝ) ^ ε * (1 + Real.log (N_k : ℝ)) ^ 3)
          ≤ (N_k : ℝ) ^ (ε / 4) *
              (C_sieve * (B_const ^ 2 * ((N_k : ℝ) ^ (-5 * ε / 4)) ^ 2 * t ^ (-1 - 3 * ε)) *
                T ^ ε * (2 * T) * (N_k : ℝ) ^ ε * (C_log3 * (N_k : ℝ) ^ (ε / 4))) := by
            have hb_sq : (B_const * (N_k : ℝ) ^ (-5 * ε / 4) * t ^ (-(1 / 2 + ε))) ^ 2 ≤
                B_const ^ 2 * ((N_k : ℝ) ^ (-5 * ε / 4)) ^ 2 * t ^ (-1 - 3 * ε) := by
              rw [mul_pow, mul_pow]
              exact mul_le_mul_of_nonneg_left ht_sq (by positivity)
            gcongr
        _ = C_sieve * B_const ^ 2 * C_log3 * (T ^ ε * (2 * T)) * t ^ (-1 - 3 * ε) *
              ((N_k : ℝ) ^ (ε / 4) * ((N_k : ℝ) ^ (-5 * ε / 4)) ^ 2 * (N_k : ℝ) ^ ε *
                (N_k : ℝ) ^ (ε / 4)) := by ring
        _ ≤ (16 * C_sieve * B_const ^ 2 * C_log3) * T ^ (1 + 8 * ε) * t ^ (-1 - 3 * ε) *
              (((2 : ℝ) ^ (-(ε / 4))) ^ k) := by
            have h2_16 : C_sieve * B_const ^ 2 * C_log3 * (T ^ ε * (2 * T)) ≤
                (16 * C_sieve * B_const ^ 2 * C_log3) * T ^ (1 + 8 * ε) := by
              have hc_pos : 0 ≤ C_sieve * B_const ^ 2 * C_log3 := by positivity
              nlinarith [hT_pow, Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hT1) (1 + 8 * ε)]
            exact mul_le_mul
              (mul_le_mul_of_nonneg_right h2_16 (by positivity))
              hNk_combine (by positivity) (by positivity)
    · push_neg at hNt
      let B_u2 : ℝ := B_const * (N_k : ℝ) ^ (-3 / 2 - ε / 4) * t ^ (-2 : ℝ)
      have hu_bd2 : ∀ n : ℕ, 1 ≤ n → n ≤ N_k → ‖u_k n‖ ≤ B_u2 * (n : ℝ) ^ (ε / 2 - 1 / 2) := by
        intro n hn1 _
        dsimp only [u_k]
        by_cases hmem : n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1))
        · rw [if_pos hmem, norm_mul, Complex.norm_real]
          rw [Finset.mem_Ico] at hmem
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
          have hn_half : (N_k : ℝ) / 2 ≤ (n : ℝ) := by
            dsimp [N_k]; rw [pow_succ]; push_cast
            have hc : (2 ^ k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmem.1
            linarith
          have hWn : |W ((n : ℝ) * t)| ≤ C_W * ((n : ℝ) * t) ^ (-2 : ℝ) :=
            (hCW _ (mul_pos hn_pos ht_pos)).trans
              (mul_le_mul_of_nonneg_left (min_le_right _ _) hCW_pos.le)
          calc
            ‖c n‖ * |W ((n : ℝ) * t)|
              ≤ (C_div * (n : ℝ) ^ (ε / 4)) * (C_W * ((n : ℝ) * t) ^ (-2 : ℝ)) :=
                mul_le_mul (hc_bd n hn1) hWn (abs_nonneg _) (by positivity)
            _ = C_div * C_W * t ^ (-2 : ℝ) * (n : ℝ) ^ (-3 / 2 - ε / 4) *
                  (n : ℝ) ^ (ε / 2 - 1 / 2) := by
                rw [Real.mul_rpow hn_pos.le ht_pos.le]
                have hcomb : (n : ℝ) ^ (ε / 4) * (n : ℝ) ^ (-2 : ℝ) =
                    (n : ℝ) ^ (-3 / 2 - ε / 4) * (n : ℝ) ^ (ε / 2 - 1 / 2) := by
                  rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; ring_nf
                calc
                  C_div * (n : ℝ) ^ (ε / 4) * (C_W * ((n : ℝ) ^ (-2 : ℝ) * t ^ (-2 : ℝ)))
                    = C_div * C_W * t ^ (-2 : ℝ) * ((n : ℝ) ^ (ε / 4) * (n : ℝ) ^ (-2 : ℝ)) := by ring
                  _ = _ := by rw [hcomb]; ring
            _ ≤ B_u2 * (n : ℝ) ^ (ε / 2 - 1 / 2) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                have hn_neg : (n : ℝ) ^ (-3 / 2 - ε / 4) ≤ 16 * (N_k : ℝ) ^ (-3 / 2 - ε / 4) := by
                  have hpos_exp : 0 < 3 / 2 + ε / 4 := by positivity
                  rw [show (-3 / 2 - ε / 4 : ℝ) = -(3 / 2 + ε / 4) by ring,
                    Real.rpow_neg hn_pos.le, Real.rpow_neg hNk_real_pos.le]
                  have hle_div := inv_anti₀ (Real.rpow_pos_of_pos (div_pos hNk_real_pos two_pos) _)
                    ((Real.rpow_le_rpow_iff (div_pos hNk_real_pos two_pos).le hn_pos.le hpos_exp).mpr hn_half)
                  rw [Real.div_rpow hNk_real_pos.le two_pos.le, inv_div] at hle_div
                  have h2_16 : (2 : ℝ) ^ (3 / 2 + ε / 4) ≤ 16 := by
                    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num]
                    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
                  calc
                    ((n : ℝ) ^ (3 / 2 + ε / 4))⁻¹
                      ≤ (2 : ℝ) ^ (3 / 2 + ε / 4) / (N_k : ℝ) ^ (3 / 2 + ε / 4) := hle_div
                    _ ≤ 16 / (N_k : ℝ) ^ (3 / 2 + ε / 4) := by gcongr
                    _ = 16 * ((N_k : ℝ) ^ (3 / 2 + ε / 4))⁻¹ := div_eq_mul_inv _ _
                dsimp [B_u2, B_const]
                calc
                  C_div * C_W * t ^ (-2 : ℝ) * (n : ℝ) ^ (-3 / 2 - ε / 4)
                    ≤ C_div * C_W * t ^ (-2 : ℝ) * (16 * (N_k : ℝ) ^ (-3 / 2 - ε / 4)) :=
                      mul_le_mul_of_nonneg_left hn_neg (by positivity)
                  _ = 16 * C_div * C_W * (N_k : ℝ) ^ (-3 / 2 - ε / 4) * t ^ (-2 : ℝ) := by ring
        · rw [if_neg hmem, norm_zero]; positivity
      have hs2 := hsieve X N_k B_u2 hX1 hNk_pos (by positivity) u_k hu_bd2
      refine (mul_le_mul_of_nonneg_left hs2 (sq_nonneg (q_wt k)⁻¹)).trans ?_
      have hXNk_split : ((X : ℝ) * (N_k : ℝ)) ^ (ε / 2) ≤ T ^ (ε / 2) * (N_k : ℝ) ^ (ε / 2) := by
        rw [Real.mul_rpow (Nat.cast_nonneg X) hNk_real_pos.le]
        exact mul_le_mul_of_nonneg_right
          ((Real.rpow_le_rpow_iff (Nat.cast_nonneg X) (by positivity) (by positivity)).mpr hXT)
          (by positivity)
      have hNk_inv_lt_t : (N_k : ℝ)⁻¹ < t := by
        rw [← one_div, div_lt_iff₀ hNk_real_pos]; linarith
      have hcore_Nt :
          (N_k : ℝ) ^ (ε / 4) * ((N_k : ℝ) ^ (-3 / 2 - ε / 4)) ^ 2 * (t ^ (-2 : ℝ)) ^ 2 *
            (T ^ (ε / 2) * (N_k : ℝ) ^ (ε / 2)) * ((X : ℝ) + (N_k : ℝ)) *
            (N_k : ℝ) ^ ε * (N_k : ℝ) ^ (ε / 4) ≤
          2 * T ^ (1 + 8 * ε) * t ^ (-1 - 3 * ε) * (((2 : ℝ) ^ (-(ε / 4))) ^ k) := by
        have hNk_simp :
            (N_k : ℝ) ^ (ε / 4) * ((N_k : ℝ) ^ (-3 / 2 - ε / 4)) ^ 2 *
              (N_k : ℝ) ^ (ε / 2) * (N_k : ℝ) ^ ε * (N_k : ℝ) ^ (ε / 4) =
            (N_k : ℝ) ^ (-3 + 3 * ε / 2) := by
          rw [← Real.rpow_natCast (_ ^ (-3 / 2 - ε / 4)) 2, ← Real.rpow_mul hNk_real_pos.le]
          repeat rw [← Real.rpow_add hNk_real_pos]
          congr 1; push_cast; ring
        have ht_simp : (t ^ (-2 : ℝ)) ^ 2 = t ^ (-4 : ℝ) := by
          rw [← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul ht_pos.le]; norm_num
        have hlhs_rew :
            (N_k : ℝ) ^ (ε / 4) * ((N_k : ℝ) ^ (-3 / 2 - ε / 4)) ^ 2 * (t ^ (-2 : ℝ)) ^ 2 *
              (T ^ (ε / 2) * (N_k : ℝ) ^ (ε / 2)) * ((X : ℝ) + (N_k : ℝ)) *
              (N_k : ℝ) ^ ε * (N_k : ℝ) ^ (ε / 4) =
            ((N_k : ℝ) ^ (-3 + 3 * ε / 2)) * (T ^ (ε / 2) * t ^ (-4 : ℝ) * ((X : ℝ) + (N_k : ℝ))) := by
          rw [ht_simp, ← hNk_simp]; ring
        rw [hlhs_rew]
        by_cases ht1 : t ≤ 1
        · have hpart_X :
              (N_k : ℝ) ^ (-3 + 3 * ε / 2) * (T ^ (ε / 2) * t ^ (-4 : ℝ) * (X : ℝ)) ≤
                T ^ (1 + 8 * ε) * t ^ (-1 - 3 * ε) * (N_k : ℝ) ^ (-(ε / 4)) := by
            have hN_split : (N_k : ℝ) ^ (-3 + 3 * ε / 2) ≤
                (N_k : ℝ) ^ (-3 + 3 * ε) * (N_k : ℝ) ^ (-(ε / 4)) := by
              rw [← Real.rpow_add hNk_real_pos]
              exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hNk_pos) (by linarith)
            have hN_to_t : (N_k : ℝ) ^ (-3 + 3 * ε) ≤ t ^ (3 - 3 * ε) := by
              have hrew : (N_k : ℝ) ^ (-3 + 3 * ε) = ((N_k : ℝ)⁻¹) ^ (3 - 3 * ε) := by
                rw [Real.inv_rpow hNk_real_pos.le, ← Real.rpow_neg hNk_real_pos.le]; ring_nf
              rw [hrew]
              exact (Real.rpow_le_rpow_iff (by positivity) ht_pos.le (by linarith)).mpr hNk_inv_lt_t.le
            have ht_comb : t ^ (3 - 3 * ε) * t ^ (-4 : ℝ) = t ^ (-1 - 3 * ε) := by
              rw [← Real.rpow_add ht_pos]; ring_nf
            have hTX : T ^ (ε / 2) * (X : ℝ) ≤ T ^ (1 + 8 * ε) := by
              calc
                T ^ (ε / 2) * (X : ℝ) ≤ T ^ (ε / 2) * T ^ (1 : ℝ) := by
                  rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_left hXT (by positivity)
                _ = T ^ (1 + ε / 2) := by rw [← Real.rpow_add (by linarith)]; ring_nf
                _ ≤ T ^ (1 + 8 * ε) := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
            calc
              (N_k : ℝ) ^ (-3 + 3 * ε / 2) * (T ^ (ε / 2) * t ^ (-4 : ℝ) * (X : ℝ))
                ≤ ((N_k : ℝ) ^ (-3 + 3 * ε) * (N_k : ℝ) ^ (-(ε / 4))) *
                    (T ^ (ε / 2) * t ^ (-4 : ℝ) * (X : ℝ)) :=
                  mul_le_mul_of_nonneg_right hN_split (by positivity)
              _ ≤ (t ^ (3 - 3 * ε) * (N_k : ℝ) ^ (-(ε / 4))) *
                    (T ^ (1 + 8 * ε) * t ^ (-4 : ℝ)) := by
                  have h1 := mul_le_mul_of_nonneg_right hN_to_t
                    (Real.rpow_pos_of_pos hNk_real_pos (-(ε / 4))).le
                  have h2 : T ^ (ε / 2) * t ^ (-4 : ℝ) * (X : ℝ) ≤ T ^ (1 + 8 * ε) * t ^ (-4 : ℝ) := by
                    calc
                      T ^ (ε / 2) * t ^ (-4 : ℝ) * (X : ℝ) = (T ^ (ε / 2) * (X : ℝ)) * t ^ (-4 : ℝ) := by ring
                      _ ≤ T ^ (1 + 8 * ε) * t ^ (-4 : ℝ) :=
                        mul_le_mul_of_nonneg_right hTX (by positivity)
                  exact mul_le_mul h1 h2 (by positivity) (by positivity)
              _ = T ^ (1 + 8 * ε) * (t ^ (3 - 3 * ε) * t ^ (-4 : ℝ)) * (N_k : ℝ) ^ (-(ε / 4)) := by ring
              _ = T ^ (1 + 8 * ε) * t ^ (-1 - 3 * ε) * (N_k : ℝ) ^ (-(ε / 4)) := by rw [ht_comb]
          have hpart_Nk :
              (N_k : ℝ) ^ (-3 + 3 * ε / 2) * (T ^ (ε / 2) * t ^ (-4 : ℝ) * (N_k : ℝ)) ≤
                T ^ (1 + 8 * ε) * t ^ (-1 - 3 * ε) * (N_k : ℝ) ^ (-(ε / 4)) := by
            have hN_mul : (N_k : ℝ) ^ (-3 + 3 * ε / 2) * (N_k : ℝ) =
                (N_k : ℝ) ^ (-2 + 3 * ε / 2) := by
              rw [show (-2 + 3 * ε / 2 : ℝ) = (-3 + 3 * ε / 2) + 1 by ring,
                Real.rpow_add hNk_real_pos (-3 + 3 * ε / 2) 1, Real.rpow_one]
            have hN_split : (N_k : ℝ) ^ (-2 + 3 * ε / 2) ≤
                (N_k : ℝ) ^ (-2 + 2 * ε) * (N_k : ℝ) ^ (-(ε / 4)) := by
              rw [← Real.rpow_add hNk_real_pos]
              exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hNk_pos) (by linarith)
            have hN_to_t : (N_k : ℝ) ^ (-2 + 2 * ε) ≤ t ^ (2 - 2 * ε) := by
              have hrew : (N_k : ℝ) ^ (-2 + 2 * ε) = ((N_k : ℝ)⁻¹) ^ (2 - 2 * ε) := by
                rw [Real.inv_rpow hNk_real_pos.le, ← Real.rpow_neg hNk_real_pos.le]; ring_nf
              rw [hrew]
              exact (Real.rpow_le_rpow_iff (by positivity) ht_pos.le (by linarith)).mpr hNk_inv_lt_t.le
            have ht_inv_le_T : t ^ (-1 + ε) ≤ T ^ (1 : ℝ) := by
              have hinv_le_T : t⁻¹ ≤ T := (inv_le_comm₀ ht_pos (by linarith)).mpr ht_inv
              have hinv_ge1 : 1 ≤ t⁻¹ := (one_le_inv₀ ht_pos).mpr ht1
              have hrw : t ^ (-1 + ε) = (t⁻¹) ^ (1 - ε) := by
                rw [Real.inv_rpow ht_pos.le, ← Real.rpow_neg ht_pos.le]; ring_nf
              rw [hrw, Real.rpow_one]
              calc
                (t⁻¹) ^ (1 - ε) ≤ (t⁻¹) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hinv_ge1 (by linarith)
                _ = t⁻¹ := Real.rpow_one _
                _ ≤ T := hinv_le_T
            have ht_factor : T ^ (ε / 2) * (t ^ (2 - 2 * ε) * t ^ (-4 : ℝ)) ≤
                T ^ (1 + 8 * ε) * t ^ (-1 - 3 * ε) := by
              have ht_split : t ^ (2 - 2 * ε) * t ^ (-4 : ℝ) = t ^ (-1 + ε) * t ^ (-1 - 3 * ε) := by
                rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]; ring_nf
              rw [ht_split, ← mul_assoc]
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              calc
                T ^ (ε / 2) * t ^ (-1 + ε) ≤ T ^ (ε / 2) * T ^ (1 : ℝ) :=
                  mul_le_mul_of_nonneg_left ht_inv_le_T (by positivity)
                _ = T ^ (1 + ε / 2) := by rw [← Real.rpow_add (by linarith)]; ring_nf
                _ ≤ T ^ (1 + 8 * ε) := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
            calc
              (N_k : ℝ) ^ (-3 + 3 * ε / 2) * (T ^ (ε / 2) * t ^ (-4 : ℝ) * (N_k : ℝ))
                = ((N_k : ℝ) ^ (-3 + 3 * ε / 2) * (N_k : ℝ)) * (T ^ (ε / 2) * t ^ (-4 : ℝ)) := by ring
              _ ≤ ((N_k : ℝ) ^ (-2 + 2 * ε) * (N_k : ℝ) ^ (-(ε / 4))) *
                    (T ^ (ε / 2) * t ^ (-4 : ℝ)) := by
                  rw [hN_mul]; exact mul_le_mul_of_nonneg_right hN_split (by positivity)
              _ ≤ (t ^ (2 - 2 * ε) * (N_k : ℝ) ^ (-(ε / 4))) *
                    (T ^ (ε / 2) * t ^ (-4 : ℝ)) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hN_to_t (by positivity)) (by positivity)
              _ = (T ^ (ε / 2) * (t ^ (2 - 2 * ε) * t ^ (-4 : ℝ))) * (N_k : ℝ) ^ (-(ε / 4)) := by ring
              _ ≤ T ^ (1 + 8 * ε) * t ^ (-1 - 3 * ε) * (N_k : ℝ) ^ (-(ε / 4)) :=
                  mul_le_mul_of_nonneg_right ht_factor (by positivity)
          calc
            (N_k : ℝ) ^ (-3 + 3 * ε / 2) * (T ^ (ε / 2) * t ^ (-4 : ℝ) * ((X : ℝ) + (N_k : ℝ)))
              = (N_k : ℝ) ^ (-3 + 3 * ε / 2) * (T ^ (ε / 2) * t ^ (-4 : ℝ) * (X : ℝ)) +
                  (N_k : ℝ) ^ (-3 + 3 * ε / 2) * (T ^ (ε / 2) * t ^ (-4 : ℝ) * (N_k : ℝ)) := by ring
            _ ≤ 2 * T ^ (1 + 8 * ε) * t ^ (-1 - 3 * ε) * (N_k : ℝ) ^ (-(ε / 4)) := by
                linarith [hpart_X, hpart_Nk]
            _ ≤ 2 * T ^ (1 + 8 * ε) * t ^ (-1 - 3 * ε) * (((2 : ℝ) ^ (-(ε / 4))) ^ k) :=
                mul_le_mul_of_nonneg_left hNk_le_2k (by positivity)
        · push_neg at ht1
          have ht4_le : t ^ (-4 : ℝ) ≤ t ^ (-1 - 3 * ε) :=
            Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
          have hX_add_Nk : (X : ℝ) + (N_k : ℝ) ≤ 2 * T * (N_k : ℝ) := by
            have h1 : (1 : ℝ) ≤ (N_k : ℝ) := by exact_mod_cast hNk_pos
            nlinarith [hXT, hT1]
          have hN_decay : (N_k : ℝ) ^ (-3 + 3 * ε / 2) * (N_k : ℝ) ≤ (N_k : ℝ) ^ (-(ε / 4)) := by
            calc
              (N_k : ℝ) ^ (-3 + 3 * ε / 2) * (N_k : ℝ) = (N_k : ℝ) ^ ((-3 + 3 * ε / 2) + 1) := by
                rw [Real.rpow_add hNk_real_pos (-3 + 3 * ε / 2) 1, Real.rpow_one]
              _ ≤ (N_k : ℝ) ^ (-(ε / 4)) :=
                Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hNk_pos) (by linarith)
          have hT_grow : T ^ (ε / 2) * T ≤ T ^ (1 + 8 * ε) := by
            calc
              T ^ (ε / 2) * T = T ^ (ε / 2 + 1) := by
                rw [Real.rpow_add (by linarith), Real.rpow_one]
              _ ≤ T ^ (1 + 8 * ε) := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
          calc
            (N_k : ℝ) ^ (-3 + 3 * ε / 2) * (T ^ (ε / 2) * t ^ (-4 : ℝ) * ((X : ℝ) + (N_k : ℝ)))
              ≤ (N_k : ℝ) ^ (-3 + 3 * ε / 2) *
                  (T ^ (ε / 2) * t ^ (-1 - 3 * ε) * (2 * T * (N_k : ℝ))) := by gcongr
            _ = 2 * (T ^ (ε / 2) * T) * t ^ (-1 - 3 * ε) *
                  ((N_k : ℝ) ^ (-3 + 3 * ε / 2) * (N_k : ℝ)) := by ring
            _ ≤ 2 * T ^ (1 + 8 * ε) * t ^ (-1 - 3 * ε) * (N_k : ℝ) ^ (-(ε / 4)) := by gcongr
            _ ≤ 2 * T ^ (1 + 8 * ε) * t ^ (-1 - 3 * ε) * (((2 : ℝ) ^ (-(ε / 4))) ^ k) :=
                mul_le_mul_of_nonneg_left hNk_le_2k (by positivity)
      dsimp only [B_u2]
      rw [show (2 : ℝ) * (ε / 2) = ε by ring]
      calc
        (q_wt k)⁻¹ ^ 2 *
            (C_sieve * (B_const * (N_k : ℝ) ^ (-3 / 2 - ε / 4) * t ^ (-2 : ℝ)) ^ 2 *
              ((X : ℝ) * (N_k : ℝ)) ^ (ε / 2) * ((X : ℝ) + (N_k : ℝ)) *
              (N_k : ℝ) ^ ε * (1 + Real.log (N_k : ℝ)) ^ 3)
          ≤ (N_k : ℝ) ^ (ε / 4) *
              (C_sieve * (B_const ^ 2 * ((N_k : ℝ) ^ (-3 / 2 - ε / 4)) ^ 2 * (t ^ (-2 : ℝ)) ^ 2) *
                (T ^ (ε / 2) * (N_k : ℝ) ^ (ε / 2)) * ((X : ℝ) + (N_k : ℝ)) *
                (N_k : ℝ) ^ ε * (C_log3 * (N_k : ℝ) ^ (ε / 4))) := by
            have hb_sq : (B_const * (N_k : ℝ) ^ (-3 / 2 - ε / 4) * t ^ (-2 : ℝ)) ^ 2 =
                B_const ^ 2 * ((N_k : ℝ) ^ (-3 / 2 - ε / 4)) ^ 2 * (t ^ (-2 : ℝ)) ^ 2 := by ring
            rw [hb_sq]; gcongr
        _ = C_sieve * B_const ^ 2 * C_log3 *
              ((N_k : ℝ) ^ (ε / 4) * ((N_k : ℝ) ^ (-3 / 2 - ε / 4)) ^ 2 * (t ^ (-2 : ℝ)) ^ 2 *
                (T ^ (ε / 2) * (N_k : ℝ) ^ (ε / 2)) * ((X : ℝ) + (N_k : ℝ)) *
                (N_k : ℝ) ^ ε * (N_k : ℝ) ^ (ε / 4)) := by ring
        _ ≤ C_sieve * B_const ^ 2 * C_log3 *
              (2 * T ^ (1 + 8 * ε) * t ^ (-1 - 3 * ε) * (((2 : ℝ) ^ (-(ε / 4))) ^ k)) :=
            mul_le_mul_of_nonneg_left hcore_Nt (by positivity)
        _ ≤ (16 * C_sieve * B_const ^ 2 * C_log3) * T ^ (1 + 8 * ε) *
              t ^ (-1 - 3 * ε) * (((2 : ℝ) ^ (-(ε / 4))) ^ k) := by
            have hpos_tail : 0 ≤ T ^ (1 + 8 * ε) * t ^ (-1 - 3 * ε) * (((2 : ℝ) ^ (-(ε / 4))) ^ k) := by
              positivity
            nlinarith [mul_pos (mul_pos hCsieve_pos (sq_pos_of_pos (show 0 < B_const by dsimp [B_const]; positivity)))
              (show 0 < C_log3 by dsimp [C_log3]; positivity)]
  have hsum_d_summable : ∀ d ∈ P_d, Summable (fun k : ℕ ↦ (q_wt k)⁻¹ ^ 2 * ‖blockSum d k‖ ^ 2) := by
    intro d _
    let r_dom : ℝ := (2 : ℝ) ^ (ε / 4 - 3 / 2)
    have hr_lt1 : r_dom < 1 := by
      dsimp [r_dom]; rw [← Real.rpow_zero (2 : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (by dsimp [r_dom]; positivity) hr_lt1).mul_left
        ((4 * C_div * C_W * t ^ (-2 : ℝ)) ^ 2))
    have hb_sq := pow_le_pow_left₀ (norm_nonneg _) (hblock_norm_le d k) 2
    refine (mul_le_mul_of_nonneg_left hb_sq (sq_nonneg (q_wt k)⁻¹)).trans_eq ?_
    dsimp only [q_wt, r_dom]
    have hq_inv_sq : ((2 : ℝ) ^ (-(ε / 8) * (k : ℝ)))⁻¹ ^ 2 = ((2 : ℝ) ^ (ε / 4)) ^ k := by
      rw [← Real.rpow_neg two_pos.le, ← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul two_pos.le,
        ← Real.rpow_natCast (_ ^ _) k, ← Real.rpow_mul two_pos.le]
      congr 1; ring
    rw [hq_inv_sq, mul_pow, mul_left_comm _ ((4 * C_div * C_W * t ^ (-2 : ℝ)) ^ 2)]
    congr 1
    rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow]
    congr 1
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-3 / 4 : ℝ)) 2, ← Real.rpow_mul two_pos.le,
      ← Real.rpow_add two_pos]
    congr 1; push_cast; ring
  calc
    (∑ d ∈ P_d, ‖heckeThetaSeq W (fun n ↦ c n * (jacobiSym (n : ℤ) d : ℂ)) t‖ ^ 2)
      ≤ ∑ d ∈ P_d, S_q2 * ∑' k : ℕ, (q_wt k)⁻¹ ^ 2 * ‖blockSum d k‖ ^ 2 :=
        Finset.sum_le_sum (fun d _ ↦ hcs_blocks d)
    _ = S_q2 * ∑' k : ℕ, (q_wt k)⁻¹ ^ 2 * ∑ d ∈ P_d, ‖blockSum d k‖ ^ 2 := by
        rw [← Finset.mul_sum, ← Summable.tsum_finsetSum hsum_d_summable]
        congr 1
        exact tsum_congr (fun k ↦ (Finset.mul_sum _ _ _).symm)
    _ ≤ S_q2 * ∑' k : ℕ,
          (16 * C_sieve * B_const ^ 2 * C_log3) * T ^ (1 + 8 * ε) *
            t ^ (-1 - 3 * ε) * (((2 : ℝ) ^ (-(ε / 4))) ^ k) := by
        refine mul_le_mul_of_nonneg_left ?_ hSq2_pos.le
        exact hasSum_le hblock_sieve
          ((summable_sum hsum_d_summable).congr (fun k ↦ (Finset.mul_sum _ _ _).symm)).hasSum
          (hr_sum.mul_left _).hasSum
    _ = (S_q2 * S_r * (16 * C_sieve * B_const ^ 2 * C_log3)) *
          T ^ (1 + 8 * ε) * t ^ (-1 - 3 * ε) := by
        rw [tsum_mul_left]; dsimp [S_r]; ring
    _ ≤ C_sq * T ^ (1 + 8 * ε) * t ^ (-1 - 3 * ε) := by
        have hpos_T : 0 ≤ T ^ (1 + 8 * ε) * t ^ (-1 - 3 * ε) := by positivity
        dsimp [C_sq]; nlinarith

/-- Integrated tail mean-value bound (`math/PAPER-readable.md` §4.2, eq. (4.20)):
`∑_{d ∈ P_d} heckeThetaTail W (c * jacobiSym · d) T⁻¹ ≤ C_tail * √X * T ^ (1 / 2 + 6 * ε)`. -/
theorem sum_heckeThetaTail_le
    {W : ℝ → ℝ}
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / 8)
    (hW_decay : ∃ C_W > (0 : ℝ), ∀ u : ℝ, 0 < u →
      |W u| ≤ C_W * min (u ^ (-(1 / 2 + ε))) (u ^ (-2 : ℝ)))
    {c : ℕ → ℂ} {C_div : ℝ} (hC_div : 0 < C_div)
    (hc_bd : ∀ n : ℕ, 1 ≤ n → ‖c n‖ ≤ C_div * (n : ℝ) ^ (ε / 4)) :
    ∃ C_tail > (0 : ℝ), ∀ (X : ℕ), 1 ≤ X → ∀ (T : ℝ),
      1 ≤ T → (X : ℝ) ≤ T →
        (∑ d ∈ (Finset.Icc 1 X).filter (fun d ↦ d.Prime ∧ d % 8 = 7),
          heckeThetaTail W (fun n ↦ c n * (jacobiSym (n : ℤ) d : ℂ)) T⁻¹) ≤
          C_tail * Real.sqrt (X : ℝ) * T ^ (1 / 2 + 6 * ε) := by
  obtain ⟨C_sq, hCsq_pos, hsq⟩ :=
    sum_sq_heckeThetaSeq_le hε_pos hε_lt hW_decay hC_div hc_bd
  let C_tail : ℝ := Real.sqrt C_sq * (2 / (3 * ε)) + 1
  refine ⟨C_tail, by positivity, ?_⟩
  intro X hX1 T hT1 hXT
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  let P_d := (Finset.Icc 1 X).filter (fun d ↦ d.Prime ∧ d % 8 = 7)
  let P_int := P_d.filter (fun d ↦
    IntegrableOn
      (fun t : ℝ ↦ ‖heckeThetaSeq W (fun n ↦ c n * (jacobiSym (n : ℤ) d : ℂ)) t‖ / Real.sqrt t)
      (Set.Ioi T⁻¹))
  have hsum_filter :
      (∑ d ∈ P_d, heckeThetaTail W (fun n ↦ c n * (jacobiSym (n : ℤ) d : ℂ)) T⁻¹) =
        ∑ d ∈ P_int, heckeThetaTail W (fun n ↦ c n * (jacobiSym (n : ℤ) d : ℂ)) T⁻¹ := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun d hd hnot ↦ ?_)
    have hni : ¬IntegrableOn
        (fun t : ℝ ↦ ‖heckeThetaSeq W (fun n ↦ c n * (jacobiSym (n : ℤ) d : ℂ)) t‖ / Real.sqrt t)
        (Set.Ioi T⁻¹) := fun hi ↦ hnot (Finset.mem_filter.mpr ⟨hd, hi⟩)
    unfold heckeThetaTail
    exact MeasureTheory.integral_undef hni
  rw [hsum_filter]
  unfold heckeThetaTail
  have hint_sum : IntegrableOn
      (fun t : ℝ ↦ ∑ d ∈ P_int,
        ‖heckeThetaSeq W (fun n ↦ c n * (jacobiSym (n : ℤ) d : ℂ)) t‖ / Real.sqrt t)
      (Set.Ioi T⁻¹) :=
    MeasureTheory.integrable_finsetSum P_int (fun d hd ↦ (Finset.mem_filter.mp hd).2)
  rw [← MeasureTheory.integral_finsetSum P_int (fun d hd ↦ (Finset.mem_filter.mp hd).2)]
  let K_mult : ℝ := Real.sqrt (X : ℝ) * Real.sqrt C_sq * T ^ (1 / 2 + 4 * ε)
  have hdom_int : IntegrableOn (fun t : ℝ ↦ K_mult * t ^ (-1 - 3 * ε / 2)) (Set.Ioi T⁻¹) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -1 - 3 * ε / 2 < -1)
      (inv_pos.mpr hT_pos)).const_mul K_mult
  have hpwise : ∀ t ∈ Set.Ioi T⁻¹,
      (∑ d ∈ P_int,
        ‖heckeThetaSeq W (fun n ↦ c n * (jacobiSym (n : ℤ) d : ℂ)) t‖ / Real.sqrt t) ≤
        K_mult * t ^ (-1 - 3 * ε / 2) := by
    intro t ht
    rw [Set.mem_Ioi] at ht
    have ht_pos : 0 < t := lt_trans (inv_pos.mpr hT_pos) ht
    rw [← Finset.sum_div]
    have hcs_d :
        (∑ d ∈ P_int, ‖heckeThetaSeq W (fun n ↦ c n * (jacobiSym (n : ℤ) d : ℂ)) t‖) ^ 2 ≤
          (P_int.card : ℝ) *
            ∑ d ∈ P_int, ‖heckeThetaSeq W (fun n ↦ c n * (jacobiSym (n : ℤ) d : ℂ)) t‖ ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq
    have hcard_X : (P_int.card : ℝ) ≤ (X : ℝ) := by
      have hsub1 : P_int ⊆ Finset.Icc 1 X :=
        (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      have hc : P_int.card ≤ X := (Finset.card_le_card hsub1).trans (by rw [Nat.card_Icc]; omega)
      exact_mod_cast hc
    have hsub_sum :
        (∑ d ∈ P_int, ‖heckeThetaSeq W (fun n ↦ c n * (jacobiSym (n : ℤ) d : ℂ)) t‖ ^ 2) ≤
          ∑ d ∈ P_d, ‖heckeThetaSeq W (fun n ↦ c n * (jacobiSym (n : ℤ) d : ℂ)) t‖ ^ 2 :=
      sum_le_sum_of_subset_nonneg (Finset.filter_subset _ _) (fun _ _ ↦ sq_nonneg _)
    have hsq_all :
        (∑ d ∈ P_int, ‖heckeThetaSeq W (fun n ↦ c n * (jacobiSym (n : ℤ) d : ℂ)) t‖) ^ 2 ≤
          (X : ℝ) * (C_sq * T ^ (1 + 8 * ε) * t ^ (-1 - 3 * ε)) :=
      hcs_d.trans (mul_le_mul hcard_X (hsub_sum.trans (hsq X hX1 T t hT1 hXT ht.le))
        (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)) (Nat.cast_nonneg X))
    have hsqrt_all := Real.le_sqrt_of_sq_le hsq_all
    have hrew_sqrt :
        Real.sqrt ((X : ℝ) * (C_sq * T ^ (1 + 8 * ε) * t ^ (-1 - 3 * ε))) / Real.sqrt t =
          K_mult * t ^ (-1 - 3 * ε / 2) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg X), Real.sqrt_mul (by positivity),
        Real.sqrt_mul hCsq_pos.le, Real.sqrt_eq_rpow (T ^ _), Real.sqrt_eq_rpow (t ^ _),
        Real.sqrt_eq_rpow t, ← Real.rpow_mul (by positivity), ← Real.rpow_mul ht_pos.le,
        div_eq_mul_inv, ← Real.rpow_neg ht_pos.le]
      dsimp only [K_mult]
      have hT_e : (1 + 8 * ε) * (1 / 2 : ℝ) = 1 / 2 + 4 * ε := by ring
      have ht_e : t ^ ((-1 - 3 * ε) * (1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ)) = t ^ (-1 - 3 * ε / 2) := by
        rw [← Real.rpow_add ht_pos]; ring_nf
      rw [hT_e]
      calc
        Real.sqrt (X : ℝ) * (Real.sqrt C_sq * T ^ (1 / 2 + 4 * ε) * t ^ ((-1 - 3 * ε) * (1 / 2 : ℝ))) *
            t ^ (-(1 / 2 : ℝ))
          = Real.sqrt (X : ℝ) * Real.sqrt C_sq * T ^ (1 / 2 + 4 * ε) *
              (t ^ ((-1 - 3 * ε) * (1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ))) := by ring
        _ = K_mult * t ^ (-1 - 3 * ε / 2) := by rw [ht_e]
    rw [← hrew_sqrt]
    exact div_le_div_of_nonneg_right hsqrt_all (Real.sqrt_nonneg t)
  refine (MeasureTheory.setIntegral_mono_on hint_sum hdom_int measurableSet_Ioi hpwise).trans ?_
  rw [MeasureTheory.integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith : -1 - 3 * ε / 2 < -1) (inv_pos.mpr hT_pos)]
  have hT_rpow : -((T⁻¹) ^ ((-1 - 3 * ε / 2) + 1)) / ((-1 - 3 * ε / 2) + 1) =
      (2 / (3 * ε)) * T ^ (3 * ε / 2) := by
    have he1 : (-1 - 3 * ε / 2) + 1 = -(3 * ε / 2) := by ring
    rw [he1, Real.inv_rpow hT_pos.le, ← Real.rpow_neg hT_pos.le, neg_neg]
    field_simp [hε_pos.ne']
  rw [hT_rpow]
  dsimp only [K_mult, C_tail]
  have hT_merge : T ^ (1 / 2 + 4 * ε) * T ^ (3 * ε / 2) ≤ T ^ (1 / 2 + 6 * ε) := by
    rw [← Real.rpow_add hT_pos]
    exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
  calc
    Real.sqrt (X : ℝ) * Real.sqrt C_sq * T ^ (1 / 2 + 4 * ε) * ((2 / (3 * ε)) * T ^ (3 * ε / 2))
      = (Real.sqrt C_sq * (2 / (3 * ε))) * Real.sqrt (X : ℝ) *
          (T ^ (1 / 2 + 4 * ε) * T ^ (3 * ε / 2)) := by ring
    _ ≤ (Real.sqrt C_sq * (2 / (3 * ε))) * Real.sqrt (X : ℝ) * T ^ (1 / 2 + 6 * ε) :=
        mul_le_mul_of_nonneg_left hT_merge (by positivity)
    _ ≤ (Real.sqrt C_sq * (2 / (3 * ε)) + 1) * Real.sqrt (X : ℝ) * T ^ (1 / 2 + 6 * ε) := by
        have hpos_end : 0 ≤ Real.sqrt (X : ℝ) * T ^ (1 / 2 + 6 * ε) := by positivity
        nlinarith

/-! ### 3. Zero-density `O(X ^ (1 - η))` and Proposition 4.1 (`exists_packet_quadTwist_ne_zero`) -/

/-- **Proposition 4.1 (`math/PAPER-readable.md` §4.2)**:
Given a real quadratic field `K`, a finite index type `ι` (`[Fintype ι]`, such as `A →* ℂˣ`), the
untwisted characters `charOfArtin : ι → FiniteOrderHeckeCharacter K`, their quadratic twists
`twistChar : ι → ℕ → FiniteOrderHeckeCharacter K` satisfying the properties of
`ClassField.takagi_artin_packet`, an invertible progression `a : ZMod N₀` whose primes
satisfy `d % 8 = 7` and `N_ram.Coprime d`, any `β > 1 / 2`, any height `Y : ℝ`, and any threshold
`B₀ : ℕ`, there exists a prime `d > B₀` with `(d : ZMod N₀) = a` such that NO twisted L-function
`(twistChar ξ d).LFunction` vanishes on `[β, 1] × [-Y, Y]`. -/
theorem exists_packet_quadTwist_ne_zero
    {K : Type u} [Field K] [NumberField K]
    (hK : IsRealQuadraticField K)
    {ι : Type*} [Fintype ι]
    (charOfArtin : ι → FiniteOrderHeckeCharacter K)
    (twistChar : ι → ℕ → FiniteOrderHeckeCharacter K)
    (twistType : ι → NumberField.InfinitePlace K → Fin 2)
    {N_ram condMax : ℕ} (hcond : 1 ≤ condMax)
    (htwist_spec : ∀ (ξ : ι) (d : ℕ) (hd : d.Prime), d % 8 = 7 → N_ram.Coprime d →
      haveI : Fact d.Prime := ⟨hd⟩
      (twistChar ξ d).IsPrimitive ∧ ¬(twistChar ξ d).IsPrincipal ∧
      (twistChar ξ d).conductor.absNorm ≤ condMax * d ^ 2 ∧
      (twistChar ξ d).HasInfinityType (fun v ↦ (twistType ξ v : ℕ)) ∧
      (∀ n : ℕ, 1 ≤ n →
        heckeNormCoeff (twistChar ξ d) n =
          heckeNormCoeff (charOfArtin ξ) n * (legendreSym d (n : ℤ) : ℂ) ∧
        heckeNormCoeff (twistChar ξ d).dual n =
          heckeNormCoeff (charOfArtin ξ).dual n * (legendreSym d (n : ℤ) : ℂ) ∧
        heckeMobiusCoeff (twistChar ξ d) n =
          heckeMobiusCoeff (charOfArtin ξ) n * (legendreSym d (n : ℤ) : ℂ)))
    {N₀ : ℕ} [NeZero N₀] {a : ZMod N₀} (ha : IsUnit a)
    (hprog : ∀ d : ℕ, d.Prime → (d : ZMod N₀) = a → d % 8 = 7 ∧ N_ram.Coprime d)
    {β Y : ℝ} (hβ : 1 / 2 < β) (B₀ : ℕ) :
    ∃ d : ℕ, B₀ < d ∧ d.Prime ∧ (d : ZMod N₀) = a ∧
      ∀ (ξ : ι) (s : ℂ), β ≤ s.re → s.re ≤ 1 → |s.im| ≤ Y →
        (twistChar ξ d).LFunction s ≠ 0 := by
  have hno_cplx : IsEmpty {v : NumberField.InfinitePlace K // v.IsComplex} :=
    ⟨fun ⟨v, hv⟩ ↦ (NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr hv) (hK.2 v)⟩
  have hcplx0 : NumberField.InfinitePlace.nrComplexPlaces K = 0 :=
    Fintype.card_eq_zero_iff.mpr hno_cplx
  have hcard_inf : Fintype.card (NumberField.InfinitePlace K) = Module.finrank ℚ K := by
    have h1 := NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces (K := K)
    have h2 := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank (K := K)
    omega
  let i_eq : NumberField.InfinitePlace K ≃ Fin (Module.finrank ℚ K) :=
    Fintype.equivFinOfCardEq hcard_inf
  let η : ℝ := min (1 / 64) ((β - 1 / 2) / 10)
  have hη_pos : 0 < η := lt_min (by norm_num) (by linarith)
  have hη_lt16 : η < 1 / 16 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hη_lt1 : η < 1 := by linarith
  have hη_β : 1 / 2 + 10 * η ≤ β := by
    have hle : η ≤ (β - 1 / 2) / 10 := min_le_right _ _
    linarith
  let ε : ℝ := η / 8
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_lt8 : ε < 1 / 8 := by dsimp [ε]; linarith
  let Y₀ : ℝ := max |Y| 1
  let K_rect : Set ℂ := Set.Icc (1 / 2 : ℝ) 1 ×ℂ Set.Icc (-Y₀) Y₀
  have hK_cpt : IsCompact K_rect := isCompact_Icc.reProdIm isCompact_Icc
  have hK_re_pos : ∀ z ∈ K_rect, 0 < z.re := fun z hz ↦ by
    have hre := (Complex.mem_reProdIm.mp hz).1.1
    linarith
  have hsum_19 : Summable (fun n : ℕ+ ↦ ((n : ℝ) ^ (-19 / 16 : ℝ))) :=
    summable_pnat_iff_summable_nat.mpr (Real.summable_nat_rpow.mpr (by norm_num))
  let S_19 : ℝ := ∑' n : ℕ+, ((n : ℝ) ^ (-19 / 16 : ℝ))
  have hS19_pos : 0 < S_19 :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < ((1 : ℕ+) : ℝ) ^ (-19 / 16 : ℝ))
      (hsum_19.le_tsum 1 (fun _ _ ↦ by positivity))
  let M_cond : ℝ := Real.sqrt ((((NumberField.discr K).natAbs * condMax : ℕ) : ℝ) + 4) + 2
  have hM_cond_ge4 : 4 ≤ M_cond := by
    have h4 : (4 : ℝ) ≤ (((NumberField.discr K).natAbs * condMax : ℕ) : ℝ) + 4 :=
      le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hsq2 : (2 : ℝ) ≤ Real.sqrt ((((NumberField.discr K).natAbs * condMax : ℕ) : ℝ) + 4) := by
      rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
      exact Real.sqrt_le_sqrt h4
    dsimp [M_cond]; linarith
  let BadOne (ξ : ι) (d : ℕ) : Prop :=
    ∃ s : ℂ, β ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ Y ∧ (twistChar ξ d).LFunction s = 0
  let BadAll (d : ℕ) : Prop := ∃ ξ : ι, BadOne ξ d
  have hbigO_xi : ∀ ξ : ι,
      (fun X : ℕ ↦
        (((Finset.Ioc 0 X).filter (fun d : ℕ ↦ d.Prime ∧ (d : ZMod N₀) = a ∧ BadOne ξ d)).card : ℝ))
      =O[Filter.atTop] (fun X : ℕ ↦ (X : ℝ) ^ (1 - η)) := by
    intro ξ
    -- the twists of `charOfArtin ξ` all have infinity type `twistType ξ`
    let sig : Fin (Module.finrank ℚ K) → Fin 2 := fun i ↦ twistType ξ (i_eq.symm i)
    obtain ⟨W, _hW_mellin, hG_diff, hG_ne0, ⟨M_G, hMG_pos, hG_bdd⟩, hW_meas, hW_decay,
      hmellin_gen, hdiv_all, hhecke⟩ := Imported.hecke_completed_theta_mellin K sig
    set G : ℂ → ℂ := heckeGammaFactor sig with hG_def
    obtain ⟨c_min, hc_min_pos, hc_min⟩ : ∃ c > 0, ∀ z ∈ K_rect, c ≤ ‖G z‖ :=
      hK_cpt.exists_forall_le' (hG_diff.continuousOn.mono hK_re_pos).norm
        (fun z hz ↦ norm_pos_iff.mpr (hG_ne0 z (hK_re_pos z hz)))
    obtain ⟨C_W54, hCW54_pos, hCW54⟩ :=
      hW_decay (5 / 4) 2 (by norm_num) (by norm_num)
    have hW_eps : ∃ C_W > (0 : ℝ), ∀ u : ℝ, 0 < u →
        |W u| ≤ C_W * min (u ^ (-(1 / 2 + ε))) (u ^ (-2 : ℝ)) :=
      hW_decay (1 / 2 + ε) 2 (by positivity) (by norm_num)
    obtain ⟨C_d16, hCd16_pos, hdiv16⟩ := (hdiv_all (charOfArtin ξ)).1 (1 / 16) (by norm_num)
    obtain ⟨C_div1, hCdiv1_pos, hdiv_eps1⟩ :=
      (hdiv_all (charOfArtin ξ)).1 (ε / 4) (by positivity)
    obtain ⟨C_div2, hCdiv2_pos, hdiv_eps2⟩ :=
      (hdiv_all (charOfArtin ξ).dual).1 (ε / 4) (by positivity)
    let C_W0 : ℝ := C_d16 * C_W54 * S_19 + 1
    have hCW0_pos : 0 < C_W0 := by dsimp [C_W0]; positivity
    obtain ⟨C_t1, hCt1_pos, htail1⟩ :=
      sum_heckeThetaTail_le hε_pos hε_lt8 hW_eps hCdiv1_pos (fun n hn ↦ (hdiv_eps1 n hn).1)
    obtain ⟨C_t2, hCt2_pos, htail2⟩ :=
      sum_heckeThetaTail_le hε_pos hε_lt8 hW_eps hCdiv2_pos (fun n hn ↦ (hdiv_eps2 n hn).1)
    obtain ⟨C_t3, hCt3_pos, htail3⟩ :=
      sum_heckeThetaTail_le hε_pos hε_lt8 hW_eps hCdiv1_pos (fun n hn ↦ (hdiv_eps1 n hn).2)
    let C_3L : ℝ := (M_G ^ 2 + 2) + 16 * M_G * C_W0 + 1
    let C_xi : ℝ := (C_t1 + C_t2 + C_t3) * M_cond ^ (1 / 2 + 6 * ε)
    have hCxi_pos : 0 < C_xi := by dsimp [C_xi]; positivity
    have hev_thr : ∀ᶠ X : ℕ in Filter.atTop, C_3L / c_min ^ 2 < (X : ℝ) ^ η :=
      ((tendsto_rpow_atTop hη_pos).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop
        (C_3L / c_min ^ 2)
    refine Asymptotics.IsBigO.of_bound C_xi ?_
    filter_upwards [hev_thr, Filter.mem_atTop 1] with X hX_thr hX1
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
    have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
    rw [Real.norm_natCast, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hX_pos.le _)]
    let T : ℝ := M_cond * (X : ℝ)
    have hT_ge4 : 4 ≤ T := by dsimp [T]; nlinarith
    have hT_ge2 : 2 ≤ T := by linarith
    have hT_ge1 : 1 ≤ T := by linarith
    have hT_pos : 0 < T := by linarith
    have hXT : (X : ℝ) ≤ T := by dsimp [T]; nlinarith
    have hTη_gt : C_3L / T ^ η < c_min ^ 2 := by
      have hX_le_Tη : (X : ℝ) ^ η ≤ T ^ η :=
        (Real.rpow_le_rpow_iff hX_pos.le hT_pos.le hη_pos).mpr hXT
      have hgt : C_3L / c_min ^ 2 < T ^ η := lt_of_lt_of_le hX_thr hX_le_Tη
      exact (div_lt_iff₀ (Real.rpow_pos_of_pos hT_pos η)).mpr
        ((div_lt_iff₀ (sq_pos_of_pos hc_min_pos)).mp hgt |>.trans_eq (mul_comm _ _))
    let S_bad := (Finset.Ioc 0 X).filter (fun d : ℕ ↦ d.Prime ∧ (d : ZMod N₀) = a ∧ BadOne ξ d)
    let P_d := (Finset.Icc 1 X).filter (fun d ↦ d.Prime ∧ d % 8 = 7)
    have hS_sub_P : S_bad ⊆ P_d := by
      intro d hd
      rw [Finset.mem_filter, Finset.mem_Ioc] at hd
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hd.1.1, hd.1.2⟩, hd.2.1, (hprog d hd.2.1 hd.2.2.1).1⟩
    have hpt_lower : ∀ d ∈ S_bad,
        T ^ (2 * η) ≤
          heckeThetaTail W (fun n ↦ heckeNormCoeff (charOfArtin ξ) n * (jacobiSym (n : ℤ) d : ℂ)) T⁻¹ +
          heckeThetaTail W (fun n ↦ heckeNormCoeff (charOfArtin ξ).dual n * (jacobiSym (n : ℤ) d : ℂ)) T⁻¹ +
          heckeThetaTail W (fun n ↦ heckeMobiusCoeff (charOfArtin ξ) n * (jacobiSym (n : ℤ) d : ℂ)) T⁻¹ := by
      intro d hd
      rw [Finset.mem_filter] at hd
      obtain ⟨hd_Ioc, hd_prime, hd_mod, s, hs_β, hs_le1, hs_im, hzero⟩ := hd
      haveI : Fact d.Prime := ⟨hd_prime⟩
      obtain ⟨hd8, hd_cop⟩ := hprog d hd_prime hd_mod
      obtain ⟨hprim, hntriv, hcond_d, hinf_d, hcoeff_d⟩ :=
        htwist_spec ξ d hd_prime hd8 hd_cop
      let χ := twistChar ξ d
      have hsig_χ : ∃ i_eq' : NumberField.InfinitePlace K ≃ Fin (Module.finrank ℚ K),
          χ.HasInfinityType (fun v ↦ (sig (i_eq' v) : ℕ)) :=
        ⟨i_eq, by simp only [sig, Equiv.symm_apply_apply]; exact hinf_d⟩
      obtain ⟨hexp_χ, hmellin_χ, hQ1, hfeq_χ⟩ := hhecke χ hprim hntriv hcard_inf hsig_χ
      obtain ⟨D_bd, hD_pos, hD_bounds⟩ := hexp_χ hK.1.le
      have hseq_a : heckeThetaSeq W (heckeNormCoeff χ) =
          heckeThetaSeq W (fun n ↦ heckeNormCoeff (charOfArtin ξ) n * (jacobiSym (n : ℤ) d : ℂ)) := by
        ext t; unfold heckeThetaSeq
        exact tsum_congr (fun n ↦ by rw [(hcoeff_d n n.2).1, jacobiSym.legendreSym.to_jacobiSym])
      have hseq_ad : heckeThetaSeq W (heckeNormCoeff χ.dual) =
          heckeThetaSeq W (fun n ↦ heckeNormCoeff (charOfArtin ξ).dual n * (jacobiSym (n : ℤ) d : ℂ)) := by
        ext t; unfold heckeThetaSeq
        exact tsum_congr (fun n ↦ by rw [(hcoeff_d n n.2).2.1, jacobiSym.legendreSym.to_jacobiSym])
      have hseq_b : heckeThetaSeq W (heckeMobiusCoeff χ) =
          heckeThetaSeq W (fun n ↦ heckeMobiusCoeff (charOfArtin ξ) n * (jacobiSym (n : ℤ) d : ℂ)) := by
        ext t; unfold heckeThetaSeq
        exact tsum_congr (fun n ↦ by rw [(hcoeff_d n n.2).2.2, jacobiSym.legendreSym.to_jacobiSym])
      have hb_bd16 : ∀ n : ℕ, 1 ≤ n → ‖heckeMobiusCoeff χ n‖ ≤ C_d16 * (n : ℝ) ^ (1 / 16 : ℝ) := by
        intro n hn
        rw [(hcoeff_d n hn).2.2, jacobiSym.legendreSym.to_jacobiSym, norm_mul]
        have hleg : ‖(jacobiSym (n : ℤ) d : ℂ)‖ ≤ 1 := by
          rcases jacobiSym.trichotomy (n : ℤ) d with h | h | h <;> simp [h]
        exact (mul_le_mul_of_nonneg_left hleg (norm_nonneg _)).trans
          (by rw [mul_one]; exact (hdiv16 n hn).2)
      have hb_short : ∀ t : ℝ, 0 < t → t ≤ 1 →
          ‖heckeThetaSeq W (heckeMobiusCoeff χ) t‖ ≤ C_W0 * t ^ (-5 / 4 : ℝ) := by
        intro t ht _
        have hterm_le : ∀ n : ℕ+,
            ‖heckeMobiusCoeff χ n * (W ((n : ℝ) * t) : ℂ)‖ ≤
              (C_d16 * C_W54 * t ^ (-5 / 4 : ℝ)) * ((n : ℝ) ^ (-19 / 16 : ℝ)) := by
          intro n
          have hn1 : 1 ≤ (n : ℕ) := n.2
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
          have hWn : |W ((n : ℝ) * t)| ≤ C_W54 * ((n : ℝ) * t) ^ (-5 / 4 : ℝ) := by
            rw [show (-5 / 4 : ℝ) = -(5 / 4) by norm_num]
            exact (hCW54 _ (mul_pos hn_pos ht)).trans
              (mul_le_mul_of_nonneg_left (min_le_left _ _) hCW54_pos.le)
          rw [norm_mul, Complex.norm_real]
          calc
            ‖heckeMobiusCoeff χ n‖ * |W ((n : ℝ) * t)|
              ≤ (C_d16 * (n : ℝ) ^ (1 / 16 : ℝ)) * (C_W54 * ((n : ℝ) * t) ^ (-5 / 4 : ℝ)) :=
                mul_le_mul (hb_bd16 n hn1) hWn (abs_nonneg _) (by positivity)
            _ = (C_d16 * C_W54 * t ^ (-5 / 4 : ℝ)) * ((n : ℝ) ^ (1 / 16 + (-5 / 4 : ℝ))) := by
                rw [Real.mul_rpow hn_pos.le ht.le, Real.rpow_add hn_pos]; ring
            _ = (C_d16 * C_W54 * t ^ (-5 / 4 : ℝ)) * ((n : ℝ) ^ (-19 / 16 : ℝ)) := by
                congr 2; norm_num
        have hdom := hsum_19.mul_left (C_d16 * C_W54 * t ^ (-5 / 4 : ℝ))
        have hnorm_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hdom
        calc
          ‖heckeThetaSeq W (heckeMobiusCoeff χ) t‖
            ≤ ∑' n : ℕ+, ‖heckeMobiusCoeff χ n * (W ((n : ℝ) * t) : ℂ)‖ :=
              norm_tsum_le_tsum_norm hnorm_sum
          _ ≤ ∑' n : ℕ+, (C_d16 * C_W54 * t ^ (-5 / 4 : ℝ)) * ((n : ℝ) ^ (-19 / 16 : ℝ)) :=
              hasSum_le hterm_le hnorm_sum.hasSum hdom.hasSum
          _ = (C_d16 * C_W54 * S_19) * t ^ (-5 / 4 : ℝ) := by
              rw [tsum_mul_left]; dsimp [S_19]; ring
          _ ≤ C_W0 * t ^ (-5 / 4 : ℝ) := by
              have ht_p : 0 ≤ t ^ (-5 / 4 : ℝ) := by positivity
              dsimp [C_W0]; nlinarith
      have hmellin_prod2 : ∀ z : ℂ, z.re = 2 →
          G z ^ 2 = (G z * χ.LFunction z) * mellin (heckeThetaSeq W (heckeMobiusCoeff χ)) z := by
        intro z hz
        have hmb := (hmellin_gen (heckeMobiusCoeff χ) (by norm_num : (0 : ℝ) ≤ 1 / 16)
          (by norm_num : (1 / 16 : ℝ) ≤ 1 / 8) hCd16_pos hb_bd16).2 z (by linarith)
        obtain ⟨hL_eq, hL_inv, _⟩ := (hdiv_all χ).2 z (by linarith)
        unfold heckeThetaSeq at *
        rw [hmb, ← hL_eq]
        calc
          G z ^ 2 = G z ^ 2 * 1 := (mul_one _).symm
          _ = G z ^ 2 * (LSeries (heckeNormCoeff χ) z * LSeries (heckeMobiusCoeff χ) z) := by
              rw [hL_inv]
          _ = (G z * LSeries (heckeNormCoeff χ) z) * (G z * LSeries (heckeMobiusCoeff χ) z) := by
              ring
      have hL_bdd2 : ∀ z : ℂ, z.re = 2 → ‖χ.LFunction z‖ ≤ 4 :=
        fun z hz ↦ ((hdiv_all χ).2 z (by linarith)).2.2 hK.1.le
      let Q_χ : ℝ := (((NumberField.discr K).natAbs * χ.conductor.absNorm : ℕ) : ℝ)
      have hd_le_X : d ≤ X := (Finset.mem_Ioc.mp hd_Ioc).2
      have hQ_le_T2 : Q_χ ≤ T ^ 2 := by
        have hnat : (NumberField.discr K).natAbs * χ.conductor.absNorm ≤
            ((NumberField.discr K).natAbs * condMax) * X ^ 2 := by
          calc
            (NumberField.discr K).natAbs * χ.conductor.absNorm
              ≤ (NumberField.discr K).natAbs * (condMax * d ^ 2) := Nat.mul_le_mul_left _ hcond_d
            _ = ((NumberField.discr K).natAbs * condMax) * d ^ 2 := (Nat.mul_assoc _ _ _).symm
            _ ≤ ((NumberField.discr K).natAbs * condMax) * X ^ 2 :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd_le_X 2)
        have hreal_le : Q_χ ≤ (((NumberField.discr K).natAbs * condMax : ℕ) : ℝ) * (X : ℝ) ^ 2 := by
          dsimp [Q_χ]; exact_mod_cast hnat
        have hM_sq : (((NumberField.discr K).natAbs * condMax : ℕ) : ℝ) ≤ M_cond ^ 2 := by
          have h1 : (((NumberField.discr K).natAbs * condMax : ℕ) : ℝ) + 4 ≤ M_cond ^ 2 := by
            dsimp [M_cond]
            have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ (((NumberField.discr K).natAbs * condMax : ℕ) : ℝ) + 4 by positivity)
            nlinarith [Real.sqrt_nonneg ((((NumberField.discr K).natAbs * condMax : ℕ) : ℝ) + 4)]
          linarith
        calc
          Q_χ ≤ (((NumberField.discr K).natAbs * condMax : ℕ) : ℝ) * (X : ℝ) ^ 2 := hreal_le
          _ ≤ M_cond ^ 2 * (X : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hM_sq (sq_nonneg _)
          _ = T ^ 2 := by dsimp [T]; ring
      have hfeq_Q : ∀ t : ℝ, 0 < t →
          Real.sqrt Q_χ * t * ‖heckeThetaSeq W (heckeNormCoeff χ) t‖ =
            ‖heckeThetaSeq W (heckeNormCoeff χ.dual) ((Q_χ * t)⁻¹)‖ := by
        obtain ⟨w, hw1, hw⟩ := hfeq_χ hK.1
        intro t ht
        have hnorm := congrArg (fun z : ℂ ↦ ‖z‖) (hw t ht)
        simp only [norm_mul, hw1, one_mul, Complex.norm_real, Real.norm_eq_abs] at hnorm
        rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos ht] at hnorm
        exact hnorm
      by_contra! hlt_tail
      have htail_χ :
          heckeThetaTail W (heckeNormCoeff χ) T⁻¹ +
          heckeThetaTail W (heckeNormCoeff χ.dual) T⁻¹ +
          heckeThetaTail W (heckeMobiusCoeff χ) T⁻¹ ≤ T ^ (2 * η) := by
        unfold heckeThetaTail at hlt_tail ⊢
        rw [hseq_a, hseq_ad, hseq_b]
        exact hlt_tail.le
      have h3L := three_lines_bound_of_heckeThetaTail hW_meas hG_diff hMG_pos hCW0_pos hG_bdd
        hL_bdd2 hmellin_χ hmellin_prod2 hb_short hD_pos
        (fun t ht ↦ (hD_bounds t ht).1) (fun t ht ↦ (hD_bounds t ht).2.1)
        (fun t ht ↦ (hD_bounds t ht).2.2) hQ1 hT_ge2 hQ_le_T2 hη_pos hη_lt16 hfeq_Q
        htail_χ (hη_β.trans hs_β) hs_le1 hzero
      have hs_mem_rect : s ∈ K_rect := by
        rw [Complex.mem_reProdIm]
        have him_Y0 : |s.im| ≤ Y₀ := hs_im.trans ((le_abs_self Y).trans (le_max_left |Y| 1))
        exact ⟨⟨by linarith, hs_le1⟩, abs_le.mp him_Y0⟩
      have hc_le : c_min ^ 2 ≤ ‖G s‖ ^ 2 :=
        pow_le_pow_left₀ hc_min_pos.le (hc_min s hs_mem_rect) 2
      linarith [h3L, hTη_gt, hc_le]
    have hnonneg_tail : ∀ (c : ℕ → ℂ) (d : ℕ),
        0 ≤ heckeThetaTail W (fun n ↦ c n * (jacobiSym (n : ℤ) d : ℂ)) T⁻¹ :=
      fun _ _ ↦ MeasureTheory.setIntegral_nonneg measurableSet_Ioi (fun _ _ ↦ by positivity)
    have hmarkov :
        (S_bad.card : ℝ) * T ^ (2 * η) ≤ C_xi * (X : ℝ) ^ (1 + 6 * ε) := by
      calc
        (S_bad.card : ℝ) * T ^ (2 * η)
          = ∑ _d ∈ S_bad, T ^ (2 * η) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ d ∈ S_bad,
              (heckeThetaTail W (fun n ↦ heckeNormCoeff (charOfArtin ξ) n * (jacobiSym (n : ℤ) d : ℂ)) T⁻¹ +
               heckeThetaTail W (fun n ↦ heckeNormCoeff (charOfArtin ξ).dual n * (jacobiSym (n : ℤ) d : ℂ)) T⁻¹ +
               heckeThetaTail W (fun n ↦ heckeMobiusCoeff (charOfArtin ξ) n * (jacobiSym (n : ℤ) d : ℂ)) T⁻¹) :=
            Finset.sum_le_sum hpt_lower
        _ ≤ ∑ d ∈ P_d,
              (heckeThetaTail W (fun n ↦ heckeNormCoeff (charOfArtin ξ) n * (jacobiSym (n : ℤ) d : ℂ)) T⁻¹ +
               heckeThetaTail W (fun n ↦ heckeNormCoeff (charOfArtin ξ).dual n * (jacobiSym (n : ℤ) d : ℂ)) T⁻¹ +
               heckeThetaTail W (fun n ↦ heckeMobiusCoeff (charOfArtin ξ) n * (jacobiSym (n : ℤ) d : ℂ)) T⁻¹) :=
            Finset.sum_le_sum_of_subset_of_nonneg hS_sub_P (fun d _ _ ↦
              add_nonneg (add_nonneg (hnonneg_tail _ d) (hnonneg_tail _ d)) (hnonneg_tail _ d))
        _ = (∑ d ∈ P_d, heckeThetaTail W (fun n ↦ heckeNormCoeff (charOfArtin ξ) n * (jacobiSym (n : ℤ) d : ℂ)) T⁻¹) +
            (∑ d ∈ P_d, heckeThetaTail W (fun n ↦ heckeNormCoeff (charOfArtin ξ).dual n * (jacobiSym (n : ℤ) d : ℂ)) T⁻¹) +
            (∑ d ∈ P_d, heckeThetaTail W (fun n ↦ heckeMobiusCoeff (charOfArtin ξ) n * (jacobiSym (n : ℤ) d : ℂ)) T⁻¹) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ ≤ (C_t1 + C_t2 + C_t3) * Real.sqrt (X : ℝ) * T ^ (1 / 2 + 6 * ε) := by
            have h1 := htail1 X hX1 T hT_ge1 hXT
            have h2 := htail2 X hX1 T hT_ge1 hXT
            have h3 := htail3 X hX1 T hT_ge1 hXT
            linarith
        _ = C_xi * (X : ℝ) ^ (1 + 6 * ε) := by
            dsimp only [T, C_xi]
            rw [Real.sqrt_eq_rpow, Real.mul_rpow (by positivity) hX_pos.le]
            have hX_e : (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 + 6 * ε) = (X : ℝ) ^ (1 + 6 * ε) := by
              rw [← Real.rpow_add hX_pos]; ring_nf
            calc
              (C_t1 + C_t2 + C_t3) * (X : ℝ) ^ (1 / 2 : ℝ) *
                  (M_cond ^ (1 / 2 + 6 * ε) * (X : ℝ) ^ (1 / 2 + 6 * ε))
                = (C_t1 + C_t2 + C_t3) * M_cond ^ (1 / 2 + 6 * ε) *
                    ((X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 + 6 * ε)) := by ring
              _ = (C_t1 + C_t2 + C_t3) * M_cond ^ (1 / 2 + 6 * ε) * (X : ℝ) ^ (1 + 6 * ε) := by
                  rw [hX_e]
    have hX2η_le_T2η : (X : ℝ) ^ (2 * η) ≤ T ^ (2 * η) :=
      (Real.rpow_le_rpow_iff hX_pos.le hT_pos.le (by positivity)).mpr hXT
    have hcard_mul : (S_bad.card : ℝ) * (X : ℝ) ^ (2 * η) ≤ C_xi * (X : ℝ) ^ (1 + 6 * ε) :=
      (mul_le_mul_of_nonneg_left hX2η_le_T2η (Nat.cast_nonneg _)).trans hmarkov
    have hdiv_X : (S_bad.card : ℝ) ≤ C_xi * (X : ℝ) ^ (1 + 6 * ε - 2 * η) := by
      have hpos_2η : 0 < (X : ℝ) ^ (2 * η) := Real.rpow_pos_of_pos hX_pos (2 * η)
      rw [Real.rpow_sub hX_pos, ← mul_div_assoc]
      exact (le_div_iff₀ hpos_2η).mpr hcard_mul
    refine hdiv_X.trans (mul_le_mul_of_nonneg_left ?_ hCxi_pos.le)
    refine Real.rpow_le_rpow_of_exponent_le hX_ge1 ?_
    dsimp [ε]; linarith
  have hbigO_all :
      (fun X : ℕ ↦
        (((Finset.Ioc 0 X).filter (fun d : ℕ ↦ d.Prime ∧ (d : ZMod N₀) = a ∧ BadAll d)).card : ℝ))
      =O[Filter.atTop] (fun X : ℕ ↦ (X : ℝ) ^ (1 - η)) := by
    have hsum_O :
        (fun X : ℕ ↦ ∑ ξ ∈ (Finset.univ : Finset ι),
          (((Finset.Ioc 0 X).filter (fun d : ℕ ↦ d.Prime ∧ (d : ZMod N₀) = a ∧ BadOne ξ d)).card : ℝ))
        =O[Filter.atTop] (fun X : ℕ ↦ (X : ℝ) ^ (1 - η)) :=
      Asymptotics.IsBigO.fun_sum (fun ξ _ ↦ hbigO_xi ξ)
    refine Asymptotics.IsBigO.trans (Asymptotics.IsBigO.of_bound 1 ?_) hsum_O
    filter_upwards with X
    rw [one_mul, Real.norm_natCast, Real.norm_eq_abs]
    have hsub_union :
        (Finset.Ioc 0 X).filter (fun d : ℕ ↦ d.Prime ∧ (d : ZMod N₀) = a ∧ BadAll d) ⊆
          (Finset.univ : Finset ι).biUnion (fun ξ ↦
            (Finset.Ioc 0 X).filter (fun d : ℕ ↦ d.Prime ∧ (d : ZMod N₀) = a ∧ BadOne ξ d)) := by
      intro d hd
      rw [Finset.mem_filter] at hd
      obtain ⟨hd_Ioc, hd_p, hd_a, ξ, hbad_ξ⟩ := hd
      exact Finset.mem_biUnion.mpr ⟨ξ, Finset.mem_univ ξ,
        Finset.mem_filter.mpr ⟨hd_Ioc, hd_p, hd_a, hbad_ξ⟩⟩
    have hcard_le :
        ((Finset.Ioc 0 X).filter (fun d : ℕ ↦ d.Prime ∧ (d : ZMod N₀) = a ∧ BadAll d)).card ≤
          ∑ ξ ∈ (Finset.univ : Finset ι),
            ((Finset.Ioc 0 X).filter (fun d : ℕ ↦ d.Prime ∧ (d : ZMod N₀) = a ∧ BadOne ξ d)).card :=
      (Finset.card_le_card hsub_union).trans (Finset.card_biUnion_le)
    have hcast_le :
        (((Finset.Ioc 0 X).filter (fun d : ℕ ↦ d.Prime ∧ (d : ZMod N₀) = a ∧ BadAll d)).card : ℝ) ≤
          ∑ ξ ∈ (Finset.univ : Finset ι),
            (((Finset.Ioc 0 X).filter (fun d : ℕ ↦ d.Prime ∧ (d : ZMod N₀) = a ∧ BadOne ξ d)).card : ℝ) := by
      exact_mod_cast hcard_le
    exact hcast_le.trans (le_abs_self _)
  obtain ⟨d, hd_gt, hd_prime, hd_mod, hnot_bad⟩ :=
    exists_unbounded_prime_in_class_avoiding ha hη_pos hη_lt1 hbigO_all B₀
  refine ⟨d, hd_gt, hd_prime, hd_mod, fun ξ s hs_β hs_1 hs_im hzero ↦ ?_⟩
  exact hnot_bad ⟨ξ, s, hs_β, hs_1, hs_im, hzero⟩

end RealQuadraticHecke.Packet
