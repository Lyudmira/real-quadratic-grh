import K.Imported.Selmer
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

/-! The special-value bound uses the explicit classical Artin functional
equation, the convergent Euler product, and elementary finite-factor estimates. -/

noncomputable section
open NumberField Filter Set
open scoped BigOperators Topology

namespace RealQuadraticHecke.RelSha

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [Algebra F Ω] [Algebra H Ω] [IsScalarTower F H Ω] [Normal F H]
  (G : Type) [CommGroup G] [Fintype G] (e : G ≃* Gal(H/F))

private theorem continuation_unique (χ : G →* ℂˣ) (S : Set (FinPlace F))
    (f g : ℂ → ℂ) (hf : IsArtinContinuation F H G e χ S f)
    (hg : IsArtinContinuation F H G e χ S g) : EqOn f g ({1} : Set ℂ)ᶜ := by
  have ho : IsOpen ({1} : Set ℂ)ᶜ := isOpen_compl_singleton
  refine (hf.1.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
    (hg.1.analyticOnNhd ho)
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
    (z₀ := (2 : ℂ)) (by norm_num) ?_
  have h : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  filter_upwards [h] with s hs
  rw [hf.2 s hs, hg.2 s hs]

private theorem continuation_delete (χ : G →* ℂˣ) (S : Finset (FinPlace F))
    (L : ℂ → ℂ) (hL : IsArtinContinuation F H G e χ ∅ L) :
    IsArtinContinuation F H G e χ ↑S
      (fun s ↦ L s * ∏ v ∈ S, (1 - charAt F H G e χ v * (v.q : ℂ) ^ (-s))) := by
  classical
  constructor
  · apply hL.1.mul
    apply Differentiable.differentiableOn
    apply Differentiable.fun_finsetProd
    intro v hv
    haveI : NeZero (v.q : ℂ) := ⟨by exact_mod_cast (Nat.ne_of_gt (lt_trans Nat.zero_lt_one v.one_lt_q))⟩
    exact (differentiable_const _).sub ((differentiable_const _).mul
      ((differentiable_const_cpow_of_neZero (v.q : ℂ)).comp differentiable_id.neg))
  · intro s hs
    change L s * (∏ v ∈ S, (1 - charAt F H G e χ v * (v.q : ℂ) ^ (-s))) =
      artinL F H G e χ ↑S s
    rw [hL.2 s hs]
    induction S using Finset.induction_on with
    | empty => simp
    | @insert v S hv ih =>
      rw [Finset.coe_insert, artinL_insert F H G e χ _ v (by simpa using hv) hs,
        Finset.prod_insert hv, ← ih]
      ring

private theorem artin_positive_value (χ : G →* ℂˣ) (n : ℕ) (hn : 2 ≤ n) :
    artinL F H G e χ ∅ (n : ℂ) ≠ 0 ∧
      ‖artinL F H G e χ ∅ (n : ℂ)‖ ≤ (9 : ℝ) ^ Module.finrank ℚ F := by
  classical
  let m : Ideal (𝓞 F) →* ℂ :=
    { toFun := charIdeal F H G e χ ∅
      map_one' := by
        have h : (1 : Ideal (𝓞 F)) ≠ ⊥ := by simp
        rw [charIdeal, if_neg h, UniqueFactorizationMonoid.normalizedFactors_one]
        simp
      map_mul' := charIdeal_mul F H G e χ ∅ }
  have hm : ∀ I, ‖m I‖ ≤ 1 := norm_charIdeal_le_one F H G e χ ∅
  have hs : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have he : artinL F H G e χ ∅ (n : ℂ) =
      eulerProd (fun v : FinPlace F ↦ m v.asIdeal) (n : ℝ) := by
    simpa [artinL, m] using (hasSum_eulerProd (K := F) m hm hs).tsum_eq
  rw [he]
  obtain ⟨hne, hb⟩ := abs_log_norm_eulerProd_le (K := F)
    (a := fun v : FinPlace F ↦ m v.asIdeal) (s := (n : ℝ)) (σ := 2)
    (fun v ↦ hm v.asIdeal) le_rfl (by exact_mod_cast hn)
  refine ⟨hne, ?_⟩
  have hp := norm_pos_iff.mpr hne
  have hlog : Real.log ‖eulerProd (fun v : FinPlace F ↦ m v.asIdeal) (n : ℝ)‖ ≤
      2 * (Module.finrank ℚ F : ℝ) := by
    simpa using (le_abs_self _).trans hb
  calc
    _ = Real.exp (Real.log ‖eulerProd (fun v : FinPlace F ↦ m v.asIdeal) (n : ℝ)‖) :=
      (Real.exp_log hp).symm
    _ ≤ Real.exp (2 * (Module.finrank ℚ F : ℝ)) := Real.exp_le_exp.mpr hlog
    _ = Real.exp 2 ^ Module.finrank ℚ F := by
      rw [show 2 * (Module.finrank ℚ F : ℝ) = Module.finrank ℚ F • (2 : ℝ) by simp [nsmul_eq_mul, mul_comm], Real.exp_nsmul]
    _ ≤ (9 : ℝ) ^ Module.finrank ℚ F := by
      apply pow_le_pow_left₀ (Real.exp_pos _).le _ _
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]

private theorem gamma_value_bound (n : ℕ) (hn : 2 ≤ n) :
    Complex.Gammaℂ (n : ℂ) ≠ 0 ∧
      ‖Complex.Gammaℂ (n : ℂ)‖ ≤ (n : ℝ) ^ n / 8 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
  have hgamma : Complex.Gamma ((k + 1 : ℕ) : ℂ) = (k.factorial : ℂ) := by
    simpa using Complex.Gamma_nat_eq_factorial k
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  have hp' : ((2 : ℂ) * (Real.pi : ℂ)) ≠ 0 := by
    exact_mod_cast hp.ne'
  rw [Complex.Gammaℂ_def, hgamma, Complex.cpow_neg, Complex.cpow_natCast]
  refine ⟨mul_ne_zero (mul_ne_zero (by norm_num) (inv_ne_zero (pow_ne_zero _ hp')))
    (by exact_mod_cast Nat.factorial_ne_zero k), ?_⟩
  rw [norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast,
    show ‖(2 : ℂ)‖ = 2 by norm_num, show ‖(2 : ℂ) * (Real.pi : ℂ)‖ = 2 * Real.pi by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]; norm_num]
  have hbase : (4 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have hpow : (16 : ℝ) ≤ (2 * Real.pi) ^ (k + 1) := by
    calc
      _ = (4 : ℝ) ^ (2 : ℕ) := by norm_num
      _ ≤ (4 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) hn
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hbase _
  have hfac : (k.factorial : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ (k + 1) := by
    exact_mod_cast (Nat.factorial_le (show k ≤ k + 1 by omega)).trans (Nat.factorial_le_pow (k + 1))
  have hi : ((2 * Real.pi) ^ (k + 1))⁻¹ ≤ (16 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) hpow
  calc
    _ ≤ 2 * (16 : ℝ)⁻¹ * (((k + 1 : ℕ) : ℝ) ^ (k + 1)) := by gcongr
    _ = _ := by ring

open Classical in
private theorem parity_trig (z : ℂ) (n : ℕ) (hz : z = (-1) ^ n) :
    ‖if z = 1 then Complex.cos ((Real.pi : ℂ) * (n : ℂ) / 2)
      else Complex.sin ((Real.pi : ℂ) * (n : ℂ) / 2)‖ = 1 := by
  classical
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hn : n = 2 * k := by omega
    have hz' : z = 1 := by rw [hz, hn, pow_mul]; norm_num
    rw [if_pos hz', hn]
    rw [show (Real.pi : ℂ) * ((2 * k : ℕ) : ℂ) / 2 = (k : ℂ) * (Real.pi : ℂ) by push_cast; ring]
    have hcos : Complex.cos ((k : ℂ) * (Real.pi : ℂ)) = (-1 : ℂ) ^ k := by
      exact_mod_cast Real.cos_nat_mul_pi k
    rw [hcos, norm_pow]; simp
  · have hn : n = 2 * k + 1 := by omega
    have hz' : z = -1 := by rw [hz, hn, pow_succ, pow_mul]; norm_num
    rw [if_neg (by rw [hz']; norm_num), hn]
    rw [show (Real.pi : ℂ) * ((2 * k + 1 : ℕ) : ℂ) / 2 =
        (Real.pi : ℂ) / 2 + (k : ℂ) * (Real.pi : ℂ) by push_cast; ring]
    have hsin : Complex.sin ((Real.pi : ℂ) / 2 + (k : ℂ) * (Real.pi : ℂ)) = (-1 : ℂ) ^ k := by
      have h := Real.sin_add_nat_mul_pi (Real.pi / 2) k
      rw [Real.sin_pi_div_two, mul_one] at h
      exact_mod_cast h
    rw [hsin, norm_pow]; simp

private theorem finite_factor_bound (χ : G →* ℂˣ) (n : ℕ) (hn : 2 ≤ n)
    (v : FinPlace F) :
    (1 - charAt F H G e χ v * (v.q : ℂ) ^ (-(1 - (n : ℂ)))) ≠ 0 ∧
      ‖1 - charAt F H G e χ v * (v.q : ℂ) ^ (-(1 - (n : ℂ)))‖ ≤ 2 * (v.q : ℝ) ^ n := by
  classical
  have hq : (1 : ℝ) < v.q := by exact_mod_cast v.one_lt_q
  have he : -(1 - (n : ℂ)) = ((n - 1 : ℕ) : ℂ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
  rw [he, Complex.cpow_natCast]
  have hpow : (1 : ℝ) < (v.q : ℝ) ^ (n - 1) := one_lt_pow₀ hq (by omega)
  have hle : (v.q : ℝ) ^ (n - 1) ≤ (v.q : ℝ) ^ n := pow_le_pow_right₀ hq.le (by omega)
  have hnorm := norm_charAt_le_one F H G e χ v
  refine ⟨?_, ?_⟩
  · unfold charAt
    split_ifs with hu
    · intro h
      have hh := congrArg (fun x : ℂ ↦ ‖x‖) (sub_eq_zero.mp h)
      simp only [norm_one, norm_mul, norm_coe_char, one_mul, norm_pow, Complex.norm_natCast] at hh
      linarith
    · simp
  · calc
      _ ≤ ‖(1 : ℂ)‖ + ‖charAt F H G e χ v * (v.q : ℂ) ^ (n - 1)‖ := norm_sub_le _ _
      _ ≤ 1 + (v.q : ℝ) ^ n := by
        rw [norm_one, norm_mul, norm_pow, Complex.norm_natCast]
        exact add_le_add_right ((mul_le_of_le_one_left (by positivity) hnorm).trans hle) 1
      _ ≤ _ := by
        have : (1 : ℝ) ≤ (v.q : ℝ) ^ n := hpow.le.trans hle
        linarith

theorem artinContinuation_value_bound
    (hF : ∀ v : InfinitePlace F, v.IsReal) (hdeg : Module.finrank F H = 2)
    (c : G) (hc : ∀ (φ : H →+* ℂ) (x : H), φ (e c x) = starRingEnd ℂ (φ x))
    (χ : G →* ℂˣ) (n : ℕ) (hn : 2 ≤ n) (hχ : (χ c : ℂ) = (-1) ^ n)
    (S : Finset (FinPlace F)) (f : ℂ → ℂ) (hf : IsArtinContinuation F H G e χ ↑S f) :
    f (1 - (n : ℂ)) ≠ 0 ∧
      ‖f (1 - (n : ℂ))‖ ≤ ((discr H).natAbs : ℝ) ^ n * ((n : ℝ) ^ n * 3) ^ Module.finrank ℚ F *
        ∏ v ∈ S, (2 * (v.q : ℝ) ^ n) := by
  classical
  obtain ⟨Q, W, L, hQ, hcond, hW, hL, hfe⟩ :=
    Imported.artin_quadratic_functional_equation F H G e hF hdeg c hc χ
  have hD : 0 < (discr H).natAbs := by
    exact Nat.pos_of_ne_zero (by simpa using discr_ne_zero H)
  have hDF : 0 < (discr F).natAbs := by
    exact Nat.pos_of_ne_zero (by simpa using discr_ne_zero F)
  have hQD : Q ≤ (discr H).natAbs := by
    split_ifs at hcond with htriv
    · rw [hcond]
      obtain ⟨a, ha⟩ := discr_dvd_discr F H
      have hh := congrArg Int.natAbs ha
      rw [Int.natAbs_mul] at hh
      rw [hh] at hD ⊢
      have ha0 : 0 < a.natAbs := by
        apply Nat.pos_of_ne_zero
        intro hz
        simp [hz] at hD
      exact Nat.le_mul_of_pos_right _ ha0
    · rw [← hcond]
      exact Nat.le_mul_of_pos_right _ hDF
  have hnre : 1 < (n : ℂ).re := by
    rw [Complex.natCast_re]
    exact_mod_cast (show 1 < n by omega)
  have hpoint : 1 - (n : ℂ) ∈ ({1} : Set ℂ)ᶜ := by
    simp only [mem_compl_iff, mem_singleton_iff]
    intro h
    have hh := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.natCast_re] at hh
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have heq := continuation_unique F H G e χ ↑S f _ hf
    (continuation_delete F H G e χ S L hL) hpoint
  change f (1 - (n : ℂ)) = L (1 - (n : ℂ)) *
    ∏ v ∈ S, (1 - charAt F H G e χ v * (v.q : ℂ) ^ (-(1 - (n : ℂ)))) at heq
  have hfe' := hfe (n : ℂ) hnre
  obtain ⟨hpos, hposB⟩ := artin_positive_value F H G e χ⁻¹ n hn
  obtain ⟨hgam, hgamB⟩ := gamma_value_bound n hn
  have htr := parity_trig (χ c : ℂ) n hχ
  have htrne : (if (χ c : ℂ) = 1 then Complex.cos ((Real.pi : ℂ) * (n : ℂ) / 2)
      else Complex.sin ((Real.pi : ℂ) * (n : ℂ) / 2)) ≠ 0 := by
    intro h
    rw [h, norm_zero] at htr
    norm_num at htr
  have hQne : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hWne : W ≠ 0 := by intro h; simp [h] at hW
  have hQbound : ‖(Q : ℂ) ^ ((n : ℂ) - 1 / 2)‖ ≤ ((discr H).natAbs : ℝ) ^ n := by
    rw [Complex.norm_natCast_cpow_of_pos hQ]
    calc
      _ ≤ (Q : ℝ) ^ (n : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ Q by omega))
        norm_num [Complex.div_re]
      _ = (Q : ℝ) ^ n := Real.rpow_natCast _ _
      _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hQD) _
  have hLB : ‖L (1 - (n : ℂ))‖ ≤ ((discr H).natAbs : ℝ) ^ n *
      ((n : ℝ) ^ n * 3) ^ Module.finrank ℚ F := by
    rw [hfe', norm_mul, norm_mul, norm_mul, hW, one_mul, norm_pow, norm_mul, htr, mul_one]
    calc
      _ ≤ (((discr H).natAbs : ℝ) ^ n * ((n : ℝ) ^ n / 8) ^ Module.finrank ℚ F) *
          (9 : ℝ) ^ Module.finrank ℚ F := by gcongr
      _ = ((discr H).natAbs : ℝ) ^ n * (((n : ℝ) ^ n / 8) * 9) ^ Module.finrank ℚ F := by
        rw [mul_pow]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply pow_le_pow_left₀ (by positivity) _ _
        nlinarith [pow_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) n]
  rw [heq]
  refine ⟨mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun v _ ↦ (finite_factor_bound F H G e χ n hn v).1), ?_⟩
  · rw [hfe']
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hWne (Complex.cpow_ne_zero_iff.mpr (Or.inl hQne)))
      (pow_ne_zero _ (mul_ne_zero hgam htrne))) hpos
  · rw [norm_mul, norm_prod]
    exact mul_le_mul hLB (Finset.prod_le_prod₀ (fun v _ ↦ norm_nonneg _)
      (fun v _ ↦ (finite_factor_bound F H G e χ n hn v).2))
      (Finset.prod_nonneg fun v _ ↦ norm_nonneg _) (by positivity)

end RealQuadraticHecke.RelSha
