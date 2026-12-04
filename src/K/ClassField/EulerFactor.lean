import K.ClassField.RayClass

/-!
# Removing finitely many Euler factors

For a finite-order Hecke character `χ` and a nonzero prime `P` of `K`, `removePrime χ P` is the
same character on the modulus `conductor · P`. Its L-function is
`(1 - χ(P) N(P)^{-s}) L(s, χ)` (`removePrime_LFunction`), so the two have the same zeros in
`re s > 0`. Consequently two characters that agree on the ideals prime to some nonzero ideal have
the same zeros in `re s > 0`, `s ≠ 1` (`LFunction_eq_zero_iff_of_coeff_eq`).
-/

noncomputable section

open NumberField Filter Topology

universe u

namespace RealQuadraticHecke.ClassField

open FiniteOrderHeckeCharacter

variable {K : Type u} [Field K] [NumberField K]

/-! ### The L-function depends only on the values -/

lemma isPrincipal_iff_coeff (ψ : FiniteOrderHeckeCharacter K) :
    ψ.IsPrincipal ↔ ∀ I : Ideal (𝓞 K), I ≠ ⊥ → ψ.coeff I ≠ 0 → ψ.coeff I = 1 := by
  refine ⟨fun h I hI hne ↦ h I hI ?_, fun h I hI hc ↦ h I hI (coeff_ne_zero ψ hI hc)⟩
  by_contra hc
  exact hne ((ψ.coeff_eq_zero_iff I).mpr (Or.inr hc))

lemma LFunction_eq_of_coeff_eq {χ₁ χ₂ : FiniteOrderHeckeCharacter K}
    (h : χ₁.coeff = χ₂.coeff) : χ₁.LFunction = χ₂.LFunction := by
  have hp : χ₁.IsPrincipal ↔ χ₂.IsPrincipal := by
    rw [isPrincipal_iff_coeff, isPrincipal_iff_coeff, h]
  have hc : χ₁.coeffSeq = χ₂.coeffSeq := by
    funext n
    unfold coeffSeq
    rw [h]
  have hd : χ₁.dirichletSeries = χ₂.dirichletSeries := by
    funext s
    simp only [dirichletSeries, hc]
  have hL : χ₁.IsLFunction = χ₂.IsLFunction := by
    funext L
    simp only [IsLFunction, hd, hp]
  unfold FiniteOrderHeckeCharacter.LFunction
  rw [hL]

/-! ### Summability -/

lemma norm_coeff_le_one (ψ : FiniteOrderHeckeCharacter K) (I : Ideal (𝓞 K)) :
    ‖ψ.coeff I‖ ≤ 1 := by
  by_cases h : I ≠ ⊥ ∧ IsCoprime I ψ.conductor
  · obtain ⟨n, hn, hpow⟩ := ψ.finite_order
    exact (Complex.norm_eq_one_of_pow_eq_one (hpow I h.1 h.2) hn.ne').le
  · have h0 : ψ.coeff I = 0 := (ψ.coeff_eq_zero_iff I).mpr (by tauto)
    simp [h0]

lemma coeffSeq_eq_sum (ψ : FiniteOrderHeckeCharacter K) (n : ℕ) :
    ψ.coeffSeq n = ∑ I ∈ (Ideal.finite_setOfPred_absNorm_eq n).toFinset, ψ.coeff I := by
  rw [coeffSeq, finsum_mem_eq_finite_toFinset_sum _ (Ideal.finite_setOfPred_absNorm_eq n)]

lemma norm_coeffSeq_le (ψ : FiniteOrderHeckeCharacter K) (n : ℕ) :
    ‖ψ.coeffSeq n‖ ≤ ‖((Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℕ) : ℂ)‖ := by
  rw [coeffSeq_eq_sum, Complex.norm_natCast]
  have hfin := Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n
  have hcard : Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} = hfin.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card _ hfin, ← Nat.card_coe_set_eq]
    rfl
  rw [hcard]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ I ∈ (Ideal.finite_setOfPred_absNorm_eq n).toFinset, ‖ψ.coeff I‖
      ≤ ∑ _I ∈ (Ideal.finite_setOfPred_absNorm_eq n).toFinset, (1 : ℝ) :=
        Finset.sum_le_sum fun I _ ↦ norm_coeff_le_one ψ I
    _ = _ := by simp

lemma lseriesSummable_card_absNorm {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ ((Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℕ) : ℂ)) s := by
  have hev := ((tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne
    (Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K))).and (Ioc_mem_nhdsGT hs)
  obtain ⟨t, h, -, k⟩ := hev.exists
  have hsum : LSeriesSummable
      (fun n ↦ ((Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℕ) : ℂ)) (t : ℂ) := by
    by_contra hns
    apply h
    simp only [dedekindZeta, LSeries]
    rw [tsum_eq_zero_of_not_summable hns, mul_zero]
  exact hsum.of_re_le_re (by simpa using k)

lemma lseriesSummable_coeffSeq (ψ : FiniteOrderHeckeCharacter K) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable ψ.coeffSeq s :=
  Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ LSeries.norm_term_le s (norm_coeffSeq_le ψ n)) (lseriesSummable_card_absNorm hs).norm)

/-! ### Dilation of a Dirichlet series -/

/-- The coefficients `n ↦ c(n / q)` supported on the multiples of `q`. -/
def dilate (c : ℕ → ℂ) (q : ℕ) (n : ℕ) : ℂ := if q ∣ n then c (n / q) else 0

lemma term_dilate_mul (c : ℕ → ℂ) {q : ℕ} (hq : 0 < q) (s : ℂ) (m : ℕ) :
    LSeries.term (dilate c q) s (q * m) = (q : ℂ) ^ (-s) * LSeries.term c s m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hqm : q * m ≠ 0 := (Nat.mul_pos hq hm).ne'
  rw [LSeries.term_of_ne_zero hqm, LSeries.term_of_ne_zero hm.ne', dilate,
    if_pos (dvd_mul_right q m), Nat.mul_div_cancel_left m hq, Nat.cast_mul,
    Complex.natCast_mul_natCast_cpow, Complex.cpow_neg]
  ring

lemma support_term_dilate_subset (c : ℕ → ℂ) (q : ℕ) (s : ℂ) :
    Function.support (LSeries.term (dilate c q) s) ⊆ Set.range (q * ·) := by
  intro n hn
  by_contra hr
  apply hn
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have hnd : ¬ q ∣ n := fun ⟨m, hm⟩ ↦ hr ⟨m, hm.symm⟩
  rw [LSeries.term_of_ne_zero hn0, dilate, if_neg hnd, zero_div]

lemma lseriesSummable_dilate {c : ℕ → ℂ} {q : ℕ} (hq : 0 < q) {s : ℂ}
    (hc : LSeriesSummable c s) : LSeriesSummable (dilate c q) s := by
  have hinj : Function.Injective (q * · : ℕ → ℕ) := fun a b h ↦ Nat.eq_of_mul_eq_mul_left hq h
  refine (hinj.summable_iff (fun n hn ↦ ?_)).mp ?_
  · by_contra hne
    exact hn (support_term_dilate_subset c q s hne)
  · have : (LSeries.term (dilate c q) s ∘ (q * ·)) =
        fun m ↦ (q : ℂ) ^ (-s) * LSeries.term c s m := funext (term_dilate_mul c hq s)
    rw [this]
    exact hc.mul_left _

lemma LSeries_dilate (c : ℕ → ℂ) {q : ℕ} (hq : 0 < q) (s : ℂ) :
    LSeries (dilate c q) s = (q : ℂ) ^ (-s) * LSeries c s := by
  have hinj : Function.Injective (q * · : ℕ → ℕ) := fun a b h ↦ Nat.eq_of_mul_eq_mul_left hq h
  rw [LSeries, ← hinj.tsum_eq (support_term_dilate_subset c q s), LSeries, ← tsum_mul_left]
  exact tsum_congr (term_dilate_mul c hq s)

/-! ### Removing one prime -/

/-- `χ` on the modulus `conductor · P`: the ideals divisible by `P` are given the value `0`. -/
def removePrime (χ : FiniteOrderHeckeCharacter K) (P : Ideal (𝓞 K)) (hP : P ≠ ⊥) :
    FiniteOrderHeckeCharacter K where
  conductor := χ.conductor * P
  conductor_ne_bot := mul_ne_zero χ.conductor_ne_bot hP
  infiniteConductor := χ.infiniteConductor
  infiniteConductor_isReal := χ.infiniteConductor_isReal
  coeff I := if IsCoprime I P then χ.coeff I else 0
  coeff_top := by rw [if_pos (isCoprime_top_left P), χ.coeff_top]
  coeff_mul I J := by
    by_cases hI : IsCoprime I P
    · by_cases hJ : IsCoprime J P
      · rw [if_pos (hI.mul_left hJ), if_pos hI, if_pos hJ, χ.coeff_mul]
      · rw [if_neg (fun h ↦ hJ (IsCoprime.mul_left_iff.mp h).2), if_neg hJ, mul_zero]
    · rw [if_neg (fun h ↦ hI (IsCoprime.mul_left_iff.mp h).1), if_neg hI, zero_mul]
  coeff_eq_zero_iff I := by
    rw [IsCoprime.mul_right_iff]
    by_cases hI : IsCoprime I P
    · rw [if_pos hI, χ.coeff_eq_zero_iff]
      tauto
    · rw [if_neg hI]
      simp only [true_iff]
      exact Or.inr (fun h ↦ hI h.2)
  principal_trivial a ha hmod hpos := by
    have h1 : a - 1 ∈ χ.conductor := Ideal.mul_le_left hmod
    have h2 : a - 1 ∈ P := Ideal.mul_le_right hmod
    rw [if_pos (isCoprime_span_of_sub_one_mem h2), χ.principal_trivial a ha h1 hpos]
  finite_order := by
    obtain ⟨n, hn, hpow⟩ := χ.finite_order
    refine ⟨n, hn, fun I hI hc ↦ ?_⟩
    rw [IsCoprime.mul_right_iff] at hc
    rw [if_pos hc.2]
    exact hpow I hI hc.1

lemma removePrime_coeff (χ : FiniteOrderHeckeCharacter K) {P : Ideal (𝓞 K)} (hP : P ≠ ⊥)
    (I : Ideal (𝓞 K)) :
    (removePrime χ P hP).coeff I = if IsCoprime I P then χ.coeff I else 0 := rfl

lemma isCoprime_iff_not_dvd {P I : Ideal (𝓞 K)} (hP : P.IsMaximal) :
    IsCoprime I P ↔ ¬ P ∣ I := by
  rw [Ideal.dvd_iff_le, Ideal.isCoprime_iff_sup_eq]
  constructor
  · intro h hle
    exact hP.ne_top (top_unique (h ▸ sup_le hle le_rfl))
  · intro h
    by_contra hne
    exact h (le_sup_left.trans ((hP.eq_of_le hne le_sup_right).symm.le))

/-- The coefficient identity `a_χ(n) = a_{χ_P}(n) + χ(P) a_χ(n / N P)`. -/
lemma coeffSeq_eq_removePrime_add (χ : FiniteOrderHeckeCharacter K) {P : Ideal (𝓞 K)}
    (hPm : P.IsMaximal) (hP : P ≠ ⊥) (n : ℕ) :
    χ.coeffSeq n = (removePrime χ P hP).coeffSeq n +
      χ.coeff P * dilate χ.coeffSeq (Ideal.absNorm P) n := by
  classical
  have hq : 0 < Ideal.absNorm P := absNorm_pos_of_ne_bot hP
  set F := (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset with hF
  rw [coeffSeq_eq_sum, coeffSeq_eq_sum, ← hF]
  have hsplit : ∑ I ∈ F, χ.coeff I =
      ∑ I ∈ F, (removePrime χ P hP).coeff I + ∑ I ∈ F.filter (P ∣ ·), χ.coeff I := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [removePrime_coeff]
    by_cases h : P ∣ I
    · rw [if_neg ((isCoprime_iff_not_dvd hPm).not.mpr (not_not.mpr h)), if_pos h, zero_add]
    · rw [if_pos ((isCoprime_iff_not_dvd hPm).mpr h), if_neg h, add_zero]
  rw [hsplit]
  congr 1
  unfold dilate
  by_cases hdvd : Ideal.absNorm P ∣ n
  · rw [if_pos hdvd, coeffSeq_eq_sum, Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun J _ ↦ P * J) (fun J hJ ↦ ?_) (fun J₁ _ J₂ _ h ↦ ?_)
      (fun I hI ↦ ?_) (fun J _ ↦ by rw [χ.coeff_mul])
    · rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hJ
      rw [Finset.mem_filter, hF, Set.Finite.mem_toFinset, Set.mem_setOf_eq, map_mul, hJ]
      exact ⟨Nat.mul_div_cancel' hdvd, dvd_mul_right P J⟩
    · exact mul_left_cancel₀ (show P ≠ 0 from hP) h
    · rw [Finset.mem_filter, hF, Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hI
      obtain ⟨hIn, J, rfl⟩ := hI
      refine ⟨J, ?_, rfl⟩
      rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq]
      rw [map_mul] at hIn
      rw [← hIn, Nat.mul_div_cancel_left _ hq]
  · rw [if_neg hdvd, mul_zero]
    refine Finset.sum_eq_zero fun I hI ↦ ?_
    rw [Finset.mem_filter, hF, Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hI
    obtain ⟨hIn, J, rfl⟩ := hI
    rw [map_mul] at hIn
    exact absurd ⟨_, hIn.symm⟩ hdvd

lemma dirichletSeries_removePrime (χ : FiniteOrderHeckeCharacter K) {P : Ideal (𝓞 K)}
    (hPm : P.IsMaximal) (hP : P ≠ ⊥) {s : ℂ} (hs : 1 < s.re) :
    (removePrime χ P hP).dirichletSeries s =
      (1 - χ.coeff P * (Ideal.absNorm P : ℂ) ^ (-s)) * χ.dirichletSeries s := by
  have hq : 0 < Ideal.absNorm P := absNorm_pos_of_ne_bot hP
  have h1 := lseriesSummable_coeffSeq χ hs
  have h2 := lseriesSummable_coeffSeq (removePrime χ P hP) hs
  have h3 : LSeriesSummable (χ.coeff P • dilate χ.coeffSeq (Ideal.absNorm P)) s :=
    (lseriesSummable_dilate hq h1).smul _
  have hfun : χ.coeffSeq = (removePrime χ P hP).coeffSeq +
      χ.coeff P • dilate χ.coeffSeq (Ideal.absNorm P) := by
    funext n
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact coeffSeq_eq_removePrime_add χ hPm hP n
  have hL : χ.dirichletSeries s = (removePrime χ P hP).dirichletSeries s +
      χ.coeff P * ((Ideal.absNorm P : ℂ) ^ (-s) * χ.dirichletSeries s) := by
    simp only [dirichletSeries]
    conv_lhs => rw [hfun]
    rw [LSeries_add h2 h3, LSeries_smul, LSeries_dilate _ hq]
  linear_combination (-1 : ℂ) * hL

lemma isPrincipal_of_removePrime {χ : FiniteOrderHeckeCharacter K} {P : Ideal (𝓞 K)}
    (hP : P ≠ ⊥) (h : χ.IsPrincipal) : (removePrime χ P hP).IsPrincipal := by
  intro I hI hc
  have hc' : IsCoprime I χ.conductor ∧ IsCoprime I P := IsCoprime.mul_right_iff.mp hc
  rw [removePrime_coeff, if_pos hc'.2]
  exact h I hI hc'.1

lemma removePrime_LFunction (χ : FiniteOrderHeckeCharacter K) {P : Ideal (𝓞 K)}
    (hPm : P.IsMaximal) (hP : P ≠ ⊥) {s : ℂ} (hs : s ≠ 1) :
    (removePrime χ P hP).LFunction s =
      (1 - χ.coeff P * (Ideal.absNorm P : ℂ) ^ (-s)) * χ.LFunction s := by
  have hχ : χ.IsLFunction χ.LFunction :=
    isLFunction_LFunction (Imported.heckeLFunction_exists χ)
  have hχ' : (removePrime χ P hP).IsLFunction (removePrime χ P hP).LFunction :=
    isLFunction_LFunction (Imported.heckeLFunction_exists _)
  have hq : (Ideal.absNorm P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (absNorm_pos_of_ne_bot hP).ne'
  have hdiff : ∀ z : ℂ, DifferentiableAt ℂ
      (fun s : ℂ ↦ 1 - χ.coeff P * (Ideal.absNorm P : ℂ) ^ (-s)) z := fun z ↦
    (differentiableAt_const _).sub ((differentiableAt_const _).mul
      ((differentiableAt_id.neg).const_cpow (Or.inl hq)))
  have hL : (removePrime χ P hP).IsLFunction
      (fun s ↦ (1 - χ.coeff P * (Ideal.absNorm P : ℂ) ^ (-s)) * χ.LFunction s) := by
    refine ⟨fun s hs ↦ ?_, fun s hs ↦ (hdiff s).mul (hχ.2.1 s hs), fun hnp ↦ ?_⟩
    · dsimp only
      rw [hχ.1 s hs, dirichletSeries_removePrime χ hPm hP hs]
    · have hnp' : ¬χ.IsPrincipal := fun h ↦ hnp (isPrincipal_of_removePrime hP h)
      exact (hdiff 1).mul (hχ.2.2 hnp')
  exact hχ'.eqOn_compl hL hs

lemma one_sub_mul_cpow_ne_zero (χ : FiniteOrderHeckeCharacter K) {P : Ideal (𝓞 K)}
    (hPm : P.IsMaximal) (hP : P ≠ ⊥) {s : ℂ} (hs : 0 < s.re) :
    1 - χ.coeff P * (Ideal.absNorm P : ℂ) ^ (-s) ≠ 0 := by
  have hq0 : Ideal.absNorm P ≠ 0 := fun h ↦ hP (Ideal.absNorm_eq_zero_iff.mp h)
  have hq1' : Ideal.absNorm P ≠ 1 := fun h ↦ hPm.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  have hq1 : 1 < Ideal.absNorm P := by omega
  intro h0
  have h1 : χ.coeff P * (Ideal.absNorm P : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h0).symm
  have hn := congrArg norm h1
  rw [norm_mul, norm_one] at hn
  have hle : ‖χ.coeff P‖ ≤ 1 := norm_coeff_le_one χ P
  have hcpow : ‖(Ideal.absNorm P : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hq1) (by linarith)
  have : ‖χ.coeff P‖ * ‖(Ideal.absNorm P : ℂ) ^ (-s)‖ < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hle) hcpow
  linarith

lemma removePrime_LFunction_eq_zero_iff (χ : FiniteOrderHeckeCharacter K) {P : Ideal (𝓞 K)}
    (hPm : P.IsMaximal) (hP : P ≠ ⊥) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    (removePrime χ P hP).LFunction s = 0 ↔ χ.LFunction s = 0 := by
  rw [removePrime_LFunction χ hPm hP hs1, mul_eq_zero, or_iff_right
    (one_sub_mul_cpow_ne_zero χ hPm hP hs)]

/-! ### Removing finitely many primes -/

lemma exists_removePrimes (χ : FiniteOrderHeckeCharacter K) (T : Finset (Ideal (𝓞 K)))
    (hT : ∀ P ∈ T, P.IsMaximal ∧ P ≠ ⊥) :
    ∃ χ' : FiniteOrderHeckeCharacter K,
      (∀ I, χ'.coeff I = if ∀ P ∈ T, IsCoprime I P then χ.coeff I else 0) ∧
      ∀ s : ℂ, 0 < s.re → s ≠ 1 → (χ'.LFunction s = 0 ↔ χ.LFunction s = 0) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨χ, fun I ↦ by simp, fun _ _ _ ↦ Iff.rfl⟩
  | insert P T hPT ih =>
    obtain ⟨χ₀, hcoeff, hzero⟩ := ih (fun Q hQ ↦ hT Q (Finset.mem_insert_of_mem hQ))
    obtain ⟨hPm, hP⟩ := hT P (Finset.mem_insert_self P T)
    refine ⟨removePrime χ₀ P hP, fun I ↦ ?_, fun s hs hs1 ↦
      (removePrime_LFunction_eq_zero_iff χ₀ hPm hP hs hs1).trans (hzero s hs hs1)⟩
    rw [removePrime_coeff, hcoeff]
    simp only [Finset.mem_insert, forall_eq_or_imp]
    by_cases h1 : IsCoprime I P <;> by_cases h2 : ∀ Q ∈ T, IsCoprime I Q <;> simp [h1, h2]

/-- Two finite-order Hecke characters that agree on the ideals prime to a nonzero ideal `𝔫` have
the same zeros in `re s > 0`, `s ≠ 1`. -/
theorem LFunction_eq_zero_iff_of_coeff_eq {χ₁ χ₂ : FiniteOrderHeckeCharacter K}
    {𝔫 : Ideal (𝓞 K)} (h𝔫 : 𝔫 ≠ ⊥) (h : ∀ I, IsCoprime I 𝔫 → χ₁.coeff I = χ₂.coeff I)
    {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    χ₁.LFunction s = 0 ↔ χ₂.LFunction s = 0 := by
  classical
  let T : Finset (Ideal (𝓞 K)) :=
    (Ideal.finite_factors (show 𝔫 ≠ 0 from h𝔫)).toFinset.image
      (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) ↦ v.asIdeal)
  have hT : ∀ P ∈ T, P.IsMaximal ∧ P ≠ ⊥ := by
    intro P hP
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hP
    exact ⟨v.isMaximal, v.ne_bot⟩
  have hcop : ∀ I, (∀ P ∈ T, IsCoprime I P) ↔ IsCoprime I 𝔫 := by
    intro I
    constructor
    · intro hI
      rw [Ideal.isCoprime_iff_sup_eq]
      by_contra hne
      obtain ⟨P, hPmax, hP⟩ := Ideal.exists_le_maximal _ hne
      have hPT : P ∈ T := Finset.mem_image.mpr
        ⟨⟨P, hPmax.isPrime, ne_bot_of_le_ne_bot h𝔫 (le_sup_right.trans hP)⟩,
          (Set.Finite.mem_toFinset _).mpr (Ideal.dvd_iff_le.mpr (le_sup_right.trans hP)), rfl⟩
      have h1 := Ideal.isCoprime_iff_sup_eq.mp (hI P hPT)
      have h2 : I ⊔ P ≤ P := sup_le (le_sup_left.trans hP) le_rfl
      rw [h1] at h2
      exact hPmax.ne_top (top_unique h2)
    · intro hI P hP
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hP
      have hv' : v ∈ {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) | v.asIdeal ∣ 𝔫} :=
        (Set.Finite.mem_toFinset _).mp hv
      exact isCoprime_of_le_right hI (Ideal.le_of_dvd hv')
  obtain ⟨χ₁', h₁c, h₁z⟩ := exists_removePrimes χ₁ T hT
  obtain ⟨χ₂', h₂c, h₂z⟩ := exists_removePrimes χ₂ T hT
  have hc : χ₁'.coeff = χ₂'.coeff := by
    funext I
    rw [h₁c, h₂c]
    by_cases hI : ∀ P ∈ T, IsCoprime I P
    · rw [if_pos hI, if_pos hI, h I ((hcop I).mp hI)]
    · rw [if_neg hI, if_neg hI]
  rw [← h₁z s hs hs1, ← h₂z s hs hs1, LFunction_eq_of_coeff_eq hc]

end RealQuadraticHecke.ClassField
