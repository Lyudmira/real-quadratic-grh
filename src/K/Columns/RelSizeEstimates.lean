import New.Columns.SizeEstimates
import K.Columns.RelColumnDefs

/-!
# Size bookkeeping for the columns (port of compact `New/Columns/SizeEstimates.lean`)

For the relative datum `KData`:
* `nonsplitPrimes`, `primeSum_eq_sum_localAsk` (compact names). The packet weight is
  `Λ(ν)(1 − χ_K(ν))` (`KParams.w₁_eq_lambdaClass`), and the partner of `σ` under `p^e` is
  `T(p^e) σ` in both the prime sum and the local ask;
* `diagramWeight_le_by_index`, `norm_map_star_piG_sq`, `jetSize_le_add` (compact names);
* the class number bound `card_stdClasses_le_exp_mul_log`: compact uses the integer `N₁ d` of the
  different of `K(ζ_{N₁})`; here the absolute norm of the different, `|disc E| = rd(E)^{2f}`, lies in
  it, and the bound is `exp(Q⁴(1 + log G))` (compact `exp(x²⁹(1 + log G))`): `f ≤ e^c Q`;
* `allowedLoss`, `sum_allowedLoss_mul_log_le`: the loss carries the factor `m` at the active
  exceptional primes only (readable (6.15)), whose weight `∑ log p/p ≤ x^{−49}` is the datum field
  `KData.aux_bad` (readable (6.10)); compact counts its short primes `p ≡ ±1 mod m` directly.
-/

noncomputable section

open Nat ArithmeticFunction Finset NeZero NumberField Real Space Subgroup

namespace RealQuadraticHecke

namespace KData

attribute [-simp] posPart_of_nonneg posPart_of_nonpos

variable {P : KParams} (D : KData P) (σ : ℂ ≃+* ℂ) {n : Type} [Fintype n] {K : Subgroup (Gf D.E n)}

/-- The period scale `Ω = e^ℓ 2π/rd(E)` lies in `[exp(−(2c + log Q)), 1]` (compact:
`[x^{−13}, 1]`). -/
lemma bigOmega_mem : D.bigOmega ∈ Set.Icc (exp (-(2 * P.c + D.logQ))) 1 := by
  have hℓ : |P.ℓ| ≤ P.c := P.c_ge.2.2.2.2.2
  rw [abs_le] at hℓ
  have hrd := D.rootDisc_mem
  have hrd0 := D.rootDisc_pos
  have hpi : 2 * π ≤ 7 := by linarith [Real.pi_lt_d2]
  have hpi1 : 1 ≤ 2 * π := by linarith [Real.two_le_pi]
  obtain ⟨s1, s2, -, -, -⟩ := D.scale
  have hc := P.c_ge.1
  have hX : P.c + 2 ≤ 10 * D.logX := by nlinarith [D.scale_pos.1]
  unfold bigOmega
  rw [exp_logRootDisc]
  constructor
  · calc exp (-(2 * P.c + D.logQ)) = exp (-P.c) * (1 / exp (P.c + D.logQ)) := by
          rw [one_div, ← exp_neg, ← exp_add]; ring_nf
      _ ≤ exp P.ℓ * (2 * π / D.rootDisc) := by
          apply mul_le_mul (exp_le_exp.2 (by linarith)) _ (by positivity) (exp_pos _).le
          calc 1 / exp (P.c + D.logQ) ≤ 1 / D.rootDisc :=
                one_div_le_one_div_of_le hrd0 hrd.2
            _ ≤ 2 * π / D.rootDisc := div_le_div_of_nonneg_right hpi1 hrd0.le
  · calc exp P.ℓ * (2 * π / D.rootDisc) ≤ exp P.c * (7 / exp (10 * D.logX)) := by
          apply mul_le_mul (exp_le_exp.2 hℓ.2) _ (by positivity) (exp_pos _).le
          exact div_le_div₀ (by norm_num) hpi (exp_pos _) hrd.1
      _ = 7 * exp (P.c - 10 * D.logX) := by rw [exp_sub]; ring
      _ ≤ 7 * exp (-2) := by gcongr; linarith
      _ ≤ 1 := by
          have : exp 2 ≥ 7 := by
            have h1 := Real.exp_one_gt_d9
            have h2 : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
            nlinarith
          rw [exp_neg]; rw [← div_eq_mul_inv, div_le_one (exp_pos _)]; linarith

instance {u : Bool} : D.HasLogBound u D.bigOmega (ite u 0 (-(2 * P.c + D.logQ))) :=
  ⟨by
    obtain ⟨h1, h2⟩ := D.bigOmega_mem
    have h0 : 0 < D.bigOmega := lt_of_lt_of_le (exp_pos _) h1
    cases u
    · simpa using h1
    · simpa [abs_of_pos h0] using h2⟩

/-- The set of primes `p < x₁` with `(p|d) ≠ 1` (compact `Data.nonsplitPrimes`). -/
abbrev nonsplitPrimes := {p ∈ range ⌈D.x₁⌉₊ | Nat.Prime p ∧ chiK P.d p ≠ 1}

/-- The prime sum in the form of compact `Data.primeSum`: weight `Λ(ν)(1 − χ_K(ν))`. -/
lemma primeSum_eq_lambdaClass (y : ℝ) (σ : D.Γ) : D.primeSum y σ = ∑ ν ∈ Finset.Icc 1 D.a,
    lambdaClass P.d 1 ν * (y / ν - D.nominalWeight (D.partner ν σ))⁺ := by
  simp only [primeSum, P.w₁_eq_lambdaClass, posPart_def, partner]

/-- For `y ≤ a`, a place `σ` and `U ≥ ⌈x₁⌉`, `Ask(y, σ) = ∑ 2 ask_p(y, σ) log p` over the primes
`p < U` (compact `Data.primeSum_eq_sum_localAsk`). -/
lemma primeSum_eq_sum_localAsk {U} (hU : ⌈D.x₁⌉₊ ≤ U) {y} (σ : D.Γ) (hy : y ≤ ↑D.a) :
    D.primeSum y σ = ∑ p ∈ range U with p.Prime, 2 * D.localAsk p y σ * .log p := by
  rw [primeSum_eq_lambdaClass]
  simp [lambdaClass, Unique.eq_default, ← sum_subtype_eq_sum_filter, localAsk, posPart_def]
  set G := fun _ ↦ _
  have h0 : ∀ ν ∉ range ⌈D.x₁⌉₊, G ν = 0 := by
    simp [G]; grw [← (nominalWeight_mem_Icc ..).1]; bound
  convert tsum_eq_tsum_primes_of_support_subset_prime_powers (summable_of_ne_finset_zero h0) (by
    simp_all [G, vonMangoldt]) <;> rw [tsum_eq_sum]
  grind [(D.nat_le_of_hasLogBound : ⌈D.x₁⌉₊ ≤ D.a), vonMangoldt.map_zero]; congr with ⟨p, hp⟩
  erw [mul_right_comm, ← mul_assoc, ← tsum_mul_left, ← succ_injective.tsum_eq (by aesop)]
  obtain ⟨rfl, _⟩ | ⟨_, ⟨⟩⟩ := @chiK_cases P.d p ⟨hp⟩ _ <;> simp_all [G, neg_one_pow_eq_ite,
    vonMangoldt_apply_pow, vonMangoldt_apply_prime]
  · congr 1; funext c; ring
  · congr 1; funext c
    rcases Nat.even_or_odd (c + 1) with hc | hc
    · have hc' : ¬Odd (c + 1) := Nat.not_odd_iff_even.2 hc
      simp only [hc, hc', if_true, if_false]; ring
    · have hc' : ¬Even (c + 1) := Nat.not_even_iff_odd.2 hc
      simp only [hc, hc', if_true, if_false]; ring
  simp +contextual (disch := grind [le_self_pow₀, Primes]) [h0]

/-- For `j < m`, row `i` of the weight on `X_{j+1}` at `τ` has length at most `h₂²` plus `κ_τ(1) +
b₁ + b₂` if `i = 0`, `w_0(τ)` if `0 < i < k` (compact `Data.diagramWeight_le_by_index`). -/
lemma diagramWeight_le_by_index {j} (hj : j < D.m) (τ : D.Φ) (i : ℕ) :
    diagramWeight (rankAt (D.X (j + 1))) D.κΦ (τ, i) ≤ ite (i = 0)
    (D.κΦ τ 1) (ite (i < D.k) (D.w 0 (D.placeEquiv τ)) 0) + (ite (i = 0) (D.b₁ + D.b₂) 0 +
      D.h₂ ^ 2) := by
  grw [diagramWeight_apply, rankAt, card_X, n_mono _ hj]
  rw [show D.κΦ τ = fun h ↦ D.κ (D.placeEquiv τ) h from rfl]
  grw [(ite_self _).ge.trans (κ_le ..)]
  simp [tsub_mul]
  grind [(D.nat_le_of_hasLogBound : (D.n D.m + 2) * D.h ≤ D.h₂ ^ 2)]

lemma norm_map_star_piG_sq : ‖σ (star (D.piG : QuadField P.d).1)‖ ^ 2 = D.gProd := by
  simpa [-RingHom.coe_comp, gProd, sq] using!
    congr(‖σ.toRingHom.comp (star (QuadField P.d).val.1) $D.norm_piG‖)

/-- For `l ≤ r + e`, `st(l) ≤ st(r) + e (log(r + e + 1) − log(Ω/g))` (compact
`Data.jetSize_le_add`). -/
lemma jetSize_le_add {l r e : ℕ} (h : l ≤ r + e) :
    D.jetSize l ≤ D.jetSize r + (Real.log (↑(r + e) + 1) - (D.bigOmega / D.gProd).log) * e := by
  grw [jetSize, jetSize, factorial_le h, ← factorial_mul_ascFactorial,
    (ascFactorial_le_pow_add ..).trans (by grw [le_succ (_ + _)])]
  simp (disch := positivity) [log_mul]; rify at h
  nlinarith [(D.bigOmega / D.gProd).log_inv ▸ log_nonneg D.le_of_hasLogBound]

/-- The divisor `M` of `γ` of size `≤ C_rd N` (field `KHost.γ_dvd_le`). -/
def γNat : ℕ := D.host.γ_dvd_le.choose

lemma γNat_pos : 0 < D.γNat := D.host.γ_dvd_le.choose_spec.1

lemma γNat_le : (D.γNat : ℝ) ≤ P.Crd * D.N₁ := D.host.γ_dvd_le.choose_spec.2.1

lemma γ_dvd_γNat : D.host.γ ∣ (D.γNat : 𝓞 D.E) := D.host.γ_dvd_le.choose_spec.2.2

/-- An integer of the absolute different, `M d` with `γ ∣ M`, of size `≤ C_rd N d` (compact:
`N₁ d`, `Parameters.cycloConductor_mem_different`). -/
def diffNat : ℕ := D.γNat * P.d

instance : NeZero D.diffNat := ⟨Nat.mul_ne_zero D.γNat_pos.ne' P.d_prime.ne_zero⟩

lemma diffNat_mem : (D.diffNat : 𝓞 D.E) ∈ differentIdeal ℤ (𝓞 D.E) := by
  obtain ⟨k, hk⟩ := D.γ_dvd_γNat
  rw [D.host.different_eq_span_γ_mul, Ideal.mem_span_singleton]
  refine ⟨k * -D.host.sqrtNegDInE, ?_⟩
  have hs := D.host.sqrtNegDInE_mul_self
  rw [diffNat, Nat.cast_mul, hk]
  linear_combination (D.host.γ * k) * hs

/-- `log (M d) ≤ 2c + log Q`. -/
lemma log_diffNat_le : Real.log D.diffNat ≤ 2 * P.c + D.logQ := by
  have hc := P.c_ge
  have hd : (P.d : ℝ) ≤ exp P.c := hc.2.2.2.1.trans (by linarith [add_one_le_exp P.c])
  have hCrd : P.Crd ≤ exp P.c := P.Crd_le_c.trans (by linarith [add_one_le_exp P.c])
  have h0 : (0 : ℝ) < D.diffNat := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hle : (D.diffNat : ℝ) ≤ exp (2 * P.c + D.logQ) := by
    rw [diffNat, Nat.cast_mul]
    calc (D.γNat : ℝ) * P.d ≤ (P.Crd * D.N₁) * P.d :=
          mul_le_mul_of_nonneg_right D.γNat_le (Nat.cast_nonneg _)
      _ ≤ (exp P.c * exp D.logQ) * exp P.c := by
          gcongr
          exact D.Ns_le_Q
      _ = exp (2 * P.c + D.logQ) := by rw [← exp_add, ← exp_add]; ring_nf
  have := Real.log_le_log h0 hle
  rwa [Real.log_exp] at this

/-- A real number is at most its exponential. -/
lemma le_exp_self' (y : ℝ) : y ≤ exp y := by linarith [add_one_le_exp y]

/-- The sizes entering the class number bound: `f ≤ e^c Q`, `n_m ≤ e^{5.5 log x + 12}`,
`M d ≤ e^{2c} Q`, and `log x, c` small against `log Q`. -/
lemma classNumber_sizes : (D.f : ℝ) ≤ exp (D.logQ + P.c) ∧ (1 : ℝ) ≤ D.f ∧
    (D.n D.m : ℝ) ≤ exp (11 / 2 * D.logX + 12) ∧ (1 : ℝ) ≤ D.n D.m ∧
    (D.diffNat : ℝ) ≤ exp (2 * P.c + D.logQ) ∧ (1 : ℝ) ≤ D.diffNat ∧
    1e14 * P.c ≤ D.logX ∧ 100 * D.logX ≤ D.logQ ∧ 1e14 ≤ D.logX := by
  obtain ⟨-, -, -, hf⟩ := D.scaleF
  have hf0 := D.f_pos
  obtain ⟨s1, s2, -, -, -, s6⟩ := D.scale
  have hc := P.c_ge.1
  have hlogB := D.scale_pos.1
  refine ⟨by rw [← exp_log hf0]; exact exp_le_exp.2 hf, by exact_mod_cast Fintype.card_pos,
    ?_, ?_, ?_, ?_, by nlinarith, s6, by nlinarith⟩
  · have := (inferInstance : D.HasLogBound true (D.n D.m) (5.5 * D.logX + ite true 12 0)).1
    simpa [abs_of_nonneg, show (5.5 : ℝ) = 11 / 2 by norm_num] using this
  · have : 1 ≤ D.n D.m := le_trans D.k_pos (by unfold n; omega)
    exact_mod_cast this
  · have h0 : (0 : ℝ) < D.diffNat := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    rw [← exp_log h0]; exact exp_le_exp.2 D.log_diffNat_le
  · exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)

/-- Let `G ≥ 1` and `n` an index set of size at most `2 n_m`. If `K` contains the principal level
`K(G)`, then `I_n` has at most `exp(Q² (1 + log G))` classes at level `K` (compact
`Data.card_stdClasses_le_exp_mul_log`, `exp(x²⁹(1 + log G))`; here `f ≤ e^c Q`). -/
lemma card_stdClasses_le_exp_mul_log (G : ℕ) [NeZero G] (hn : Fintype.card n ≤ 2 * D.n D.m)
    (h : principalLevel n G ≤ K) :
    Nat.card (StdClasses K) ≤ exp (D.Q ^ 2 * (1 + Real.log G)) := by
  have : Fact ((G : 𝓞 D.E) ≠ 0) := ⟨out⟩
  have := FiniteIndex.mk (relIndex_ne_zero_of_isLevel _ ∘ relIndex_eq_zero_of_le_left h)
  grw [card_le_card_of_surjective _ (surjective_doubleCoset_mk_mul _ (Kf ..) K), card_prod, ← index,
    ← relIndex, relIndex_le_of_le_left h, relIndex_principalLevel_le, Ideal.absNorm_span_natCast,
    RingOfIntegers.rank, finrank_eq_two_mul_card_infinitePlace,
    card_classes_le D.diffNat_mem, shortBasisConst, hn, hn, ← le_exp_of_log_le] <;>
    simp [-cast_add, NeZero.one_le, NeZero.pos, ne, log_mul, mul_add, ← mul_assoc]
  have hfE : (numInfPlaces D.E : ℝ) = D.f := by rw [numInfPlaces, D.card_places]
  obtain ⟨hF, hF1, hN, hN1, hdN, hdN1, hcX, hXQ, hX⟩ := D.classNumber_sizes
  have hG : 0 ≤ Real.log G := Real.log_natCast_nonneg G
  push_cast
  rw [hfE]
  set F : ℝ := (D.f : ℝ)
  set Nn : ℝ := (D.n D.m : ℝ)
  set dN : ℝ := (D.diffNat : ℝ)
  set L := D.logQ
  have hc := P.c_ge.1
  -- `1 + 2 S³ ≤ exp (10 log Q)`
  set S := 6 * dN * (F * 2 * Nn) ^ 2 with hSdef
  have hS1 : 1 ≤ S := by
    have : 1 ≤ (F * 2 * Nn) ^ 2 := one_le_pow₀ (by nlinarith)
    nlinarith
  set a := exp (L + P.c) with ha
  set bb := exp (11 / 2 * D.logX + 12) with hbb
  set e := exp (2 * P.c + L) with he
  have hS : S ≤ 24 * (e * a ^ 2 * bb ^ 2) := by
    rw [hSdef]
    have : (F * 2 * Nn) ^ 2 ≤ (a * 2 * bb) ^ 2 := pow_le_pow_left₀ (by positivity) (by gcongr) 2
    calc 6 * dN * (F * 2 * Nn) ^ 2 ≤ 6 * e * (a * 2 * bb) ^ 2 := by gcongr
      _ = 24 * (e * a ^ 2 * bb ^ 2) := by ring
  have hprod : e ^ 3 * a ^ 6 * bb ^ 6 = exp (12 * P.c + 9 * L + 33 * D.logX + 72) := by
    rw [he, ha, hbb, ← exp_nat_mul, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add]
    congr 1; push_cast; ring
  have hlog : Real.log (1 + 2 * S ^ 3) ≤ 10 * L := by
    have hpos : 0 < 1 + 2 * S ^ 3 := by positivity
    have h1 : 1 + 2 * S ^ 3 ≤ 3 * S ^ 3 := by nlinarith [one_le_pow₀ (n := 3) hS1]
    have h2 : 3 * S ^ 3 ≤ 3 * (24 * (e * a ^ 2 * bb ^ 2)) ^ 3 := by gcongr
    have h3 : 3 * (24 * (e * a ^ 2 * bb ^ 2)) ^ 3 ≤ exp (10 * L) := by
      have e' : 3 * (24 * (e * a ^ 2 * bb ^ 2)) ^ 3 = 41472 * (e ^ 3 * a ^ 6 * bb ^ 6) := by ring
      rw [e', hprod]
      calc 41472 * exp (12 * P.c + 9 * L + 33 * D.logX + 72) ≤
            exp 41472 * exp (12 * P.c + 9 * L + 33 * D.logX + 72) :=
            mul_le_mul_of_nonneg_right (le_exp_self' _) (exp_pos _).le
        _ = exp (41472 + (12 * P.c + 9 * L + 33 * D.logX + 72)) := (exp_add _ _).symm
        _ ≤ exp (10 * L) := exp_le_exp.2 (by linarith)
    have := Real.log_le_log hpos (h1.trans (h2.trans h3))
    rwa [Real.log_exp] at this
  -- the two parts
  have hFN : F * (2 * Nn) ^ 2 ≤ 4 * exp (L + P.c + 11 * D.logX + 24) := by
    have : (2 * Nn) ^ 2 ≤ (2 * bb) ^ 2 := pow_le_pow_left₀ (by positivity) (by gcongr) 2
    have hab : a * bb ^ 2 = exp (L + P.c + 11 * D.logX + 24) := by
      rw [ha, hbb, ← exp_nat_mul, ← exp_add]; congr 1; push_cast; ring
    calc F * (2 * Nn) ^ 2 ≤ a * (2 * bb) ^ 2 := by gcongr
      _ = 4 * (a * bb ^ 2) := by ring
      _ = 4 * exp (L + P.c + 11 * D.logX + 24) := by rw [hab]
  have hQ2 : 160 * L * exp (L + P.c + 11 * D.logX + 24) ≤ D.Q ^ 2 := by
    have hL : 160 * L ≤ exp (L / 2) := by
      have hL0 : 0 ≤ L / 2 := by linarith
      have := Real.quadratic_le_exp_of_nonneg hL0
      nlinarith
    calc 160 * L * exp (L + P.c + 11 * D.logX + 24) ≤
        exp (L / 2) * exp (L + P.c + 11 * D.logX + 24) :=
          mul_le_mul_of_nonneg_right hL (exp_pos _).le
      _ = exp (L / 2 + (L + P.c + 11 * D.logX + 24)) := (exp_add _ _).symm
      _ ≤ exp (2 * L) := exp_le_exp.2 (by nlinarith)
      _ = D.Q ^ 2 := by rw [show 2 * L = ((2 : ℕ) : ℝ) * L by norm_num, exp_nat_mul]
  have hQ2' : 8 * exp (L + P.c + 11 * D.logX + 24) ≤ D.Q ^ 2 := by
    have h8 : (8 : ℝ) ≤ 160 * L := by nlinarith
    calc 8 * exp (L + P.c + 11 * D.logX + 24) ≤ 160 * L * exp (L + P.c + 11 * D.logX + 24) :=
          mul_le_mul_of_nonneg_right h8 (exp_pos _).le
      _ ≤ _ := hQ2
  have hp1 : 4 * F * (2 * Nn) ^ 2 * Real.log (1 + 2 * S ^ 3) ≤ D.Q ^ 2 := by
    calc 4 * F * (2 * Nn) ^ 2 * Real.log (1 + 2 * S ^ 3) =
          4 * (F * (2 * Nn) ^ 2) * Real.log (1 + 2 * S ^ 3) := by ring
      _ ≤ 4 * (4 * exp (L + P.c + 11 * D.logX + 24)) * (10 * L) := by
          have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + 2 * S ^ 3 by nlinarith [one_le_pow₀ (n := 3) hS1])
          gcongr
      _ = 160 * L * exp (L + P.c + 11 * D.logX + 24) := by ring
      _ ≤ _ := hQ2
  have hp2 : (2 * Nn) ^ 2 * 2 * F ≤ D.Q ^ 2 := by
    calc (2 * Nn) ^ 2 * 2 * F = 2 * (F * (2 * Nn) ^ 2) := by ring
      _ ≤ 2 * (4 * exp (L + P.c + 11 * D.logX + 24)) := by gcongr
      _ ≤ _ := by linarith
  have := mul_le_mul_of_nonneg_right hp2 hG
  linarith

/-- `1 + log(g N) ≤ Q`: `log g ≤ 22 log b`, `log N ≤ 30 m log b`, `m log b ≤ x ≤ Q`. -/
lemma one_add_log_gProd_N_le : 1 + Real.log ((D.gProd * D.N : ℕ) : ℝ) ≤ D.Q := by
  have hg := D.log_gProd_mem.2
  have hN := D.log_N_mem_Icc.2
  have hg0 : (0 : ℝ) < D.gProd := lt_of_lt_of_le (by positivity) D.gProd_mem.1
  have hN0 : (0 : ℝ) < D.N := by exact_mod_cast D.N_prime.pos
  push_cast
  rw [Real.log_mul hg0.ne' hN0.ne']
  have hmu : (D.m : ℝ) ≤ 2 * exp (D.logX / 2) := D.m_mem.2
  obtain ⟨s1, s2, -, -, -, s6⟩ := D.scale
  have hc := P.c_ge.1
  have hX := D.scale_pos.2.1
  have hlogB : D.logB ≤ exp (D.logX / 100) := by
    rw [← Real.exp_log D.scale_pos.2.2.2.1]; exact exp_le_exp.2 (by linarith)
  have hB0 := D.scale_pos.2.2.2.1
  have hm1 : (1 : ℝ) ≤ D.m := by linarith [D.m_ge]
  -- `53 m log b ≤ 106 x^{1/2 + 1/100} ≤ x ≤ Q`
  have h1 : 1 + (22 * D.logB + 30 * D.m * D.logB) ≤ 53 * D.m * D.logB := by nlinarith [D.logB_ge]
  have h2 : 53 * (D.m : ℝ) * D.logB ≤ 106 * exp (D.logX / 2 + D.logX / 100) := by
    rw [exp_add]
    have := mul_le_mul hmu hlogB hB0.le (by positivity)
    nlinarith
  have hX1 : 1e14 ≤ D.logX := by nlinarith [D.scale_pos.1]
  have h3 : 106 * exp (D.logX / 2 + D.logX / 100) ≤ exp D.logQ := by
    calc 106 * exp (D.logX / 2 + D.logX / 100) ≤ exp 106 * exp (D.logX / 2 + D.logX / 100) :=
          mul_le_mul_of_nonneg_right (le_exp_self' _) (exp_pos _).le
      _ = exp (106 + (D.logX / 2 + D.logX / 100)) := (exp_add _ _).symm
      _ ≤ exp D.logQ := exp_le_exp.2 (by linarith)
  linarith

/-- For `K ⊇ K(π̄_G π_N)` and `#n ≤ n_m`: at most `exp(Q³)` classes (compact
`Data.card_stdClasses_le_exp`, `exp(x³⁰)`). -/
lemma card_stdClasses_le_exp (h : principalLevel n (D.piGBar * D.piN) ≤ K)
    (hn : Fintype.card n ≤ D.n D.m) : Nat.card (StdClasses K) ≤ exp (D.Q ^ 3) := by
  haveI : NeZero (D.gProd * D.N) := ⟨Nat.mul_ne_zero D.gProd_pos.ne' D.N_prime.ne_zero⟩
  have hle := D.card_stdClasses_le_exp_mul_log (K := K) (D.gProd * D.N) (by omega) (by
      grw [← h, principalLevel_le_of_dvd]
      simp [← piGBar_mul_star, ← piN_mul_star, mul_dvd_mul])
  refine hle.trans (exp_le_exp.2 ?_)
  have := D.one_add_log_gProd_N_le
  have hQ : 0 ≤ D.Q ^ 2 := by positivity
  calc D.Q ^ 2 * (1 + Real.log ((D.gProd * D.N : ℕ) : ℝ)) ≤ D.Q ^ 2 * D.Q :=
        mul_le_mul_of_nonneg_left this hQ
    _ = D.Q ^ 3 := by ring

/-- The allowed loss `err(p)`: `3 loss(p)` for a non-split prime `p < x₁` (with the factor `m` at
the active exceptional primes), `4 m f b` for `p = N`, and `0` otherwise (compact
`Data.allowedLoss`). -/
def allowedLoss (p : ℕ) : ℝ :=
  ite (p ∈ D.nonsplitPrimes) (3 * D.loss p) (ite (p = D.N) (4 * D.m * D.f * D.b) 0)

/-- `∑_{p < x₁ nonsplit} log p / p ≤ log x₁ (1 + log x₁)`. -/
lemma sum_nonsplit_log_div_le :
    ∑ p ∈ D.nonsplitPrimes, Real.log p / p ≤ D.logX₁ * (1 + D.logX₁) := by
  have hX₁ := D.scale_pos.2.2.1
  have hx1 : (1 : ℝ) ≤ D.x₁ := one_le_exp hX₁.le
  have hsub : D.nonsplitPrimes ⊆ Finset.Icc 1 ⌊D.x₁⌋₊ := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    rw [Finset.mem_Icc]
    exact ⟨hp.2.1.one_lt.le, Nat.le_floor (Nat.lt_ceil.1 hp.1).le⟩
  calc ∑ p ∈ D.nonsplitPrimes, Real.log p / p
      ≤ ∑ p ∈ D.nonsplitPrimes, D.logX₁ * (p : ℝ)⁻¹ := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_range] at hp
        have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.2.1.pos
        rw [div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 hp0.le)
        have := Real.log_le_log hp0 (Nat.lt_ceil.1 hp.1).le
        rwa [Real.log_exp] at this
    _ ≤ ∑ p ∈ Finset.Icc 1 ⌊D.x₁⌋₊, D.logX₁ * (p : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦
          mul_nonneg hX₁.le (inv_nonneg.2 (Nat.cast_nonneg _))
    _ = D.logX₁ * (harmonic ⌊D.x₁⌋₊ : ℝ) := by
        rw [← Finset.mul_sum, harmonic_eq_sum_Icc]; push_cast; rfl
    _ ≤ D.logX₁ * (1 + D.logX₁) := by
        refine mul_le_mul_of_nonneg_left ?_ hX₁.le
        have := harmonic_floor_le_one_add_log D.x₁ hx1
        rwa [Real.log_exp] at this

/-- The active exceptional primes below `x₁` carry `∑ log p / p ≤ x^{−49}` (datum field
`KData.aux_bad`, readable (6.10)). -/
lemma sum_short_log_div_le : ∑ p ∈ D.nonsplitPrimes with D.IsShortPrime p, Real.log p / p ≤
    exp (-49 * D.logX) := by
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ ↦
    div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)) D.aux_bad
  intro p hp
  rw [Finset.mem_filter] at hp
  obtain ⟨hp1, hs⟩ := hp
  rw [Finset.mem_filter, Finset.mem_range] at hp1
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨hp1.1, hp1.2.1, hs.1, hs.2⟩

/-- `(log x₁)² ≤ log b / 10¹²` and `log x₁ ≤ log b / 10⁶`. -/
lemma logX₁_sq_le : D.logX₁ ^ 2 ≤ D.logB / 1e12 := by
  obtain ⟨-, -, s3, s4, s5, -⟩ := D.scale
  have hX₁ := D.scale_pos.2.2.1
  have hB := D.scale_pos.2.2.2.1
  have h6 : D.logX₁ ^ 6 ≤ D.logB := by
    have := Real.exp_le_exp.2 s5
    rwa [Real.exp_log hB, show (6 : ℝ) * Real.log D.logX₁ = ((6 : ℕ) : ℝ) * Real.log D.logX₁ by
      norm_num, Real.exp_nat_mul, Real.exp_log hX₁] at this
  have hQ := D.logQ_pos
  have hX₁big : 1e6 ≤ D.logX₁ := by
    have : (1 : ℝ) ≤ D.logQ := by
      have := D.logX_le_logQ; have := D.scale_pos.2.1
      obtain ⟨s1, s2, -⟩ := D.scale
      have hc := P.c_ge.1
      nlinarith [D.scale_pos.1]
    linarith
  have h4 : 1e12 ≤ D.logX₁ ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num) hX₁big 4
    norm_num at this ⊢; linarith
  calc D.logX₁ ^ 2 = D.logX₁ ^ 6 / D.logX₁ ^ 4 := by field_simp
    _ ≤ D.logB / 1e12 := div_le_div₀ hB.le h6 (by norm_num) h4

/-- `∑_{p ∈ U} err(p) log p ≤ f a (log b)³` (compact `Data.sum_allowedLoss_mul_log_le`). -/
lemma sum_allowedLoss_mul_log_le (U : Finset ℕ) :
    ∑ p ∈ U, D.allowedLoss p * Real.log p ≤ D.budget := by
  set T := D.nonsplitPrimes with hT
  have hf := D.f_pos
  have ha := D.a_pos
  have hB := D.logB_ge
  have hm0 : (0 : ℝ) ≤ D.m := Nat.cast_nonneg _
  have hb0 := D.b_pos
  have hlogN0 : 0 ≤ Real.log D.N := Real.log_natCast_nonneg _
  set L := D.f * D.logB ^ 2 * D.a with hL
  have hL0 : 0 ≤ L := by positivity
  set W := 4 * D.m * D.f * D.b * Real.log D.N with hW
  have hW0 : 0 ≤ W := by positivity
  -- pointwise
  have hpt : ∀ p ∈ U, D.allowedLoss p * Real.log p ≤
      (if p ∈ T then 3 * D.loss p * Real.log p else 0) + (if p = D.N then W else 0) := by
    intro p _
    unfold allowedLoss
    by_cases h1 : p ∈ T
    · rw [if_pos h1, if_pos h1]
      have : 0 ≤ if p = D.N then W else 0 := by split_ifs <;> positivity
      linarith
    · rw [if_neg h1, if_neg h1, zero_add]
      by_cases h2 : p = D.N
      · subst h2; rw [if_pos rfl, if_pos rfl]
      · rw [if_neg h2, if_neg h2, zero_mul]
  have hsum1 : ∑ p ∈ U, (if p ∈ T then 3 * D.loss p * Real.log p else 0) ≤
      ∑ p ∈ T, 3 * D.loss p * Real.log p := by
    rw [Finset.sum_ite_mem]
    refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun p _ _ ↦ ?_
    unfold loss
    have := Real.log_natCast_nonneg p
    split_ifs <;> positivity
  have hsum2 : ∑ p ∈ U, (if p = D.N then W else 0) ≤ W := by
    rw [Finset.sum_ite_eq']; split_ifs <;> linarith
  -- the losses at the nonsplit primes
  have hloss : ∀ p ∈ T, 3 * D.loss p * Real.log p ≤
      3 * L * (Real.log p / p) + 3 * L * D.m * (if D.IsShortPrime p then Real.log p / p else 0) := by
    intro p hp
    have hlp := Real.log_natCast_nonneg p
    have hp0 : (0 : ℝ) < p := by
      simp only [hT, Finset.mem_filter, Finset.mem_range] at hp; exact_mod_cast hp.2.1.pos
    have hlp' : 0 ≤ Real.log p / p := div_nonneg hlp hp0.le
    unfold loss
    split_ifs with hs
    · have e : 3 * (D.f * D.logB ^ 2 * (D.a / p * D.m)) * Real.log p =
          3 * L * D.m * (Real.log p / p) := by rw [hL]; field_simp
      rw [e]; nlinarith
    · push_cast
      have e : 3 * (D.f * D.logB ^ 2 * (D.a / p * 1)) * Real.log p = 3 * L * (Real.log p / p) := by
        rw [hL]; field_simp
      rw [e]; linarith
  have hT1 := D.sum_nonsplit_log_div_le
  have hT2 := D.sum_short_log_div_le
  have hsumT : ∑ p ∈ T, 3 * D.loss p * Real.log p ≤
      3 * L * (D.logX₁ * (1 + D.logX₁)) + 3 * L * D.m * exp (-49 * D.logX) := by
    calc ∑ p ∈ T, 3 * D.loss p * Real.log p ≤ ∑ p ∈ T, (3 * L * (Real.log p / p) +
          3 * L * D.m * (if D.IsShortPrime p then Real.log p / p else 0)) :=
          Finset.sum_le_sum hloss
      _ = 3 * L * ∑ p ∈ T, Real.log p / p + 3 * L * D.m *
          ∑ p ∈ T with D.IsShortPrime p, Real.log p / p := by
          rw [Finset.sum_filter (fun p ↦ D.IsShortPrime p), Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib]
      _ ≤ _ := by gcongr
  -- the size of the terms
  have hm_exp : (D.m : ℝ) * exp (-49 * D.logX) ≤ 1 := by
    have hX := D.scale_pos.2.1
    have hmu : (D.m : ℝ) ≤ 2 * exp (D.logX / 2) := D.m_mem.2
    have h2 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
    have hX1 : 1 ≤ D.logX := by
      obtain ⟨s1, s2, -⟩ := D.scale; have hc := P.c_ge.1; nlinarith [D.scale_pos.1]
    calc (D.m : ℝ) * exp (-49 * D.logX) ≤ 2 * exp (D.logX / 2) * exp (-49 * D.logX) :=
          mul_le_mul_of_nonneg_right hmu (exp_pos _).le
      _ ≤ exp 1 * exp (D.logX / 2) * exp (-49 * D.logX) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (exp_pos _).le) (exp_pos _).le
      _ = exp (1 + D.logX / 2 + -49 * D.logX) := by rw [exp_add, exp_add]
      _ ≤ exp 0 := exp_le_exp.2 (by linarith)
      _ = 1 := exp_zero
  have hWle : W ≤ 480 * D.f * D.a * D.logB := by
    have hlogN : Real.log D.N ≤ 30 * D.m * D.logB := D.log_N_mem_Icc.2
    have hmu : (D.m : ℝ) ≤ 2 * exp (D.logX / 2) := D.m_mem.2
    have hm2 : (D.m : ℝ) ^ 2 ≤ 4 * D.x := by
      have : (2 * exp (D.logX / 2)) ^ 2 = 4 * exp D.logX := by
        rw [mul_pow, ← exp_nat_mul]; push_cast; ring_nf
      have hm0' : (0 : ℝ) ≤ D.m := Nat.cast_nonneg _
      have := pow_le_pow_left₀ hm0' hmu 2
      show (D.m : ℝ) ^ 2 ≤ 4 * exp D.logX
      linarith
    have hxb : D.x * D.b ≤ D.a := D.xb_le_a
    have hB0 : 0 ≤ D.logB := D.scale_pos.2.2.2.1.le
    calc W ≤ 4 * D.m * D.f * D.b * (30 * D.m * D.logB) := by rw [hW]; gcongr
      _ = 120 * D.m ^ 2 * D.f * D.b * D.logB := by ring
      _ ≤ 120 * (4 * D.x) * D.f * D.b * D.logB := by gcongr
      _ = 480 * D.f * (D.x * D.b) * D.logB := by ring
      _ ≤ 480 * D.f * D.a * D.logB := by gcongr
  have hX₁sq := D.logX₁_sq_le
  have hX₁le : D.logX₁ ≤ D.logB / 1e6 := by
    obtain ⟨-, -, -, s4, -⟩ := D.scale; linarith
  have hBpos := D.scale_pos.2.2.2.1
  -- assemble
  have hfin : 3 * L * (D.logX₁ * (1 + D.logX₁)) + 3 * L * D.m * exp (-49 * D.logX) +
      480 * D.f * D.a * D.logB ≤ D.budget := by
    have e1 : 3 * L * D.m * exp (-49 * D.logX) ≤ 3 * L := by
      have := mul_le_mul_of_nonneg_left hm_exp (by positivity : (0 : ℝ) ≤ 3 * L)
      linarith
    have e2 : D.logX₁ * (1 + D.logX₁) ≤ D.logB / 1e6 + D.logB / 1e12 := by nlinarith
    have e3 : 480 * D.f * D.a * D.logB ≤ L * (D.logB / 100) := by
      rw [hL]
      have : (480 : ℝ) ≤ D.logB ^ 2 / 100 := by nlinarith
      have hfa : 0 ≤ D.f * D.a := by positivity
      nlinarith
    have hbud : D.budget = L * D.logB := by simp only [budget, hL]; ring
    rw [hbud]
    have e4 : 3 * L * (D.logX₁ * (1 + D.logX₁)) ≤ 3 * L * (D.logB / 1e6 + D.logB / 1e12) :=
      mul_le_mul_of_nonneg_left e2 (by positivity)
    nlinarith
  calc ∑ p ∈ U, D.allowedLoss p * Real.log p
      ≤ ∑ p ∈ U, ((if p ∈ T then 3 * D.loss p * Real.log p else 0) + (if p = D.N then W else 0)) :=
        Finset.sum_le_sum hpt
    _ = ∑ p ∈ U, (if p ∈ T then 3 * D.loss p * Real.log p else 0) +
        ∑ p ∈ U, (if p = D.N then W else 0) := Finset.sum_add_distrib
    _ ≤ ∑ p ∈ T, 3 * D.loss p * Real.log p + W := add_le_add hsum1 hsum2
    _ ≤ _ := by linarith

end KData

end RealQuadraticHecke
