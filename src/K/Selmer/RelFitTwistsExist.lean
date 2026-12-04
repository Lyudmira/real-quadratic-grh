import New.Selmer.FitTwistsExist
import K.Rows.RelRowVolume
import K.Selmer.RelTwistForRows
import K.Selmer.RelRowsExist
import K.Selmer.RelDenominatorBound

/-!
# A fit twist family for the relative datum (port of compact `New/Selmer/FitTwistsExist.lean`)

Compact bounds the budgets summed over the coefficient primes with the integer of
`exists_length_shaOdd_le` (`X ≤ 2^{4(N+t+3)^{27}} h_E`). Here the integer is that of the Selmer bound
of the host (`KData.SelmerBound`, readable Theorem 11.1): `log X ≤ 1000 D_E t² [1 + log(4D_E(t+1)) +
log(2Δ_E)] ≤ Q³` (`KData.posLog_selmer_le`; readable §11.8: `log X_rel ≤ Q⁶`). The tight frames of the
host enter through the value families and the twist (`exists_mFoldTwist_selmerLengthLe`).
-/

namespace RealQuadraticHecke

open Submodule KData Polynomial Multiset Finset Real

variable {P : KParams} (D : KData P)

/-- The Selmer integer has `log⁺ X ≤ Q³`: `D_E = 2f`, `log Δ_E = 2f log rd_E`, with
`f ≤ e^c Q`, `t ≤ e⁸ x⁵`, `log rd_E ≤ c + log Q` (readable §11.8). -/
lemma KData.posLog_selmer_le {X : ℕ} (hX0 : X ≠ 0) (hXlog : Real.log X ≤
    1000 * Module.finrank ℚ D.E * D.t ^ 2 * (1 + Real.log (4 * Module.finrank ℚ D.E * (D.t + 1)) +
      Real.log (2 * |(NumberField.discr D.E : ℝ)|))) : log⁺ (X : ℝ) ≤ D.Q ^ 3 := by
  have hd : (Module.finrank ℚ D.E : ℝ) = 2 * D.f := by
    rw [finrank_eq_two_mul_card_infinitePlace]; norm_num [KData.f]
  have hΔ : Real.log (2 * |(NumberField.discr D.E : ℝ)|) = Real.log 2 + 2 * D.f * D.logRootDisc := by
    rw [abs_discr_eq_rootDiscr_pow, Real.log_mul (by norm_num)
      (pow_ne_zero _ (pow_ne_zero _ (rootDiscr_pos D.E).ne')), ← pow_mul,
      Real.log_pow]
    simp only [KData.logRootDisc, KData.rootDisc, KData.f]
    push_cast; ring
  rw [hd, hΔ] at hXlog
  have hrd : D.logRootDisc ≤ D.logB := by
    have h1 := D.logRootDisc_mem.2
    have h2 : P.c + D.logQ ≤ D.logB := by
      obtain ⟨s1, s2, s3, s4, -, s6⟩ := D.scale
      have := P.c_ge.1; have := D.logQ_pos; have := D.scale_pos
      linarith
    linarith
  haveI : D.HasLogUpper D.logRootDisc (Real.log D.logB) :=
    D.hasLogUpper_of_le_of_nonneg (F := D.logB) hrd D.logRootDisc_nonneg
  rw [Real.log_of_nat_eq_posLog]
  refine hXlog.trans ?_
  exact D.le_of_hasLogBound

variable {D}

/-- **A fit twist family** (compact `exists_isFitFamily`): for every prime `ℓ` and identification
`ι : ℂ ≅ ℚ̄_ℓ` an `m`-fold twist `θ_ι` such that the family `(θ_ι^n)` is fit (`KData.IsFitFamily`)
for `1 ≤ n ≤ m`. The two hypotheses on the host are the tight frames and the Selmer bound. -/
lemma KData.exists_isFitFamily (hFr : D.host.HasFrames P.Cfr P.Qfr) (hS : D.SelmerBound) :
    ∃ θ, D.IsFitFamily θ := by
  -- the rows for the rank-one pairs do not involve the Selmer integer (kept out of `grind`'s context)
  choose R' F' using fun {ℓ} {_ : ThePrime ℓ} {ι : PadicIso ℓ} (p : {p : D.Pair × D.LiftIndex //
    p.1.IsRankOne p.2}) ↦ exists_row_for_all_twists ι (isApt_rank_one 1 p.2) 1 (fun _ ↦ {0}) 1 (by
    have := (@isFiniteTypeAt_char ℓ _ _ D.E _ _ · 1 Unit _ _ continuous_one (by simp))
    simp_rw [← C_1]
    use! continuous_one <;> simp_all [IsTraceNondeg, Matrix.trace, ← Matrix.ext_iff, IsLabelledAt,
      ↓aroots_X_sub_C, isGoodAt_iff]) (by simp) (by use ?_, ?_, ⟨p.1.2, ?_⟩ <;> simp [← cons_zero,
         countP_cons] <;> grind [Pair.IsRankOne, wΦ,
    Int.units_natAbs, !(D.nat_lt_of_hasLogBound : 2 * D.h₂ ^ 2 + D.t < D.w _ _)])
  obtain ⟨X, hX0, hXlog, hX⟩ := hS
  have hXQ := D.posLog_selmer_le hX0 hXlog
  choose R F using fun {ℓ} {_ : ThePrime ℓ} {ι} (a : _ × (D.finite_eigenPart _
    (D.goodForms _)).toFinset) ↦ exists_hasRow_auxPair ι ((Set.Finite.mem_toFinset _).1 a.2.2) a.1
  choose τ H using fun κ : PrimePadicIso ↦ @exists_mFoldTwist_selmerLengthLe _ D hFr κ.1 ⟨⟩ ⟨κ.2⟩ _ _
    (·.getRight?.map 0 |> @RowBlockIndex _ 1) _
    (Sum.rec _ _) (Sum.rec (⟨_, F · |>.1⟩) (⟨_, F' · |>.1⟩)) ⌊D.r * rowBudget D X κ.1⌋₊.succ
  choose s s' using fun T (hT : ∀ l ∈ T, Nat.Prime l) ↦ show ∑ l ∈ T, rowBudget D X l * log l ≤
      D.B₀ ∧ ∑ l ∈ T, 9 * crudeUnit l D * log l ≤ D.Q ^ 999 by -- the budgets, over the primes
    clear * - hT hXQ
    have L {a} : ∑ l ∈ T, padicValNat l a * log l ≤ log⁺ a := by grw [log_of_nat_eq_posLog,
      log_nat_eq_sum_factorization, Finsupp.sum_of_support_subset _ subset_union_right,
      ← T.subset_union_left] <;> simp_all [Nat.factorization_def]
    push_cast [rowBudget, RealQuadraticHecke.loss, lambdaLoss, crudeUnit, add_mul, @mul_assoc ℝ,
      sum_add_distrib, ← mul_sum]
    grw [L, sum_le_sum fun _ _ ↦ by grw [mul_comm, log_le_self (by simp)], sum_le_hasSum _ (by simp)
      (hasSum_coe_mul_geometric_of_norm_lt_one (by bound)), L, hXQ, L, L,
      prod_le_prod' (by simp; tauto), prod_const, Nat.card_Ioc, tsub_tsub_le_tsub_add,
      add_tsub_cancel_left]
    push_cast [↓log_of_nat_eq_posLog, sub_half]
    any_goals exact neg_one_lt_zero.le.trans (Nat.cast_nonneg _)
    exacts [⟨add_halves D.B₀ ▸ add_le_add D.le_of_hasLogBound D.le_of_hasLogBound,
      D.le_of_hasLogBound⟩, D.nat_le_of_hasLogBound]
  use τ, fun κ ↦ (@coprime_q_of_isAuxiliary _ _ _ ⟨⟩ _ (H κ ⟨1, .refl,
    D.nat_le_of_hasLogBound⟩).1.1).1, fun j ↦ ⟨_, s, fun κ ↦
    have := ThePrime.mk; ⟨denominatorLe_rowBudgetK hX0 hX _ _ (H ..).1 (D.range_goodLift_le
      fun q y a c k m ↦ dite (y = 0) (by simp [·]) (subset_span ⟨⟨⟨y, a.1⟩, rfl⟩,
      ⟨c, m, isApt_auxPair D _ j k, D.range_tupleIdem_le k⟩, _, D.lifts_auxLift _ a.2, _, _,
      F ⟨j, q, by simpa using mt (D.goodForms_inf_eigenPart_eq_bot (D.hasRigidLabels_spaceW j)
      (D.hasRigidLabels_spaceW ⟨_, D.nat_le_of_hasLogBound, .refl⟩) · |>.le a) ·⟩, by simp [auxPair,
      liftChar, twist_one_spec], (H ..).2.1 (.inl _)⟩)), fun p h ↦ denominatorLe_rowBudgetK hX0 hX _ _
      (H ..).1 (span_mono (forall_eq.2 ⟨by simp, ⟨_, trivialLift_mem_range_tupleProj_rank_one _ h,
      isApt_rank_one _ h, by with_reducible exact le_rfl⟩, _, LValueData.auxPair_lifts_trivialLift _, _, _, F' ⟨(p, j),
      h⟩, by simp [twist_one_spec], (H ..).2.1 (.inr _)⟩))⟩⟩, (.of_le s' fun _ ↦ H _ · |>.2.2 · · ·)

end RealQuadraticHecke
