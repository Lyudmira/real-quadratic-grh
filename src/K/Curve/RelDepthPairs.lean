import K.Curve.RelThetaProducts
import K.Curve.RelLiveSum
import New.Curve.DepthPairs

/-!
# Frobenius packing and the large-split construction (partial port of compact
`New/Curve/DepthPairs.lean`; readable §10.5, Fact B.34)

* `IsFrobPacking` (compact `IsFrobPacking`): the partner `pr` is a parameter. Compact fixes
  `pr j σ = placeOfInt (−p^j) · σ`; for the relative host the partner is the left multiplication by
  a conjugate of `T(p^j) = c_M F^j` (readable (10.13)–(10.15), `KHost.frobPartner`), the conjugator
  depending on the `p`-adic embedding (`KHost.exists_frob_at_padicEmb`);
* `KData.summable_localAsk` (compact `Data.summable_localAsk`, partner `KData.partner`),
  `KData.depthLossInt` (compact `Data.depthLossInt`);
* `KHost.exists_hasLargeSplit_of_pairs` (compact `exists_hasLargeSplit_of_pairs`): for a conjugator
  `k` of the Frobenius at the place of `ιₚ ∘ lift` (`KHost.IsFrobConj`), the packing is for the
  partners `v ↦ frobPartner k p j · v`; the proof is compact's, through
  `KHost.thetaProducts_normal_form_of`.

The packing itself (compact `Data.exists_isFrobPacking`, readable (10.18)–(10.20)) is
`KData.exists_isFrobPacking` (`K/Curve/RelFrobPacking.lean`), for the conjugator `KData.frobConj`.
-/
noncomputable section

open Nat Finset Real

namespace RealQuadraticHecke

/-- **Admissible pairing data** (compact `IsFrobPacking`, with the partner `pr` as a parameter;
readable §10.5, Fact B.34): with `σ* = pr (i_σ) σ`, `y_σ ≠ 0` forces `i_σ` odd and `(p/d) = −1`;
if `y_σ, y_t ≠ 0`, `j < i_σ` odd, then `pr j t ≠ σ*`; `p^{i_t} y_t + ∑_{σ* = t} y_σ ≤ n_t`.
Compact fixes `pr j σ = placeOfInt (−p^j) · σ`; for the relative host the partner is the left
multiplication by (a conjugate of) `T(p^j) = c_M F^j` (readable (10.13)–(10.15)). -/
def IsFrobPacking {Φ : Type} [Fintype Φ] [DecidableEq Φ] (d : ℕ) [Fact d.Prime] (p : ℕ)
    (pr : ℕ → Φ → Φ) (n i y : Φ → ℕ) : Prop :=
  (∀ σ, y σ ≠ 0 → Odd (i σ) ∧ chiK d p = -1) ∧ (∀ σ t, ∀ j < i σ, y σ ≠ 0 → y t ≠ 0 → Odd j →
    pr j t ≠ pr (i σ) σ) ∧ ∀ t, p ^ i t * y t + ∑ σ with pr (i σ) σ = t, y σ ≤ n t

namespace KData

variable {P : KParams} (D : KData P) {p : ℕ}

lemma summable_localAsk [Fact p.Prime] (h : chiK P.d p ≠ 1) (y : ℝ) (σ : D.Γ) :
    Summable fun e : ℕ ↦ ite (0 < e ∧ (Odd e ∨ p = P.d))
      (max (y / p ^ e - D.nominalWeight (D.partner (p ^ e) σ)) 0) 0 := by
  refine (hasSum_live_inv_pow h y).summable.norm.of_norm_bounded fun e ↦ ?_
  have hw := (D.nominalWeight_pos (D.partner (p ^ e) σ)).le
  split_ifs
  · rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
    exact max_le (by linarith [le_abs_self (y / (p : ℝ) ^ e)]) (abs_nonneg _)
  · simp

/-- The square of `∏_{i=1}^{c} (l + i)`, `c = ⌈60b/k⌉`, `l = max(n − c, 0)` (compact
`Data.depthLossInt`; readable §10.5, the depth-loss integer `A_σ²`). -/
def depthLossInt (n : ℕ) : ℕ := let c := ⌈60 * D.b / D.k⌉₊; (n - c + 1).ascFactorial c ^ 2

end KData

open MvPowerSeries IsLocalRing IsUltrametricDist Finsupp HasAntidiagonal

namespace KHost

variable {P : KParams} {S c A : ℕ} [NeZero A] (H : KHost P S c A)

/-- **Pairs construction** (compact `exists_hasLargeSplit_of_pairs`; readable §10.5, Fact B.34):
let `(p/d) ≠ 1`, `p ∤ N₀ A`, `k ∈ Γ` a conjugator of the Frobenius at the place of `ιₚ ∘ lift`
(`KHost.IsFrobConj`). For `Θ` in `KHost.thetaProducts` (`δ = r = 1`, one copy), `Θ(0) = 1`, `Θ` carried by one
copy and `Θ⁻¹` by five (`IsCarriedBy`), and `(i, y)` admissible for `n` with the partners
`v ↦ (k T(p^j) k⁻¹) v` (`IsFrobPacking`), some `b, τ ≤ n` with `|b| = ∑ y_σ (p^{i_σ} + 1)`,
`|τ| = ∑ y_σ` satisfy `HasLargeSplit N 6 b (p^{(1 − 1/(p−1))|τ| + ρ_p|b|}/|τ!|_p)`. The proof is
compact's. -/
lemma exists_hasLargeSplit_of_pairs {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (l : chiK P.d p ≠ 1) (hpA : ¬p ∣ P.N₀ * A) (k : P.C S c A × P.G₀) (hk : H.IsFrobConj p k) :
    ∀ {N Θ} {i y : H.Φ → ℕ} {n : H.Φ × Unit →₀ ℕ},
    IsFrobPacking P.d p (fun j v ↦ H.frobPartner k p j * v)
      (fun σ ↦ n (σ, ())) i y → IsCarriedBy N 1 Θ → constantCoeff Θ = 1 →
    IsCarriedBy N 5 Θ⁻¹ → Θ ∈ H.thetaProducts 1 1 Unit → ∃ b ≤ n,
    ∃ τ ≤ n, b.degree = ∑ σ, y σ * (p ^ i σ + 1) ∧ τ.degree = ∑ σ, y σ ∧ HasLargeSplit N 6 b
      (p ^ ((1 - 1 / (p - 1)) * τ.degree + nonsplitWeight P.d p * b.degree +
        ∑ x, ↑(padicValNat p (τ x)!))) := by
  obtain ⟨ϖ, _, hϖ, -, J⟩ := H.thetaProducts_normal_form_of l hpA k hk
  intro N Θ i y n A h0 h1 r HΘ
  have := hp.1.pos
  let t σ := (H.frobPartner k p (i σ) * σ, ())
  let F := Θ.rescale fun _ ↦ ϖ
  let τ (s : Finset (Σ σ, Fin (y σ))) := ∑ x ∈ s, fun₀ | t x.1 => 1
  have ⟨Q, _, u, q, g⟩ := @cons_induction _ (fun s ↦ ∃ Q, ∃ u ≠ 0, IsLowestTerm (if y ·.1 = 0 then
    p ^ iSup i else 1) (.map (residue (valRingCp p)) Q) (∑ x ∈ s, .single (x.1, ()) (p ^ i x.1)) u ∧
    ∀ P, (p ^ (1 - 1 / (p - 1) : ℝ)) ^ (τ s).degree * ‖jet _ P (seriesToCp Q * F)‖ =
    ‖jet _ (P * .monomial (τ s) 1) F‖) ⟨1, 1, by simp [IsLowestTerm, τ]⟩ ?_ ⊤
  have q : _ ≤ ‖(seriesToCp Q).coeff _‖ := (isUnit_integer_iff_norm_eq_one.1
    ((residue_ne_zero_iff_isUnit _).1 ((q _ le_rfl).trans_ne (by simpa)))).ge
  grw [← mul_one (seriesToCp Q), ← map_mul_eq_one (rescale fun _ ↦ ϖ) (Θ.inv_mul_cancel
    (by simp [*])), mul_left_comm, coeff_mul, (nonempty_antidiagonal _).norm_sum_le_sup'_norm] at q
  obtain ⟨γ, β, h, le⟩ := by simpa using q
  refine ⟨_, ?A, _, .trans (le_add_left le_add_self) ?A, ?_, ?_, ((r γ).mul (h0 (β + τ ⊤))).mono ?_⟩
  iterate 3 simp +zetaDelta [Fintype.sum_sigma, mul_add, -single_mul, le_def, h,
    single_apply, ← add_assoc, by simpa [sum_filter, mul_comm] using A.2.2]
  have e := (g (.monomial β 1)).le
  simp [prod_fintype, ← add_choose_mul_factorial_mul_factorial, field, F, mul_add,
    norm_natCast_eq_inv_pow_padicValNat,
    ← cast_sum, rpow_neg, rpow_add, prod_pow_eq_pow_sum, ← degree_eq_sum, rpow_mul, *] at e le ⊢
  grw [norm_natCast_le_one, prod_const_one, one_mul] at e; grw [le, ← e]; linear_combination
  rintro ⟨σ, _, e⟩ z m ⟨Q, _, u, q, g⟩
  obtain ⟨o, κ, Ψ, V, w, Ψ0, HR, D⟩ := (A.1 σ e.ne_bot).imp_right ((J 1 le_rfl Θ HΘ).2 · rfl)
  have hk1 :=
    w.trans_gt (by apply one_lt_rpow <;> grw [← P.thirteen_le_of_chiK_ne_one hp.1 l] <;> norm_num)
  have ⟨G, v⟩ := (V.isUnit_iff_constantCoeff.2 (by
    simpa [h1, Ψ0] using congr(‖coeff 0 $HR‖).symm)).dvd (a := V.pderiv (t σ))
  let R := Ψ.pderiv (t σ) * Q + C ⟨_, norm_inv κ ▸ inv_le_one_of_one_le₀ hk1.le⟩ *
    (Q.pderiv (t σ) + Q * G)
  refine ⟨R, _, mul_ne_zero ((D ..).2 (by use i σ, (σ, ()))) u, ?_, by simp [τ, ← mul_assoc, m, w,
    MvPolynomial.monomial_single_add, ← g, jet_mul_X, one_add, pow_succ,
    show (seriesToCp Q * F).pderiv (t σ) = κ • (seriesToCp R * F) by
    simp [R, F, *, PowerSeries.subst, add_mul, mul_add, ← map_pderiv, ← smul_eq_C_mul,
      ← PowerSeries.derivative.eq_def, PowerSeries.derivative_exp, ← norm_pos_iff, rpow_pos_of_pos]
    ring_nf]⟩
  simp [m, R, (residue_eq_zero_iff _).2, hk1.ne', map_pderiv]; refine .mul ?_ q
  simp +contextual [t, IsLowestTerm, coeff_monomial, eq_ite_iff, (D ..).not_right,
    or_iff_not_imp_left, weight_single, ← pow_add, @forall_comm (_ ≤ _)]
  clear * - A e; grind [IsFrobPacking, Finite.le_ciSup i σ, pow_le_pow_iff_right₀ hp.1.one_lt,
    mul_right_inj]

end KHost

end RealQuadraticHecke
