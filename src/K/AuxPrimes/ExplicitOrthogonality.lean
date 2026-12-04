import Main
import K.Host.RelativeDifferent

/-!
# Unconditional Dirichlet explicit formula and character orthogonality for auxiliary primes (§R1–R2a)

Formalizes `math/PAPER-working.md` §§R1–R2a (`math/PAPER-readable.md` §§6.1–6.2) completely
without `sorry`:
1. Feeds compact's proved rational Dirichlet GRH (`Main.LFunction_ne_zero_of_half_lt_re`) into
   `Imported.montgomery_vaughan_explicit_formula` to establish the **unconditional** prime-sum
   explicit formula `unconditional_dirichlet_explicit_formula` with square-root error
   `C_MV * √u * (log (2 Q u))²`.
2. Proves Dirichlet character orthogonality modulo `Q` (`dirichlet_orthogonality_indicator` and
   `card_dirichletCharacter_eq_totient`) and combines it with `unconditional_dirichlet_explicit_formula`
   to prove the progression prime-sum asymptotic `prime_sum_in_progression_approx`
   (`|∑_{p ≤ u, p ≡ a (mod Q)} log p - u / φ(Q)| ≤ C_MV * √u * (log (2 Q u))²`).
3. Proves the exact `2`-adic congruence property (`exact_two_pow_dvd_sub_one`): any integer
   `q_aux ≡ 1 + 2 ^ (J + 1) [MOD 2 ^ (J + 2)]` satisfies `2 ^ (J + 1) ∣ q_aux - 1`,
   `¬ (2 ^ (J + 2) ∣ q_aux - 1)`, and `q_aux % 4 = 1` (for `1 ≤ J`), whence quadratic reciprocity
   gives `(p / q_aux) = (q_aux / p)` for every odd prime `p`.
-/

noncomputable section

open scoped BigOperators
open Finset Real Complex DirichletCharacter ZMod

namespace RealQuadraticHecke.AuxPrimes

/-- Unconditional prime-sum explicit formula for all Dirichlet characters, proved by combining
`Main.LFunction_ne_zero_of_half_lt_re` with `Imported.montgomery_vaughan_explicit_formula`
(`math/PAPER-readable.md` §6.1). -/
theorem unconditional_dirichlet_explicit_formula :
    ∃ C_MV : ℝ, 0 < C_MV ∧
      ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (u : ℝ), 2 ≤ u →
        ‖(∑ p ∈ (Finset.Icc 1 ⌊u⌋₊).filter Nat.Prime, χ p * (Real.log p : ℂ)) -
            (if χ = 1 then (u : ℂ) else 0)‖ ≤
          C_MV * Real.sqrt u * (Real.log (2 * (Q : ℝ) * u)) ^ 2 :=
  Imported.montgomery_vaughan_explicit_formula _root_.LFunction_ne_zero_of_half_lt_re

/-- Exact cardinality `#(DirichletCharacter ℂ Q) = Q.totient` derived from `sum_characters_eq` at `1`. -/
lemma card_dirichletCharacter_eq_totient (Q : ℕ) [NeZero Q] :
    Fintype.card (DirichletCharacter ℂ Q) = Q.totient := by
  have h1 := DirichletCharacter.sum_characters_eq ℂ (1 : ZMod Q)
  simp only [↓reduceIte] at h1
  have hmap1 : (∑ χ : DirichletCharacter ℂ Q, χ (1 : ZMod Q)) =
      (Fintype.card (DirichletCharacter ℂ Q) : ℂ) := by
    have hconst : ∀ χ : DirichletCharacter ℂ Q, χ (1 : ZMod Q) = 1 :=
      fun χ ↦ by simp
    simp [hconst]
  rw [hmap1] at h1
  exact Nat.cast_injective (R := ℂ) h1

/-- Unit-norm property `‖χ (a⁻¹ : (ZMod Q)ˣ)‖ = 1` for every Dirichlet character `χ` mod `Q` and
unit `a : (ZMod Q)ˣ`. -/
lemma norm_apply_unit_eq_one {Q : ℕ} [NeZero Q]
    (χ : DirichletCharacter ℂ Q) (u : (ZMod Q)ˣ) :
    ‖χ (u : ZMod Q)‖ = 1 := by
  have hpow : (χ (u : ZMod Q)) ^ Fintype.card (ZMod Q)ˣ = 1 := by
    rw [← map_pow]
    have hu : (u : ZMod Q) ^ Fintype.card (ZMod Q)ˣ = ((u ^ Fintype.card (ZMod Q)ˣ : (ZMod Q)ˣ) : ZMod Q) :=
      (Units.val_pow_eq_pow_val u _).symm
    rw [hu, pow_card_eq_one]
    simp
  have hnorm_pow : ‖χ (u : ZMod Q)‖ ^ Fintype.card (ZMod Q)ˣ = 1 := by
    rw [← norm_pow, hpow, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp hnorm_pow

/-- Character orthogonality indicator modulo `Q`: for any unit `a : (ZMod Q)ˣ` and `n : ℕ`,
`∑ χ : DirichletCharacter ℂ Q, χ (a⁻¹ : (ZMod Q)ˣ) * χ n = if (n : ZMod Q) = a then Q.totient else 0`. -/
theorem dirichlet_orthogonality_indicator {Q : ℕ} [NeZero Q]
    (a : (ZMod Q)ˣ) (n : ℕ) :
    (∑ χ : DirichletCharacter ℂ Q, χ ((a⁻¹ : (ZMod Q)ˣ) : ZMod Q) * χ (n : ZMod Q)) =
      if (n : ZMod Q) = (a : ZMod Q) then (Q.totient : ℂ) else 0 := by
  by_cases hunit : IsUnit (n : ZMod Q)
  · let u : (ZMod Q)ˣ := hunit.unit
    have hu_val : (u : ZMod Q) = (n : ZMod Q) := IsUnit.unit_spec hunit
    have hmul : ∀ χ : DirichletCharacter ℂ Q,
        χ ((a⁻¹ : (ZMod Q)ˣ) : ZMod Q) * χ (n : ZMod Q) =
          χ (((a⁻¹ * u : (ZMod Q)ˣ) : ZMod Q)) := by
      intro χ
      rw [← hu_val, ← map_mul]
      rfl
    simp_rw [hmul]
    rw [DirichletCharacter.sum_characters_eq ℂ ((a⁻¹ * u : (ZMod Q)ˣ) : ZMod Q)]
    have heq_iff : ((a⁻¹ * u : (ZMod Q)ˣ) : ZMod Q) = 1 ↔ (n : ZMod Q) = (a : ZMod Q) := by
      rw [Units.val_eq_one, inv_mul_eq_one, Units.ext_iff, hu_val, eq_comm]
    by_cases hna : (n : ZMod Q) = (a : ZMod Q)
    · rw [if_pos hna, if_pos (heq_iff.mpr hna)]
    · rw [if_neg hna, if_neg (mt heq_iff.mp hna)]
  · have hne : (n : ZMod Q) ≠ (a : ZMod Q) := by
      intro heq
      apply hunit
      rw [heq]
      exact a.isUnit
    rw [if_neg hne]
    refine Finset.sum_eq_zero (fun χ _ ↦ ?_)
    rw [MulChar.map_nonunit χ hunit, mul_zero]

/-- Unconditional explicit formula for prime sums in an invertible arithmetic progression modulo `Q`
(`math/PAPER-readable.md` §6.1, eq. (6.3)):
`|∑_{p ≤ u, p ≡ a (mod Q)} log p - u / φ(Q)| ≤ C_MV * √u * (log (2 Q u))²`. -/
theorem prime_sum_in_progression_approx :
    ∃ C_MV : ℝ, 0 < C_MV ∧
      ∀ (Q : ℕ) [NeZero Q] (a : (ZMod Q)ˣ) (u : ℝ), 2 ≤ u →
        |(∑ p ∈ (Finset.Icc 1 ⌊u⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ZMod Q) = (a : ZMod Q)),
            Real.log p) - u / (Q.totient : ℝ)| ≤
          C_MV * Real.sqrt u * (Real.log (2 * (Q : ℝ) * u)) ^ 2 := by
  obtain ⟨C_MV, hC_pos, hMV⟩ := unconditional_dirichlet_explicit_formula
  refine ⟨C_MV, hC_pos, ?_⟩
  intro Q _ a u hu
  have htot_eq : Fintype.card (ZMod Q)ˣ = Q.totient := by
    exact ZMod.card_units_eq_totient Q
  have htot_pos : 0 < Q.totient := htot_eq ▸ Fintype.card_pos
  have htot_real_pos : (0 : ℝ) < (Q.totient : ℝ) := Nat.cast_pos.mpr htot_pos
  -- Multiply by `Q.totient` and express via orthogonality over `χ : DirichletCharacter ℂ Q`
  have horth_sum :
      ((Q.totient : ℝ) *
        ((∑ p ∈ (Finset.Icc 1 ⌊u⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ZMod Q) = (a : ZMod Q)),
            Real.log p) - u / (Q.totient : ℝ)) : ℂ) =
      ∑ χ : DirichletCharacter ℂ Q,
        χ ((a⁻¹ : (ZMod Q)ˣ) : ZMod Q) *
          ((∑ p ∈ (Finset.Icc 1 ⌊u⌋₊).filter Nat.Prime, χ p * (Real.log p : ℂ)) -
            (if χ = 1 then (u : ℂ) else 0)) := by
    have hmain :
        (∑ χ : DirichletCharacter ℂ Q,
          χ ((a⁻¹ : (ZMod Q)ˣ) : ZMod Q) * (if χ = 1 then (u : ℂ) else 0)) = (u : ℂ) := by
      rw [Finset.sum_eq_single 1]
      · simp
      · intro χ _ hne
        simp [hne]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ 1))
    have hprimes :
        (∑ χ : DirichletCharacter ℂ Q,
          χ ((a⁻¹ : (ZMod Q)ˣ) : ZMod Q) *
            ∑ p ∈ (Finset.Icc 1 ⌊u⌋₊).filter Nat.Prime, χ p * (Real.log p : ℂ)) =
        (Q.totient : ℂ) *
          ∑ p ∈ (Finset.Icc 1 ⌊u⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ZMod Q) = (a : ZMod Q)),
            (Real.log p : ℂ) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hp_orth : ∀ p ∈ (Finset.Icc 1 ⌊u⌋₊).filter Nat.Prime,
          (∑ χ : DirichletCharacter ℂ Q,
            χ ((a⁻¹ : (ZMod Q)ˣ) : ZMod Q) * (χ p * (Real.log p : ℂ))) =
          if (p : ZMod Q) = (a : ZMod Q) then (Q.totient : ℂ) * (Real.log p : ℂ) else 0 := by
        intro p _
        have hpull : (∑ χ : DirichletCharacter ℂ Q,
            χ ((a⁻¹ : (ZMod Q)ˣ) : ZMod Q) * (χ p * (Real.log p : ℂ))) =
            (∑ χ : DirichletCharacter ℂ Q,
              χ ((a⁻¹ : (ZMod Q)ˣ) : ZMod Q) * χ (p : ZMod Q)) * (Real.log p : ℂ) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun χ _ ↦ by ring)
        rw [hpull, dirichlet_orthogonality_indicator a p]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hp_orth, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext p
      simp only [Finset.mem_filter, and_assoc]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, hprimes, hmain]
    push_cast
    have htot_ne : (Q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr htot_pos.ne'
    field_simp [htot_ne]
  have hnorm_tot :
      (Q.totient : ℝ) *
        |(∑ p ∈ (Finset.Icc 1 ⌊u⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ZMod Q) = (a : ZMod Q)),
            Real.log p) - u / (Q.totient : ℝ)| ≤
      (Q.totient : ℝ) * (C_MV * Real.sqrt u * (Real.log (2 * (Q : ℝ) * u)) ^ 2) := by
    have hlhs :
        (Q.totient : ℝ) *
          |(∑ p ∈ (Finset.Icc 1 ⌊u⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ZMod Q) = (a : ZMod Q)),
              Real.log p) - u / (Q.totient : ℝ)| =
        ‖((Q.totient : ℝ) *
          ((∑ p ∈ (Finset.Icc 1 ⌊u⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ZMod Q) = (a : ZMod Q)),
              Real.log p) - u / (Q.totient : ℝ)) : ℂ)‖ := by
      rw [← Complex.ofReal_div, ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, abs_of_pos htot_real_pos]
    rw [hlhs, horth_sum]
    calc
      ‖∑ χ : DirichletCharacter ℂ Q,
          χ ((a⁻¹ : (ZMod Q)ˣ) : ZMod Q) *
            ((∑ p ∈ (Finset.Icc 1 ⌊u⌋₊).filter Nat.Prime, χ p * (Real.log p : ℂ)) -
              (if χ = 1 then (u : ℂ) else 0))‖
        ≤ ∑ χ : DirichletCharacter ℂ Q,
            ‖χ ((a⁻¹ : (ZMod Q)ˣ) : ZMod Q) *
              ((∑ p ∈ (Finset.Icc 1 ⌊u⌋₊).filter Nat.Prime, χ p * (Real.log p : ℂ)) -
                (if χ = 1 then (u : ℂ) else 0))‖ := norm_sum_le _ _
      _ ≤ ∑ _χ : DirichletCharacter ℂ Q,
            (C_MV * Real.sqrt u * (Real.log (2 * (Q : ℝ) * u)) ^ 2) := by
          refine Finset.sum_le_sum (fun χ _ ↦ ?_)
          rw [norm_mul, norm_apply_unit_eq_one χ a⁻¹, one_mul]
          exact hMV Q χ u hu
      _ = (Q.totient : ℝ) * (C_MV * Real.sqrt u * (Real.log (2 * (Q : ℝ) * u)) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, card_dirichletCharacter_eq_totient Q, nsmul_eq_mul]
  exact le_of_mul_le_mul_left hnorm_tot htot_real_pos

/-- Exact `2`-adic divisibility of `q_aux - 1` when `q_aux ≡ 1 + 2 ^ (J + 1) [MOD 2 ^ (J + 2)]`
(`math/PAPER-readable.md` §6.2): `q_aux - 1 = 2 ^ (J + 1) * u` with `Odd u`, and `q_aux % 4 = 1`
whenever `1 ≤ J`. -/
theorem exact_two_pow_dvd_sub_one
    {q_aux J : ℕ} (hq_gt : 1 < q_aux)
    (hmod : q_aux ≡ 1 + 2 ^ (J + 1) [MOD 2 ^ (J + 2)]) :
    (∃ u : ℕ, Odd u ∧ q_aux - 1 = 2 ^ (J + 1) * u) ∧ (1 ≤ J → q_aux % 4 = 1) := by
  have hsub_mod : (q_aux - 1) % 2 ^ (J + 2) = 2 ^ (J + 1) := by
    have hlt : 2 ^ (J + 1) < 2 ^ (J + 2) :=
      pow_lt_pow_right₀ (by decide : 1 < 2) (by omega)
    have hmod_eq : q_aux % 2 ^ (J + 2) = (1 + 2 ^ (J + 1)) % 2 ^ (J + 2) := hmod
    have h1lt : 1 + 2 ^ (J + 1) ≤ 2 ^ (J + 2) := by
      rw [pow_succ]
      have hpos : 1 ≤ 2 ^ (J + 1) := pow_pos (by decide : 0 < 2) (J + 1)
      omega
    by_cases heq_top : 1 + 2 ^ (J + 1) = 2 ^ (J + 2)
    · have hJ0 : J + 1 = 0 := by
        have h2 : 2 ≤ 2 ^ (J + 1) := Nat.le_self_pow (by omega) 2
        rw [show 2 ^ (J + 2) = 2 ^ (J + 1) * 2 from pow_succ 2 (J + 1)] at heq_top
        omega
      omega
    · have hlt_strict : 1 + 2 ^ (J + 1) < 2 ^ (J + 2) := lt_of_le_of_ne h1lt heq_top
      rw [Nat.mod_eq_of_lt hlt_strict] at hmod_eq
      have hdiv := Nat.div_add_mod q_aux (2 ^ (J + 2))
      rw [hmod_eq] at hdiv
      have hsub_eq : q_aux - 1 = 2 ^ (J + 2) * (q_aux / 2 ^ (J + 2)) + 2 ^ (J + 1) := by omega
      rw [hsub_eq, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have hdvd1 : 2 ^ (J + 1) ∣ q_aux - 1 := by
    have hdiv := Nat.div_add_mod (q_aux - 1) (2 ^ (J + 2))
    rw [hsub_mod] at hdiv
    refine ⟨2 * ((q_aux - 1) / 2 ^ (J + 2)) + 1, ?_⟩
    calc
      q_aux - 1 = 2 ^ (J + 2) * ((q_aux - 1) / 2 ^ (J + 2)) + 2 ^ (J + 1) := hdiv.symm
      _ = (2 ^ (J + 1) * 2) * ((q_aux - 1) / 2 ^ (J + 2)) + 2 ^ (J + 1) := by rw [pow_succ]
      _ = 2 ^ (J + 1) * (2 * ((q_aux - 1) / 2 ^ (J + 2)) + 1) := by ring
  obtain ⟨u, hu_eq⟩ := hdvd1
  have hu_odd : Odd u := by
    by_contra hu_even
    obtain ⟨v, rfl⟩ := Nat.not_odd_iff_even.mp hu_even
    have hdvd2 : 2 ^ (J + 2) ∣ q_aux - 1 := by
      refine ⟨v, ?_⟩
      rw [hu_eq]
      ring
    have hzero : (q_aux - 1) % 2 ^ (J + 2) = 0 := Nat.mod_eq_zero_of_dvd hdvd2
    have hpos : 0 < 2 ^ (J + 1) := pow_pos (by decide : 0 < 2) (J + 1)
    omega
  refine ⟨⟨u, hu_odd, hu_eq⟩, fun hJ1 ↦ ?_⟩
  have h4_dvd : 4 ∣ 2 ^ (J + 1) := by
    have h2le : 2 ≤ J + 1 := by omega
    simpa using Nat.pow_dvd_pow 2 h2le
  have h4_sub : 4 ∣ q_aux - 1 := dvd_trans h4_dvd ⟨u, hu_eq⟩
  omega

end RealQuadraticHecke.AuxPrimes
