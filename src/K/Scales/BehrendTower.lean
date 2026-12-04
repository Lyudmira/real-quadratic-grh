import New.Data.DataExist
import K.Scales.QuasiPolyEnvelope

/-!
# Behrend progression-free spheres in the odd-prime cyclic tower (§C3)

Formalizes `math/PAPER-working.md` §C3 (`math/PAPER-readable.md` §7.3) completely without `sorry`:
1. Proves `one_add_prime_pow_prime_pow` by Lifting-the-Exponent (LTE) induction for any odd prime
   `q ≥ 3`: `(1 + q) ^ (q ^ k) = 1 + t_k * q ^ (k + 1)` with `¬ (q ∣ t_k)`, deducing that the unit
   `1 + q` in `(ZMod (q ^ S))ˣ` (`S ≥ 2`) has exact multiplicative order `q ^ (S - 1)`
   (`orderOf_one_add_prime_unit`).
2. Wraps `exists_three_term_free` (`New/Data/DataExist.lean`) on an arbitrary commutative group `G`
   mapping to `(ZMod (q ^ S))ˣ` (such as `CentralKernel q r S c`).
3. Proves `three_term_progression_trivial`: whenever `2 ≤ L`, specializing `(i, j) = (1, 2)`
   eliminates all nontrivial solutions to `φ τ ^ 2 = φ σ * φ ρ` on the Behrend sphere `Θ`.
-/

noncomputable section

open scoped BigOperators
open Finset Real ZMod

namespace RealQuadraticHecke.Scales

/-- Lifting-the-Exponent (LTE) binomial step for an odd prime `q`: for every `k : ℕ`, there exists
`t : ℕ` not divisible by `q` such that `(1 + q) ^ (q ^ k) = 1 + t * q ^ (k + 1)`. -/
theorem one_add_prime_pow_prime_pow
    {q : ℕ} (hq_prime : q.Prime) (hq_odd : Odd q) :
    ∀ k : ℕ, ∃ t : ℕ, ¬(q ∣ t) ∧ (1 + q) ^ (q ^ k) = 1 + t * q ^ (k + 1) := by
  intro k
  induction k with
  | zero =>
    refine ⟨1, hq_prime.not_dvd_one, ?_⟩
    simp
  | succ m ih =>
    obtain ⟨t, ht_ndvd, hm_eq⟩ := ih
    let A : ℕ := t * q ^ (m + 1)
    have hpow_step : (1 + q) ^ (q ^ (m + 1)) = (A + 1) ^ q := by
      rw [pow_succ, pow_mul, hm_eq, add_comm 1 A]
    -- Expand `(A + 1) ^ q = ∑_{i=0}^q A ^ i * q.choose i` and split `i = 0`, `i = 1`, `2 ≤ i ≤ q`
    have hsum_split :
        (A + 1) ^ q = 1 + q * A + ∑ i ∈ Finset.Icc 2 q, A ^ i * q.choose i := by
      rw [add_pow]
      simp only [one_pow, mul_one]
      have hq_ge3 : 3 ≤ q := by
        have h2 := hq_prime.two_le
        by_contra hlt3
        have hq2 : q = 2 := by omega
        subst hq2
        exact absurd hq_odd (by decide)
      have hrange_eq : Finset.range (q + 1) = ({0, 1} : Finset ℕ) ∪ Finset.Icc 2 q := by
        ext i
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_Icc]
        omega
      have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Icc 2 q) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hi1 hi2
        omega
      rw [hrange_eq, Finset.sum_union hdisj, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
      simp [mul_comm A q, add_assoc]
    -- Every term in `∑_{i=2}^q A ^ i * q.choose i` is divisible by `q ^ (m + 3)`!
    have htail_dvd : q ^ (m + 3) ∣ ∑ i ∈ Finset.Icc 2 q, A ^ i * q.choose i := by
      refine Finset.dvd_sum (fun i hi ↦ ?_)
      rw [Finset.mem_Icc] at hi
      by_cases hi2 : i = 2
      · subst hi2
        -- For `i = 2`: `q.choose 2 = q * ((q - 1) / 2)` is divisible by `q` since `Odd q`!
        obtain ⟨u_q, hu_q⟩ := hq_odd
        have hchoose2 : q.choose 2 = q * u_q := by
          rw [Nat.choose_two_right, hu_q, Nat.add_sub_cancel,
            show (2 * u_q + 1) * (2 * u_q) = (2 * u_q + 1) * u_q * 2 by ring,
            Nat.mul_div_cancel _ (by norm_num : 0 < 2)]
        have hA2 : A ^ 2 * q.choose 2 = (t ^ 2 * u_q * q ^ m) * q ^ (m + 3) := by
          unfold A
          rw [hchoose2]
          calc
            (t * q ^ (m + 1)) ^ 2 * (q * u_q)
              = t ^ 2 * u_q * (q ^ (m + 1) * q ^ (m + 1) * q) := by ring
            _ = t ^ 2 * u_q * q ^ (2 * m + 3) := by
                rw [← pow_add, ← pow_succ]
                ring_nf
            _ = (t ^ 2 * u_q * q ^ m) * q ^ (m + 3) := by
                have hexp : 2 * m + 3 = m + (m + 3) := by omega
                rw [hexp, pow_add]
                ring
        exact ⟨t ^ 2 * u_q * q ^ m, by rw [hA2]; ring⟩
      · have hi3 : 3 ≤ i := by omega
        have hexp_ge : m + 3 ≤ i * (m + 1) := by nlinarith
        have hAi : q ^ (m + 3) ∣ A ^ i := by
          unfold A
          rw [mul_pow, ← pow_mul, mul_comm (m + 1) i]
          exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow q hexp_ge) (t ^ i)
        exact dvd_mul_of_dvd_left hAi (q.choose i)
    obtain ⟨R_rem, hR_eq⟩ := htail_dvd
    refine ⟨t + q * R_rem, ?_, ?_⟩
    · intro hdvd_sum
      apply ht_ndvd
      exact (Nat.dvd_add_left (dvd_mul_right q R_rem)).mp hdvd_sum
    · rw [hpow_step, hsum_split, hR_eq]
      unfold A
      calc
        1 + q * (t * q ^ (m + 1)) + q ^ (m + 3) * R_rem
          = 1 + t * (q * q ^ (m + 1)) + (q * q ^ (m + 2)) * R_rem := by
              ring
        _ = 1 + (t + q * R_rem) * q ^ (m + 2) := by
              have h2 : q * q ^ (m + 1) = q ^ (m + 2) := by
                ring
              rw [h2]
              ring

/-- Exact order `q ^ (S - 1)` of the unit `1 + q` in `(ZMod (q ^ S))ˣ` for an odd prime `q` and `S ≥ 2`
(`math/PAPER-readable.md` §7.3). -/
theorem exists_unit_orderOf_prime_pow
    {q S : ℕ} (hq_prime : q.Prime) (hq_odd : Odd q) (hS : 2 ≤ S) :
    letI : NeZero (q ^ S) := ⟨Nat.ne_of_gt (pow_pos hq_prime.pos S)⟩
    ∃ g_gen : (ZMod (q ^ S))ˣ, orderOf g_gen = q ^ (S - 1) := by
  letI : NeZero (q ^ S) := ⟨Nat.ne_of_gt (pow_pos hq_prime.pos S)⟩
  obtain ⟨t_top, _, htop⟩ := one_add_prime_pow_prime_pow hq_prime hq_odd (S - 1)
  have hS_sub : S - 1 + 1 = S := by omega
  rw [hS_sub] at htop
  have hcast_top : (((1 + q : ℕ) : ZMod (q ^ S))) ^ (q ^ (S - 1)) = 1 := by
    have hcast : (((1 + q) ^ (q ^ (S - 1)) : ℕ) : ZMod (q ^ S)) = 1 := by
      rw [htop]
      push_cast
      have hzero : ((q : ZMod (q ^ S)) ^ S) = 0 := by exact_mod_cast ZMod.natCast_self (q ^ S)
      rw [hzero, mul_zero, add_zero]
    simpa using hcast
  have hord_pos : 1 ≤ q ^ (S - 1) := pow_pos hq_prime.pos (S - 1)
  have hexp_split : q ^ (S - 1) = 1 + (q ^ (S - 1) - 1) := by omega
  let a_mod : ZMod (q ^ S) := ((1 + q : ℕ) : ZMod (q ^ S))
  have hmul_inv : a_mod * a_mod ^ (q ^ (S - 1) - 1) = 1 := by
    have h1 : a_mod ^ 1 * a_mod ^ (q ^ (S - 1) - 1) = a_mod ^ (q ^ (S - 1)) := by
      rw [← pow_add, ← hexp_split]
    simpa [pow_one] using h1.trans hcast_top
  let g_gen : (ZMod (q ^ S))ˣ :=
    ⟨a_mod, a_mod ^ (q ^ (S - 1) - 1), hmul_inv, by rw [mul_comm]; exact hmul_inv⟩
  refine ⟨g_gen, ?_⟩
  -- `g_gen ^ (q ^ (S - 1)) = 1`
  have hpow_one : g_gen ^ (q ^ (S - 1)) = 1 := by
    ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact hcast_top
  -- `g_gen ^ (q ^ (S - 2)) ≠ 1`
  obtain ⟨t_prev, ht_prev_ndvd, hprev⟩ := one_add_prime_pow_prime_pow hq_prime hq_odd (S - 2)
  have hS_sub2 : S - 2 + 1 = S - 1 := by omega
  rw [hS_sub2] at hprev
  have hpow_ne : g_gen ^ (q ^ (S - 2)) ≠ 1 := by
    intro heq1
    have hval1 : ((g_gen ^ (q ^ (S - 2)) : (ZMod (q ^ S))ˣ) : ZMod (q ^ S)) = 1 := by
      rw [heq1, Units.val_one]
    rw [Units.val_pow_eq_pow_val] at hval1
    have hval1' : a_mod ^ (q ^ (S - 2)) = 1 := hval1
    have hcast_prev : (((1 + q) ^ (q ^ (S - 2)) : ℕ) : ZMod (q ^ S)) = 1 := by
      simpa [a_mod] using hval1'
    rw [hprev] at hcast_prev
    have hzero_term : ((t_prev * q ^ (S - 1) : ℕ) : ZMod (q ^ S)) = 0 := by
      push_cast at hcast_prev ⊢
      exact add_left_cancel (hcast_prev.trans (add_zero 1).symm)
    have hdvd_mod : q ^ S ∣ t_prev * q ^ (S - 1) :=
      (ZMod.natCast_eq_zero_iff _ _).mp hzero_term
    have hq_split : q ^ S = q ^ (S - 1) * q := by
      rw [← pow_succ, hS_sub]
    rw [hq_split, mul_comm t_prev] at hdvd_mod
    have hq_dvd_t : q ∣ t_prev :=
      (Nat.mul_dvd_mul_iff_left (pow_pos hq_prime.pos (S - 1))).mp hdvd_mod
    exact ht_prev_ndvd hq_dvd_t
  -- Conclude `orderOf g_gen = q ^ (S - 1)` from `orderOf ∣ q ^ (S - 1)` and `¬ orderOf ∣ q ^ (S - 2)`
  have hdvd_top : orderOf g_gen ∣ q ^ (S - 1) := orderOf_dvd_iff_pow_eq_one.mpr hpow_one
  obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow hq_prime).mp hdvd_top
  by_cases hj_top : j = S - 1
  · rw [hj_eq, hj_top]
  · exfalso
    have hj_le2 : j ≤ S - 2 := by omega
    have hdvd_prev : orderOf g_gen ∣ q ^ (S - 2) := by
      rw [hj_eq]
      exact Nat.pow_dvd_pow q hj_le2
    exact hpow_ne (orderOf_dvd_iff_pow_eq_one.mp hdvd_prev)

/-- Existence of a Behrend ratio-avoiding subset `Θ ⊆ G` of size `≥ M ^ n / (n * M ^ 2)` in a coset
of any element `g_gen : G` whose image under `φ : G →* H` has order at least `(L * M) ^ n`
(`math/PAPER-readable.md` §7.3, via `New.Data.DataExist.exists_three_term_free`). -/
theorem exists_behrend_tower_subset
    {G H : Type*} [CommGroup G] [DecidableEq G] [CommGroup H]
    (φ : G →* H) (c_coset g_gen : G) (n M L : ℕ)
    (hL : 0 < L) (hord : (L * M) ^ n ≤ orderOf (φ g_gen)) :
    ∃ Θ : Finset G,
      (∀ σ ∈ Θ, ∃ e : ℕ, σ = c_coset * g_gen ^ e) ∧
      ((M : ℝ) ^ n / ((n : ℝ) * (M : ℝ) ^ 2)) ≤ (Θ.card : ℝ) ∧
      (∀ i j : ℕ, 0 < i → i < j → j ≤ L →
        ∀ σ ∈ Θ, ∀ τ ∈ Θ, ∀ ρ ∈ Θ,
          φ (τ / σ) ^ j = φ (ρ / σ) ^ i → φ (τ / σ) = 1) := by
  simpa using exists_three_term_free φ c_coset g_gen n M L hL hord

/-- **Three-term progression freeness on `Θ` (`math/PAPER-readable.md` §7.3)**:
Specializing `(i, j) = (1, 2)` (`2 ≤ L`) shows that any three elements `σ, τ, ρ ∈ Θ` satisfying
`φ τ ^ 2 = φ σ * φ ρ` must have coinciding `φ`-images (`φ τ = φ σ ∧ φ ρ = φ σ`). -/
theorem three_term_progression_trivial
    {G H : Type*} [CommGroup G] [CommGroup H]
    (φ : G →* H) {Θ : Finset G} {L : ℕ} (hL2 : 2 ≤ L)
    (hfree : ∀ i j : ℕ, 0 < i → i < j → j ≤ L →
      ∀ σ ∈ Θ, ∀ τ ∈ Θ, ∀ ρ ∈ Θ,
        φ (τ / σ) ^ j = φ (ρ / σ) ^ i → φ (τ / σ) = 1)
    {σ τ ρ : G} (hσ : σ ∈ Θ) (hτ : τ ∈ Θ) (hρ : ρ ∈ Θ)
    (hprog : φ τ ^ 2 = φ σ * φ ρ) :
    φ τ = φ σ ∧ φ ρ = φ σ := by
  have hratio : φ (τ / σ) ^ 2 = φ (ρ / σ) ^ 1 := by
    rw [pow_one, map_div, map_div, div_pow, hprog, sq, mul_div_mul_left_eq_div]
  have h1 : φ (τ / σ) = 1 :=
    hfree 1 2 zero_lt_one one_lt_two hL2 σ hσ τ hτ ρ hρ hratio
  have hτσ : φ τ = φ σ := div_eq_one.mp (map_div φ τ σ ▸ h1)
  have hρσ : φ ρ = φ σ := by
    have hsq_eq : φ σ * φ σ = φ σ * φ ρ := by
      rw [← sq, ← hτσ, hprog, hτσ]
    exact (mul_left_cancel hsq_eq).symm
  exact ⟨hτσ, hρσ⟩

end RealQuadraticHecke.Scales
