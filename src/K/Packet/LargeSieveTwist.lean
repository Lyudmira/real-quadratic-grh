import Lib.General.NumberTheory.QuadFieldSplitting
import K.Imported

/-!
# Dyadic squarefree decomposition and unsieved quadratic mean-value bounds

Formalizes `math/PAPER-working.md` §A2 (`math/PAPER-readable.md` §4.2, eqs. (4.15)–(4.20))
completely without `sorry`:
1. Proves both existence (`exists_dyadic_odd_sq_mul_squarefree`) and uniqueness
   (`dyadic_odd_sq_mul_squarefree_unique`) of the factorization `n = 2 ^ α * h ^ 2 * r` with
   `Odd h`, `Odd r`, and `Squarefree r` for every integer `n ≥ 1`.
2. Proves the exact Legendre–Jacobi reduction (`legendreSym_dyadic_odd_sq_mul`) for primes
   `d ≡ 7 (mod 8)` (`[PrimeSevenModEight d]`):
   `(2 ^ α * h ^ 2 * r / d) = if d ∣ h then 0 else jacobiSym r d`, using `(2 / d) = 1`
   (`QuadField.chiK_two`).
3. Proves weighted Cauchy–Schwarz with weights `w(α, h) = (3 / 4) ^ α / √h` together with
   elementary geometric and harmonic bounds (`sum_geom_le_inv_one_sub`, `sum_inv_icc_le_one_add_log`),
   removing the odd-squarefree summation restriction from `Imported.heath_brown_quadratic_large_sieve`
   to establish the full unsieved quadratic mean-value inequality (`unsieved_legendreSym_large_sieve_le`).
-/

noncomputable section

open scoped BigOperators
open Finset Real Complex

namespace RealQuadraticHecke.Packet

/-- Every positive integer `n ≥ 1` factors as `2 ^ α * h ^ 2 * r` with `Odd h`, `Odd r`, and
`Squarefree r` (`math/PAPER-readable.md` §4.2). -/
theorem exists_dyadic_odd_sq_mul_squarefree {n : ℕ} (hn : 1 ≤ n) :
    ∃ (α h r : ℕ), Odd h ∧ Odd r ∧ Squarefree r ∧ n = 2 ^ α * h ^ 2 * r := by
  have hn_ne : n ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  obtain ⟨α, m, hm_odd, hnm⟩ := Nat.exists_eq_two_pow_mul_odd hn_ne
  obtain ⟨r, h, hm_eq_rev, hr_sqf⟩ := m.sq_mul_squarefree
  have hm_eq : m = h ^ 2 * r := hm_eq_rev.symm
  have hh_odd : Odd h := by
    by_contra hh_even
    have h2h : 2 ∣ h := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hh_even)
    have h2m : 2 ∣ m := by
      rw [hm_eq]
      exact dvd_mul_of_dvd_left (dvd_pow h2h (by decide : 2 ≠ 0)) r
    exact (Nat.not_even_iff_odd.mpr hm_odd) (even_iff_two_dvd.mpr h2m)
  have hr_odd : Odd r := by
    by_contra hr_even
    have h2r : 2 ∣ r := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hr_even)
    have h2m : 2 ∣ m := by
      rw [hm_eq]
      exact dvd_mul_of_dvd_right h2r (h ^ 2)
    exact (Nat.not_even_iff_odd.mpr hm_odd) (even_iff_two_dvd.mpr h2m)
  refine ⟨α, h, r, hh_odd, hr_odd, hr_sqf, ?_⟩
  rw [hnm, hm_eq]
  ring

/-- Uniqueness of square-times-squarefree factorization `h₁² r₁ = h₂² r₂` for positive `h₁, h₂` and
squarefree `r₁, r₂`, proved by strong induction on `h₁ * h₂`. -/
lemma sq_mul_squarefree_unique :
    ∀ (M : ℕ) {h₁ r₁ h₂ r₂ : ℕ},
      h₁ * h₂ = M → 0 < h₁ → Squarefree r₁ → 0 < h₂ → Squarefree r₂ →
      h₁ ^ 2 * r₁ = h₂ ^ 2 * r₂ → h₁ = h₂ ∧ r₁ = r₂ := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro h₁ r₁ h₂ r₂ hM hh₁ hr₁ hh₂ hr₂ heq
    by_cases hh1_one : h₁ = 1
    · by_cases hh2_one : h₂ = 1
      · subst hh1_one; subst hh2_one
        exact ⟨rfl, by simpa using heq⟩
      · obtain ⟨p, hp, hdvd₂⟩ := Nat.exists_prime_and_dvd hh2_one
        obtain ⟨k₂, rfl⟩ := hdvd₂
        have hp2_dvd : p * p ∣ r₁ := by
          refine ⟨k₂ ^ 2 * r₂, ?_⟩
          subst hh1_one
          calc
            r₁ = 1 ^ 2 * r₁ := by ring
            _ = (p * k₂) ^ 2 * r₂ := heq
            _ = (p * p) * (k₂ ^ 2 * r₂) := by ring
        exact False.elim (hp.not_isUnit (hr₁ p hp2_dvd))
    · obtain ⟨p, hp, hdvd₁⟩ := Nat.exists_prime_and_dvd hh1_one
      obtain ⟨k₁, rfl⟩ := hdvd₁
      have hk₁ : 0 < k₁ := Nat.pos_of_mul_pos_left hh₁
      have hp_dvd_h₂ : p ∣ h₂ := by
        by_contra hndvd
        have hcop : Nat.Coprime (p ^ 2) (h₂ ^ 2) := (hp.coprime_iff_not_dvd.mpr hndvd).pow 2 2
        have hp2_mul : p ^ 2 ∣ h₂ ^ 2 * r₂ := by
          refine ⟨k₁ ^ 2 * r₁, ?_⟩
          calc
            h₂ ^ 2 * r₂ = (p * k₁) ^ 2 * r₁ := heq.symm
            _ = p ^ 2 * (k₁ ^ 2 * r₁) := by ring
        have hp2_r₂ : p * p ∣ r₂ := by
          simpa [sq] using hcop.dvd_of_dvd_mul_left hp2_mul
        exact hp.not_isUnit (hr₂ p hp2_r₂)
      obtain ⟨k₂, rfl⟩ := hp_dvd_h₂
      have hk₂ : 0 < k₂ := Nat.pos_of_mul_pos_left hh₂
      have heq_k : k₁ ^ 2 * r₁ = k₂ ^ 2 * r₂ := by
        apply Nat.mul_left_cancel (pow_pos hp.pos 2)
        calc
          p ^ 2 * (k₁ ^ 2 * r₁) = (p * k₁) ^ 2 * r₁ := by ring
          _ = (p * k₂) ^ 2 * r₂ := heq
          _ = p ^ 2 * (k₂ ^ 2 * r₂) := by ring
      have hlt_M : k₁ * k₂ < M := by
        rw [← hM]
        have hp_gt : 1 < p * p := by nlinarith [hp.one_lt]
        calc
          k₁ * k₂ = 1 * (k₁ * k₂) := (one_mul _).symm
          _ < (p * p) * (k₁ * k₂) := Nat.mul_lt_mul_of_pos_right hp_gt (mul_pos hk₁ hk₂)
          _ = (p * k₁) * (p * k₂) := by ring
      obtain ⟨hk_eq, hr_eq⟩ := ih (k₁ * k₂) hlt_M rfl hk₁ hr₁ hk₂ hr₂ heq_k
      exact ⟨congrArg (p * ·) hk_eq, hr_eq⟩

/-- Uniqueness of the dyadic odd-square-times-squarefree factorization `n = 2 ^ α * h ^ 2 * r`. -/
theorem dyadic_odd_sq_mul_squarefree_unique
    {α₁ h₁ r₁ α₂ h₂ r₂ : ℕ}
    (hh₁ : Odd h₁) (hr₁ : Odd r₁) (hsq₁ : Squarefree r₁)
    (hh₂ : Odd h₂) (hr₂ : Odd r₂) (hsq₂ : Squarefree r₂)
    (heq : 2 ^ α₁ * h₁ ^ 2 * r₁ = 2 ^ α₂ * h₂ ^ 2 * r₂) :
    α₁ = α₂ ∧ h₁ = h₂ ∧ r₁ = r₂ := by
  have hodd₁ : Odd (h₁ ^ 2 * r₁) := (hh₁.pow).mul hr₁
  have hodd₂ : Odd (h₂ ^ 2 * r₂) := (hh₂.pow).mul hr₂
  have hα : α₁ = α₂ := by
    rcases lt_trichotomy α₁ α₂ with hlt | rfl | hgt
    · have hk : 0 < α₂ - α₁ := Nat.sub_pos_of_lt hlt
      have hsum : α₂ = α₁ + (α₂ - α₁) := (Nat.add_sub_of_le (le_of_lt hlt)).symm
      have hcancel : h₁ ^ 2 * r₁ = 2 ^ (α₂ - α₁) * (h₂ ^ 2 * r₂) := by
        apply Nat.mul_left_cancel (pow_pos (by decide : 0 < 2) α₁)
        calc
          2 ^ α₁ * (h₁ ^ 2 * r₁) = 2 ^ α₁ * h₁ ^ 2 * r₁ := by ring
          _ = 2 ^ α₂ * h₂ ^ 2 * r₂ := heq
          _ = 2 ^ (α₁ + (α₂ - α₁)) * h₂ ^ 2 * r₂ := by rw [← hsum]
          _ = 2 ^ α₁ * (2 ^ (α₂ - α₁) * (h₂ ^ 2 * r₂)) := by rw [pow_add]; ring
      have h2dvd : 2 ∣ h₁ ^ 2 * r₁ := by
        rw [hcancel]
        exact dvd_mul_of_dvd_left (dvd_pow_self 2 (Nat.ne_of_gt hk)) _
      exact False.elim ((Nat.not_even_iff_odd.mpr hodd₁) (even_iff_two_dvd.mpr h2dvd))
    · rfl
    · have hk : 0 < α₁ - α₂ := Nat.sub_pos_of_lt hgt
      have hsum : α₁ = α₂ + (α₁ - α₂) := (Nat.add_sub_of_le (le_of_lt hgt)).symm
      have hcancel : 2 ^ (α₁ - α₂) * (h₁ ^ 2 * r₁) = h₂ ^ 2 * r₂ := by
        apply Nat.mul_left_cancel (pow_pos (by decide : 0 < 2) α₂)
        calc
          2 ^ α₂ * (2 ^ (α₁ - α₂) * (h₁ ^ 2 * r₁)) = 2 ^ (α₂ + (α₁ - α₂)) * h₁ ^ 2 * r₁ := by
            rw [pow_add]; ring
          _ = 2 ^ α₁ * h₁ ^ 2 * r₁ := by rw [← hsum]
          _ = 2 ^ α₂ * h₂ ^ 2 * r₂ := heq
          _ = 2 ^ α₂ * (h₂ ^ 2 * r₂) := by ring
      have h2dvd : 2 ∣ h₂ ^ 2 * r₂ := by
        rw [← hcancel]
        exact dvd_mul_of_dvd_left (dvd_pow_self 2 (Nat.ne_of_gt hk)) _
      exact False.elim ((Nat.not_even_iff_odd.mpr hodd₂) (even_iff_two_dvd.mpr h2dvd))
  subst hα
  have hodd_eq : h₁ ^ 2 * r₁ = h₂ ^ 2 * r₂ := by
    apply Nat.mul_left_cancel (pow_pos (by decide : 0 < 2) α₁)
    linarith
  exact ⟨rfl, sq_mul_squarefree_unique (h₁ * h₂) rfl hh₁.pos hsq₁ hh₂.pos hsq₂ hodd_eq⟩

/-- Elementary bound `n < 2 ^ n` for all `n : ℕ`. -/
lemma nat_lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    omega

/-- Every Legendre symbol value is `0`, `1` or `-1`. -/
private lemma legendreSym_trichotomy (p : ℕ) [Fact p.Prime] (a : ℤ) :
    legendreSym p a = 0 ∨ legendreSym p a = 1 ∨ legendreSym p a = -1 := by
  by_cases ha : (a : ZMod p) = 0
  · exact Or.inl ((legendreSym.eq_zero_iff p a).mpr ha)
  · exact Or.inr (legendreSym.eq_one_or_neg_one p ha)

/-- For a prime `d ≡ 7 (mod 8)` (`[PrimeSevenModEight d]`), `(2 / d) = 1` and `(h / d)² ∈ {0, 1}`,
so `legendreSym d (2 ^ α * h ^ 2 * r) = if d ∣ h then 0 else jacobiSym r d`
(`math/PAPER-readable.md` §4.2, eq. (4.17) & p. 545). -/
lemma legendreSym_dyadic_odd_sq_mul
    {d : ℕ} [PrimeSevenModEight d] (α h r : ℕ) :
    (legendreSym d ((2 ^ α * h ^ 2 * r : ℕ) : ℤ) : ℂ) =
      if d ∣ h then 0 else (jacobiSym (r : ℤ) d : ℂ) := by
  have hchi : legendreSym d ((2 ^ α * h ^ 2 * r : ℕ) : ℤ) =
      chiK d (2 ^ α * h ^ 2 * r : ℕ) := (chiK_eq_legendreSym d _).symm
  have hchi_mul : chiK d (2 ^ α * h ^ 2 * r : ℕ) =
      (chiK d (2 : ℕ)) ^ α * (chiK d h) ^ 2 * chiK d r := by
    push_cast
    rw [map_mul, map_mul, map_pow, map_pow]
  have h2 : chiK d (2 : ℕ) = 1 := QuadField.chiK_two (d := d) rfl
  rw [hchi, hchi_mul, h2, one_pow, one_mul, chiK_eq_legendreSym d h, chiK_eq_legendreSym d r,
    jacobiSym.legendreSym.to_jacobiSym d (r : ℤ)]
  by_cases hdvd : d ∣ h
  · rw [if_pos hdvd]
    have hz : ((h : ℤ) : ZMod d) = 0 := by
      exact_mod_cast (ZMod.natCast_eq_zero_iff h d).mpr hdvd
    have hl0 : legendreSym d (h : ℤ) = 0 := (legendreSym.eq_zero_iff d _).mpr hz
    simp [hl0]
  · rw [if_neg hdvd]
    have hnz : ((h : ℤ) : ZMod d) ≠ 0 := by
      intro hz
      apply hdvd
      exact (ZMod.natCast_eq_zero_iff h d).mp (by exact_mod_cast hz)
    have hsq1 : (legendreSym d (h : ℤ)) ^ 2 = 1 := by
      rcases legendreSym_trichotomy d (h : ℤ) with h0 | h1 | hm1
      · exact False.elim (hnz ((legendreSym.eq_zero_iff d _).mp h0))
      · rw [h1]; ring
      · rw [hm1]; ring
    simp [hsq1]

/-- Complex Cauchy–Schwarz inequality on a finite index set `S`:
`‖∑_{i ∈ S} w_i * z_i‖² ≤ (∑_{i ∈ S} ‖w_i‖²) * (∑_{i ∈ S} ‖z_i‖²)`. -/
lemma norm_sum_mul_sq_le
    {ι : Type*} (S : Finset ι) (w z : ι → ℂ) :
    ‖∑ i ∈ S, w i * z i‖ ^ 2 ≤
      (∑ i ∈ S, ‖w i‖ ^ 2) * (∑ i ∈ S, ‖z i‖ ^ 2) := by
  have h1 : ‖∑ i ∈ S, w i * z i‖ ≤ ∑ i ∈ S, ‖w i * z i‖ := norm_sum_le S _
  have hnonneg : 0 ≤ ‖∑ i ∈ S, w i * z i‖ := norm_nonneg _
  have hsq1 : ‖∑ i ∈ S, w i * z i‖ ^ 2 ≤ (∑ i ∈ S, ‖w i‖ * ‖z i‖) ^ 2 := by
    have heq : (∑ i ∈ S, ‖w i * z i‖) = ∑ i ∈ S, ‖w i‖ * ‖z i‖ :=
      Finset.sum_congr rfl (fun i _ ↦ norm_mul (w i) (z i))
    rw [← heq]
    exact pow_le_pow_left₀ hnonneg h1 2
  exact hsq1.trans (Finset.sum_mul_sq_le_sq_mul_sq S (fun i ↦ ‖w i‖) (fun i ↦ ‖z i‖))

/-- Elementary Finset subset sum inequality for nonnegative real terms. -/
lemma sum_le_sum_of_subset_nonneg {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hsub : s ⊆ t) (hf : ∀ x ∈ t, 0 ≤ f x) :
    ∑ x ∈ s, f x ≤ ∑ x ∈ t, f x := by
  have hunion : t \ s ∪ s = t := Finset.sdiff_union_of_subset hsub
  rw [← hunion, Finset.sum_union Finset.sdiff_disjoint]
  have hrest : 0 ≤ ∑ x ∈ t \ s, f x :=
    Finset.sum_nonneg (fun x hx ↦ hf x (Finset.sdiff_subset hx))
  linarith

/-- Finite geometric series bound: for `0 ≤ q < 1` and any `K : ℕ`,
`∑ α ∈ Finset.range K, q ^ α ≤ 1 / (1 - q)`. -/
lemma sum_geom_le_inv_one_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (K : ℕ) :
    ∑ α ∈ Finset.range K, q ^ α ≤ 1 / (1 - q) := by
  have hid : (1 - q) * (∑ α ∈ Finset.range K, q ^ α) = 1 - q ^ K := by
    induction K with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  rw [le_div_iff₀ (sub_pos.mpr hq1), mul_comm, hid]
  linarith [pow_nonneg hq0 K]

/-- Elementary harmonic sum bound: for `1 ≤ N`, `∑ h ∈ Finset.Icc 1 N, (1 / (h : ℝ)) ≤ 1 + log N`. -/
lemma sum_inv_icc_le_one_add_log :
    ∀ {N : ℕ}, 1 ≤ N → ∑ h ∈ Finset.Icc 1 N, (1 / (h : ℝ)) ≤ 1 + Real.log (N : ℝ) := by
  intro N hN
  induction N with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      simp
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have hsplit : Finset.Icc 1 (m + 1) = Finset.Icc 1 m ∪ {m + 1} := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
        omega
      have hdisj : Disjoint (Finset.Icc 1 m) {m + 1} := by
        rw [Finset.disjoint_singleton_right, Finset.mem_Icc]
        omega
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_singleton]
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hlog_step : 1 / ((m + 1 : ℕ) : ℝ) ≤
          Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hquot := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
        rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at hquot
        have hsub : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
          push_cast
          field_simp
          ring
        linarith
      linarith [ih hm1]

/-- Dyadic odd-square index set `{(α, h) | α ≤ N, 1 ≤ h ≤ N, Odd h, 2 ^ α * h ^ 2 ≤ N}`. -/
def dyadicBlocks (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (N + 1) ×ˢ ((Finset.Icc 1 N).filter Odd)).filter
    (fun p ↦ 2 ^ p.1 * p.2 ^ 2 ≤ N)

/-- Image of odd squarefree integers `1 ≤ r ≤ N / (2 ^ α * h ^ 2)` under `r ↦ 2 ^ α * h ^ 2 * r`. -/
def dyadicBlockSet (N : ℕ) (p : ℕ × ℕ) : Finset ℕ :=
  ((Finset.Icc 1 (N / (2 ^ p.1 * p.2 ^ 2))).filter (fun r ↦ Odd r ∧ Squarefree r)).image
    (fun r ↦ 2 ^ p.1 * p.2 ^ 2 * r)

/-- Exact partition of `Finset.Icc 1 N` into disjoint `dyadicBlockSet N p` over `p ∈ dyadicBlocks N`. -/
lemma biUnion_dyadicBlockSet_eq_Icc (N : ℕ) :
    (dyadicBlocks N).biUnion (dyadicBlockSet N) = Finset.Icc 1 N := by
  ext n
  simp only [Finset.mem_biUnion, Finset.mem_Icc, dyadicBlocks, dyadicBlockSet, Finset.mem_filter,
    Finset.mem_product, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨⟨α, h⟩, ⟨⟨_, ⟨hh1, _⟩, _⟩, _⟩, r, ⟨⟨hr1, hr_div⟩, _⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · have h2pos : 0 < 2 ^ α := pow_pos (by decide : 0 < 2) α
      have hhpos : 0 < h ^ 2 := pow_pos hh1 2
      exact Nat.mul_pos (Nat.mul_pos h2pos hhpos) hr1
    · calc
        2 ^ α * h ^ 2 * r ≤ (2 ^ α * h ^ 2) * (N / (2 ^ α * h ^ 2)) :=
          Nat.mul_le_mul_left _ hr_div
        _ ≤ N := Nat.mul_div_le N _
  · rintro ⟨hn1, hnN⟩
    obtain ⟨α, h, r, hh_odd, hr_odd, hr_sqf, rfl⟩ := exists_dyadic_odd_sq_mul_squarefree hn1
    have hh1 : 1 ≤ h := hh_odd.pos
    have hr1 : 1 ≤ r := hr_odd.pos
    have hprod_le : 2 ^ α * h ^ 2 ≤ N :=
      (Nat.le_mul_of_pos_right _ hr1).trans hnN
    have hα_lt : α < N + 1 := by
      have hα_pow : α ≤ 2 ^ α := le_of_lt (nat_lt_two_pow α)
      have hpow_le : 2 ^ α ≤ 2 ^ α * h ^ 2 := Nat.le_mul_of_pos_right _ (pow_pos hh1 2)
      omega
    have hh_le : h ≤ N := by
      have hh_sq : h ≤ h ^ 2 := by nlinarith
      have hsq_le : h ^ 2 ≤ 2 ^ α * h ^ 2 :=
        Nat.le_mul_of_pos_left _ (pow_pos (by decide : 0 < 2) α)
      omega
    have hr_div : r ≤ N / (2 ^ α * h ^ 2) := by
      have hpos : 0 < 2 ^ α * h ^ 2 :=
        Nat.mul_pos (pow_pos (by decide : 0 < 2) α) (pow_pos hh1 2)
      exact (Nat.le_div_iff_mul_le hpos).mpr (by rwa [mul_comm])
    exact ⟨(α, h), ⟨⟨hα_lt, ⟨⟨hh1, hh_le⟩, hh_odd⟩⟩, hprod_le⟩,
      r, ⟨⟨hr1, hr_div⟩, hr_odd, hr_sqf⟩, rfl⟩

/-- Pairwise disjointness of `dyadicBlockSet N` across `dyadicBlocks N`. -/
lemma pairwiseDisjoint_dyadicBlockSet (N : ℕ) :
    (dyadicBlocks N : Set (ℕ × ℕ)).PairwiseDisjoint (dyadicBlockSet N) := by
  intro p₁ hp₁ p₂ hp₂ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro n hn₁ hn₂
  simp only [dyadicBlocks, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
  simp only [dyadicBlockSet, Finset.mem_image, Finset.mem_filter] at hn₁ hn₂
  obtain ⟨r₁, ⟨_, hr₁_odd, hr₁_sqf⟩, heq₁⟩ := hn₁
  obtain ⟨r₂, ⟨_, hr₂_odd, hr₂_sqf⟩, heq₂⟩ := hn₂
  obtain ⟨hα, hh, _⟩ := dyadic_odd_sq_mul_squarefree_unique
    hp₁.1.2.2 hr₁_odd hr₁_sqf hp₂.1.2.2 hr₂_odd hr₂_sqf (heq₁.trans heq₂.symm)
  exact hne (Prod.ext hα hh)

/-- Full unsieved quadratic large sieve over primes `d ≤ M` with `d ≡ 7 (mod 8)` (`math/PAPER-readable.md`
§4.2, eqs. (4.17)–(4.18)): for any `0 < ε < 1/4`, if `‖u n‖ ≤ B_u * (n : ℝ) ^ (ε - 1 / 2)` for all
`1 ≤ n ≤ N`, then summing `‖∑_{n=1}^N u n * jacobiSym n d‖²` (the Legendre symbol `(n / d)`) over all primes `d ∈ Icc 1 M` with
`d % 8 = 7` is bounded by `C_sieve * B_u ^ 2 * (M * N) ^ ε * (M + N) * N ^ (2 * ε) * (1 + log N) ^ 3`. -/
theorem unsieved_legendreSym_large_sieve_le
    {ε : ℝ} (hε_pos : 0 < ε) :
    ∃ C_sieve : ℝ, 0 < C_sieve ∧
      ∀ (M N : ℕ) (B_u : ℝ), 1 ≤ M → 1 ≤ N → 0 ≤ B_u →
        ∀ (u : ℕ → ℂ),
          (∀ n : ℕ, 1 ≤ n → n ≤ N → ‖u n‖ ≤ B_u * (n : ℝ) ^ (ε - 1 / 2)) →
          (∑ d ∈ (Finset.Icc 1 M).filter (fun d ↦ d.Prime ∧ d % 8 = 7),
            ‖∑ n ∈ Finset.Icc 1 N, u n * (jacobiSym (n : ℤ) d : ℂ)‖ ^ 2) ≤
            C_sieve * B_u ^ 2 * ((M : ℝ) * (N : ℝ)) ^ ε * ((M : ℝ) + (N : ℝ)) *
              (N : ℝ) ^ (2 * ε) * (1 + Real.log (N : ℝ)) ^ 3 := by
  obtain ⟨C_HB, hC_HB_pos, hHB⟩ := Imported.heath_brown_quadratic_large_sieve ε hε_pos
  refine ⟨27 * C_HB, by positivity, ?_⟩
  intro M N B_u hM hN hBu u hu
  let P_d := (Finset.Icc 1 M).filter (fun d ↦ d.Prime ∧ d % 8 = 7)
  let B := dyadicBlocks N
  let w : ℕ × ℕ → ℝ := fun p ↦ (3 / 4 : ℝ) ^ p.1 / Real.sqrt (p.2 : ℝ)
  let R_of : ℕ × ℕ → ℕ := fun p ↦ N / (2 ^ p.1 * p.2 ^ 2)
  let S_r : ℕ × ℕ → Finset ℕ := fun p ↦ (Finset.Icc 1 (R_of p)).filter (fun r ↦ Odd r ∧ Squarefree r)
  -- Step 1: Rewrite the inner sum over `Icc 1 N` via the disjoint dyadic block partition
  have dinner : ∀ d : ℕ,
      (∑ n ∈ Finset.Icc 1 N, u n * (jacobiSym (n : ℤ) d : ℂ)) =
        ∑ p ∈ B, (w p : ℂ) *
          (((w p)⁻¹ : ℝ) *
            ∑ r ∈ S_r p,
              u (2 ^ p.1 * p.2 ^ 2 * r) *
                (jacobiSym ((2 ^ p.1 * p.2 ^ 2 * r : ℕ) : ℤ) d : ℂ)) := by
    intro d
    rw [← biUnion_dyadicBlockSet_eq_Icc N, Finset.sum_biUnion (pairwiseDisjoint_dyadicBlockSet N)]
    refine Finset.sum_congr rfl (fun p hp ↦ ?_)
    have hp_mem : p ∈ dyadicBlocks N := hp
    simp only [dyadicBlocks, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp_mem
    have hh_pos : 0 < p.2 := hp_mem.1.2.1.1
    have hw_ne : w p ≠ 0 := by
      unfold w
      exact div_ne_zero (pow_ne_zero _ (by norm_num))
        (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hh_pos))
    have hinj : Set.InjOn (fun r ↦ 2 ^ p.1 * p.2 ^ 2 * r) (S_r p) := by
      intro r₁ _ r₂ _ heq
      exact Nat.mul_left_cancel
        (Nat.mul_pos (pow_pos (by decide : 0 < 2) p.1) (pow_pos hh_pos 2)) heq
    unfold dyadicBlockSet
    rw [Finset.sum_image hinj]
    have hmul : (w p : ℂ) * (((w p)⁻¹ : ℝ) : ℂ) = 1 := by
      exact_mod_cast mul_inv_cancel₀ hw_ne
    rw [← mul_assoc, hmul, one_mul]
  -- Step 2: Bound `∑_{p ∈ B} ‖w p‖² ≤ 3 * (1 + log N)`
  have hw_sum : (∑ p ∈ B, ‖(w p : ℂ)‖ ^ 2) ≤ 3 * (1 + Real.log (N : ℝ)) := by
    have hsub : B ⊆ Finset.range (N + 1) ×ˢ Finset.Icc 1 N := by
      intro p hp
      simp only [B, dyadicBlocks, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨hp.1.1, hp.1.2.1⟩
    calc
      (∑ p ∈ B, ‖(w p : ℂ)‖ ^ 2)
        ≤ ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.Icc 1 N, ‖(w p : ℂ)‖ ^ 2 :=
          sum_le_sum_of_subset_nonneg hsub (fun _ _ ↦ sq_nonneg _)
      _ = (∑ α ∈ Finset.range (N + 1), (9 / 16 : ℝ) ^ α) *
            (∑ h ∈ Finset.Icc 1 N, (1 / (h : ℝ))) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun α _ ↦ ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun h hh ↦ ?_)
          have hh_nonneg : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
          rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
          unfold w
          rw [div_pow, Real.sq_sqrt hh_nonneg]
          have hpow : ((3 / 4 : ℝ) ^ α) ^ 2 = (9 / 16 : ℝ) ^ α := by
            rw [← pow_mul, mul_comm α 2, pow_mul]
            norm_num
          rw [hpow]
          ring
      _ ≤ (1 / (1 - (9 / 16 : ℝ))) * (1 + Real.log (N : ℝ)) :=
          mul_le_mul (sum_geom_le_inv_one_sub (by norm_num) (by norm_num) (N + 1))
            (sum_inv_icc_le_one_add_log hN)
            (Finset.sum_nonneg (fun _ _ ↦ by positivity)) (by norm_num)
      _ ≤ 3 * (1 + Real.log (N : ℝ)) := by
          have hlog0 : 0 ≤ 1 + Real.log (N : ℝ) :=
            add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hN))
          nlinarith
  -- Step 3: Apply Cauchy-Schwarz in `p ∈ B` for each `d ∈ P_d` and interchange `d` and `p`
  have hcs_d :
      (∑ d ∈ P_d, ‖∑ n ∈ Finset.Icc 1 N, u n * (jacobiSym (n : ℤ) d : ℂ)‖ ^ 2) ≤
        3 * (1 + Real.log (N : ℝ)) *
          ∑ p ∈ B, (w p)⁻¹ ^ 2 *
            ∑ d ∈ P_d,
              ‖∑ r ∈ S_r p, u (2 ^ p.1 * p.2 ^ 2 * r) *
                (jacobiSym ((2 ^ p.1 * p.2 ^ 2 * r : ℕ) : ℤ) d : ℂ)‖ ^ 2 := by
    calc
      (∑ d ∈ P_d, ‖∑ n ∈ Finset.Icc 1 N, u n * (jacobiSym (n : ℤ) d : ℂ)‖ ^ 2)
        ≤ ∑ d ∈ P_d,
            (∑ p ∈ B, ‖(w p : ℂ)‖ ^ 2) *
            (∑ p ∈ B,
              ‖(((w p)⁻¹ : ℝ) : ℂ) *
                ∑ r ∈ S_r p, u (2 ^ p.1 * p.2 ^ 2 * r) *
                  (jacobiSym ((2 ^ p.1 * p.2 ^ 2 * r : ℕ) : ℤ) d : ℂ)‖ ^ 2) := by
          refine Finset.sum_le_sum (fun d _ ↦ ?_)
          rw [dinner d]
          exact norm_sum_mul_sq_le B (fun p ↦ (w p : ℂ)) _
      _ ≤ ∑ d ∈ P_d,
            (3 * (1 + Real.log (N : ℝ))) *
            (∑ p ∈ B, (w p)⁻¹ ^ 2 *
              ‖∑ r ∈ S_r p, u (2 ^ p.1 * p.2 ^ 2 * r) *
                (jacobiSym ((2 ^ p.1 * p.2 ^ 2 * r : ℕ) : ℤ) d : ℂ)‖ ^ 2) := by
          refine Finset.sum_le_sum (fun d _ ↦ ?_)
          have heq_w : (∑ p ∈ B,
              ‖(((w p)⁻¹ : ℝ) : ℂ) *
                ∑ r ∈ S_r p, u (2 ^ p.1 * p.2 ^ 2 * r) *
                  (jacobiSym ((2 ^ p.1 * p.2 ^ 2 * r : ℕ) : ℤ) d : ℂ)‖ ^ 2) =
              ∑ p ∈ B, (w p)⁻¹ ^ 2 *
                ‖∑ r ∈ S_r p, u (2 ^ p.1 * p.2 ^ 2 * r) *
                  (jacobiSym ((2 ^ p.1 * p.2 ^ 2 * r : ℕ) : ℤ) d : ℂ)‖ ^ 2 := by
            refine Finset.sum_congr rfl (fun p _ ↦ ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
          rw [heq_w]
          exact mul_le_mul_of_nonneg_right hw_sum
            (Finset.sum_nonneg (fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      _ = 3 * (1 + Real.log (N : ℝ)) *
            ∑ p ∈ B, (w p)⁻¹ ^ 2 *
              ∑ d ∈ P_d,
                ‖∑ r ∈ S_r p, u (2 ^ p.1 * p.2 ^ 2 * r) *
                  (jacobiSym ((2 ^ p.1 * p.2 ^ 2 * r : ℕ) : ℤ) d : ℂ)‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl (fun p _ ↦ (Finset.mul_sum _ _ _).symm)
  -- Step 4: Bound the inner sum over `d ∈ P_d` for each `p ∈ B` via Legendre-Jacobi & Heath-Brown
  have hblock_bound : ∀ p ∈ B,
      (w p)⁻¹ ^ 2 *
        (∑ d ∈ P_d,
          ‖∑ r ∈ S_r p, u (2 ^ p.1 * p.2 ^ 2 * r) *
            (jacobiSym ((2 ^ p.1 * p.2 ^ 2 * r : ℕ) : ℤ) d : ℂ)‖ ^ 2) ≤
        C_HB * B_u ^ 2 * ((M : ℝ) * (N : ℝ)) ^ ε * ((M : ℝ) + (N : ℝ)) *
          (N : ℝ) ^ (2 * ε) * (1 + Real.log (N : ℝ)) *
          ((8 / 9 : ℝ) ^ p.1 * (1 / (p.2 : ℝ))) := by
    intro p hp
    have hp_mem : p ∈ dyadicBlocks N := hp
    simp only [dyadicBlocks, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp_mem
    have hh1 : 1 ≤ p.2 := hp_mem.1.2.1.1
    have hprod_le : 2 ^ p.1 * p.2 ^ 2 ≤ N := hp_mem.2
    have hR_pos : 1 ≤ R_of p :=
      Nat.div_pos hprod_le (Nat.mul_pos (pow_pos (by decide : 0 < 2) p.1) (pow_pos hh1 2))
    have hR_le : R_of p ≤ N := Nat.div_le_self N _
    -- Compare `d ∈ P_d` with `m ∈ (Icc 1 M).filter (Odd ∧ Squarefree)` via `legendreSym_dyadic_odd_sq_mul`
    have hd_to_HB :
        (∑ d ∈ P_d,
          ‖∑ r ∈ S_r p, u (2 ^ p.1 * p.2 ^ 2 * r) *
            (jacobiSym ((2 ^ p.1 * p.2 ^ 2 * r : ℕ) : ℤ) d : ℂ)‖ ^ 2) ≤
        ∑ m ∈ (Finset.Icc 1 M).filter (fun m ↦ Odd m ∧ Squarefree m),
          ‖∑ r ∈ S_r p, u (2 ^ p.1 * p.2 ^ 2 * r) * (jacobiSym (r : ℤ) m : ℂ)‖ ^ 2 := by
      have hP_sub : P_d ⊆ (Finset.Icc 1 M).filter (fun m ↦ Odd m ∧ Squarefree m) := by
        intro d hd
        simp only [P_d, Finset.mem_filter, Finset.mem_Icc] at hd ⊢
        refine ⟨hd.1, ?_, hd.2.1.squarefree⟩
        exact Nat.odd_iff.mpr (by omega)
      calc
        (∑ d ∈ P_d,
            ‖∑ r ∈ S_r p, u (2 ^ p.1 * p.2 ^ 2 * r) *
              (jacobiSym ((2 ^ p.1 * p.2 ^ 2 * r : ℕ) : ℤ) d : ℂ)‖ ^ 2)
          ≤ ∑ d ∈ P_d,
              ‖∑ r ∈ S_r p, u (2 ^ p.1 * p.2 ^ 2 * r) * (jacobiSym (r : ℤ) d : ℂ)‖ ^ 2 := by
            refine Finset.sum_le_sum (fun d hd ↦ ?_)
            simp only [P_d, Finset.mem_filter] at hd
            letI : Fact d.Prime := ⟨hd.2.1⟩
            letI : PrimeSevenModEight d := { mod_eight := hd.2.2 }
            have hleg : ∀ r ∈ S_r p,
                u (2 ^ p.1 * p.2 ^ 2 * r) *
                  (jacobiSym ((2 ^ p.1 * p.2 ^ 2 * r : ℕ) : ℤ) d : ℂ) =
                if d ∣ p.2 then 0
                else u (2 ^ p.1 * p.2 ^ 2 * r) * (jacobiSym (r : ℤ) d : ℂ) := by
              intro r _
              rw [← jacobiSym.legendreSym.to_jacobiSym d, legendreSym_dyadic_odd_sq_mul p.1 p.2 r]
              split_ifs <;> simp
            rw [Finset.sum_congr rfl hleg]
            by_cases hdvd : d ∣ p.2
            · simp [hdvd]
            · simp [hdvd]
        _ ≤ ∑ m ∈ (Finset.Icc 1 M).filter (fun m ↦ Odd m ∧ Squarefree m),
              ‖∑ r ∈ S_r p, u (2 ^ p.1 * p.2 ^ 2 * r) * (jacobiSym (r : ℤ) m : ℂ)‖ ^ 2 :=
            sum_le_sum_of_subset_nonneg hP_sub (fun _ _ ↦ sq_nonneg _)
    -- Bound the coefficient L² norm `∑_{r=1}^{R_of p} ‖u (2^α h² r)‖²`
    have hu_sum :
        (∑ r ∈ Finset.Icc 1 (R_of p), ‖u (2 ^ p.1 * p.2 ^ 2 * r)‖ ^ 2) ≤
          B_u ^ 2 * ((2 ^ p.1 * p.2 ^ 2 : ℕ) : ℝ)⁻¹ *
            (N : ℝ) ^ (2 * ε) * (1 + Real.log (N : ℝ)) := by
      calc
        (∑ r ∈ Finset.Icc 1 (R_of p), ‖u (2 ^ p.1 * p.2 ^ 2 * r)‖ ^ 2)
          ≤ ∑ r ∈ Finset.Icc 1 (R_of p),
              B_u ^ 2 * ((2 ^ p.1 * p.2 ^ 2 : ℕ) : ℝ)⁻¹ * (N : ℝ) ^ (2 * ε) * (1 / (r : ℝ)) := by
            refine Finset.sum_le_sum (fun r hr ↦ ?_)
            rw [Finset.mem_Icc] at hr
            have hn1 : 1 ≤ 2 ^ p.1 * p.2 ^ 2 * r :=
              Nat.mul_pos (Nat.mul_pos (pow_pos (by decide : 0 < 2) p.1) (pow_pos hh1 2)) hr.1
            have hnN : 2 ^ p.1 * p.2 ^ 2 * r ≤ N :=
              (Nat.mul_le_mul_left _ hr.2).trans (Nat.mul_div_le N _)
            have hu_r := hu _ hn1 hnN
            have hsq_le : ‖u (2 ^ p.1 * p.2 ^ 2 * r)‖ ^ 2 ≤
                (B_u * ((2 ^ p.1 * p.2 ^ 2 * r : ℕ) : ℝ) ^ (ε - 1 / 2)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hu_r 2
            refine hsq_le.trans ?_
            have hcast_pos : (0 : ℝ) < ((2 ^ p.1 * p.2 ^ 2 * r : ℕ) : ℝ) :=
              Nat.cast_pos.mpr hn1
            rw [mul_pow, ← Real.rpow_natCast (_ ^ (ε - 1 / 2)) 2,
              ← Real.rpow_mul hcast_pos.le]
            have hexp : (ε - 1 / 2) * ((2 : ℕ) : ℝ) = 2 * ε - (1 : ℕ) := by push_cast; ring
            rw [hexp, Real.rpow_sub hcast_pos, Real.rpow_natCast, pow_one, div_eq_mul_inv]
            have hN_pow : ((2 ^ p.1 * p.2 ^ 2 * r : ℕ) : ℝ) ^ (2 * ε) ≤ (N : ℝ) ^ (2 * ε) :=
              (Real.rpow_le_rpow_iff hcast_pos.le (Nat.cast_nonneg N) (by positivity)).mpr
                (by exact_mod_cast hnN)
            have hinv_eq : (((2 ^ p.1 * p.2 ^ 2 * r : ℕ) : ℝ))⁻¹ =
                (((2 ^ p.1 * p.2 ^ 2 : ℕ) : ℝ))⁻¹ * (1 / (r : ℝ)) := by
              push_cast
              field_simp
            rw [hinv_eq]
            have hnonneg_tail : 0 ≤ (((2 ^ p.1 * p.2 ^ 2 : ℕ) : ℝ))⁻¹ * (1 / (r : ℝ)) := by
              positivity
            calc
              B_u ^ 2 * (((2 ^ p.1 * p.2 ^ 2 * r : ℕ) : ℝ) ^ (2 * ε) *
                  ((((2 ^ p.1 * p.2 ^ 2 : ℕ) : ℝ))⁻¹ * (1 / (r : ℝ))))
                ≤ B_u ^ 2 * ((N : ℝ) ^ (2 * ε) *
                    ((((2 ^ p.1 * p.2 ^ 2 : ℕ) : ℝ))⁻¹ * (1 / (r : ℝ)))) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hN_pow hnonneg_tail) (sq_nonneg B_u)
              _ = B_u ^ 2 * (((2 ^ p.1 * p.2 ^ 2 : ℕ) : ℝ))⁻¹ *
                    (N : ℝ) ^ (2 * ε) * (1 / (r : ℝ)) := by ring
        _ = B_u ^ 2 * ((2 ^ p.1 * p.2 ^ 2 : ℕ) : ℝ)⁻¹ * (N : ℝ) ^ (2 * ε) *
              ∑ r ∈ Finset.Icc 1 (R_of p), (1 / (r : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ B_u ^ 2 * ((2 ^ p.1 * p.2 ^ 2 : ℕ) : ℝ)⁻¹ * (N : ℝ) ^ (2 * ε) *
              (1 + Real.log (N : ℝ)) := by
            have hlog_R : ∑ r ∈ Finset.Icc 1 (R_of p), (1 / (r : ℝ)) ≤
                1 + Real.log (N : ℝ) := by
              refine (sum_inv_icc_le_one_add_log hR_pos).trans ?_
              gcongr
            exact mul_le_mul_of_nonneg_left hlog_R (by positivity)
    -- Combine Heath-Brown with `(w p)⁻¹ ^ 2 * (2 ^ p.1 * p.2 ^ 2)⁻¹ = (8 / 9) ^ p.1 * (1 / p.2)`
    have hHB_p := hHB M (R_of p) hM hR_pos (fun r ↦ u (2 ^ p.1 * p.2 ^ 2 * r))
    have hMN_mono : ((M : ℝ) * (R_of p : ℝ)) ^ ε * ((M : ℝ) + (R_of p : ℝ)) ≤
        ((M : ℝ) * (N : ℝ)) ^ ε * ((M : ℝ) + (N : ℝ)) := by
      have hMR : (M : ℝ) * (R_of p : ℝ) ≤ (M : ℝ) * (N : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hR_le) (Nat.cast_nonneg M)
      have hpow_le : ((M : ℝ) * (R_of p : ℝ)) ^ ε ≤ ((M : ℝ) * (N : ℝ)) ^ ε :=
        (Real.rpow_le_rpow_iff (by positivity) (by positivity) hε_pos).mpr hMR
      have hadd_le : (M : ℝ) + (R_of p : ℝ) ≤ (M : ℝ) + (N : ℝ) := by
        exact_mod_cast Nat.add_le_add_left hR_le M
      exact mul_le_mul hpow_le hadd_le (by positivity) (by positivity)
    have hw_cancel : (w p)⁻¹ ^ 2 * ((2 ^ p.1 * p.2 ^ 2 : ℕ) : ℝ)⁻¹ =
        (8 / 9 : ℝ) ^ p.1 * (1 / (p.2 : ℝ)) := by
      have hh_pos : (0 : ℝ) < (p.2 : ℝ) := Nat.cast_pos.mpr hh1
      unfold w
      rw [inv_div, div_pow, Real.sq_sqrt hh_pos.le]
      push_cast
      have hpow16 : ((3 / 4 : ℝ) ^ p.1) ^ 2 = (9 / 16 : ℝ) ^ p.1 := by
        rw [← pow_mul, mul_comm p.1 2, pow_mul]
        norm_num
      rw [hpow16]
      have hpow89 : (p.2 : ℝ) / (9 / 16 : ℝ) ^ p.1 * ((2 : ℝ) ^ p.1 * (p.2 : ℝ) ^ 2)⁻¹ =
          ((16 / 9 : ℝ) / 2) ^ p.1 * (1 / (p.2 : ℝ)) := by
        rw [show ((16 / 9 : ℝ) / 2) = (9 / 16 : ℝ)⁻¹ * 2⁻¹ by norm_num, mul_pow, inv_pow, inv_pow]
        field_simp
      rw [hpow89]
      norm_num
    calc
      (w p)⁻¹ ^ 2 *
          (∑ d ∈ P_d,
            ‖∑ r ∈ S_r p, u (2 ^ p.1 * p.2 ^ 2 * r) *
              (jacobiSym ((2 ^ p.1 * p.2 ^ 2 * r : ℕ) : ℤ) d : ℂ)‖ ^ 2)
        ≤ (w p)⁻¹ ^ 2 *
            (C_HB * ((M : ℝ) * (R_of p : ℝ)) ^ ε * ((M : ℝ) + (R_of p : ℝ)) *
              ∑ r ∈ Finset.Icc 1 (R_of p), ‖u (2 ^ p.1 * p.2 ^ 2 * r)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hd_to_HB.trans hHB_p) (sq_nonneg _)
      _ ≤ (w p)⁻¹ ^ 2 *
            (C_HB * ((M : ℝ) * (N : ℝ)) ^ ε * ((M : ℝ) + (N : ℝ)) *
              (B_u ^ 2 * ((2 ^ p.1 * p.2 ^ 2 : ℕ) : ℝ)⁻¹ *
                (N : ℝ) ^ (2 * ε) * (1 + Real.log (N : ℝ)))) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have h1 : C_HB * ((M : ℝ) * (R_of p : ℝ)) ^ ε * ((M : ℝ) + (R_of p : ℝ)) ≤
              C_HB * ((M : ℝ) * (N : ℝ)) ^ ε * ((M : ℝ) + (N : ℝ)) := by
            rw [mul_assoc, mul_assoc]
            exact mul_le_mul_of_nonneg_left hMN_mono hC_HB_pos.le
          exact mul_le_mul h1 hu_sum
            (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)) (by positivity)
      _ = C_HB * B_u ^ 2 * ((M : ℝ) * (N : ℝ)) ^ ε * ((M : ℝ) + (N : ℝ)) *
            (N : ℝ) ^ (2 * ε) * (1 + Real.log (N : ℝ)) *
            ((w p)⁻¹ ^ 2 * ((2 ^ p.1 * p.2 ^ 2 : ℕ) : ℝ)⁻¹) := by ring
      _ = C_HB * B_u ^ 2 * ((M : ℝ) * (N : ℝ)) ^ ε * ((M : ℝ) + (N : ℝ)) *
            (N : ℝ) ^ (2 * ε) * (1 + Real.log (N : ℝ)) *
            ((8 / 9 : ℝ) ^ p.1 * (1 / (p.2 : ℝ))) := by rw [hw_cancel]
  -- Step 5: Sum `((8 / 9) ^ p.1 * (1 / p.2))` over `p ∈ B` (`≤ 9 * (1 + log N)`) and assemble
  have hw_dual_sum : (∑ p ∈ B, (8 / 9 : ℝ) ^ p.1 * (1 / (p.2 : ℝ))) ≤
      9 * (1 + Real.log (N : ℝ)) := by
    have hsub : B ⊆ Finset.range (N + 1) ×ˢ Finset.Icc 1 N := by
      intro p hp
      simp only [B, dyadicBlocks, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨hp.1.1, hp.1.2.1⟩
    calc
      (∑ p ∈ B, (8 / 9 : ℝ) ^ p.1 * (1 / (p.2 : ℝ)))
        ≤ ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.Icc 1 N, (8 / 9 : ℝ) ^ p.1 * (1 / (p.2 : ℝ)) :=
          sum_le_sum_of_subset_nonneg hsub (fun _ _ ↦ by positivity)
      _ = (∑ α ∈ Finset.range (N + 1), (8 / 9 : ℝ) ^ α) *
            (∑ h ∈ Finset.Icc 1 N, (1 / (h : ℝ))) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun α _ ↦
            (Finset.mul_sum (Finset.Icc 1 N) (fun h : ℕ ↦ 1 / (h : ℝ)) ((8 / 9 : ℝ) ^ α)).symm)
      _ ≤ (1 / (1 - (8 / 9 : ℝ))) * (1 + Real.log (N : ℝ)) :=
          mul_le_mul (sum_geom_le_inv_one_sub (by norm_num) (by norm_num) (N + 1))
            (sum_inv_icc_le_one_add_log hN)
            (Finset.sum_nonneg (fun _ _ ↦ by positivity)) (by norm_num)
      _ = 9 * (1 + Real.log (N : ℝ)) := by ring
  have hsum_B :
      (∑ p ∈ B, (w p)⁻¹ ^ 2 *
        ∑ d ∈ P_d,
          ‖∑ r ∈ S_r p, u (2 ^ p.1 * p.2 ^ 2 * r) *
            (jacobiSym ((2 ^ p.1 * p.2 ^ 2 * r : ℕ) : ℤ) d : ℂ)‖ ^ 2) ≤
        9 * C_HB * B_u ^ 2 * ((M : ℝ) * (N : ℝ)) ^ ε * ((M : ℝ) + (N : ℝ)) *
          (N : ℝ) ^ (2 * ε) * (1 + Real.log (N : ℝ)) ^ 2 := by
    calc
      (∑ p ∈ B, (w p)⁻¹ ^ 2 *
          ∑ d ∈ P_d,
            ‖∑ r ∈ S_r p, u (2 ^ p.1 * p.2 ^ 2 * r) *
              (jacobiSym ((2 ^ p.1 * p.2 ^ 2 * r : ℕ) : ℤ) d : ℂ)‖ ^ 2)
        ≤ ∑ p ∈ B,
            C_HB * B_u ^ 2 * ((M : ℝ) * (N : ℝ)) ^ ε * ((M : ℝ) + (N : ℝ)) *
              (N : ℝ) ^ (2 * ε) * (1 + Real.log (N : ℝ)) *
              ((8 / 9 : ℝ) ^ p.1 * (1 / (p.2 : ℝ))) :=
          Finset.sum_le_sum hblock_bound
      _ = C_HB * B_u ^ 2 * ((M : ℝ) * (N : ℝ)) ^ ε * ((M : ℝ) + (N : ℝ)) *
            (N : ℝ) ^ (2 * ε) * (1 + Real.log (N : ℝ)) *
            ∑ p ∈ B, (8 / 9 : ℝ) ^ p.1 * (1 / (p.2 : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ C_HB * B_u ^ 2 * ((M : ℝ) * (N : ℝ)) ^ ε * ((M : ℝ) + (N : ℝ)) *
            (N : ℝ) ^ (2 * ε) * (1 + Real.log (N : ℝ)) *
            (9 * (1 + Real.log (N : ℝ))) := by
          refine mul_le_mul_of_nonneg_left hw_dual_sum ?_
          have hlog0 : 0 ≤ 1 + Real.log (N : ℝ) :=
            add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hN))
          positivity
      _ = 9 * C_HB * B_u ^ 2 * ((M : ℝ) * (N : ℝ)) ^ ε * ((M : ℝ) + (N : ℝ)) *
            (N : ℝ) ^ (2 * ε) * (1 + Real.log (N : ℝ)) ^ 2 := by ring
  have hlog0 : 0 ≤ 1 + Real.log (N : ℝ) :=
    add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hN))
  calc
    (∑ d ∈ P_d, ‖∑ n ∈ Finset.Icc 1 N, u n * (jacobiSym (n : ℤ) d : ℂ)‖ ^ 2)
      ≤ 3 * (1 + Real.log (N : ℝ)) *
          (9 * C_HB * B_u ^ 2 * ((M : ℝ) * (N : ℝ)) ^ ε * ((M : ℝ) + (N : ℝ)) *
            (N : ℝ) ^ (2 * ε) * (1 + Real.log (N : ℝ)) ^ 2) :=
        hcs_d.trans (mul_le_mul_of_nonneg_left hsum_B (by positivity))
    _ = 27 * C_HB * B_u ^ 2 * ((M : ℝ) * (N : ℝ)) ^ ε * ((M : ℝ) + (N : ℝ)) *
          (N : ℝ) ^ (2 * ε) * (1 + Real.log (N : ℝ)) ^ 3 := by ring

end RealQuadraticHecke.Packet
