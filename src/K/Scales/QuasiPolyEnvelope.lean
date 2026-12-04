import K.Host.RelativeDifferent

/-!
# Quasipolynomial host envelope, decoupled weight gaps, and rank scales (§C1–C2 & §A7)

Formalizes `math/PAPER-working.md` §§C1–C2 & §A7 (`math/PAPER-readable.md` §§7.1–7.2 & §12.5)
completely without `sorry`:
1. Defines `QuasiPolyScale` with primary scale `x` (`4 ≤ Real.log x`), `L_scale = x ^ ε`,
   `b_scale = exp (x ^ ε)`, `m = 2 ^ ⌈log x / (2 * log 2)⌉₊ ∈ [√x, 2 * √x]`, and
   `R_rank = ⌈x ^ 5⌉₊` depending **only on `x`** (so `(S, C_s, Tops, Thick)` are fixed prior to
   selecting the secondary Landau window point `u₁ ∈ [t₀, t₀²]`, `x₁ = exp u₁`, eliminating any
   circularity in quantifier order).
2. Proves all domination inequalities required by Chapters R, G, S, and A:
   - `Q_size ^ 304 ≤ x₁`, `h₂ ≤ x₁`, `J_round ≤ x₁`,
   - `400 * Real.log x ≤ h₂` (discharging `AuxPrimes.unmarked_tail_le_inv_x48`),
   - `√x ≤ m ≤ 2 * √x`, `x ^ 5 ≤ R_rank ≤ 2 * x ^ 5`, `m < R_rank`, `0 < κ_rank`,
   - exact real subtraction `(κ_rank : ℝ) = (R_rank : ℝ) + 1 - (m : ℝ)`.
-/

noncomputable section

open scoped BigOperators
open Real Set

namespace RealQuadraticHecke.Scales

/-- Quasipolynomial scale bundle at primary scale `x` and Landau window point `u₁ ∈ [t₀, t₀²]`
(`math/PAPER-working.md` §§C1–C2 & §A7). -/
structure QuasiPolyScale where
  C₀ : ℝ
  one_le_C₀ : 1 ≤ C₀
  ε : ℝ
  ε_pos : 0 < ε
  ε_lt : ε < 1 / 100
  x : ℝ
  x_pos : 0 < x
  four_le_log_x : 4 ≤ Real.log x
  u₁ : ℝ
  u₁_ge_t₀ : (304 * C₀ + 1000000) * (Real.log x) ^ 2 ≤ u₁
  u₁_le_t₀_sq : u₁ ≤ ((304 * C₀ + 1000000) * (Real.log x) ^ 2) ^ 2

namespace QuasiPolyScale

variable (P : QuasiPolyScale)

/-- Window scale constant `C_win = 304 * C₀ + 10⁶`. -/
def C_win : ℝ := 304 * P.C₀ + 1000000

/-- Lower window endpoint `t₀ = C_win * (log x)²`. -/
def t₀ : ℝ := P.C_win * (Real.log P.x) ^ 2

/-- Quasipolynomial host size `Q_size = exp(C₀ * (log x)²)`. -/
def Q_size : ℝ := Real.exp (P.C₀ * (Real.log P.x) ^ 2)

/-- Decoupled weight half-gap `h₂ = ⌈Q_size ^ 100⌉₊`. -/
def h₂ : ℕ := ⌈P.Q_size ^ (100 : ℝ)⌉₊

/-- Full weight gap `h = 2 * h₂`. -/
def h : ℕ := 2 * P.h₂

/-- Rounding modulus scale `J_round = ⌈Q_size ^ 201⌉₊`. -/
def J_round : ℕ := ⌈P.Q_size ^ (201 : ℝ)⌉₊

/-- Secondary scale `x₁ = exp u₁` selected inside the polar Landau window `[exp t₀, exp (t₀²)]`. -/
def x₁ : ℝ := Real.exp P.u₁

/-- Primary logarithmic prime-window scale `L_scale = x ^ ε` (depends only on `x`!). -/
def L_scale : ℝ := P.x ^ P.ε

/-- Exponential prime-window scale `b_scale = exp (x ^ ε)` (`log b_scale = x ^ ε`). -/
def b_scale : ℝ := Real.exp P.L_scale

/-- Dyadic exponent `J_exp = ⌈log x / (2 * log 2)⌉₊` at primary scale `x`. -/
def J_exp : ℕ := ⌈Real.log P.x / (2 * Real.log 2)⌉₊

/-- Dyadic lift count `m = 2 ^ J_exp ∈ [√x, 2 * √x]` (`math/PAPER-working.md` §A7, p. 3617). -/
def m : ℕ := 2 ^ P.J_exp

/-- Base unitary rank parameter `R_rank = ⌈x ^ 5⌉₊`. -/
def R_rank : ℕ := ⌈P.x ^ (5 : ℝ)⌉₊

/-- Starting unitary rank `κ_rank = R_rank + 1 - m`. -/
def κ_rank : ℕ := P.R_rank + 1 - P.m

/-- Step count `t_steps = 5 * R_rank`. -/
def t_steps : ℕ := 5 * P.R_rank

/-- Error budget `B_bud = f * a * L_scale ^ 3`. -/
def budget (f a : ℕ) : ℝ := (f : ℝ) * (a : ℝ) * P.L_scale ^ 3

/-- Selmer length scale `L_len = L_scale * budget f a = f * a * L_scale ^ 4`. -/
def selmerBudget (f a : ℕ) : ℝ := P.L_scale * P.budget f a

lemma x_ge_four : 4 ≤ P.x := by
  have hexp4 : Real.exp 4 ≤ P.x := by
    rw [← Real.log_le_log_iff (Real.exp_pos 4) P.x_pos, Real.log_exp]
    exact P.four_le_log_x
  have h5_le_exp4 : (5 : ℝ) ≤ Real.exp 4 := by
    linarith [Real.add_one_le_exp (4 : ℝ)]
  linarith

lemma x_ge_two : 2 ≤ P.x := by linarith [P.x_ge_four]

lemma log_x_sq_ge_16 : 16 ≤ (Real.log P.x) ^ 2 := by
  nlinarith [P.four_le_log_x]

lemma u₁_ge_million : 16000000 ≤ P.u₁ := by
  have hc : 1000000 ≤ 304 * P.C₀ + 1000000 := by linarith [P.one_le_C₀]
  nlinarith [P.u₁_ge_t₀, P.log_x_sq_ge_16]

lemma one_le_Q_size : 1 ≤ P.Q_size := by
  unfold Q_size
  refine Real.one_le_exp ?_
  nlinarith [P.one_le_C₀, P.log_x_sq_ge_16]

lemma two_le_Q_size : 2 ≤ P.Q_size := by
  unfold Q_size
  have hexp := Real.add_one_le_exp (P.C₀ * (Real.log P.x) ^ 2)
  nlinarith [P.one_le_C₀, P.log_x_sq_ge_16]

/-- `Q_size ^ 304 ≤ x₁` (`math/PAPER-readable.md` §7.1). -/
theorem Q_size_rpow_304_le_x₁ : P.Q_size ^ (304 : ℝ) ≤ P.x₁ := by
  unfold Q_size x₁
  rw [← Real.exp_mul]
  refine Real.exp_le_exp.mpr ?_
  nlinarith [P.u₁_ge_t₀, P.log_x_sq_ge_16]

/-- `400 * Real.log x ≤ h₂`, discharging the unmarked geometric tail condition in §R4. -/
theorem four_hundred_log_x_le_h₂ : 400 * Real.log P.x ≤ (P.h₂ : ℝ) := by
  have h1 : 400 * Real.log P.x ≤ 100 * P.C₀ * (Real.log P.x) ^ 2 := by
    nlinarith [P.one_le_C₀, P.four_le_log_x]
  have h2 : 100 * P.C₀ * (Real.log P.x) ^ 2 ≤ P.Q_size ^ (100 : ℝ) := by
    unfold Q_size
    rw [← Real.exp_mul]
    have hexp := Real.add_one_le_exp (P.C₀ * (Real.log P.x) ^ 2 * 100)
    linarith
  exact (h1.trans h2).trans (Nat.le_ceil _)

/-- `(h₂ : ℝ) ≤ x₁` and `(J_round : ℝ) ≤ x₁` (`math/PAPER-readable.md` §7.1). -/
theorem h₂_and_J_round_le_x₁ : (P.h₂ : ℝ) ≤ P.x₁ ∧ (P.J_round : ℝ) ≤ P.x₁ := by
  have hQ201_add_1 : P.Q_size ^ (201 : ℝ) + 1 ≤ P.Q_size ^ (304 : ℝ) := by
    have hQ1 := P.one_le_Q_size
    have hQ100 : P.Q_size ^ (201 : ℝ) * 2 ≤ P.Q_size ^ (304 : ℝ) := by
      have hdiff : (2 : ℝ) ≤ P.Q_size ^ (103 : ℝ) := by
        unfold Q_size
        rw [← Real.exp_mul]
        have hexp := Real.add_one_le_exp (P.C₀ * (Real.log P.x) ^ 2 * 103)
        nlinarith [P.one_le_C₀, P.log_x_sq_ge_16]
      calc
        P.Q_size ^ (201 : ℝ) * 2 ≤ P.Q_size ^ (201 : ℝ) * P.Q_size ^ (103 : ℝ) :=
          mul_le_mul_of_nonneg_left hdiff (by positivity)
        _ = P.Q_size ^ (304 : ℝ) := by
            rw [← Real.rpow_add (lt_of_lt_of_le zero_lt_one hQ1)]
            norm_num
    have hge1 : 1 ≤ P.Q_size ^ (201 : ℝ) := Real.one_le_rpow hQ1 (by norm_num)
    linarith
  have hJ : (P.J_round : ℝ) ≤ P.x₁ := by
    have hceil : (P.J_round : ℝ) ≤ P.Q_size ^ (201 : ℝ) + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (Real.rpow_nonneg (le_trans zero_le_one P.one_le_Q_size) _))
    exact (hceil.trans hQ201_add_1).trans P.Q_size_rpow_304_le_x₁
  have hh₂ : (P.h₂ : ℝ) ≤ (P.J_round : ℝ) := by
    have hnat : P.h₂ ≤ P.J_round :=
      Nat.ceil_le.mpr ((Real.rpow_le_rpow_of_exponent_le P.one_le_Q_size (by norm_num)).trans
        (Nat.le_ceil _))
    exact_mod_cast hnat
  exact ⟨hh₂.trans hJ, hJ⟩

/-- `√x ≤ m ≤ 2 * √x` (`math/PAPER-working.md` §A7, p. 3617). -/
theorem m_mem_sqrt_window : Real.sqrt P.x ≤ (P.m : ℝ) ∧ (P.m : ℝ) ≤ 2 * Real.sqrt P.x := by
  have hx_pos := P.x_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h2log2_pos : 0 < 2 * Real.log 2 := mul_pos two_pos hlog2_pos
  have hsqrt_eq : Real.sqrt P.x = Real.exp (Real.log P.x / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx_pos]
    ring_nf
  have hm_eq : (P.m : ℝ) = Real.exp ((P.J_exp : ℝ) * Real.log 2) := by
    unfold m
    push_cast
    rw [← Real.rpow_natCast (2 : ℝ) P.J_exp, Real.rpow_def_of_pos two_pos, mul_comm]
  rw [hsqrt_eq, hm_eq]
  constructor
  · refine Real.exp_le_exp.mpr ?_
    have hge : Real.log P.x / (2 * Real.log 2) ≤ (P.J_exp : ℝ) := Nat.le_ceil _
    have hm_mul := mul_le_mul_of_nonneg_right hge hlog2_pos.le
    have hcancel : Real.log P.x / (2 * Real.log 2) * Real.log 2 = Real.log P.x / 2 := by
      field_simp [hlog2_pos.ne']
    rwa [hcancel] at hm_mul
  · have h2exp : 2 * Real.exp (Real.log P.x / 2) = Real.exp (Real.log P.x / 2 + Real.log 2) := by
      rw [Real.exp_add, Real.exp_log two_pos, mul_comm]
    rw [h2exp]
    refine Real.exp_le_exp.mpr ?_
    have hdiv_nonneg : 0 ≤ Real.log P.x / (2 * Real.log 2) :=
      div_nonneg (by linarith [P.four_le_log_x]) h2log2_pos.le
    have hlt : (P.J_exp : ℝ) ≤ Real.log P.x / (2 * Real.log 2) + 1 :=
      le_of_lt (Nat.ceil_lt_add_one hdiv_nonneg)
    have hm_mul := mul_le_mul_of_nonneg_right hlt hlog2_pos.le
    have hcancel : (Real.log P.x / (2 * Real.log 2) + 1) * Real.log 2 =
        Real.log P.x / 2 + Real.log 2 := by
      field_simp [hlog2_pos.ne']
    rwa [hcancel] at hm_mul

/-- `x ^ 5 ≤ R_rank ≤ 2 * x ^ 5`, `m < R_rank`, `0 < κ_rank`, and `(κ_rank : ℝ) = R_rank + 1 - m`. -/
theorem R_and_κ_bounds :
    P.x ^ (5 : ℝ) ≤ (P.R_rank : ℝ) ∧
    (P.R_rank : ℝ) ≤ 2 * P.x ^ (5 : ℝ) ∧
    P.m < P.R_rank ∧
    0 < P.κ_rank ∧
    (P.κ_rank : ℝ) = (P.R_rank : ℝ) + 1 - (P.m : ℝ) := by
  have hx_ge_4 := P.x_ge_four
  have hx_pos := P.x_pos
  have hR_low : P.x ^ (5 : ℝ) ≤ (P.R_rank : ℝ) := Nat.le_ceil _
  have hR_high : (P.R_rank : ℝ) ≤ 2 * P.x ^ (5 : ℝ) := by
    have hceil : (P.R_rank : ℝ) ≤ P.x ^ (5 : ℝ) + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (by positivity))
    have h1_le : 1 ≤ P.x ^ (5 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    linarith
  have hm_lt_R_real : (P.m : ℝ) < (P.R_rank : ℝ) := by
    have hm_hi := P.m_mem_sqrt_window.2
    have hsqrt_lt : 2 * Real.sqrt P.x < P.x ^ (5 : ℝ) := by
      have hsqrt_le_x : Real.sqrt P.x ≤ P.x := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith
      have hx_5 : P.x ^ (5 : ℝ) = P.x ^ (5 : ℕ) := Real.rpow_natCast P.x 5
      rw [hx_5]
      have hpow : 4 * P.x < P.x ^ (5 : ℕ) := by
        have h4 : 4 < P.x ^ (4 : ℕ) := by
          have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hx_ge_4 4
          norm_num at h
          linarith
        calc
          4 * P.x < P.x ^ (4 : ℕ) * P.x := mul_lt_mul_of_pos_right h4 hx_pos
          _ = P.x ^ (5 : ℕ) := by ring
      linarith
    exact lt_of_le_of_lt hm_hi (lt_of_lt_of_le hsqrt_lt hR_low)
  have hm_lt_R : P.m < P.R_rank := Nat.cast_lt.mp hm_lt_R_real
  have hκ_pos : 0 < P.κ_rank := by
    unfold κ_rank
    omega
  have hκ_cast : (P.κ_rank : ℝ) = (P.R_rank : ℝ) + 1 - (P.m : ℝ) := by
    unfold κ_rank
    have hle : P.m ≤ P.R_rank + 1 := by omega
    rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
  exact ⟨hR_low, hR_high, hm_lt_R, hκ_pos, hκ_cast⟩

end QuasiPolyScale

end RealQuadraticHecke.Scales
