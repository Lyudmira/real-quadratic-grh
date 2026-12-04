import K.AuxPrimes.CharacterSums
import K.AuxPrimes.PoolSelection

/-!
# The auxiliary primes of readable §6.3–6.4

`auxSupply_core`: for `18480 ∣ N₀ ∣ d + 1`, `d` prime, at every large scale `x = e^v` and for every
power of two `m ∈ [√x, 2√x]` there is a set of at most `1000 log x + 1` primes
`q_i ∈ [x⁴, 2x⁴]`, `q_i ≡ 1 mod N₀ d`, `q_i ≡ 1 + 2m mod 4m`, whose exceptional active primes
`p < exp((10¹⁰ (log x)²)²)` (`χ_K(p) = -1` and `J(p | q_i) ≠ -1` for every `i`) carry
`∑ log p / p ≤ x^{-49}`. This is `KParams.AuxSupply` (`K/AuxPrimes/RelAuxSupply.lean`).

The argument is readable §6.3–6.4:
* the pool `𝒫` of primes in `(Z, 2Z]`, `Z = x⁴`, in the class `a = 1 + 2mw` modulo `4mw`
  (`N₀ d = 2^t w`, `w` odd; (6.2)); its weighted count `≥ x^{7/2} / (9 N₀ d)` (6.3) from
  `prime_sum_in_progression_approx` (`pool_lower`);
* for every active `p ≤ Y_aux = x^{100}`, the sum over `𝒫` twisted by `(·/p)` has no main term
  (6.4) (`pool_twisted`, from `norm_twisted_progression_le`), so at most two thirds of `𝒫` are
  residues of `p` (`card_residue_le`; quadratic reciprocity, `q ≡ 1 mod 4`);
* the union bound (6.5): `exists_injective_covering_tuple` and `union_bound_lt_one_of_log_scale`
  with `K_x = ⌈1000 log x⌉` give distinct `q_1, …, q_{K_x} ∈ 𝒫` covering every active
  `p ≤ Y_aux` (6.6);
* the tail (6.8)–(6.10) above `Y_aux`: `tail_sum_le` (the expansion over subsets of the `q_i` and
  partial summation of (1.4)) and `tail_numeric`.
The analytic input is (1.4) only (`unconditional_dirichlet_explicit_formula`, i.e.
`Imported.montgomery_vaughan_explicit_formula` with compact's GRH).
-/

noncomputable section
open scoped BigOperators
open Finset Real Filter

namespace RealQuadraticHecke.AuxPrimes

/-! ### Elementary pieces -/

/-- The class (6.2): for `D = 2^t w`, `w` odd, `2^t ∣ 2m`, a residue `q ≡ 1 + 2mw mod 4mw` satisfies
`q ≡ 1 mod D` and `q ≡ 1 + 2m mod 4m`. -/
lemma pool_class_spec {D t w m q : ℕ} (hD : D = 2 ^ t * w) (hw : Odd w) (ht : 2 ^ t ∣ 2 * m)
    (hq : q ≡ 1 + 2 * m * w [MOD 4 * m * w]) :
    q ≡ 1 [MOD D] ∧ q ≡ 1 + 2 * m [MOD 4 * m] := by
  constructor
  · have h1 : q ≡ 1 + 2 * m * w [MOD 2 * m * w] := Nat.ModEq.of_dvd ⟨2, by ring⟩ hq
    have h2 : 1 + 2 * m * w ≡ 1 [MOD 2 * m * w] := Nat.add_mod_right 1 _
    have hDd : D ∣ 2 * m * w := by rw [hD]; exact Nat.mul_dvd_mul_right ht w
    exact Nat.ModEq.of_dvd hDd (h1.trans h2)
  · have h1 : q ≡ 1 + 2 * m * w [MOD 4 * m] := Nat.ModEq.of_dvd ⟨w, by ring⟩ hq
    obtain ⟨j, rfl⟩ := hw
    have h2 : 1 + 2 * m * (2 * j + 1) ≡ 1 + 2 * m [MOD 4 * m] := by
      have : 1 + 2 * m * (2 * j + 1) = 1 + 2 * m + 4 * m * j := by ring
      rw [this]
      exact Nat.add_mul_mod_self_left (1 + 2 * m) (4 * m) j
    exact h1.trans h2

lemma pool_class_coprime (m w : ℕ) : Nat.Coprime (1 + 2 * m * w) (4 * m * w) := by
  have h1 : Nat.Coprime (1 + 2 * m * w) (2 * m * w) := by
    rw [Nat.coprime_add_self_left]; exact Nat.coprime_one_left _
  have h2 : Nat.Coprime (1 + 2 * m * w) 2 := by
    rw [Nat.coprime_two_right]; exact ⟨m * w, by ring⟩
  have : 4 * m * w = 2 * (2 * m * w) := by ring
  rw [this]
  exact Nat.Coprime.mul_right h2 h1

/-- Splitting a progression sum over `(a, b]`. -/
lemma sum_filter_Ioc_eq_sub {β : Type*} [AddCommGroup β] (P : ℕ → Prop) [DecidablePred P]
    (f : ℕ → β) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ (Ioc a b).filter P, f k =
      ∑ k ∈ (Icc 1 b).filter P, f k - ∑ k ∈ (Icc 1 a).filter P, f k := by
  have hI : ∀ n : ℕ, Icc 1 n = Ioc 0 n := fun n ↦ by ext k; simp; omega
  rw [hI, hI, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
  rw [eq_sub_iff_add_eq', Finset.sum_Ioc_consecutive _ (Nat.zero_le a) hab]

/-- The two error terms of a pool count. -/
lemma pool_err_le {C Q Z L : ℝ} (hC : 0 ≤ C) (hQ : 1 ≤ Q) (hZ : 1 ≤ Z)
    (hL : Real.log (4 * Q * Z) ≤ L) :
    C * Real.sqrt (2 * Z) * Real.log (2 * Q * (2 * Z)) ^ 2 +
        C * Real.sqrt Z * Real.log (2 * Q * Z) ^ 2 ≤ 3 * C * Real.sqrt Z * L ^ 2 := by
  have h1 : Real.log (2 * Q * (2 * Z)) = Real.log (4 * Q * Z) := by ring_nf
  have h0a : 0 ≤ Real.log (4 * Q * Z) := Real.log_nonneg (by nlinarith)
  have h0b : 0 ≤ Real.log (2 * Q * Z) := Real.log_nonneg (by nlinarith)
  have hle : Real.log (2 * Q * Z) ≤ Real.log (4 * Q * Z) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hsq1 : Real.log (4 * Q * Z) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ h0a hL 2
  have hsq2 : Real.log (2 * Q * Z) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ h0b (hle.trans hL) 2
  have hsZ := Real.sqrt_nonneg Z
  have hs2 : Real.sqrt (2 * Z) ≤ 2 * Real.sqrt Z := by
    rw [Real.sqrt_mul (by norm_num)]
    have h22 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have h2n := Real.sqrt_nonneg 2
    have : Real.sqrt 2 ≤ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this hsZ
  rw [h1]
  have t1 : C * Real.sqrt (2 * Z) * Real.log (4 * Q * Z) ^ 2 ≤ C * (2 * Real.sqrt Z) * L ^ 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hs2 hC) hsq1 (sq_nonneg _) (by positivity)
  have t2 : C * Real.sqrt Z * Real.log (2 * Q * Z) ^ 2 ≤ C * Real.sqrt Z * L ^ 2 :=
    mul_le_mul_of_nonneg_left hsq2 (by positivity)
  linarith

lemma eventually_pow_mul_le_exp (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ v : ℝ in atTop, v ^ k * c ≤ exp v := by
  have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
  filter_upwards [h.eventually (gt_mem_nhds (inv_pos.2 hc))] with v hv
  have he := Real.exp_pos v
  rw [Real.exp_neg] at hv
  have h1 : v ^ k * c = v ^ k * (exp v)⁻¹ * c * exp v := by field_simp
  rw [h1]
  calc v ^ k * (exp v)⁻¹ * c * exp v ≤ c⁻¹ * c * exp v := by gcongr
    _ = exp v := by rw [inv_mul_cancel₀ hc.ne', one_mul]

/-- The numerical conditions on the scale `v = log x` used below. -/
lemma eventually_numeric {C D : ℝ} (hC : 0 ≤ C) (hD : 1 ≤ D) : ∀ᶠ v : ℝ in atTop,
    1 ≤ v ∧ D ≤ exp (v / 2) ∧ Real.log (32 * D) ≤ v / 2 ∧
      v ^ 2 * (10 ^ 8 * (C + 1) * D) ≤ exp v ∧ v ^ 3 * (10 ^ 9 * D) ≤ exp v ∧
      v ^ 8 * (10 ^ 42 * (C + 1)) ≤ exp v := by
  have hexp : Tendsto (fun v : ℝ ↦ exp (v / 2)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const two_pos)
  filter_upwards [eventually_ge_atTop 1, hexp.eventually (eventually_ge_atTop D),
    eventually_ge_atTop (2 * Real.log (32 * D)),
    eventually_pow_mul_le_exp 2 (c := 10 ^ 8 * (C + 1) * D) (by positivity),
    eventually_pow_mul_le_exp 3 (c := 10 ^ 9 * D) (by positivity),
    eventually_pow_mul_le_exp 8 (c := 10 ^ 42 * (C + 1)) (by positivity)]
    with v h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, by linarith, h4, h5, h6⟩

/-- The tail numerics (readable (6.10) with `Y_aux = x^{100}`, `log U = 10^{20} (log x)^4`). -/
lemma tail_numeric {C v Qr Nr MYr : ℝ} {K : ℕ} (hC : 0 ≤ C) (hv : 1 ≤ v)
    (hv8 : v ^ 8 * (10 ^ 42 * (C + 1)) ≤ exp v) (hK : 1000 * v ≤ K)
    (hlogN0 : 0 ≤ Real.log Nr) (hlogN : Real.log Nr ≤ 10 ^ 20 * v ^ 4 + 1)
    (hlogQN0 : 0 ≤ Real.log (2 * Qr * Nr)) (hlogQN : Real.log (2 * Qr * Nr) ≤ 2 * 10 ^ 20 * v ^ 4)
    (hMY : exp (50 * v) / 2 ≤ Real.sqrt MYr) :
    (1 / 2) ^ K * (Real.log Nr * (1 + Real.log Nr)) +
      3 * (C * Real.log (2 * Qr * Nr) ^ 2) / Real.sqrt MYr ≤ exp (-49 * v) := by
  have hv0 : 0 ≤ v := by linarith
  have hE50 := Real.exp_pos (50 * v)
  have hsMY : 0 < Real.sqrt MYr := lt_of_lt_of_le (by positivity) hMY
  -- (1/2)^K ≤ exp(-50 v)
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h2K : exp (50 * v) ≤ 2 ^ K := by
    have : (2 : ℝ) ^ K = exp (K * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [this, Real.exp_le_exp]
    nlinarith
  have hhalf : (1 / 2 : ℝ) ^ K ≤ exp (-(50 * v)) := by
    rw [Real.exp_neg, one_div, inv_pow]
    exact inv_anti₀ hE50 h2K
  -- v^8 ≤ exp v / 10^42
  have hv8' : v ^ 8 * 10 ^ 42 ≤ exp v := by
    have : v ^ 8 * 10 ^ 42 ≤ v ^ 8 * (10 ^ 42 * (C + 1)) := by
      have : (0 : ℝ) ≤ v ^ 8 := by positivity
      nlinarith
    linarith
  have hv8C : C * v ^ 8 * 10 ^ 42 ≤ exp v := by
    have : C * v ^ 8 * 10 ^ 42 ≤ v ^ 8 * (10 ^ 42 * (C + 1)) := by
      have : (0 : ℝ) ≤ v ^ 8 := by positivity
      nlinarith
    linarith
  have hexp49 : exp v * exp (-(50 * v)) = exp (-49 * v) := by rw [← Real.exp_add]; ring_nf
  have hv4 : 1 ≤ v ^ 4 := one_le_pow₀ hv
  -- term 1
  have hH : Real.log Nr * (1 + Real.log Nr) ≤ 6 * 10 ^ 40 * v ^ 8 := by
    have hL1 : (1 : ℝ) ≤ 10 ^ 20 * v ^ 4 := by nlinarith
    have : Real.log Nr * (1 + Real.log Nr) ≤ (10 ^ 20 * v ^ 4 + 1) * (10 ^ 20 * v ^ 4 + 2) := by
      apply mul_le_mul hlogN (by linarith) (by linarith) (by positivity)
    nlinarith
  have hT1 : (1 / 2 : ℝ) ^ K * (Real.log Nr * (1 + Real.log Nr)) ≤ exp (-49 * v) / 10 := by
    calc (1 / 2 : ℝ) ^ K * (Real.log Nr * (1 + Real.log Nr))
        ≤ exp (-(50 * v)) * (6 * 10 ^ 40 * v ^ 8) :=
          mul_le_mul hhalf hH (by positivity) (by positivity)
      _ = 6 / 100 * (exp (-(50 * v)) * (v ^ 8 * 10 ^ 42)) := by ring
      _ ≤ 6 / 100 * (exp (-(50 * v)) * exp v) := by gcongr
      _ ≤ exp (-49 * v) / 10 := by rw [mul_comm (exp _), hexp49]; linarith [Real.exp_pos (-49 * v)]
  -- term 2
  have hsq : Real.log (2 * Qr * Nr) ^ 2 ≤ 4 * 10 ^ 40 * v ^ 8 := by
    have := pow_le_pow_left₀ hlogQN0 hlogQN 2
    nlinarith
  have hT2 : 3 * (C * Real.log (2 * Qr * Nr) ^ 2) / Real.sqrt MYr ≤ exp (-49 * v) / 2 := by
    rw [div_le_iff₀ hsMY]
    have hstep : 3 * (C * Real.log (2 * Qr * Nr) ^ 2) ≤ 12 * 10 ^ 40 * (C * v ^ 8) := by
      have := mul_le_mul_of_nonneg_left hsq hC
      nlinarith
    have hgoal : 12 * 10 ^ 40 * (C * v ^ 8) ≤ exp (-49 * v) / 2 * (exp (50 * v) / 2) := by
      have e1 : exp (-49 * v) * exp (50 * v) = exp v := by rw [← Real.exp_add]; ring_nf
      have : exp (-49 * v) / 2 * (exp (50 * v) / 2) = exp v / 4 := by rw [← e1]; ring
      rw [this]
      nlinarith
    calc 3 * (C * Real.log (2 * Qr * Nr) ^ 2) ≤ 12 * 10 ^ 40 * (C * v ^ 8) := hstep
      _ ≤ exp (-49 * v) / 2 * (exp (50 * v) / 2) := hgoal
      _ ≤ exp (-49 * v) / 2 * Real.sqrt MYr := by gcongr
  linarith [Real.exp_pos (-49 * v)]

/-- An active prime (`χ_K(p) = -1`) is odd and prime to `N₀ d` (readable §6.3: all primes dividing
`N₀` split in `K`, `χ_K(d) = 0`). -/
lemma active_prime_facts {N₀ d p : ℕ} [Fact d.Prime] (h18480 : 18480 ∣ N₀)
    (hdvd : N₀ ∣ 2 * (d + 1)) (hp : p.Prime) (hchi : chiK d p = -1) : ¬ p ∣ N₀ * d ∧ p ≠ 2 := by
  have hd := (Fact.out : d.Prime)
  have hpN : ¬ p ∣ N₀ := by
    intro h
    have h1 := Host.chiK_eq_one_of_dvd_two_mul h18480 hd hdvd hp h
    have h2 : chiK d p = 1 := h1
    rw [h2] at hchi
    norm_num at hchi
  have hpd : p ≠ d := by
    intro h
    rw [h, ZMod.natCast_self, MulChar.map_zero] at hchi
    norm_num at hchi
  refine ⟨fun h ↦ ?_, fun h2 ↦ ?_⟩
  · rcases hp.dvd_mul.1 h with h | h
    · exact hpN h
    · exact hpd ((Nat.prime_dvd_prime_iff_eq hp hd).1 h)
  · apply hpN
    rw [h2]
    exact dvd_trans (by norm_num) h18480

/-- Members of the pool class (6.2). -/
lemma pool_mem_facts {N₀ d t w m q : ℕ} [Fact d.Prime] (hDtw : N₀ * d = 2 ^ t * w) (hw : Odd w)
    (ht : 2 ^ t ∣ 2 * m) (hm2 : 2 ∣ m)
    (hqa : (q : ZMod (4 * m * w)) = ((1 + 2 * m * w : ℕ) : ZMod (4 * m * w))) :
    q ≡ 1 [MOD N₀ * d] ∧ q ≡ 1 + 2 * m [MOD 4 * m] ∧ q % 4 = 1 ∧ chiK d q = 1 := by
  have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).1 hqa
  obtain ⟨h1, h2⟩ := pool_class_spec hDtw hw ht hmod
  have h4 : q ≡ 1 + 2 * m [MOD 4] := Nat.ModEq.of_dvd ⟨m, rfl⟩ h2
  obtain ⟨k, rfl⟩ := hm2
  have h4' : q % 4 = 1 := by
    have : q % 4 = (1 + 2 * (2 * k)) % 4 := h4
    omega
  refine ⟨h1, h2, h4', ?_⟩
  have hd1 : q ≡ 1 [MOD d] := Nat.ModEq.of_dvd (dvd_mul_left d N₀) h1
  have : (q : ZMod d) = 1 := by
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]; exact hd1
  rw [this, map_one]

lemma log_le_of_le_exp {X Dr v s : ℝ} (hX : 0 < X) (hDr : 0 < Dr) (hle : X ≤ 32 * Dr * exp s)
    (hvlog : Real.log (32 * Dr) ≤ v / 2) : Real.log X ≤ v / 2 + s := by
  calc Real.log X ≤ Real.log (32 * Dr * exp s) := Real.log_le_log hX hle
    _ = Real.log (32 * Dr) + s := by
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    _ ≤ v / 2 + s := by linarith

/-- The weighted count of the pool (readable (6.3)) from the progression form of (1.4). -/
lemma pool_lower {C : ℝ} (hC0 : 0 ≤ C)
    (hP : ∀ (Q : ℕ) [NeZero Q] (a : (ZMod Q)ˣ) (u : ℝ), 2 ≤ u →
      |(∑ p ∈ (Finset.Icc 1 ⌊u⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ZMod Q) = (a : ZMod Q)),
          Real.log p) - u / (Q.totient : ℝ)| ≤
        C * Real.sqrt u * (Real.log (2 * (Q : ℝ) * u)) ^ 2)
    (Mp : ℕ) [NeZero Mp] (a : (ZMod Mp)ˣ) {Z L : ℝ} (hZ : 2 ≤ Z)
    (hL : Real.log (4 * (Mp : ℝ) * Z) ≤ L) (pool : Finset ℕ)
    (hpool : pool = (Ioc ⌊Z⌋₊ ⌊2 * Z⌋₊).filter
      (fun q : ℕ ↦ q.Prime ∧ (q : ZMod Mp) = (a : ZMod Mp))) :
    Z / (Mp.totient : ℝ) - 3 * C * Real.sqrt Z * L ^ 2 ≤ ∑ q ∈ pool, Real.log q := by
  have hfloor : ⌊Z⌋₊ ≤ ⌊2 * Z⌋₊ := Nat.floor_le_floor (by linarith)
  rw [hpool, sum_filter_Ioc_eq_sub _ _ hfloor]
  have h2 := abs_le.1 (hP Mp a (2 * Z) (by linarith))
  have h1 := abs_le.1 (hP Mp a Z hZ)
  have hMp1 : (1 : ℝ) ≤ Mp := by exact_mod_cast (NeZero.pos Mp)
  have herr := pool_err_le hC0 hMp1 (by linarith : (1 : ℝ) ≤ Z) hL
  have e2 : 2 * Z / (Mp.totient : ℝ) = 2 * (Z / (Mp.totient : ℝ)) := by ring
  linarith

/-- The twisted pool sum (readable (6.4)) has no main term. -/
lemma pool_twisted {C : ℝ} (hC0 : 0 ≤ C) (hE : ExplicitBound C) {Mp R : ℕ} [NeZero Mp]
    [NeZero R] (hcop : Mp.Coprime R) {ψ : DirichletCharacter ℂ R} (hψ : ψ ≠ 1) (a : (ZMod Mp)ˣ)
    {Z L : ℝ} (hZ : 2 ≤ Z) (hL : Real.log (4 * ((Mp * R : ℕ) : ℝ) * Z) ≤ L) (pool : Finset ℕ)
    (hpool : pool = (Ioc ⌊Z⌋₊ ⌊2 * Z⌋₊).filter
      (fun q : ℕ ↦ q.Prime ∧ (q : ZMod Mp) = (a : ZMod Mp))) :
    ‖∑ q ∈ pool, ψ q * (Real.log q : ℂ)‖ ≤ 3 * C * Real.sqrt Z * L ^ 2 := by
  have hfloor : ⌊Z⌋₊ ≤ ⌊2 * Z⌋₊ := Nat.floor_le_floor (by linarith)
  rw [hpool, sum_filter_Ioc_eq_sub _ _ hfloor]
  have h2 := norm_twisted_progression_le hE hcop hψ a (u := 2 * Z) (by linarith)
  have h1 := norm_twisted_progression_le hE hcop hψ a (u := Z) hZ
  have hMR1 : (1 : ℝ) ≤ ((Mp * R : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (NeZero.pos Mp) (NeZero.pos R)
  have herr := pool_err_le hC0 hMR1 (by linarith : (1 : ℝ) ≤ Z) hL
  refine (norm_sub_le _ _).trans ?_
  linarith

/-- From the weighted counts to the cardinalities (readable §6.3): if the twisted weight is at most
`1/100` of the weight and every pool prime has `log q ∈ [4v, 4v + 1]`, then at most two thirds of
the pool are residues. -/
lemma card_residue_le {pool : Finset ℕ} {p : ℕ} {v : ℝ} (hv : 1 ≤ v)
    (hlog : ∀ q ∈ pool, 4 * v ≤ Real.log q ∧ Real.log q ≤ 4 * v + 1)
    (hval : ∀ q ∈ pool, jacobiSym (p : ℤ) q = 1 ∨ jacobiSym (p : ℤ) q = -1)
    (hW : |∑ q ∈ pool, ((jacobiSym (p : ℤ) q : ℤ) : ℝ) * Real.log q| ≤
      (∑ q ∈ pool, Real.log q) / 100) :
    ((pool.filter (fun q ↦ ¬ jacobiSym (p : ℤ) q = -1)).card : ℝ) ≤ (2 / 3 : ℝ) * (#pool : ℝ) := by
  have hsum : 2 * ∑ q ∈ pool.filter (fun q ↦ ¬ jacobiSym (p : ℤ) q = -1), Real.log q =
      ∑ q ∈ pool, Real.log q + ∑ q ∈ pool, ((jacobiSym (p : ℤ) q : ℤ) : ℝ) * Real.log q := by
    rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rcases hval q hq with h | h
    · rw [h]; norm_num; ring
    · rw [h]; norm_num
  have hcard : ((pool.filter (fun q ↦ ¬ jacobiSym (p : ℤ) q = -1)).card : ℝ) * (4 * v) ≤
      ∑ q ∈ pool.filter (fun q ↦ ¬ jacobiSym (p : ℤ) q = -1), Real.log q := by
    have h := Finset.card_nsmul_le_sum (pool.filter (fun q ↦ ¬ jacobiSym (p : ℤ) q = -1))
      (fun q : ℕ ↦ Real.log q) (4 * v) (fun q hq ↦ (hlog q (Finset.mem_filter.1 hq).1).1)
    rwa [nsmul_eq_mul] at h
  have hW1 : ∑ q ∈ pool, Real.log q ≤ #pool * (4 * v + 1) := by
    have h := Finset.sum_le_card_nsmul pool (fun q : ℕ ↦ Real.log q) (4 * v + 1)
      (fun q hq ↦ (hlog q hq).2)
    rwa [nsmul_eq_mul] at h
  have hWψ := (abs_le.1 hW).2
  have hP0 : (0 : ℝ) ≤ #pool := Nat.cast_nonneg _
  have hfin : ((pool.filter (fun q ↦ ¬ jacobiSym (p : ℤ) q = -1)).card : ℝ) * (4 * v) ≤
      (2 / 3 * #pool) * (4 * v) := by
    nlinarith [mul_nonneg hP0 (sub_nonneg.2 hv)]
  exact le_of_mul_le_mul_right hfin (by linarith)

set_option maxHeartbeats 4000000 in
/-- **The auxiliary primes (readable §6.3–6.4, (6.1)–(6.10)).** For `18480 ∣ N₀ ∣ d + 1`, `d`
prime: at every large scale `x = e^v` and for every power of two `m ∈ [√x, 2√x]` there are at most
`1000 log x + 1` primes `q_i ∈ [x⁴, 2x⁴]`, `q_i ≡ 1 mod N₀ d`, `q_i ≡ 1 + 2m mod 4m`, such that the
active primes `p < exp((10¹⁰ (log x)²)²)` (`χ_K(p) = -1`) that are residues modulo every `q_i`
carry `∑ log p / p ≤ x^{-49}`. -/
theorem auxSupply_core (N₀ d : ℕ) [hdp : Fact d.Prime] (h18480 : 18480 ∣ N₀)
    (hdvd : N₀ ∣ 2 * (d + 1)) :
    ∀ᶠ v : ℝ in atTop, ∀ m : ℕ, (∃ e, m = 2 ^ (e + 1)) →
      (m : ℝ) ∈ Set.Icc (exp (v / 2)) (2 * exp (v / 2)) →
      ∃ aux : Finset ℕ, (∀ q ∈ aux, q.Prime ∧ q ≡ 1 [MOD N₀ * d]) ∧
        (∀ q ∈ aux, q ≡ 1 + 2 * m [MOD 4 * m] ∧
          (q : ℝ) ∈ Set.Icc (exp (4 * v)) (2 * exp (4 * v))) ∧
        (#aux : ℝ) ≤ 1000 * v + 1 ∧
        ∑ p ∈ (Finset.range ⌈exp ((1e10 * v ^ 2) ^ 2)⌉₊).filter (fun p : ℕ ↦ p.Prime ∧
          chiK d p = -1 ∧ ∀ q ∈ aux, jacobiSym (p : ℤ) q ≠ -1), Real.log p / p ≤
          exp (-49 * v) := by
  classical
  -- the constants of (1.4)
  obtain ⟨C₁, hC₁, hP₁⟩ := prime_sum_in_progression_approx
  obtain ⟨C₂, _, hE₂⟩ := exists_explicitBound
  set C := max C₁ C₂ with hCdef
  have hC0 : 0 ≤ C := le_trans hC₁.le (le_max_left _ _)
  have hE : ExplicitBound C := hE₂.mono (le_max_right _ _)
  have hP : ∀ (Q : ℕ) [NeZero Q] (a : (ZMod Q)ˣ) (u : ℝ), 2 ≤ u →
      |(∑ p ∈ (Finset.Icc 1 ⌊u⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ZMod Q) = (a : ZMod Q)),
          Real.log p) - u / (Q.totient : ℝ)| ≤
        C * Real.sqrt u * (Real.log (2 * (Q : ℝ) * u)) ^ 2 := by
    intro Q _ a u hu
    refine (hP₁ Q a u hu).trans ?_
    have : 0 ≤ Real.sqrt u * (Real.log (2 * (Q : ℝ) * u)) ^ 2 := by positivity
    have hle : C₁ ≤ C := le_max_left _ _
    nlinarith
  have hd := hdp.out
  have hN₀pos : 0 < N₀ := Nat.pos_of_dvd_of_pos hdvd (by omega)
  have hDpos : 0 < N₀ * d := Nat.mul_pos hN₀pos hd.pos
  obtain ⟨t, w, hw, hDtw⟩ := Nat.exists_eq_two_pow_mul_odd hDpos.ne'
  have hD1 : (1 : ℝ) ≤ ((N₀ * d : ℕ) : ℝ) := by exact_mod_cast hDpos
  filter_upwards [eventually_numeric hC0 hD1] with v ⟨hv1, hvD, hvlog, hv2, hv3, hv8⟩
  rintro m ⟨e, hme⟩ ⟨hm_lo, hm_hi⟩
  have hv0 : 0 ≤ v := by linarith
  have h2t_le : 2 ^ t ≤ m := by
    have h1 : 2 ^ t ≤ N₀ * d := by rw [hDtw]; exact Nat.le_mul_of_pos_right _ hw.pos
    have h1' : ((2 ^ t : ℕ) : ℝ) ≤ ((N₀ * d : ℕ) : ℝ) := by exact_mod_cast h1
    have h2 : ((2 ^ t : ℕ) : ℝ) ≤ m := le_trans h1' (hvD.trans hm_lo)
    exact_mod_cast h2
  set Dr : ℝ := ((N₀ * d : ℕ) : ℝ) with hDrdef
  have hDr0 : 0 < Dr := by linarith
  -- the power of two
  have hm2 : 2 ∣ m := ⟨2 ^ e, by rw [hme, pow_succ]; ring⟩
  have ht : 2 ^ t ∣ 2 * m := by
    have : t ≤ e + 1 := by
      rw [hme] at h2t_le
      exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h2t_le
    rw [hme]
    exact dvd_mul_of_dvd_right (pow_dvd_pow 2 this) 2
  -- the pool modulus and class (6.2)
  have hm_pos : 0 < m := by rw [hme]; positivity
  have hw_pos : 0 < w := hw.pos
  have hMp_pos : 0 < 4 * m * w := by positivity
  haveI : NeZero (4 * m * w) := ⟨hMp_pos.ne'⟩
  set a : (ZMod (4 * m * w))ˣ := ZMod.unitOfCoprime (1 + 2 * m * w) (pool_class_coprime m w)
    with hadef
  have ha_val : (a : ZMod (4 * m * w)) = ((1 + 2 * m * w : ℕ) : ZMod (4 * m * w)) :=
    ZMod.coe_unitOfCoprime _ _
  have hwD : w ≤ N₀ * d := by rw [hDtw]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hMp_le : ((4 * m * w : ℕ) : ℝ) ≤ 8 * Dr * exp (v / 2) := by
    have h2 : (w : ℝ) ≤ Dr := by rw [hDrdef]; exact_mod_cast hwD
    push_cast
    calc (4 : ℝ) * m * w ≤ 4 * (2 * exp (v / 2)) * Dr := by gcongr
      _ = 8 * Dr * exp (v / 2) := by ring
  -- the scales
  set Z : ℝ := exp (4 * v) with hZdef
  have hZpos : 0 < Z := Real.exp_pos _
  have hZ2 : 2 ≤ Z := by
    have := Real.add_one_le_exp (4 * v)
    linarith
  have hlogZ : Real.log Z = 4 * v := Real.log_exp _
  have hsqZ : Real.sqrt Z = exp (2 * v) := by
    have : Z = exp (2 * v) * exp (2 * v) := by rw [hZdef, ← Real.exp_add]; ring_nf
    rw [this, Real.sqrt_mul_self (Real.exp_pos _).le]
  have hlog2Z : Real.log (2 * Z) ≤ 4 * v + 1 := by
    rw [Real.log_mul (by norm_num) hZpos.ne', hlogZ]
    linarith [Real.log_two_lt_d9]
  have hlog2Z0 : 0 < Real.log (2 * Z) := Real.log_pos (by linarith)
  set T35 : ℝ := exp (4 * v - v / 2) with hT35
  have hF : ∀ K₀ : ℝ, 0 ≤ K₀ → K₀ ≤ 10 ^ 8 → K₀ * C * Dr * v ^ 2 * exp (2 * v) ≤ T35 := by
    intro K₀ hK₀ hK₀'
    have h1 : K₀ * C * Dr * v ^ 2 ≤ exp v := by
      have hKC : K₀ * C ≤ 10 ^ 8 * (C + 1) := by nlinarith
      have hDv : 0 ≤ Dr * v ^ 2 := by positivity
      calc K₀ * C * Dr * v ^ 2 = (K₀ * C) * (Dr * v ^ 2) := by ring
        _ ≤ (10 ^ 8 * (C + 1)) * (Dr * v ^ 2) := mul_le_mul_of_nonneg_right hKC hDv
        _ = v ^ 2 * (10 ^ 8 * (C + 1) * Dr) := by ring
        _ ≤ exp v := hv2
    calc K₀ * C * Dr * v ^ 2 * exp (2 * v) ≤ exp v * exp (2 * v) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = exp (3 * v) := by rw [← Real.exp_add]; ring_nf
      _ ≤ T35 := Real.exp_le_exp.2 (by linarith)
  -- the pool `𝒫` (readable (6.3))
  set pool : Finset ℕ := (Ioc ⌊Z⌋₊ ⌊2 * Z⌋₊).filter
    (fun q : ℕ ↦ q.Prime ∧ (q : ZMod (4 * m * w)) = (a : ZMod (4 * m * w))) with hpooldef
  have hpool_mem : ∀ q ∈ pool, q.Prime ∧ Z < q ∧ (q : ℝ) ≤ 2 * Z ∧ q ≡ 1 [MOD N₀ * d] ∧
      q ≡ 1 + 2 * m [MOD 4 * m] ∧ q % 4 = 1 ∧ chiK d q = 1 := by
    intro q hq
    rw [hpooldef, Finset.mem_filter, Finset.mem_Ioc] at hq
    obtain ⟨⟨hq1, hq2⟩, hqp, hqa⟩ := hq
    rw [ha_val] at hqa
    obtain ⟨f1, f2, f3, f4⟩ := pool_mem_facts hDtw hw ht hm2 hqa
    refine ⟨hqp, Nat.lt_of_floor_lt hq1, ?_, f1, f2, f3, f4⟩
    exact (Nat.le_floor_iff (by linarith)).1 hq2
  have hpool_log : ∀ q ∈ pool, 4 * v ≤ Real.log q ∧ Real.log q ≤ 4 * v + 1 := by
    intro q hq
    obtain ⟨hqp, hqZ, hq2Z, _⟩ := hpool_mem q hq
    refine ⟨?_, ?_⟩
    · rw [← hlogZ]; exact Real.log_le_log hZpos hqZ.le
    · exact (Real.log_le_log (by exact_mod_cast hqp.pos) hq2Z).trans hlog2Z
  -- the weighted count of the pool
  set W : ℝ := ∑ q ∈ pool, Real.log q with hWdef
  set W₀ : ℝ := T35 / (9 * Dr) with hW₀def
  have hlogMp : Real.log (4 * ((4 * m * w : ℕ) : ℝ) * Z) ≤ 5 * v := by
    have hle : 4 * ((4 * m * w : ℕ) : ℝ) * Z ≤ 32 * Dr * exp (v / 2 + 4 * v) := by
      rw [Real.exp_add, ← hZdef]
      calc 4 * ((4 * m * w : ℕ) : ℝ) * Z ≤ 4 * (8 * Dr * exp (v / 2)) * Z := by gcongr
        _ = 32 * Dr * (exp (v / 2) * Z) := by ring
    have := log_le_of_le_exp (by positivity) hDr0 hle hvlog
    linarith
  have hW : W₀ ≤ W := by
    have hlow := pool_lower hC0 hP (4 * m * w) a hZ2 hlogMp pool hpooldef
    have htot : (0 : ℝ) < (4 * m * w).totient := by
      exact_mod_cast Nat.totient_pos.2 hMp_pos
    have htot_le : ((4 * m * w).totient : ℝ) ≤ 8 * Dr * exp (v / 2) :=
      le_trans (by exact_mod_cast Nat.totient_le _) hMp_le
    have hZphi : T35 / (8 * Dr) ≤ Z / ((4 * m * w).totient : ℝ) := by
      calc T35 / (8 * Dr) = Z / (8 * Dr * exp (v / 2)) := by
            rw [hT35, hZdef, Real.exp_sub]; field_simp
        _ ≤ Z / ((4 * m * w).totient : ℝ) := div_le_div_of_nonneg_left hZpos.le htot htot_le
    have h75 : 3 * C * Real.sqrt Z * (5 * v) ^ 2 ≤ T35 / (72 * Dr) := by
      rw [hsqZ, le_div_iff₀ (by positivity)]
      calc 3 * C * exp (2 * v) * (5 * v) ^ 2 * (72 * Dr) =
            5400 * C * Dr * v ^ 2 * exp (2 * v) := by ring
        _ ≤ T35 := hF 5400 (by norm_num) (by norm_num)
    have hT : T35 / (8 * Dr) - T35 / (72 * Dr) = W₀ := by
      rw [hW₀def]; field_simp; ring
    linarith
  -- the number of pool primes (readable (6.3))
  have hpoolW : W ≤ #pool * (4 * v + 1) := by
    have h := Finset.sum_le_card_nsmul pool (fun q : ℕ ↦ Real.log q) (4 * v + 1)
      (fun q hq ↦ (hpool_log q hq).2)
    rwa [nsmul_eq_mul] at h
  set K : ℕ := ⌈1000 * v⌉₊ with hKdef
  have hK_lo : 1000 * v ≤ K := Nat.le_ceil _
  have hK_hi : (K : ℝ) ≤ 1000 * v + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hpool_big : 2 * (K : ℝ) ^ 2 < #pool := by
    have h1 : 2 * (K : ℝ) ^ 2 * (4 * v + 1) ≤ 10020010 * v ^ 3 := by
      have hK1 : (K : ℝ) ≤ 1001 * v := by linarith
      have h4v : 4 * v + 1 ≤ 5 * v := by linarith
      calc 2 * (K : ℝ) ^ 2 * (4 * v + 1) ≤ 2 * (1001 * v) ^ 2 * (5 * v) := by gcongr
        _ = 10020010 * v ^ 3 := by ring
    have h2 : 10020010 * v ^ 3 < W₀ := by
      rw [hW₀def, lt_div_iff₀ (by positivity)]
      calc 10020010 * v ^ 3 * (9 * Dr) = (90180090 / 10 ^ 9) * (v ^ 3 * (10 ^ 9 * Dr)) := by
            ring
        _ ≤ (90180090 / 10 ^ 9) * exp v := by gcongr
        _ < exp v := by linarith [Real.exp_pos v]
        _ ≤ T35 := Real.exp_le_exp.2 (by linarith)
    have h3 : 2 * (K : ℝ) ^ 2 * (4 * v + 1) < #pool * (4 * v + 1) := by linarith
    exact lt_of_mul_lt_mul_right h3 (by linarith)
  have hpool_pos : 0 < #pool := by
    have : (0 : ℝ) < #pool := lt_of_le_of_lt (by positivity) hpool_big
    exact_mod_cast this
  -- the active primes below `Y_aux = x^{100}`
  set MY : ℕ := ⌊exp (100 * v)⌋₊ with hMYdef
  set Targets : Finset ℕ := (Icc 1 MY).filter (fun p : ℕ ↦ p.Prime ∧ chiK d p = -1)
    with hTdef
  have hx2 : (2 : ℝ) ≤ exp v := by linarith [Real.add_one_le_exp v]
  have htargets : (#Targets : ℝ) ≤ (exp v) ^ (100 : ℝ) := by
    have e : (exp v) ^ (100 : ℝ) = exp (100 * v) := by rw [← Real.exp_mul]; ring_nf
    rw [e]
    have h1 : #Targets ≤ MY := by
      calc #Targets ≤ #(Icc 1 MY) := Finset.card_filter_le _ _
        _ = MY := by simp
    calc (#Targets : ℝ) ≤ MY := by exact_mod_cast h1
      _ ≤ exp (100 * v) := Nat.floor_le (Real.exp_pos _).le
  have hKscale : 300 * Real.log (exp v) + 3 ≤ (K : ℝ) := by
    rw [Real.log_exp]; linarith
  have hunion := union_bound_lt_one_of_log_scale hx2 htargets hKscale hpool_big
  -- every active prime `p ≤ Y_aux` is a nonresidue modulo at least a third of the pool (6.4)
  have hbad : ∀ p ∈ Targets, ((pool.filter (fun q ↦ ¬ jacobiSym (p : ℤ) q = -1)).card : ℝ) ≤
      (2 / 3 : ℝ) * (#pool : ℝ) := by
    intro p hp
    rw [hTdef, Finset.mem_filter, Finset.mem_Icc] at hp
    obtain ⟨⟨_, hpMY⟩, hpp, hchi⟩ := hp
    obtain ⟨hpD, hp2⟩ := active_prime_facts h18480 hdvd hpp hchi
    have hpodd : Odd p := hpp.odd_of_ne_two hp2
    have hpY : (p : ℝ) ≤ exp (100 * v) :=
      le_trans (by exact_mod_cast hpMY) (Nat.floor_le (Real.exp_pos _).le)
    haveI : NeZero p := ⟨hpp.ne_zero⟩
    have hcop : (4 * m * w).Coprime p := by
      refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hpp).2 fun h ↦ ?_)
      rcases hpp.dvd_mul.1 h with h | h
      · rcases hpp.dvd_mul.1 h with h | h
        · have h4 : p ∣ 2 ^ 2 := by norm_num; exact h
          exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).1 (hpp.dvd_of_dvd_pow h4))
        · rw [hme] at h
          exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).1 (hpp.dvd_of_dvd_pow h))
      · exact hpD (dvd_trans h ⟨2 ^ t, by rw [hDtw]; ring⟩)
    have hψ := auxLegChar_ne_one hpp hp2
    have hval' : ∀ q ∈ pool, jacobiSym (q : ℤ) p = 1 ∨ jacobiSym (q : ℤ) p = -1 := by
      intro q hq
      obtain ⟨hqp, _, _, _, _, _, hqchi⟩ := hpool_mem q hq
      have hne : q ≠ p := by
        intro hqp'
        rw [hqp', hchi] at hqchi
        norm_num at hqchi
      exact jacobiSym.eq_one_or_neg_one (by
        rw [Int.gcd_natCast_natCast]; exact (Nat.coprime_primes hqp hpp).2 hne)
    have hQR : ∀ q ∈ pool, jacobiSym (p : ℤ) q = jacobiSym (q : ℤ) p := fun q hq ↦
      jacobiSym.quadratic_reciprocity_one_mod_four' hpodd (hpool_mem q hq).2.2.2.2.2.1
    have hval : ∀ q ∈ pool, jacobiSym (p : ℤ) q = 1 ∨ jacobiSym (p : ℤ) q = -1 := fun q hq ↦ by
      rw [hQR q hq]; exact hval' q hq
    -- the twisted sum has no main term (6.4)
    have hlogMpp : Real.log (4 * ((4 * m * w * p : ℕ) : ℝ) * Z) ≤ 105 * v := by
      have hle : 4 * ((4 * m * w * p : ℕ) : ℝ) * Z ≤
          32 * Dr * exp (v / 2 + 100 * v + 4 * v) := by
        rw [Real.exp_add, Real.exp_add, ← hZdef]
        have : ((4 * m * w * p : ℕ) : ℝ) = ((4 * m * w : ℕ) : ℝ) * p := by push_cast; ring
        rw [this]
        calc 4 * (((4 * m * w : ℕ) : ℝ) * p) * Z ≤
              4 * ((8 * Dr * exp (v / 2)) * exp (100 * v)) * Z := by gcongr
          _ = 32 * Dr * (exp (v / 2) * exp (100 * v) * Z) := by ring
      have hpos : 0 < 4 * ((4 * m * w * p : ℕ) : ℝ) * Z := by
        have : (0 : ℝ) < ((4 * m * w * p : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_pos hMp_pos hpp.pos
        positivity
      have := log_le_of_le_exp hpos hDr0 hle hvlog
      linarith
    have htw := pool_twisted hC0 hE hcop hψ a hZ2 hlogMpp pool hpooldef
    have hW' : |∑ q ∈ pool, ((jacobiSym (p : ℤ) q : ℤ) : ℝ) * Real.log q| ≤ W / 100 := by
      have hc : ((∑ q ∈ pool, ((jacobiSym (p : ℤ) q : ℤ) : ℝ) * Real.log q : ℝ) : ℂ) =
          ∑ q ∈ pool, auxLegChar p q * (Real.log q : ℂ) := by
        push_cast
        exact Finset.sum_congr rfl fun q hq ↦ by rw [auxLegChar_apply_nat hpp, hQR q hq]
      have hnorm : |∑ q ∈ pool, ((jacobiSym (p : ℤ) q : ℤ) : ℝ) * Real.log q| ≤
          3 * C * Real.sqrt Z * (105 * v) ^ 2 := by
        rw [← Real.norm_eq_abs, ← Complex.norm_real, hc]
        exact htw
      refine hnorm.trans (le_trans ?_ (div_le_div_of_nonneg_right hW (by norm_num)))
      rw [hsqZ, hW₀def, div_div, le_div_iff₀ (by positivity)]
      calc 3 * C * exp (2 * v) * (105 * v) ^ 2 * (9 * Dr * 100) =
            29767500 * C * Dr * v ^ 2 * exp (2 * v) := by ring
        _ ≤ T35 := hF 29767500 (by norm_num) (by norm_num)
    exact card_residue_le hv1 hpool_log hval hW'
  -- the simultaneous choice (6.5)–(6.6)
  obtain ⟨qa, hinj, hmem, hcov⟩ := exists_injective_covering_tuple pool Targets
    (fun p q ↦ jacobiSym (p : ℤ) q = -1) hpool_pos hbad hunion
  set aux : Finset ℕ := Finset.univ.image qa with hauxdef
  have haux_pool : ∀ q ∈ aux, q ∈ pool := by
    intro q hq
    rw [hauxdef, Finset.mem_image] at hq
    obtain ⟨i, _, rfl⟩ := hq
    exact hmem i
  have hcard_aux : #aux = K := by
    rw [hauxdef, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  refine ⟨aux, fun q hq ↦ ?_, fun q hq ↦ ?_, ?_, ?_⟩
  · obtain ⟨hqp, _, _, h1, _⟩ := hpool_mem q (haux_pool q hq)
    exact ⟨hqp, h1⟩
  · obtain ⟨_, hqZ, hq2Z, _, h2, _⟩ := hpool_mem q (haux_pool q hq)
    exact ⟨h2, hqZ.le, hq2Z⟩
  · rw [hcard_aux]; exact hK_hi
  -- the total loss (6.8)–(6.10)
  set N : ℕ := ⌈exp ((1e10 * v ^ 2) ^ 2)⌉₊ with hNdef
  have hL : (1e10 * v ^ 2) ^ 2 = 10 ^ 20 * v ^ 4 := by norm_num; ring
  have hMY2 : 2 ≤ MY := by
    rw [hMYdef]
    apply Nat.le_floor
    have := Real.add_one_le_exp (100 * v)
    push_cast
    linarith
  have h2Z_Y : 2 * Z ≤ exp (100 * v) := by
    have h96 : 2 ≤ exp (96 * v) := by linarith [Real.add_one_le_exp (96 * v)]
    have : exp (100 * v) = exp (96 * v) * Z := by rw [hZdef, ← Real.exp_add]; ring_nf
    rw [this]
    exact mul_le_mul_of_nonneg_right h96 hZpos.le
  have hqMY : ∀ q ∈ aux, q ≤ MY := by
    intro q hq
    have hq' := haux_pool q hq
    rw [hpooldef, Finset.mem_filter, Finset.mem_Ioc] at hq'
    exact le_trans hq'.1.2 (Nat.floor_le_floor h2Z_Y)
  have haux' : ∀ q ∈ aux, q.Prime ∧ q ≠ 2 := by
    intro q hq
    obtain ⟨hqp, _, _, _, _, h4, _⟩ := hpool_mem q (haux_pool q hq)
    exact ⟨hqp, by omega⟩
  have hsub : (Finset.range N).filter (fun p : ℕ ↦ p.Prime ∧ chiK d p = -1 ∧
        ∀ q ∈ aux, jacobiSym (p : ℤ) q ≠ -1) ⊆
      (Ioc MY N).filter (fun p : ℕ ↦ p.Prime ∧ ∀ q ∈ aux, jacobiSym (p : ℤ) q ≠ -1) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨hpN, hpp, hchi, hJ⟩ := hp
    rw [Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨?_, hpN.le⟩, hpp, hJ⟩
    by_contra hle
    push_neg at hle
    have hpT : p ∈ Targets := by
      rw [hTdef, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hpp.one_lt.le, hle⟩, hpp, hchi⟩
    obtain ⟨i, hi⟩ := hcov p hpT
    exact hJ (qa i) (by rw [hauxdef]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)) hi
  have htail := tail_sum_le hC0 hE haux' hMY2 hqMY (N := N)
  -- the numerical bound
  have hN0 : 0 < N := Nat.ceil_pos.2 (Real.exp_pos _)
  have hNr1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  have hlogN : Real.log N ≤ 10 ^ 20 * v ^ 4 + 1 := by
    have hNle : (N : ℝ) ≤ exp (10 ^ 20 * v ^ 4 + 1) := by
      have h1 : (N : ℝ) < exp ((1e10 * v ^ 2) ^ 2) + 1 :=
        Nat.ceil_lt_add_one (Real.exp_pos _).le
      rw [hL] at h1
      have h3 : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h4 : (1 : ℝ) ≤ exp (10 ^ 20 * v ^ 4) := Real.one_le_exp (by positivity)
      calc (N : ℝ) ≤ exp (10 ^ 20 * v ^ 4) + 1 := h1.le
        _ ≤ exp (10 ^ 20 * v ^ 4) * 2 := by linarith
        _ ≤ exp (10 ^ 20 * v ^ 4) * exp 1 :=
            mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
        _ = exp (10 ^ 20 * v ^ 4 + 1) := (Real.exp_add _ _).symm
    calc Real.log N ≤ Real.log (exp (10 ^ 20 * v ^ 4 + 1)) :=
          Real.log_le_log (by linarith) hNle
      _ = 10 ^ 20 * v ^ 4 + 1 := Real.log_exp _
  have hQ1 : (1 : ℝ) ≤ ((∏ q ∈ aux, q : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun q hq ↦ (haux' q hq).1.pos
  have hlogQ : Real.log ((∏ q ∈ aux, q : ℕ) : ℝ) ≤ (1000 * v + 1) * (4 * v + 1) := by
    have hle : ((∏ q ∈ aux, q : ℕ) : ℝ) ≤ (2 * Z) ^ #aux := by
      rw [Nat.cast_prod, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun q _ ↦ Nat.cast_nonneg _)
        (fun q hq ↦ (hpool_mem q (haux_pool q hq)).2.2.1)
    calc Real.log ((∏ q ∈ aux, q : ℕ) : ℝ) ≤ Real.log ((2 * Z) ^ #aux) :=
          Real.log_le_log (by linarith) hle
      _ = #aux * Real.log (2 * Z) := Real.log_pow _ _
      _ ≤ (1000 * v + 1) * (4 * v + 1) := by
          rw [hcard_aux]
          exact mul_le_mul hK_hi hlog2Z hlog2Z0.le (by positivity)
  have hlogQN0 : 0 ≤ Real.log (2 * ((∏ q ∈ aux, q : ℕ) : ℝ) * N) :=
    Real.log_nonneg (by nlinarith)
  have hlogQN : Real.log (2 * ((∏ q ∈ aux, q : ℕ) : ℝ) * N) ≤ 2 * 10 ^ 20 * v ^ 4 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)]
    have hv2' : v ≤ v ^ 4 := le_self_pow₀ hv1 (by norm_num)
    have hv4' : v ^ 2 ≤ v ^ 4 := pow_le_pow_right₀ hv1 (by norm_num)
    have hv41 : 1 ≤ v ^ 4 := one_le_pow₀ hv1
    have hexp : (1000 * v + 1) * (4 * v + 1) = 4000 * v ^ 2 + 1004 * v + 1 := by ring
    linarith [Real.log_two_lt_d9]
  have hMYsq : exp (50 * v) / 2 ≤ Real.sqrt MY := by
    have h1 : exp (100 * v) - 1 < MY := Nat.sub_one_lt_floor _
    have h2 : (exp (50 * v) / 2) ^ 2 ≤ (MY : ℝ) := by
      have e : (exp (50 * v) / 2) ^ 2 = exp (100 * v) / 4 := by
        rw [div_pow, sq, ← Real.exp_add]; ring_nf
      rw [e]
      have : (2 : ℝ) ≤ exp (100 * v) := by linarith [Real.add_one_le_exp (100 * v)]
      linarith
    calc exp (50 * v) / 2 = Real.sqrt ((exp (50 * v) / 2) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt MY := Real.sqrt_le_sqrt h2
  have hnum := tail_numeric (K := #aux) hC0 hv1 hv8 (by rw [hcard_aux]; exact hK_lo)
    (Real.log_natCast_nonneg N) hlogN hlogQN0 hlogQN hMYsq
  calc ∑ p ∈ (Finset.range N).filter (fun p : ℕ ↦ p.Prime ∧ chiK d p = -1 ∧
          ∀ q ∈ aux, jacobiSym (p : ℤ) q ≠ -1), Real.log p / p
      ≤ ∑ p ∈ (Ioc MY N).filter (fun p : ℕ ↦ p.Prime ∧ ∀ q ∈ aux, jacobiSym (p : ℤ) q ≠ -1),
          Real.log p / p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦
          div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
    _ ≤ _ := htail
    _ ≤ exp (-49 * v) := hnum

end RealQuadraticHecke.AuxPrimes

