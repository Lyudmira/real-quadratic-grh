import K.Data.RelMagnitudes
import K.Scales.BehrendTower
import New.Data.DataExist
import Lib.General.NumberTheory.QuadFieldSplitting
import K.Curve.RelPeriod

/-!
# Relative admissible data exist at every large scale (Fact F5)

Port of compact `exists_data` (`New/Data/DataExist.lean:49`) to `KData`, for the host of readable
(5.6). The ingredients are those of compact where they are field-generic, and the manuscript's
where the host differs:
* the auxiliary primes `q_i` of readable §6.3–6.4 (`KParams.AuxSupply`: `K_x ≤ 1000 log x + 1`
  primes in `[x⁴, 2x⁴]`, `≡ 1 mod N₀ d`, `≡ 1 + 2m mod 4m`, whose exceptional active primes below
  `x₁` carry `∑ log p / p ≤ x^{−49}`);
* the `q`-tower `q^S ≥ x^{11(q−1)}` (readable (7.4)) and the `rt`-tower with `ord_{rt^c}(q²) > H_arc`
  (readable (7.5), lifting the exponent at `rt`: `KParams.exists_rt_exponent`);
* the thick set `Θ × 𝒞_aux`, `Θ` in the coset of `(1, −1)` (readable (7.9): full auxiliary fibres of
  a subset of `c_M⟨u⟩`): `exists_three_term_free` (compact, Behrend's construction through a
  homomorphism) applied to the projection to `(ℤ/q^S)ˣ` and an element of order `q^(S−1)`
  (`Scales.exists_unit_orderOf_prime_pow`), with coefficients up to `L_rel = 12 H_arc`;
* the prime windows in the fixed field (`KParams.frob₀_supply`, readable Proposition 8.1) for
  `g₀, g₁` and the window field, and `exists_mul_principal` (compact, class-group pigeonhole) with
  `QuadField.prime_inert_or_eq_mul`, `QuadField.q_eq_iff_legendreSym_ne_neg_one` for the integer
  `π_g` of `ℚ(√-d)` of norm `g₀ g₁`;
* the host of the level (`KParams.HostFamily`, readable §5).
The envelope is `log Q = 10⁴ (log x)²` (readable (5.7)), and `log x₁ = (10⁶ log Q)²`, the top of the
long window used in `K/Endgame/RelOneSided.lean`.
-/

noncomputable section

open Real Set Finset Filter NumberField

namespace RealQuadraticHecke

namespace KParams

variable (P : KParams)

/-- An admissible set of auxiliary primes: primes `≡ 1 mod N₀ d` (readable §6.3: they split in `K`,
lie outside `N₀ d` and are distinct from `q, rt`). -/
def AuxAdmissible (aux : Finset ℕ) : Prop := ∀ q ∈ aux, q.Prime ∧ q ≡ 1 [MOD P.N₀ * P.d]

lemma AuxAdmissible.prod_pos {aux : Finset ℕ} (h : P.AuxAdmissible aux) : 0 < ∏ q ∈ aux, q :=
  Finset.prod_pos fun q hq ↦ (h q hq).1.pos

/-- **The host family** (readable §5, (5.6), §10.1–10.2): for every level `(S, c)` and every
admissible set of auxiliary primes there is a host `E = M K` of conductor `N_pr q^S rt^c ∏ q_i`,
compatible with complete splitting, carrying the tight frames with the fixed constants
`P.Cfr, P.Qfr`. The frames come from the construction (the fixed bottom field, the base change of
its lattice, the half selector), so they are a property of the hosts of the family, not of every
`KHost`; `exists_kdata` passes them to its data. Not yet proved: the construction of `E` from the
fixed field `F`. -/
def HostFamily : Prop := ∀ (S c : ℕ) (aux : Finset ℕ) (hadm : P.AuxAdmissible aux),
  ∃ H : KHost P S c (∏ q ∈ aux, q), H.SplitCompatible ∧
    haveI : NeZero (∏ q ∈ aux, q) := ⟨(hadm.prod_pos P).ne'⟩
    H.HasFrames P.Cfr P.Qfr

/-- **The auxiliary primes** (readable §6.3–6.4, (6.1)–(6.10)): at every large scale `x = e^v` and
for the power of two `m ≍ √x`, there are at most `1000 log x + 1` admissible primes in `[x⁴, 2x⁴]`
with `v₂(q_i − 1) = v₂(m) + 1` whose exceptional active primes (`χ_K(p) = −1` and `p` a residue
at every `q_i`) below `x₁ = exp((10¹⁰ (log x)²)²)` carry `∑ log p / p ≤ x^{−49}`. Proved as
`KParams.auxSupply` (`K/AuxPrimes/RelAuxSupply.lean`, from `AuxPrimes.auxSupply_core`), from the
Dirichlet explicit formula (readable (1.4), `Imported.montgomery_vaughan_explicit_formula`). -/
def AuxSupply : Prop := ∀ᶠ v : ℝ in atTop, ∀ m : ℕ, (∃ e, m = 2 ^ (e + 1)) →
    (m : ℝ) ∈ Icc (exp (v / 2)) (2 * exp (v / 2)) →
    ∃ aux : Finset ℕ, P.AuxAdmissible aux ∧
      (∀ q ∈ aux, q ≡ 1 + 2 * m [MOD 4 * m] ∧ (q : ℝ) ∈ Icc (exp (4 * v)) (2 * exp (4 * v))) ∧
      (#aux : ℝ) ≤ 1000 * v + 1 ∧
      ∑ p ∈ (Finset.range ⌈exp ((1e10 * v ^ 2) ^ 2)⌉₊).filter (fun p : ℕ ↦ p.Prime ∧
        chiK P.d p = -1 ∧ ∀ q ∈ aux, jacobiSym (p : ℤ) q ≠ -1), Real.log p / p ≤ exp (-49 * v)

/-- The `rt`-tower separates the powers of `q²` (readable (7.4)–(7.5)): for every `H` there is an
exponent `c` with `ord_{rt^c}(q²) > H` and `rt^c ≤ K (H + 1)`, `K` depending only on `q, rt`
(lifting the exponent at the odd prime `rt`). -/
lemma exists_rt_exponent : ∃ K : ℝ, 1 ≤ K ∧ ∀ H : ℕ, ∃ c : ℕ,
    H < orderOf ((P.q : ZMod (P.rt ^ c)) ^ 2) ∧ (P.rt : ℝ) ^ c ≤ K * (H + 1) := by
  haveI : Fact P.rt.Prime := ⟨P.rt_prime⟩
  have hrt := P.rt_prime
  set y := P.q ^ 2 with hy_def
  have hy : ¬P.rt ∣ y := fun h ↦ P.q_ne_rt
    ((Nat.prime_dvd_prime_iff_eq hrt P.q_prime).1 (hrt.dvd_of_dvd_pow h)).symm
  have hcop : Nat.Coprime y P.rt :=
    Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hrt).2 hy)
  have hyu : IsUnit (y : ZMod P.rt) := (ZMod.isUnit_iff_coprime _ _).2 hcop
  set d := orderOf hyu.unit with hd_def
  have hd : 0 < d := orderOf_pos _
  set z := y ^ d with hz_def
  have hy2 : 2 ≤ y := by
    have := P.q_prime.two_le
    calc 2 ≤ P.q := this
      _ ≤ P.q ^ 2 := Nat.le_self_pow (by norm_num) _
  have hz1 : 1 < z := Nat.one_lt_pow hd.ne' (by omega)
  have hzmod : ((z : ℕ) : ZMod P.rt) = 1 := by
    have h1 : (hyu.unit ^ d : (ZMod P.rt)ˣ) = 1 := pow_orderOf_eq_one _
    have h2 := congrArg (fun u : (ZMod P.rt)ˣ ↦ (u : ZMod P.rt)) h1
    simpa [hz_def, Units.val_pow_eq_pow_val] using h2
  have hdvd : P.rt ∣ z - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hz1.le, hzmod, Nat.cast_one, sub_self]
  have hzr : ¬P.rt ∣ z := fun h ↦ hy (hrt.dvd_of_dvd_pow h)
  set a := padicValNat P.rt (z - 1) with ha_def
  refine ⟨(P.rt : ℝ) ^ (a + 1), one_le_pow₀ (by exact_mod_cast hrt.one_le), fun H ↦ ?_⟩
  set t := Nat.log P.rt H + 1 with ht_def
  have hHt : H < P.rt ^ t := Nat.lt_pow_succ_log_self hrt.one_lt H
  have hrtt : P.rt ^ t ≤ P.rt * (H + 1) := by
    rw [ht_def, pow_succ, mul_comm]
    refine Nat.mul_le_mul_left _ ?_
    calc P.rt ^ Nat.log P.rt H ≤ P.rt ^ Nat.log P.rt (H + 1) :=
          Nat.pow_le_pow_right hrt.pos (Nat.log_mono_right (Nat.le_succ H))
      _ ≤ H + 1 := Nat.pow_log_le_self P.rt (by omega)
  refine ⟨a + t, ?_, ?_⟩
  · -- `ord_{rt^{a+t}}(q²) ≥ rt^t > H`
    haveI : NeZero (P.rt ^ (a + t)) := ⟨pow_ne_zero _ hrt.ne_zero⟩
    have hyu' : IsUnit ((y : ℕ) : ZMod (P.rt ^ (a + t))) :=
      (ZMod.isUnit_iff_coprime _ _).2 (Nat.Coprime.pow_right _ hcop)
    have hcast : ((P.q : ZMod (P.rt ^ (a + t))) ^ 2) = ((y : ℕ) : ZMod (P.rt ^ (a + t))) := by
      rw [hy_def, Nat.cast_pow]
    rw [hcast]
    set o := orderOf ((y : ℕ) : ZMod (P.rt ^ (a + t))) with ho_def
    have ho : 0 < o := by
      rw [ho_def, ← hyu'.unit_spec, orderOf_units]
      exact orderOf_pos _
    have hpow : ((y : ℕ) : ZMod (P.rt ^ (a + t))) ^ o = 1 := pow_orderOf_eq_one _
    -- reduce modulo `rt`: `d ∣ o`
    have hdo : d ∣ o := by
      have hmod := congrArg (ZMod.castHom (dvd_pow_self P.rt (by omega : a + t ≠ 0))
        (ZMod P.rt)) hpow
      rw [map_pow, map_natCast, map_one] at hmod
      have : (hyu.unit ^ o : (ZMod P.rt)ˣ) = 1 := Units.ext (by simpa using hmod)
      exact orderOf_dvd_of_pow_eq_one this
    obtain ⟨k, hk⟩ := hdo
    have hk0 : k ≠ 0 := by rintro rfl; omega
    -- `rt^{a+t} ∣ z^k − 1`
    have hzk : P.rt ^ (a + t) ∣ z ^ k - 1 := by
      have h1 : ((z ^ k : ℕ) : ZMod (P.rt ^ (a + t))) = 1 := by
        rw [hz_def, ← pow_mul, ← hk, Nat.cast_pow]; exact hpow
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), h1,
        Nat.cast_one, sub_self]
    have hlte := padicValNat.pow_sub_pow (p := P.rt) P.rt_odd (x := z) (y := 1) hz1
      (by simpa using hdvd) hzr hk0
    rw [one_pow] at hlte
    have hv : a + t ≤ padicValNat P.rt (z ^ k - 1) :=
      (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt (Nat.one_lt_pow hk0 hz1))).1 hzk
    have hvk : t ≤ padicValNat P.rt k := by omega
    have hrk : P.rt ^ t ∣ k := (padicValNat_dvd_iff_le hk0).2 hvk
    have : P.rt ^ t ≤ o := by
      calc P.rt ^ t ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hrk
        _ ≤ d * k := Nat.le_mul_of_pos_left _ hd
        _ = o := hk.symm
    omega
  · -- `rt^{a+t} = rt^a rt^t ≤ rt^{a+1} (H+1)`
    have h1 : ((P.rt ^ t : ℕ) : ℝ) ≤ ((P.rt * (H + 1) : ℕ) : ℝ) := by exact_mod_cast hrtt
    push_cast at h1
    rw [pow_add, pow_succ]
    have hra : (0 : ℝ) ≤ (P.rt : ℝ) ^ a := by positivity
    calc (P.rt : ℝ) ^ a * (P.rt : ℝ) ^ t ≤ (P.rt : ℝ) ^ a * (P.rt * (H + 1)) :=
          mul_le_mul_of_nonneg_left h1 hra
      _ = _ := by ring

/-- Behrend thick sets in the old central kernel, through the projection to `(ℤ/q^S)ˣ`, inside the
coset of `(1, −1)` (readable §7.2–7.3: the thick set lies in `c_M ⟨u⟩`, `u` trivial on the
`rt`-tower; compact: the thick set of `exists_data`, through `placeClass` modulo `2^(s+1)`). -/
lemma exists_thick (S c : ℕ) (hS : 2 ≤ S) (nB M L : ℕ) (hL : 0 < L)
    (h : (L * M) ^ nB ≤ P.q ^ (S - 1)) :
    ∃ T : Finset (Host.CentralKernel P.q P.rt S c), (M ^ nB / (nB * M ^ 2) : ℝ) ≤ #T ∧
      (∀ σ ∈ T, σ.2 = -1) ∧
      ∀ i j, 0 < i → i < j → j ≤ L → ∀ σ ∈ T, ∀ τ ∈ T, ∀ ρ ∈ T,
        (τ / σ).1 ^ j = (ρ / σ).1 ^ i → (τ / σ).1 = 1 := by
  obtain ⟨g_q, hg⟩ := Scales.exists_unit_orderOf_prime_pow P.q_prime P.q_odd hS
  obtain ⟨T, hTc, hT, ht⟩ := exists_three_term_free
    (MonoidHom.fst (ZMod (P.q ^ S))ˣ (ZMod (P.rt ^ c))ˣ) (1, -1) (g_q, 1) nB M L hL
    (by simpa [hg] using h)
  refine ⟨T, hT, fun σ hσ ↦ ?_, fun i j hi hij hj σ hσ τ hτ ρ hρ e ↦
    ht i j hi hij hj σ hσ τ hτ ρ hρ e⟩
  obtain ⟨e, rfl⟩ := hTc σ hσ
  simp

end KParams

/-- A power `B^(e+1)` in `[X, B X]` (compact: `exists_nat_pow_near` in `exists_data`). -/
lemma exists_pow_succ_mem_Icc {X : ℝ} (hX : 1 ≤ X) {B : ℕ} (hB : 2 ≤ B) :
    ∃ e : ℕ, ((B ^ (e + 1) : ℕ) : ℝ) ∈ Icc X (B * X) := by
  obtain ⟨n, h1, h2⟩ := exists_nat_pow_near hX (show (1 : ℝ) < B by exact_mod_cast hB)
  refine ⟨n, ?_, ?_⟩
  · push_cast; exact h2.le
  · push_cast; rw [pow_succ']; exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- Polynomials are eventually below exponentials. -/
lemma eventually_mul_pow_le_exp (k : ℕ) (K : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ v : ℝ in atTop, K * v ^ k ≤ exp (b * v) := by
  filter_upwards [(tendsto_exp_mul_div_rpow_atTop (k : ℝ) b hb).eventually_ge_atTop (|K| + 1),
    eventually_ge_atTop (1 : ℝ)] with v hv h1
  rw [Real.rpow_natCast] at hv
  have hpos : 0 < v ^ k := pow_pos (by linarith) k
  rw [le_div_iff₀ hpos] at hv
  nlinarith [mul_nonneg (sub_nonneg.2 (le_abs_self K)) hpos.le]

lemma chiK_eq_one_of_modEq_one {d p M : ℕ} [Fact d.Prime] (h : p ≡ 1 [MOD M * d]) :
    chiK d p = 1 := by
  have h' : p ≡ 1 [MOD d] := Nat.ModEq.of_mul_left M h
  have : ((p : ℕ) : ZMod d) = ((1 : ℕ) : ZMod d) := (ZMod.natCast_eq_natCast_iff _ _ _).2 h'
  rw [show (chiK d p : ℤ) = chiK d ((p : ℕ) : ZMod d) from rfl, this]
  simp

/-- `∏_{q ∈ S} q ≤ B^{#S}` for elements `≤ B`. -/
lemma prod_le_pow_of_le {S : Finset ℕ} {B : ℝ} (h : ∀ q ∈ S, (q : ℝ) ≤ B) (hB : 0 ≤ B) :
    ((∏ q ∈ S, q : ℕ) : ℝ) ≤ B ^ #S := by
  push_cast
  calc ∏ q ∈ S, (q : ℝ) ≤ ∏ _q ∈ S, B :=
        Finset.prod_le_prod₀ (fun q _ ↦ Nat.cast_nonneg q) h
    _ = B ^ #S := Finset.prod_const B

/-- The size of the conductor: `N_pr q^{n+1} rt^c ∏ q_i ≤ exp(10⁴ v²)` for large `v`, when
`q^n ≤ exp(11 (q−1) v)`, `rt^c ≤ K (H+1)` with `H ≤ 10¹⁰ v² + 1`, and at most `1000 v + 1`
auxiliary primes `≤ 2 e^{4v}` (readable (5.8): the new primes contribute `≤ (4000 + o(1)) (log x)²`). -/
lemma Ns_le_exp_aux (P : KParams) (K : ℝ) (hK : 1 ≤ K) :
    ∀ᶠ v : ℝ in atTop, ∀ (n c : ℕ) (aux : Finset ℕ),
      (P.q : ℝ) ^ n ≤ exp (11 * (P.q - 1) * v) → (P.rt : ℝ) ^ c ≤ K * (1e10 * v ^ 2 + 2) →
      (∀ q ∈ aux, (q : ℝ) ≤ 2 * exp (4 * v)) → (#aux : ℝ) ≤ 1000 * v + 1 →
      (P.Ns (n + 1) c (∏ q ∈ aux, q) : ℝ) ≤ exp (1e4 * v ^ 2) := by
  have hN0 : (1 : ℝ) ≤ P.Npr := by exact_mod_cast P.Npr_pos
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (11 * (P.q : ℝ) + 2),
    eventually_mul_pow_le_exp 2 (P.Npr * P.q * K * 1e11 * 4) (show (0 : ℝ) < 1 by norm_num)]
    with v hv hvq hpoly
  intro n c aux hn hc haux hcard
  have hq0 : (0 : ℝ) < P.q := by exact_mod_cast P.q_prime.pos
  have hA : ((∏ q ∈ aux, q : ℕ) : ℝ) ≤ exp ((1000 * v + 1) * (4 * v + 1)) := by
    refine (prod_le_pow_of_le haux (by positivity)).trans ?_
    have h2 : 2 * exp (4 * v) ≤ exp (4 * v + 1) := by
      rw [exp_add]; nlinarith [exp_pos (4 * v), Real.add_one_le_exp (1 : ℝ)]
    calc (2 * exp (4 * v)) ^ #aux ≤ exp (4 * v + 1) ^ #aux := pow_le_pow_left₀ (by positivity) h2 _
      _ = exp (#aux * (4 * v + 1)) := by rw [← exp_nat_mul]
      _ ≤ _ := exp_le_exp.2 (mul_le_mul_of_nonneg_right hcard (by linarith))
  unfold KParams.Ns Host.towerModulus
  push_cast at hA ⊢
  rw [one_mul] at hpoly
  have hpoly' : P.Npr * P.q * K * (1e10 * v ^ 2 + 2) ≤ exp v := by
    have hK0 : 0 ≤ P.Npr * P.q * K := by positivity
    have hv2 : 2 ≤ 3e10 * v ^ 2 := by nlinarith
    have : P.Npr * P.q * K * (1e10 * v ^ 2 + 2) ≤ P.Npr * P.q * K * 1e11 * 4 * v ^ 2 := by
      have := mul_le_mul_of_nonneg_left (show 1e10 * v ^ 2 + 2 ≤ 4e11 * v ^ 2 by linarith) hK0
      linarith
    linarith
  calc (P.Npr : ℝ) * P.q ^ (n + 1) * P.rt ^ c * ∏ q ∈ aux, (q : ℝ)
      = (P.Npr * P.q) * P.q ^ n * P.rt ^ c * ∏ q ∈ aux, (q : ℝ) := by ring
    _ ≤ (P.Npr * P.q) * exp (11 * (P.q - 1) * v) * (K * (1e10 * v ^ 2 + 2)) *
        exp ((1000 * v + 1) * (4 * v + 1)) := by gcongr
    _ = (P.Npr * P.q * K * (1e10 * v ^ 2 + 2)) * exp (11 * (P.q - 1) * v +
        (1000 * v + 1) * (4 * v + 1)) := by rw [exp_add]; ring
    _ ≤ exp v * exp (11 * (P.q - 1) * v + (1000 * v + 1) * (4 * v + 1)) :=
        mul_le_mul_of_nonneg_right hpoly' (exp_pos _).le
    _ = exp (v + (11 * (P.q - 1) * v + (1000 * v + 1) * (4 * v + 1))) := by rw [← exp_add]
    _ ≤ exp (1e4 * v ^ 2) := by
        apply exp_le_exp.2
        have hq1 : (0 : ℝ) ≤ P.q - 1 := by linarith [show (1 : ℝ) ≤ P.q by exact_mod_cast P.q_prime.one_le]
        nlinarith

/-- `log M_ω² ≤ v³` for large `v` (readable (8.1) with `D = 3`: the modulus of the chosen primes is
in Kai's extended range). -/
lemma log_Mω_sq_le (P : KParams) (K : ℝ) (hK : 1 ≤ K) :
    ∀ᶠ v : ℝ in atTop, ∀ (n c : ℕ) (aux : Finset ℕ), P.AuxAdmissible aux →
      (P.q : ℝ) ^ n ≤ exp (11 * (P.q - 1) * v) → (P.rt : ℝ) ^ c ≤ K * (1e10 * v ^ 2 + 2) →
      (∀ q ∈ aux, (q : ℝ) ≤ 2 * exp (4 * v)) → (#aux : ℝ) ≤ 1000 * v + 1 →
      Real.log ((P.Mω (n + 1) c (∏ q ∈ aux, q) ^ 2 : ℕ) : ℝ) ≤ v ^ 3 := by
  set lN := Real.log ((P.N₀ * P.d : ℕ) : ℝ) with hlN
  have hNd1 : 1 ≤ P.N₀ * P.d := Nat.one_le_iff_ne_zero.2 (mul_ne_zero (NeZero.ne _) P.d_prime.ne_zero)
  have hlN0 : 0 ≤ lN := Real.log_nonneg (by exact_mod_cast hNd1)
  set C₃ := 2 * ((11 * P.q + 3 * K * 1e10 + 7) * lN + 5005) with hC₃
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop C₃] with v hv hvC
  intro n c aux hadm hn hc haux hcard
  have hq1 : (1 : ℝ) ≤ Real.log P.q := by
    have h3 : (3 : ℝ) ≤ P.q := by
      have := P.q_prime.two_le; rcases P.q_odd with ⟨k, hk⟩
      exact_mod_cast (show 3 ≤ P.q by omega)
    have := Real.exp_one_lt_d9
    rw [← Real.log_exp 1]
    exact Real.log_le_log (exp_pos _) (by linarith)
  -- `n ≤ 11 q v`
  have hn' : (n : ℝ) ≤ 11 * P.q * v := by
    have h := Real.log_le_log (pow_pos (by exact_mod_cast P.q_prime.pos) n) hn
    rw [Real.log_pow, Real.log_exp] at h
    have hq0 : (0 : ℝ) ≤ P.q := Nat.cast_nonneg _
    have h1 := mul_le_mul_of_nonneg_left hq1 (Nat.cast_nonneg (α := ℝ) n)
    have h2 : 11 * ((P.q : ℝ) - 1) * v ≤ 11 * P.q * v := by nlinarith
    linarith
  -- `c ≤ rt^c ≤ 3 K 10¹⁰ v²`
  have hc' : (c : ℝ) ≤ 3 * K * 1e10 * v ^ 2 := by
    have h1 : (c : ℝ) ≤ (P.rt : ℝ) ^ c := by
      have : c < P.rt ^ c := Nat.lt_pow_self P.rt_prime.one_lt
      exact_mod_cast this.le
    have h2 : K * (1e10 * v ^ 2 + 2) ≤ K * (3e10 * v ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    linarith
  -- `log A ≤ (1000 v + 1)(4 v + 1)`
  have hA : Real.log ((∏ q ∈ aux, q : ℕ) : ℝ) ≤ (1000 * v + 1) * (4 * v + 1) := by
    have hpos : (0 : ℝ) < ((∏ q ∈ aux, q : ℕ) : ℝ) := by exact_mod_cast hadm.prod_pos
    have h1 := Real.log_le_log hpos (prod_le_pow_of_le haux (by positivity))
    rw [Real.log_pow, Real.log_mul (by norm_num) (exp_pos _).ne', Real.log_exp] at h1
    have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hc0 : (0 : ℝ) ≤ #aux := Nat.cast_nonneg _
    nlinarith
  have hMω : ((P.Mω (n + 1) c (∏ q ∈ aux, q) ^ 2 : ℕ) : ℝ) =
      (((P.N₀ * P.d : ℕ) : ℝ) ^ (n + 1 + c + 6) * ((∏ q ∈ aux, q : ℕ) : ℝ)) ^ 2 := by
    simp [KParams.Mω]
  have hNd0 : (0 : ℝ) < ((P.N₀ * P.d : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mul_ne_zero (NeZero.ne _) P.d_prime.ne_zero)
  have hA0 : (0 : ℝ) < ((∏ q ∈ aux, q : ℕ) : ℝ) := by exact_mod_cast hadm.prod_pos
  rw [hMω, Real.log_pow, Real.log_mul (by positivity) hA0.ne', Real.log_pow, ← hlN]
  push_cast at hA ⊢
  have hsum : ((n : ℝ) + 1 + c + 6) * lN ≤ (11 * P.q + 3 * K * 1e10 + 7) * lN * v ^ 2 := by
    have hv2 : v ≤ v ^ 2 := by nlinarith
    have hq0 : (0 : ℝ) ≤ P.q := Nat.cast_nonneg _
    have h1 : (n : ℝ) + 1 + c + 6 ≤ (11 * P.q + 3 * K * 1e10 + 7) * v ^ 2 := by nlinarith
    nlinarith
  have hA2 : (1000 * v + 1) * (4 * v + 1) ≤ 5005 * v ^ 2 := by nlinarith
  have hv3 : C₃ * v ^ 2 ≤ v ^ 3 := by
    have : 0 ≤ v ^ 2 := sq_nonneg v
    nlinarith
  rw [hC₃] at hv3
  linarith

/-- The thick set of the old central kernel with its density (readable §7.3, (7.11)–(7.13)):
Behrend sets in the coset of `(1, −1)` through the projection to `(ℤ/q^{n+1})ˣ`, free of weighted
three-term relations up to `L = 12 H_arc`, with `φ(q^{n+1}) φ(rt^c) ≤ x^ε #Θ`. -/
lemma exists_thick_dense (P : KParams) {ε : ℝ} (e0 : 0 < ε) (nB : ℕ) (hnB3 : 3 ≤ nB)
    (hnBε : 44 * (P.q : ℝ) ≤ nB * ε) (Kr : ℝ) (hKr1 : 1 ≤ Kr) :
    ∀ᶠ v : ℝ in atTop, ∀ (n c harc : ℕ), 1 ≤ n → (P.q : ℝ) ^ n ≤ exp (11 * (P.q - 1) * v) →
      exp (11 * (P.q - 1) * v) < (P.q : ℝ) ^ (n + 1) → 0 < harc → (harc : ℝ) ≤ 1e10 * v ^ 2 + 1 →
      (P.rt : ℝ) ^ c ≤ Kr * (1e10 * v ^ 2 + 2) →
      ∃ T : Finset (Host.CentralKernel P.q P.rt (n + 1) c),
        (Nat.totient (P.q ^ (n + 1)) : ℝ) * Nat.totient (P.rt ^ c) ≤ exp (ε * v) * #T ∧
        (∀ σ ∈ T, σ.2 = -1) ∧
        ∀ i j, 0 < i → i < j → j ≤ 12 * harc → ∀ σ ∈ T, ∀ τ ∈ T, ∀ ρ ∈ T,
          (τ / σ).1 ^ j = (ρ / σ).1 ^ i → (τ / σ).1 = 1 := by
  have hq3 : 3 ≤ P.q := by
    have := P.q_prime.two_le; rcases P.q_odd with ⟨k, hk⟩; omega
  have hqR : (3 : ℝ) ≤ P.q := by exact_mod_cast hq3
  have hqpos : (0 : ℝ) < P.q := by linarith
  have hnBR : (3 : ℝ) ≤ nB := by exact_mod_cast hnB3
  set Cth : ℝ := P.q * Kr * 2e10 * nB * (5e11 : ℝ) ^ nB with hCth
  set Cbeh : ℝ := P.q * (3e11 : ℝ) ^ nB with hCbeh
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_mul_pow_le_exp (2 * nB + 2) Cth (show 0 < ε / 2 by positivity),
    eventually_mul_pow_le_exp (2 * nB) Cbeh (show (0 : ℝ) < 1 by norm_num)]
    with v hv1 hth hbeh
  intro n c harc hn_pos hn1 hn2 hharc0 hharcv hcK'
  have hv0 : 0 < v := by linarith
  set L : ℕ := 12 * harc with hLdef
  have hLpos : 0 < L := by omega
  have hLR : (L : ℝ) ≤ 12 * (1e10 * v ^ 2 + 2) := by
    rw [hLdef]; push_cast; linarith
  have hφq : (Nat.totient (P.q ^ (n + 1)) : ℝ) = P.q ^ n * (P.q - 1) := by
    rw [Nat.totient_prime_pow_succ P.q_prime]
    push_cast [Nat.cast_sub P.q_prime.one_le]; ring
  have hφr : (Nat.totient (P.rt ^ c) : ℝ) ≤ P.rt ^ c := by exact_mod_cast Nat.totient_le _
  set logB : ℝ := exp (ε * v) with hlogB
  have hlogBpos : 0 < logB := exp_pos _
  -- Behrend: `M = 2^j` with `(L M)^nB ≤ q^n`
  have hLq : (L : ℝ) ^ nB ≤ P.q ^ n := by
    have h1 : (L : ℝ) ^ nB ≤ (3e11 * v ^ 2) ^ nB :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by nlinarith) nB
    have h2 : (P.q : ℝ) * (3e11 * v ^ 2) ^ nB ≤ P.q * P.q ^ n := by
      rw [mul_pow, ← mul_assoc, ← pow_mul]
      calc (P.q : ℝ) * (3e11 : ℝ) ^ nB * v ^ (2 * nB) = Cbeh * v ^ (2 * nB) := by rw [hCbeh]
        _ ≤ exp (1 * v) := hbeh
        _ ≤ exp (11 * ((P.q : ℝ) - 1) * v) := exp_le_exp.2 (by nlinarith)
        _ ≤ P.q ^ (n + 1) := hn2.le
        _ = P.q * P.q ^ n := by ring
    have h3 : (3e11 * v ^ 2) ^ nB ≤ (P.q : ℝ) ^ n := le_of_mul_le_mul_left h2 hqpos
    linarith
  obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near (x := (P.q : ℝ) ^ n / (L : ℝ) ^ nB)
    (y := (2 : ℝ) ^ nB) (by rw [le_div_iff₀ (by positivity)]; linarith)
    (one_lt_pow₀ (by norm_num) (by omega))
  set M : ℕ := 2 ^ j with hMdef
  have hMpow : ((M : ℝ)) ^ nB = ((2 : ℝ) ^ nB) ^ j := by
    rw [hMdef]; push_cast; rw [← pow_mul, ← pow_mul, mul_comm]
  have hLM : (L * M) ^ nB ≤ P.q ^ (n + 1 - 1) := by
    have : ((L * M : ℕ) : ℝ) ^ nB ≤ ((P.q ^ n : ℕ) : ℝ) := by
      push_cast
      rw [mul_pow, hMpow]
      rw [le_div_iff₀ (by positivity)] at hj1
      linarith
    simpa using (by exact_mod_cast this : (L * M) ^ nB ≤ P.q ^ n)
  obtain ⟨T, hT, hTrt, hTt⟩ := P.exists_thick (n + 1) c (by omega) nB M L hLpos hLM
  refine ⟨T, ?_, hTrt, hTt⟩
  -- `M² ≤ x^{ε/2}`
  have hM2 : ((M : ℝ)) ^ 2 ≤ exp (ε / 2 * v) := by
    have hMj : ((2 : ℝ) ^ nB) ^ j ≤ exp (11 * ((P.q : ℝ) - 1) * v) := by
      refine hj1.trans ?_
      rw [div_le_iff₀ (by positivity)]
      calc (P.q : ℝ) ^ n ≤ exp (11 * ((P.q : ℝ) - 1) * v) := hn1
        _ ≤ exp (11 * ((P.q : ℝ) - 1) * v) * L ^ nB :=
            le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by exact_mod_cast hLpos))
    have hl := Real.log_le_log (by positivity) hMj
    rw [← pow_mul, Real.log_pow, Real.log_exp] at hl
    push_cast at hl
    have hMl : Real.log ((M : ℝ) ^ 2) = 2 * j * Real.log 2 := by
      rw [hMdef]; push_cast; rw [← pow_mul, Real.log_pow]; push_cast; ring
    have hjl : 0 ≤ (2 * j : ℝ) * Real.log 2 :=
      mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
    have hnBj : (2 * j : ℝ) * Real.log 2 * nB ≤ 22 * ((P.q : ℝ) - 1) * v := by linarith
    have hfin : 2 * j * Real.log 2 ≤ ε / 2 * v := by
      have h1 : (2 * j : ℝ) * Real.log 2 * nB ≤ 22 * P.q * v := by nlinarith
      have h2 : (2 * j : ℝ) * Real.log 2 * (44 * P.q) ≤ (2 * j : ℝ) * Real.log 2 * (nB * ε) :=
        mul_le_mul_of_nonneg_left hnBε hjl
      nlinarith
    calc ((M : ℝ)) ^ 2 = exp (Real.log ((M : ℝ) ^ 2)) :=
          (Real.exp_log (by rw [hMdef]; positivity)).symm
      _ ≤ _ := exp_le_exp.2 (hMl ▸ hfin)
  have hMnB : (P.q : ℝ) ^ n / ((L : ℝ) ^ nB * 2 ^ nB) ≤ (M : ℝ) ^ nB := by
    rw [div_le_iff₀ (by positivity), hMpow]
    have := hj2
    rw [div_lt_iff₀ (by positivity), pow_succ] at this
    linarith
  have hnB0 : (0 : ℝ) < nB := by linarith
  have hTge : (P.q : ℝ) ^ n / ((L : ℝ) ^ nB * 2 ^ nB) / (nB * exp (ε / 2 * v)) ≤ #T := by
    refine le_trans ?_ hT
    calc _ ≤ (M : ℝ) ^ nB / (nB * exp (ε / 2 * v)) :=
          div_le_div_of_nonneg_right hMnB (by positivity)
      _ ≤ (M : ℝ) ^ nB / (nB * (M : ℝ) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by rw [hMdef]; positivity)
            (mul_le_mul_of_nonneg_left hM2 hnB0.le)
  -- `q Kr (H+1) (2L)^nB nB ≤ x^{ε/2}`
  have hpoly : (P.q : ℝ) * (Kr * (1e10 * v ^ 2 + 2)) * ((L : ℝ) ^ nB * 2 ^ nB) * nB ≤
      exp (ε / 2 * v) := by
    refine le_trans ?_ hth
    have hL2 : (L : ℝ) * 2 ≤ 5e11 * v ^ 2 := by nlinarith
    have h1 : (L : ℝ) ^ nB * 2 ^ nB ≤ (5e11 * v ^ 2) ^ nB := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hL2 nB
    have h2 : Kr * (1e10 * v ^ 2 + 2) ≤ Kr * (2e10 * v ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    calc (P.q : ℝ) * (Kr * (1e10 * v ^ 2 + 2)) * ((L : ℝ) ^ nB * 2 ^ nB) * nB ≤
        (P.q : ℝ) * (Kr * (2e10 * v ^ 2)) * ((5e11 * v ^ 2) ^ nB) * nB := by gcongr
      _ = Cth * v ^ (2 * nB + 2) := by
        rw [hCth, mul_pow, pow_add, ← pow_mul]; ring
  have hqn : (0 : ℝ) < P.q ^ n := by positivity
  have hφq' : (Nat.totient (P.q ^ (n + 1)) : ℝ) ≤ P.q * P.q ^ n := by
    rw [hφq]; nlinarith
  have hφrt : (Nat.totient (P.rt ^ c) : ℝ) ≤ Kr * (1e10 * v ^ 2 + 2) := hφr.trans hcK'
  have hexp : logB = exp (ε / 2 * v) * exp (ε / 2 * v) := by
    rw [hlogB, ← exp_add]; congr 1; ring
  have hX : logB * ((P.q : ℝ) ^ n / ((L : ℝ) ^ nB * 2 ^ nB) / (nB * exp (ε / 2 * v))) =
      exp (ε / 2 * v) * P.q ^ n / ((L : ℝ) ^ nB * 2 ^ nB * nB) := by
    rw [hexp]; field_simp
  have hmain : (Nat.totient (P.q ^ (n + 1)) : ℝ) * Nat.totient (P.rt ^ c) ≤ logB * #T := by
    calc (Nat.totient (P.q ^ (n + 1)) : ℝ) * Nat.totient (P.rt ^ c) ≤
        (P.q * P.q ^ n) * (Kr * (1e10 * v ^ 2 + 2)) :=
          mul_le_mul hφq' hφrt (Nat.cast_nonneg _) (by positivity)
      _ ≤ exp (ε / 2 * v) * P.q ^ n / ((L : ℝ) ^ nB * 2 ^ nB * nB) := by
          rw [le_div_iff₀ (by positivity)]
          have := mul_le_mul_of_nonneg_left hpoly hqn.le
          nlinarith
      _ = logB * ((P.q : ℝ) ^ n / ((L : ℝ) ^ nB * 2 ^ nB) / (nB * exp (ε / 2 * v))) := hX.symm
      _ ≤ logB * #T := mul_le_mul_of_nonneg_left hTge hlogBpos.le
  exact hmain

/-- **Fact F5** (compact `exists_data`, `New/Data/DataExist.lean:49`), for the host of readable
(5.6): let `0 < ε < 1/100`. Given the host family and the auxiliary primes, for all large `v` there
are relative admissible data with `log x = v`, `log Q = 10⁴ v²`, `log x₁ = (10⁶ log Q)²` and
`log log b = ε v`, whose host (one of the family) carries the tight frames. -/
theorem exists_kdata (P : KParams) (hhost : P.HostFamily) (haux : P.AuxSupply)
    {ε : ℝ} (e0 : 0 < ε) (e1 : ε < 1 / 100) :
    ∀ᶠ v : ℝ in atTop, ∃ D : KData P, D.logX = v ∧ D.logQ = 1e4 * v ^ 2 ∧
      D.logX₁ = (1e6 * D.logQ) ^ 2 ∧ D.logB = exp (ε * v) ∧ D.host.HasFrames P.Cfr P.Qfr := by
  classical
  -- fixed choices: the Behrend dimension `nB`, the `rt`-tower constant, the class number `hK`
  obtain ⟨nB, hnB⟩ : ∃ nB : ℕ, nB = ⌈44 * P.q / ε⌉₊ + 3 := ⟨_, rfl⟩
  have hnB3 : 3 ≤ nB := by omega
  have hnBε : 44 * (P.q : ℝ) ≤ nB * ε := by
    have : 44 * (P.q : ℝ) / ε ≤ nB := by
      rw [hnB]; push_cast; linarith [Nat.le_ceil (44 * (P.q : ℝ) / ε)]
    rwa [div_le_iff₀ e0] at this
  clear hnB
  obtain ⟨Kr, hKr1, hKr⟩ := P.exists_rt_exponent
  obtain ⟨hK, hKdef⟩ : ∃ h : ℕ, h = classNumber (QuadField P.d) := ⟨_, rfl⟩
  have hq3 : 3 ≤ P.q := by
    have := P.q_prime.two_le; rcases P.q_odd with ⟨k, hk⟩; omega
  have hqR : (3 : ℝ) ≤ P.q := by exact_mod_cast hq3
  have hqpos : (0 : ℝ) < P.q := by linarith
  have hnBR : (3 : ℝ) ≤ nB := by exact_mod_cast hnB3
  -- the polynomial constants
  set Cth : ℝ := P.q * Kr * 2e10 * nB * (5e11 : ℝ) ^ nB with hCth
  set Cbeh : ℝ := P.q * (3e11 : ℝ) ^ nB with hCbeh
  filter_upwards [P.frob₀_supply 3 ε e0, haux, Ns_le_exp_aux P Kr hKr1, log_Mω_sq_le P Kr hKr1,
    exists_thick_dense P e0 nB hnB3 hnBε Kr hKr1,
    eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (1e12 * P.c / ε),
    eventually_mul_pow_le_exp 4 1e26 e0, eventually_mul_pow_le_exp 24 1e121 e0,
    eventually_mul_pow_le_exp (2 * nB + 2) Cth (show 0 < ε / 2 by positivity),
    eventually_mul_pow_le_exp (2 * nB) Cbeh (show (0 : ℝ) < 1 by norm_num),
    eventually_mul_pow_le_exp 0 (2 * hK + 2) e0, eventually_ge_atTop (11 * (P.q : ℝ) + 2)]
    with v hsup hauxv hNs hMω hthd hv1 hvc hs4 hs5 hth hbeh hhK hvq
  simp only [pow_zero, mul_one] at hhK
  set logQ : ℝ := 1e4 * v ^ 2 with hlogQ
  set logB : ℝ := exp (ε * v) with hlogB
  have hlogBpos : 0 < logB := exp_pos _
  have hv0 : 0 < v := by linarith
  -- the ranks `m = 2^(e+1)` and `r = 3^(e+1)`
  obtain ⟨em, hm⟩ := exists_pow_succ_mem_Icc (one_le_exp (by linarith : 0 ≤ v / 2)) le_rfl
  obtain ⟨er, hr⟩ := exists_pow_succ_mem_Icc (one_le_exp (by linarith : 0 ≤ 5 * v))
    (by norm_num : 2 ≤ 3)
  set m : ℕ := 2 ^ (em + 1) with hmdef
  have hm' : (m : ℝ) ∈ Icc (exp (v / 2)) (2 * exp (v / 2)) := by
    have := hm; push_cast at this ⊢; exact this
  -- the auxiliary primes
  obtain ⟨aux, hadm, hauxq, hcard, hbad⟩ := hauxv m ⟨em, rfl⟩ hm'
  have hApos := hadm.prod_pos
  haveI : NeZero (∏ q ∈ aux, q) := ⟨hApos.ne'⟩
  set A := ∏ q ∈ aux, q with hAdef
  -- the horizon `H_arc = ⌈10⁶ log Q⌉`, `L_rel = 12 H_arc`
  set harc : ℕ := ⌈1e6 * logQ⌉₊ with hharc
  have hharc1 : 1e6 * logQ ≤ harc := Nat.le_ceil _
  have hharc2 : (harc : ℝ) ≤ 1e6 * logQ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hharcv : (harc : ℝ) + 1 ≤ 1e10 * v ^ 2 + 2 := by rw [hlogQ] at hharc2; linarith
  set L : ℕ := 12 * harc with hLdef
  have hLpos : 0 < L := by
    have : (0 : ℝ) < harc := lt_of_lt_of_le (by positivity) hharc1
    have : 0 < harc := by exact_mod_cast this
    omega
  have hLR : (L : ℝ) ≤ 12 * (1e10 * v ^ 2 + 2) := by
    rw [hLdef]; push_cast; linarith
  -- the `rt`-tower: `ord_{rt^c}(q²) > H_arc`
  obtain ⟨c, hco, hcK⟩ := hKr harc
  have hcK' : (P.rt : ℝ) ^ c ≤ Kr * (1e10 * v ^ 2 + 2) :=
    hcK.trans (mul_le_mul_of_nonneg_left hharcv (by linarith))
  -- the `q`-tower: `q^n ≤ x^{11(q−1)} < q^{n+1}`, `S = n + 1`
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (one_le_exp (by
    have : (0 : ℝ) ≤ P.q - 1 := by linarith
    positivity : 0 ≤ 11 * ((P.q : ℝ) - 1) * v)) (show (1 : ℝ) < P.q by linarith)
  have hn_pos : 1 ≤ n := by
    by_contra h0
    have : n = 0 := by omega
    subst this
    simp only [zero_add, pow_one] at hn2
    have hq2 : (2 : ℝ) ≤ P.q - 1 := by linarith
    have : exp (11 * ((P.q : ℝ) - 1) * v) ≥ exp (22 * v) :=
      exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_right hq2 hv0.le])
    have hlt : exp (22 * v) < P.q := lt_of_le_of_lt this hn2
    have h22 := Real.add_one_le_exp (22 * v)
    linarith
  have hn_le : (n : ℝ) ≤ 11 * P.q * v := by
    have h := Real.log_le_log (by positivity) hn1
    rw [Real.log_pow, Real.log_exp] at h
    have hq1 : (1 : ℝ) ≤ Real.log P.q := by
      have := Real.exp_one_lt_d9
      rw [← Real.log_exp 1]
      exact Real.log_le_log (exp_pos _) (by linarith)
    have h1 := mul_le_mul_of_nonneg_left hq1 (Nat.cast_nonneg (α := ℝ) n)
    have h2 : 11 * ((P.q : ℝ) - 1) * v ≤ 11 * P.q * v := by nlinarith
    linarith
  obtain ⟨T, hTd, hTrt, hTt⟩ := hthd n c harc hn_pos hn1 hn2 (by
    have : (0 : ℝ) < harc := lt_of_lt_of_le (by positivity) hharc1
    exact_mod_cast this) (by rw [hlogQ] at hharc2; linarith) hcK'
  -- the thick set: full auxiliary fibres
  set thick : Finset (P.C (n + 1) c A) := T ×ˢ (Finset.univ : Finset (ZMod A)ˣ) with hthick
  -- the size of the central group
  have hφq : (Nat.totient (P.q ^ (n + 1)) : ℝ) = P.q ^ n * (P.q - 1) := by
    rw [Nat.totient_prime_pow_succ P.q_prime]
    push_cast [Nat.cast_sub P.q_prime.one_le]; ring
  have hcardC : (Fintype.card (P.C (n + 1) c A) : ℝ) =
      Nat.totient (P.q ^ (n + 1)) * Nat.totient (P.rt ^ c) * Nat.totient A := by
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card_units_eq_totient,
      ZMod.card_units_eq_totient, ZMod.card_units_eq_totient]
    push_cast; ring
  have hφr1 : (1 : ℝ) ≤ Nat.totient (P.rt ^ c) := by
    exact_mod_cast Nat.totient_pos.2 (pow_pos P.rt_prime.pos _)
  have hφA1 : (1 : ℝ) ≤ Nat.totient A := by exact_mod_cast Nat.totient_pos.2 hApos
  have hφr : (Nat.totient (P.rt ^ c) : ℝ) ≤ P.rt ^ c := by exact_mod_cast Nat.totient_le _
  -- the conductor and the envelope
  have hNsQ : (P.Ns (n + 1) c A : ℝ) ≤ exp logQ :=
    hNs n c aux hn1 hcK' (fun q hq ↦ ((hauxq q hq).2).2) hcard
  have hC_le_N : (Fintype.card (P.C (n + 1) c A) : ℝ) ≤ P.Ns (n + 1) c A := by
    rw [hcardC]
    have h1 : (Nat.totient (P.q ^ (n + 1)) : ℝ) * Nat.totient (P.rt ^ c) * Nat.totient A ≤
        (P.q ^ (n + 1) * P.rt ^ c * A : ℕ) := by
      exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul (Nat.totient_le _) (Nat.totient_le _))
        (Nat.totient_le _)
    refine h1.trans ?_
    unfold KParams.Ns Host.towerModulus
    have : P.q ^ (n + 1) * P.rt ^ c * A ≤ P.Npr * P.q ^ (n + 1) * P.rt ^ c * A := by
      have := P.Npr_pos
      calc P.q ^ (n + 1) * P.rt ^ c * A = 1 * (P.q ^ (n + 1) * P.rt ^ c * A) := by ring
        _ ≤ P.Npr * (P.q ^ (n + 1) * P.rt ^ c * A) := Nat.mul_le_mul_right _ this
        _ = _ := by ring
    exact_mod_cast this
  have hC_ge : exp (11 * v) ≤ (Fintype.card (P.C (n + 1) c A) : ℝ) := by
    rw [hcardC, hφq]
    have h1 : exp (11 * v) ≤ P.q ^ n * (P.q - 1) := by
      have h2 : exp (11 * ((P.q : ℝ) - 1) * v) < P.q * P.q ^ n := by rw [← pow_succ']; exact hn2
      have h3 : exp (11 * v) * exp (11 * v) ≤ exp (11 * ((P.q : ℝ) - 1) * v) := by
        rw [← exp_add]; exact exp_le_exp.2 (by nlinarith)
      have h4 : (P.q : ℝ) ≤ exp (11 * v) := by
        have := Real.add_one_le_exp (11 * v); nlinarith
      have hqn : (0 : ℝ) < P.q ^ n := by positivity
      nlinarith [exp_pos (11 * v)]
    have hq1 : (0 : ℝ) ≤ P.q ^ n * (P.q - 1) := by
      have : (0 : ℝ) ≤ P.q - 1 := by linarith
      positivity
    calc exp (11 * v) ≤ P.q ^ n * (P.q - 1) := h1
      _ ≤ P.q ^ n * (P.q - 1) * Nat.totient (P.rt ^ c) := le_mul_of_one_le_right hq1 hφr1
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hφA1
  -- the density of the thick set
  have hcardT : (Fintype.card (P.C (n + 1) c A) : ℝ) ≤ logB * #thick := by
    have hthc : (#thick : ℝ) = #T * Nat.totient A := by
      rw [hthick, Finset.card_product, Finset.card_univ, ZMod.card_units_eq_totient]; push_cast; ring
    rw [hcardC, hthc]
    calc (Nat.totient (P.q ^ (n + 1)) : ℝ) * Nat.totient (P.rt ^ c) * Nat.totient A ≤
        logB * #T * Nat.totient A := mul_le_mul_of_nonneg_right hTd (Nat.cast_nonneg _)
      _ = logB * (#T * Nat.totient A) := by ring
  -- the primes: modulus `M_ω²`
  set Mω := P.Mω (n + 1) c A with hMωdef
  have hlogMω : Real.log ((Mω ^ 2 : ℕ) : ℝ) ≤ v ^ 3 :=
    hMω n c aux hadm hn1 hcK' (fun q hq ↦ ((hauxq q hq).2).2) hcard
  have hMω0 : 0 < Mω ^ 2 := pow_pos (Nat.pos_of_ne_zero (NeZero.ne _)) 2
  have hprime := hsup (Mω ^ 2) hMω0 hlogMω
  -- primes `p i ≡ 1 mod M_ω²` with `log p i ∈ [10 log b + 2i, 10 log b + 2i + 1]`
  have hU : ∀ i : Fin (hK + 1), exp (ε * v) ≤ 10 * logB + 2 * (i : ℕ) := by
    intro i
    have : (0 : ℝ) ≤ 2 * (i : ℕ) := by positivity
    rw [← hlogB]; linarith
  choose p hp hpf hpm hpl using fun i : Fin (hK + 1) ↦ hprime _ (hU i)
  have hp_lt : ∀ i i' : Fin (hK + 1), (i : ℕ) < i' → p i < p i' := by
    intro i i' hii'
    have hi : ((i : ℕ) : ℝ) + 1 ≤ (i' : ℕ) := by exact_mod_cast hii'
    have h1 := (hpl i).2
    have h2 := (hpl i').1
    have : Real.log (p i) < Real.log (p i') := by linarith
    exact_mod_cast (Real.log_lt_log_iff (by exact_mod_cast (hp i).pos)
      (by exact_mod_cast (hp i').pos)).1 this
  have hp_inj : Function.Injective p := by
    intro i i' h
    rcases lt_trichotomy (i : ℕ) i' with hlt | heq | hgt
    · exact absurd h (hp_lt i i' hlt).ne
    · exact Fin.ext heq
    · exact absurd h (hp_lt i' i hgt).ne'
  have hNsMω : P.Ns (n + 1) c A * P.d ∣ Mω ^ 2 :=
    (P.Ns_mul_d_dvd_Mω _ _ _).trans (dvd_pow_self _ two_ne_zero)
  have hpN : ∀ i, p i ≡ 1 [MOD P.Ns (n + 1) c A * P.d] := fun i ↦
    Nat.ModEq.of_dvd hNsMω (hpm i)
  have hli : ∀ i' : Fin (hK + 1), Real.log (p i') ∈ Set.Icc (10 * logB) (11 * logB) := by
    intro i'
    have hi : ((i' : ℕ) : ℝ) ≤ hK := by exact_mod_cast Nat.lt_succ_iff.1 i'.2
    have hi0 : (0 : ℝ) ≤ (i' : ℕ) := Nat.cast_nonneg _
    obtain ⟨h1l, h1u⟩ := hpl i'
    have hKB : 2 * (hK : ℝ) + 2 ≤ logB := by rw [hlogB]; linarith
    constructor <;> linarith
  -- each `p i` splits in `ℚ(√-d)`; pigeonhole in the class group
  have hsplit : ∀ i, ∃ I J : FinPlace (QuadField P.d), I.q = p i ∧ J.q = p i ∧
      Ideal.span {((p i : ℕ) : 𝓞 (QuadField P.d))} = I.1 * J.1 := by
    intro i
    haveI := Fact.mk (hp i)
    obtain ⟨w, hw⟩ := FinPlace.exists_natCast_mem (QuadField P.d) (p i)
    obtain ⟨J, -, hJ⟩ := QuadField.prime_inert_or_eq_mul w hw
    have hchi : chiK P.d (p i) = 1 := chiK_eq_one_of_modEq_one (hpN i)
    have hq : w.q = p i := (QuadField.q_eq_iff_legendreSym_ne_neg_one w hw).2 (by
      rw [hchi]; decide)
    rcases hJ with ⟨-, h2⟩ | ⟨h1, h2, h3⟩
    · exfalso
      rw [hq] at h2
      have h1 := (hp i).one_lt
      have : p i * 1 < p i * p i := Nat.mul_lt_mul_of_pos_left h1 (by omega)
      rw [mul_one, ← sq] at this
      omega
    · exact ⟨w, J, h1, h2, h3⟩
  choose I J nI nJ eJ using hsplit
  subst hKdef
  obtain ⟨i₀, i₁, hne, α, hα⟩ := exists_mul_principal (I := I) (J := J)
    (fun i ↦ ⟨_, (eJ i).symm⟩)
  have hg_inj : Function.Injective (p ∘ ![i₀, i₁]) := by
    refine hp_inj.comp ?_
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
  -- the scale conditions
  have hscale : 1e12 * P.c ≤ Real.log logB ∧ 100 * Real.log logB ≤ v ∧
      1e6 * logQ ≤ (1e6 * logQ) ^ 2 ∧ 1e6 * (1e6 * logQ) ^ 2 ≤ logB ∧
      6 * Real.log ((1e6 * logQ) ^ 2) ≤ Real.log logB ∧ 100 * v ≤ logQ := by
    rw [hlogB, Real.log_exp]
    have hQ1 : 1 ≤ 1e6 * logQ := by rw [hlogQ]; nlinarith
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [div_le_iff₀ e0] at hvc; linarith
    · have := mul_le_mul_of_nonneg_right e1.le hv0.le; linarith
    · nlinarith
    · calc 1e6 * (1e6 * logQ) ^ 2 = 1e26 * v ^ 4 := by rw [hlogQ]; ring
        _ ≤ _ := hs4
    · have hpos : 0 < (1e6 * logQ) ^ 2 := by positivity
      have h1 : ((1e6 * logQ) ^ 2) ^ 6 ≤ exp (ε * v) := by
        calc ((1e6 * logQ) ^ 2) ^ 6 = 1e120 * v ^ 24 := by rw [hlogQ]; ring
          _ ≤ 1e121 * v ^ 24 := by nlinarith [pow_pos hv0 24]
          _ ≤ _ := hs5
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow, Real.log_exp] at h2
      push_cast at h2
      linarith
    · rw [hlogQ]
      have h : v ≤ v ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hv0.le hv1
      linarith
  -- the host of level `(n + 1, c)` with the auxiliary primes
  obtain ⟨H, hH, hFr⟩ := hhost (n + 1) c aux hadm
  have hmodNs : ∀ p' : ℕ, p' ≡ 1 [MOD Mω ^ 2] → p' ≡ 1 [MOD P.Ns (n + 1) c A * P.d] :=
    fun p' h ↦ Nat.ModEq.of_dvd hNsMω h
  have hlogX₁ : (1e6 * logQ) ^ 2 = (1e10 * v ^ 2) ^ 2 := by rw [hlogQ]; ring
  -- assemble the datum
  refine ⟨{
    logX := v
    logB := logB
    logX₁ := (1e6 * logQ) ^ 2
    logQ := logQ
    S := n + 1
    cr := c
    m := m
    r := 3 ^ (er + 1)
    aux := aux
    harc := harc
    thick := thick
    g := p ∘ ![i₀, i₁]
    piG := α
    host := H
    scale := hscale
    S_le := by push_cast; rw [hlogQ]; nlinarith
    m_mem := hm'
    r_mem := by have := hr; push_cast at this ⊢; exact this
    m_pow := ⟨em, rfl⟩
    r_pow := ⟨er, rfl⟩
    card_C_mem := ⟨hC_ge, hC_le_N.trans hNsQ⟩
    Ns_le_Q := hNsQ
    card_thick := hcardT
    thick_rt := fun σ hσ ↦ hTrt σ.1 (Finset.mem_product.1 hσ).1
    three_term := fun i j hi hij hj σ hσ τ hτ ρ hρ e ↦ by
      have := hTt i j hi hij hj σ.1 (Finset.mem_product.1 hσ).1 τ.1 (Finset.mem_product.1 hτ).1
        ρ.1 (Finset.mem_product.1 hρ).1 (by simpa using e)
      simpa using this
    harc_mem := ⟨hharc1, by
      have : (1 : ℝ) ≤ 1e6 * logQ := by rw [hlogQ]; nlinarith
      linarith⟩
    q_pow_ge := hn2.le
    rt_order := hco
    aux_prime := fun q hq ↦ (hadm q hq).1
    aux_modEq := fun q hq ↦ (hadm q hq).2
    aux_two := fun q hq ↦ (hauxq q hq).1
    aux_mem := fun q hq ↦ (hauxq q hq).2
    card_aux := hcard
    aux_bad := by rw [hlogX₁]; exact hbad
    g_prime := fun i ↦ hp _
    g_modEq_one := fun i ↦ hpN _
    dvd_g_sub_one := fun i ↦ (Nat.modEq_iff_dvd' (hp _).one_le).1 (hpm _).symm
    g_injective := hg_inj
    g_mem := fun i ↦ by
      have hpos : (0 : ℝ) < (p (![i₀, i₁] i) : ℕ) := by exact_mod_cast (hp _).pos
      have hl := hli (![i₀, i₁] i)
      simp only [Function.comp_apply]
      constructor
      · rw [← exp_nat_mul, ← Real.exp_log hpos]; exact exp_le_exp.2 (by push_cast; linarith [hl.1])
      · rw [← exp_nat_mul, ← Real.exp_log hpos]; exact exp_le_exp.2 (by push_cast; linarith [hl.2])
    norm_piG := by
      have h := QuadField.absNorm_span_eq_mul_star P.d α
      rw [show Ideal.span {α} = (I i₀).1 * (J i₁).1 from hα.symm, map_mul] at h
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons]
      rw [← h, show (I i₀).1.absNorm = p i₀ from nI i₀, show (J i₁).1.absNorm = p i₁ from nJ i₁]
      push_cast
      rfl
    g_split := fun i ↦ hH _ (hp _) (hpf _) (hpN _)
    exists_prime_window := by
      intro U hU'
      have hUB : exp (ε * v) ≤ U := by
        have := hU'.1; rw [← hlogB]; linarith
      obtain ⟨p', hp', hpf', hpm', hpl'⟩ := hprime U hUB
      refine ⟨p', hp', hpm', ⟨hpl'.1, hpl'.2.trans ?_⟩, hH p' hp' hpf' (hmodNs p' hpm')⟩
      have : (1 : ℝ) ≤ √logB := by
        rw [Real.one_le_sqrt]; rw [hlogB]; exact one_le_exp (by positivity)
      linarith }, rfl, rfl, rfl, rfl, hFr⟩

end RealQuadraticHecke
