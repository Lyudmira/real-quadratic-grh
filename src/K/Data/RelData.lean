import K.Endgame.FrobeniusCount
import K.Host.RelativeDifferent
import K.Data.RelHost
import New.Endgame.PrimeError
import Lib.Adelic.Adeles.CoprimeValuation
import Lib.Analytic.Primes.AuxiliaryPrimes
import K.Data.RelCMConst

/-!
# The relative admissible datum `KData` (port of compact `New/Data/AdmissibleData.lean`)

Relative analogue of compact's `Parameters` (`New/Data/Different.lean:23`) and `Data P`
(`New/Data/AdmissibleData.lean:22`), for the host of readable PAPER.md (5.6), §6.3, (7.6).

**The host model.** The conductor is `N = N_pr q^S r^c A`, `A = ∏ q_i` the product of the
auxiliary primes of readable §6.3, and the host is `E = M K`, `M = M₀' ℚ(ζ_N)`,
`M₀' = F ℚ(ζ_{N_pr})`. Since `M₀'` is unramified at `q, r` and the `q_i` and `ℚ(ζ_{q^S r^c A})` is
totally ramified there, `M₀' ∩ ℚ(ζ_{q^S r^c A}) = ℚ`, so
`Gal(E/K) ≅ Gal(M/ℚ) = C × G₀` with `C = (ℤ/q^S)ˣ × (ℤ/r^c)ˣ × (ℤ/A)ˣ` central and
`G₀ = Gal(M₀'/ℚ)`. (The manuscript writes `G₀ = Gal(M₀/ℚ)`, `M₀ = F ℚ(ζ_{N₀})`, and takes for the
central kernel `𝒞 = ker(G_s → G₀)` the principal units of the towers; then `G_s ≅ 𝒞 × G₀` only after
a Teichmüller section, and the `𝒞`-component of a Frobenius is not its residue class. With `M₀'`
the decomposition is the residue class itself. The packet argument of §4.1 only needs `Gal(M₀'/k)`
abelian of index two, which holds equally.) In the place group `Γ = C × G₀`:
* the tops are the central kernel `C × {1}` (readable §12.1: "The tops are the elements of `𝒞`");
* the thick places are `Θ × {c₀}` for the thick set `Θ ⊆ C` of the datum, inside the central
  coset of `c_M = (−1, c₀)`, disjoint from the tops (readable (12.2), §7.2; `c₀` the complex
  conjugation of `M₀'`, `KParams.c₀`);
* the partner of a place `σ` under a prime power `ν = p^e` is `T ν · σ`, left multiplication by
  `T ν = c_M F_ν`, `F_ν = (ν mod C, (frobH p)^e)` (readable (10.13), (10.15), (12.3), (12.4):
  `T_j = F^j c_E`, and `ȷ_K F^j c_E` at `p = d`, both with cyclotomic coordinate `−p^j`); `frobH p`
  is the `G₀`-component of the Frobenius of the host at its designated place above `p`, a
  conjugate of `frob₀ p` (`KHost.frobH`).
The prime weight is the packet weight `w₁ = packetPrimePowerWeight S₀ d 1` (compact
`lambdaClass d 1`), and the weight with trivial `G₀`-Frobenius is
`packetPrimePowerWeight S₀ d frob₀` (compact `lambdaClass d N₀`).

**Sizes.** With `K_x ≍ log x` auxiliary primes of size `≍ x⁴` the degree `f = #C · #G₀` is
quasipolynomial in `x` (readable (5.7)–(5.8)); the datum carries `log Q = logQ` with
`N, #C ≤ Q`, and the half-gap is `h₂ = ⌈Q¹⁰⁰⌉` (readable (5.7), §9.1: the detector gates use this
`h₂`, not the compact `r⁸`).

This file: `KParams`, `KHost`, `KData`, the named quantities of compact `AdmissibleData` (x, x₁, b,
a, f, k, t, h₂, h, b₁, b₂, w, nominalWeight, primeSum, budget, jetSize, dirCost), `mainAsk`,
`remainder`, `mainHeight` of compact `ShortAndEnough`, and Fact F4 (`KData.remainder_eq`, compact
`Data.remainder_eq`, `New/Endgame/ShortAndEnough.lean:86`) for this model.
-/

noncomputable section

open Set NumberField Real Finset

namespace RealQuadraticHecke

/-- The fixed parameters of the relative endgame (relative analogue of compact `Parameters`,
`New/Data/Different.lean:23`): the fixed finite group `G₀ = Gal(M₀'/ℚ)` with the Frobenius map
`frob₀` on primes and its central complex conjugation `c₀`, the bad primes `S₀`, the base modulus
`N₀ = N_pr q rt`, the twisting prime `d` with `N₀ ∣ d + 1`, and the two tower primes `q, rt`. -/
structure KParams where
  G₀ : Type
  [instGroup : Group G₀]
  [instFintype : Fintype G₀]
  [instDecEq : DecidableEq G₀]
  S₀ : Finset ℕ
  frob₀ : ℕ → G₀
  /-- The complex conjugation of the fixed field `M₀'` (readable §6.1: "let `c₀` be its central
  complex conjugation"); nontrivial since `i ∈ M₀'` (`5040 ∣ N_pr`). -/
  c₀ : G₀
  c₀_mul_self : c₀ * c₀ = 1
  c₀_ne_one : c₀ ≠ 1
  c₀_comm : ∀ g : G₀, c₀ * g = g * c₀
  N₀ : ℕ
  d : ℕ
  q : ℕ
  rt : ℕ
  d_prime : d.Prime
  d_mod_eight : d % 8 = 7
  lt_d : 64 < d
  /-- The excluded primes split in `K = ℚ(√-d)` (readable §4.1, (4.3): `χ_d` is locally trivial at
  every `p ∈ S₀`), so the packet weight `w₁` is `Λ(ν)(1 − χ_K(ν))` (`KParams.w₁_eq_lambdaClass`). -/
  S₀_split : ∀ p ∈ S₀, p ≠ d ∧ @legendreSym d ⟨d_prime⟩ (p : ℤ) = 1
  /-- **No return at `d`** (readable (5.5), (7.15)): `frob₀ d ^ e ≠ c₀` for every `e`. It follows
  from the congruence `KParams.d_congr` (`d ≡ N₀/2 − 1 mod N₀`): `d ≡ N_pr/2 − 1 mod N_pr` as
  `q, rt` are odd, so `d^e ≢ −1 mod 2^{v₂(N_pr)}` (`16 ∣ N_pr`), and the restriction of `frob₀ d ^ e`
  to `ℚ(ζ_{N_pr}) ⊆ M₀'` is `ζ ↦ ζ^{d^e}`, not complex conjugation. The partner `T(d^e) = c_M F_d^e`
  therefore never maps a top to a top nor a thick place to a thick place (compact:
  `Parameters.pow_d_ne_neg_one`). -/
  frob₀_d_pow_ne : ∀ e : ℕ, frob₀ d ^ e ≠ c₀
  q_prime : q.Prime
  rt_prime : rt.Prime
  q_odd : Odd q
  rt_odd : Odd rt
  q_ne_rt : q ≠ rt
  dvd_N₀ : 18480 ∣ N₀
  q_dvd_N₀ : q ∣ N₀
  rt_dvd_N₀ : rt ∣ N₀
  /-- The prime-to-tower part of `N₀ = N_pr q rt` (readable §5.2–5.3): it contains every prime
  ramified in the fixed field `F` and the conductor of `F^ab`; `q, rt ∤ N_pr`. The fixed group is
  `G₀ = Gal(M₀'/ℚ)`, `M₀' = F ℚ(ζ_{N_pr})` (see the module docstring). -/
  Npr : ℕ
  N₀_eq : N₀ = Npr * q * rt
  coprime_Npr_q : Npr.Coprime q
  coprime_Npr_rt : Npr.Coprime rt
  /-- `5040 ∣ N_pr` (readable §5.1: `55440 = lcm(5040, 18480)` divides `N_pre`), so the host contains
  the `5040`-th roots of unity (`StablyUnram`). -/
  dvd_5040 : 5040 ∣ Npr
  /-- `d ≡ N₀/2 − 1 mod N₀` (readable (4.3), (5.5); compact `Parameters.d_congr`): every prime of
  `N₀` divides `d + 1` (`KParams.dvd_d_add_one_of_dvd`), so it splits in `K`, and `d^e ≢ −1 mod N₀`
  for every `e`, which separates `frob₀ d ^ e` from `c₀` on `ℚ(ζ_{N_pr}) ⊆ M₀'` (field
  `KParams.frob₀_d_pow_ne`). The earlier congruence `N₀ ∣ d + 1` makes `frob₀ d` act as `c₀` there. -/
  d_congr : N₀ ∣ 2 * (d + 1) ∧ ¬N₀ ∣ d + 1
  coprime_N₀_d : N₀.Coprime d
  /-- The constant of the `G₀`-remainder (it cancels in every difference). -/
  κG : ℝ
  /-- The fixed constant `C_rd = √d · c_η` of the root discriminant of the host:
  `rd(E) ≤ C_rd · N` (readable (5.18), (5.20), `c_η` the normalized norm of the principalizer). -/
  Crd : ℝ
  one_le_Crd : 1 ≤ Crd
  /-- The fixed constants of the tight frames of the host family (readable §10.1–10.2; the
  interface `KHost.HasFrames Cfr Qfr`, `K/Curve/RelPeriod.lean`): every host of the family is to
  have frames of constants `Cfr, Qfr`. They are fixed parameters, so the constant of the vacuum
  generator (`KParams.jetConstN`) enters `KParams.c`. -/
  Cfr : ℕ
  Qfr : ℕ
  /-- **Prime windows in the fixed field** (readable Proposition 8.1, §7.6, §8.5): for a modulus
  `M` with `log M ≤ (log x)^D` and a window `(X, eX)` with `log X ≥ x^δ` there is a prime
  `p ∈ (X, eX)`, `p ≡ 1 mod M`, splitting completely in the fixed field `M₀'` (`frob₀ p = 1`);
  here `v = log x`, `U = log X`. This is Kai's extended-modulus theorem for prime elements of a
  fixed Galois CM field `L_fix ⊇ M₀' K` with the exceptional zero retained (readable §8.2–8.4);
  the modulus range `log M = O((log x)^D) = o(√log X)` is beyond Siegel–Walfisz. With the Frobenius
  compatibility of the host (`KHost.frob_spec`) such a prime `p ≡ 1 mod N d` splits completely in
  the host. -/
  frob₀_supply : ∀ (D : ℕ) (δ : ℝ), 0 < δ → ∀ᶠ v : ℝ in Filter.atTop, ∀ M : ℕ, 0 < M →
    Real.log M ≤ v ^ D → ∀ U : ℝ, exp (δ * v) ≤ U → ∃ p : ℕ, p.Prime ∧ frob₀ p = 1 ∧
      p ≡ 1 [MOD M] ∧ Real.log p ∈ Icc U (U + 1)

attribute [instance] KParams.instGroup KParams.instFintype KParams.instDecEq

namespace KParams

variable (P : KParams)

instance instHeegD : PrimeSevenModEight P.d := { out := P.d_prime, mod_eight := P.d_mod_eight }

instance : NeZero P.N₀ := ⟨fun h ↦ by
  have := P.d_congr.1
  rw [h, zero_dvd_iff] at this
  omega⟩

/-- Every prime of `N₀` divides `d + 1` (from `d ≡ N₀/2 − 1 mod N₀` and `d` odd). -/
lemma dvd_d_add_one_of_dvd {p : ℕ} (hp : p.Prime) (h : p ∣ P.N₀) : p ∣ P.d + 1 := by
  by_cases h2 : p = 2
  · subst h2; have := P.d_mod_eight; omega
  · rcases (Nat.Prime.dvd_mul hp).1 (h.trans P.d_congr.1) with h' | h'
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h') h2
    · exact h'

/-- Every prime of `N₀` splits in `K = ℚ(√-d)` (compact `Parameters.chiK_eq_one_of_dvd`). -/
lemma chiK_eq_one_of_dvd {p : ℕ} (hp : p.Prime) (h : p ∣ P.N₀) : chiK P.d p = 1 :=
  Host.chiK_eq_one_of_dvd_two_mul P.dvd_N₀ P.d_prime P.d_congr.1 hp h

/-- A prime nonsplit in `K` is at least `13`: `2, 3, 5, 7, 11` divide `18480 ∣ N₀`
(`Host.thirteen_le_of_chiK_ne_one` for the congruence `d ≡ N₀/2 − 1`). -/
lemma thirteen_le_of_chiK_ne_one {p : ℕ} (hp : p.Prime) (hne : chiK P.d p ≠ 1) : 13 ≤ p := by
  by_contra! hlt
  apply hne
  have hp_18480 : p ∣ 18480 := by
    have hp_ge2 : 2 ≤ p := hp.two_le
    interval_cases p
    · decide
    · decide
    · exfalso; exact absurd hp (by decide)
    · decide
    · exfalso; exact absurd hp (by decide)
    · decide
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · decide
    · exfalso; exact absurd hp (by decide)
  exact P.chiK_eq_one_of_dvd hp (hp_18480.trans P.dvd_N₀)

lemma N₀_pos : 0 < P.N₀ := Nat.pos_of_ne_zero (NeZero.ne _)

instance instNeZeroQPow (S : ℕ) : NeZero (P.q ^ S) := ⟨pow_ne_zero _ P.q_prime.ne_zero⟩

instance instNeZeroRtPow (c : ℕ) : NeZero (P.rt ^ c) := ⟨pow_ne_zero _ P.rt_prime.ne_zero⟩

lemma c₀_inv : P.c₀⁻¹ = P.c₀ := inv_eq_of_mul_eq_one_right P.c₀_mul_self

/-- The Chowla–Selberg constant `ℓ = chowlaSelbergConst d` (compact `chowlaSelbergConst P.d`). -/
def ℓ : ℝ := chowlaSelbergConst P.d

/-- The constant of the scalar remainder, `κ₁ = -1 - ℓ` (compact `re_logDerivMean_one`). -/
def κ₁ : ℝ := -1 - P.ℓ

/-- The constant of the vacuum generator for frames of constants `Cfr, Qfr`
(`KParams.isJetConjugate_generator`, `K/Curve/RelConjugateGenerator.lean`): it depends on `d`
(through the compactness bound `cmBoundD d`), on `#G₀` and on the frame constants. -/
def jetConstN (Cfr Qfr : ℕ) : ℕ :=
  (⌈cmBoundD P.d⌉₊ + 4) * (Cfr + 1) * (Qfr + 1) * (Fintype.card P.G₀ + 1)

/-- The constant `c` bounding what depends on the fixed parameters only (compact `Parameters.c`,
`New/Data/AdmissibleData.lean:15`, which also contains the constant of the vacuum generator). -/
def c : ℝ := 64 + (Fintype.card P.G₀ + (P.N₀ + (P.d + (P.q * P.rt + |P.ℓ|)))) + P.Crd +
  (P.jetConstN P.Cfr P.Qfr + (2 * P.d + 6))

lemma c_ge : 64 ≤ P.c ∧ (Fintype.card P.G₀ : ℝ) ≤ P.c ∧ (P.N₀ : ℝ) ≤ P.c ∧ (P.d : ℝ) ≤ P.c ∧
    (P.q * P.rt : ℝ) ≤ P.c ∧ |P.ℓ| ≤ P.c := by
  have h1 : (0 : ℝ) ≤ Fintype.card P.G₀ := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ P.N₀ := Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ P.d := Nat.cast_nonneg _
  have h4 : (0 : ℝ) ≤ P.q * P.rt := by positivity
  have h5 : (0 : ℝ) ≤ |P.ℓ| := abs_nonneg _
  have h6 : (0 : ℝ) ≤ P.Crd := by linarith [P.one_le_Crd]
  have h7 : (0 : ℝ) ≤ P.jetConstN P.Cfr P.Qfr := Nat.cast_nonneg _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [c] <;> linarith

lemma Crd_le_c : P.Crd ≤ P.c := by
  have h1 : (0 : ℝ) ≤ Fintype.card P.G₀ := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ P.N₀ := Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ P.d := Nat.cast_nonneg _
  have h4 : (0 : ℝ) ≤ P.q * P.rt := by positivity
  have h5 : (0 : ℝ) ≤ |P.ℓ| := abs_nonneg _
  have h7 : (0 : ℝ) ≤ P.jetConstN P.Cfr P.Qfr := Nat.cast_nonneg _
  simp only [c]; linarith

/-- The constant of the generator and of the conjugates of jets is at most `c`:
`jetConstN Cfr Qfr + 2d + 6 ≤ c` (compact: `Parameters.c` contains both). -/
lemma jetConst_le_c : (P.jetConstN P.Cfr P.Qfr : ℝ) + (2 * P.d + 6) ≤ P.c := by
  have h1 : (0 : ℝ) ≤ Fintype.card P.G₀ := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ P.N₀ := Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ P.d := Nat.cast_nonneg _
  have h4 : (0 : ℝ) ≤ P.q * P.rt := by positivity
  have h5 : (0 : ℝ) ≤ |P.ℓ| := abs_nonneg _
  have h6 : (0 : ℝ) ≤ P.Crd := by linarith [P.one_le_Crd]
  simp only [c]; linarith

/-- The central group `C = (ℤ/q^S)ˣ × (ℤ/rt^c)ˣ × (ℤ/A)ˣ` of the host of conductor
`N_pr q^S rt^c A` (readable (7.6): `𝒞 = 𝒞_old × 𝒞_aux`, `𝒞_aux = ∏ (ℤ/q_i)ˣ`). -/
abbrev C (S c A : ℕ) : Type := Host.CentralKernel P.q P.rt S c × (ZMod A)ˣ

lemma Npr_pos : 0 < P.Npr := by
  have h := P.N₀_pos
  rw [P.N₀_eq] at h
  exact Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right h)

lemma Npr_dvd_N₀ : P.Npr ∣ P.N₀ := ⟨P.q * P.rt, by rw [P.N₀_eq]; ring⟩

/-- The conductor `N = N_pr q^S rt^c A` of the host (compact `N₁`; readable (5.6)). -/
def Ns (S c A : ℕ) : ℕ := Host.towerModulus P.Npr P.q P.rt S c * A

lemma Ns_pos (S c A : ℕ) [NeZero A] : 0 < P.Ns S c A :=
  Nat.mul_pos (Host.towerModulus_pos P.Npr_pos P.q_prime.pos P.rt_prime.pos S c)
    (Nat.pos_of_ne_zero (NeZero.ne A))

lemma Ns_le (S c A : ℕ) : P.Ns S c A ≤ P.N₀ * P.q ^ S * P.rt ^ c * A := by
  unfold Ns Host.towerModulus
  have := Nat.le_of_dvd P.N₀_pos P.Npr_dvd_N₀
  gcongr

instance (S c A : ℕ) [NeZero A] : NeZero (P.Ns S c A) := ⟨(P.Ns_pos S c A).ne'⟩

/-- The modulus `M_ω = (N₀ d)^(S + c + 6) A` of the residue characters at the chosen places
(compact `Parameters.Mω`; readable (5.19) `M_ω = C_fix d N`: `N d ∣ M_ω`, same support as `N d`). -/
def Mω (S c A : ℕ) : ℕ := (P.N₀ * P.d) ^ (S + c + 6) * A

instance (S c A : ℕ) [NeZero A] : NeZero (P.Mω S c A) :=
  ⟨mul_ne_zero (pow_ne_zero _ (mul_ne_zero (NeZero.ne _) P.d_prime.ne_zero)) (NeZero.ne A)⟩

lemma Ns_mul_d_dvd_Mω (S c A : ℕ) : P.Ns S c A * P.d ∣ P.Mω S c A := by
  unfold Ns Mω Host.towerModulus
  have hq : P.q ^ S ∣ P.N₀ ^ S := pow_dvd_pow_of_dvd P.q_dvd_N₀ S
  have hr : P.rt ^ c ∣ P.N₀ ^ c := pow_dvd_pow_of_dvd P.rt_dvd_N₀ c
  have e1 : P.Npr * P.q ^ S * P.rt ^ c ∣ P.N₀ ^ (1 + S + c) := by
    rw [pow_add, pow_add, pow_one]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul P.Npr_dvd_N₀ hq) hr
  have h1 : P.Npr * P.q ^ S * P.rt ^ c * P.d ∣ (P.N₀ * P.d) ^ (S + c + 6) := by
    rw [mul_pow]
    exact Nat.mul_dvd_mul (e1.trans (pow_dvd_pow _ (by omega))) (dvd_pow_self _ (by omega))
  have h2 : P.Npr * P.q ^ S * P.rt ^ c * A * P.d = (P.Npr * P.q ^ S * P.rt ^ c * P.d) * A := by
    ring
  rw [h2]
  exact Nat.mul_dvd_mul h1 dvd_rfl

/-- The `C`-component of the Frobenius of the integer `n`: its classes modulo `q^S`, `rt^c`, `A`,
with `1` in a factor where `n` is not a unit (compact `Parameters.placeOfInt`). -/
def frobC (S c A n : ℕ) : P.C S c A :=
  ((if h : IsUnit (n : ZMod (P.q ^ S)) then h.unit else 1,
    if h : IsUnit (n : ZMod (P.rt ^ c)) then h.unit else 1),
    if h : IsUnit (n : ZMod A) then h.unit else 1)

/-- The element `−1` of `C` (the cyclotomic coordinate of complex conjugation). -/
def negC (S c A : ℕ) : P.C S c A := ((-1, -1), -1)

/-- The complex conjugation `c_M = (−1, c₀)` of `M` in `Γ = C × G₀` (readable §12.1: `c_M ∈ G_s`
central, with image `c₀` in the fixed quotient and cyclotomic coordinate `−1`). -/
def cM (S c A : ℕ) : P.C S c A × P.G₀ := (P.negC S c A, P.c₀)

/-- The scalar packet prime-power weight `w₁ = packetPrimePowerWeight S₀ d 1`
(compact `lambdaClass d 1`). -/
def w₁ : ℕ → ℝ := Packet.packetPrimePowerWeight P.S₀ P.d (fun _ ↦ (1 : PUnit.{1}))

/-- The packet weight is `Λ(ν)(1 − χ_K(ν))` (compact `lambdaClass d 1`), since the excluded primes
split in `K` (`KParams.S₀_split`). -/
lemma w₁_eq_lambdaClass : P.w₁ = lambdaClass P.d 1 := funext fun n ↦
  Packet.packetPrimePowerWeight_eq_lambdaClass_one P.S₀ P.d P.S₀_split n

/-- The packet prime-power weight with trivial `G₀`-Frobenius, `packetPrimePowerWeight S₀ d frob₀`
(compact `lambdaClass d N₀`). -/
def wG : ℕ → ℝ := Packet.packetPrimePowerWeight P.S₀ P.d P.frob₀

/-- The normalised remainder `R_{G₀}` of the `G₀`-trivial weight (compact `primeError d N₀`). -/
def RG (y : ℝ) : ℝ := Packet.centeredRemainder P.wG (Fintype.card P.G₀) P.κG y

/-- The normalised scalar remainder `R_1` (compact `primeError d 1`). -/
def R1 (y : ℝ) : ℝ := Packet.centeredRemainder P.w₁ 1 P.κ₁ y

end KParams

/-- The relative host `E = M K` of conductor `N = N_pr q^S rt^c A` (readable §5.3–5.5, (5.6)): a CM
host over `K = ℚ(√-d)` (`CMHost`, `K/Data/RelHost.lean`) with `Gal(E/K) ≃* C × G₀`, and
* a primitive `N`-th root of unity `ζ`, every root of unity of `E` a power of it (readable
  (5.14), §9.2 `μ(E) = μ_N`), the `N`-th cyclotomic polynomial irreducible over `K`;
* the `C`-component of `galEquiv` is the cyclotomic character on `ζ` (restriction of
  `Gal(M/ℚ) = G₀ × (ℤ/q^S rt^c A)ˣ` to the second factor);
* a purely imaginary generator `ϖ = √-d η θ_N` of the different of `E/ℚ` (readable (5.16),
  (5.17)), with `q^S / C_rd ≤ |ϖ|_v ≤ C_rd N²` at every place (readable (5.18)), and
  `rd(E) ≤ C_rd N` (readable (5.20));
* a generator `γ = η g_N` of the relative different `𝔇_{E/K}` (readable (5.15), (5.17));
* the restriction `resM : Gal(E/ℚ) → C × G₀` to `M`, with the Frobenius compatibility
  `frob_spec`, complex conjugation mapping to `c_M`, and the designated Frobenius components
  `frobH p` (conjugates of `frob₀ p`) used for the partners `T ν` of the datum.
Compact (`New/Data/Different.lean`) has all of these for `K(ζ_{N₁})` by construction. -/
structure KHost (P : KParams) (S c A : ℕ) extends CMHost P.d (P.C S c A × P.G₀) where
  /-- `E = M K` is Galois over `ℚ` (readable §5.3). -/
  [instGalQ : IsGalois ℚ E]
  ζ : E
  isPrimitiveRoot_ζ : IsPrimitiveRoot ζ (P.Ns S c A)
  exists_pow_eq : ∀ y : E, IsOfFinOrder y → ∃ k < P.Ns S c A, ζ ^ k = y
  irreducible_cyclotomic : Irreducible (Polynomial.cyclotomic (P.Ns S c A) (QuadField P.d))
  /-- The `C`-component of an element of `Gal(E/K)` is its cyclotomic character on `ζ`, read
  modulo `q^S`, `rt^c`, `A`. -/
  galEquiv_fst : ∀ (g : E ≃ₐ[QuadField P.d] E) (n : ℕ), g ζ = ζ ^ n →
    (galEquiv g).1 = P.frobC S c A n
  /-- The `G₀`-component reads the `N_pr`-th roots of unity (readable §5.4, §6.1: `G₀` is the
  Galois group of `M₀'`, and `ζ_{N_pr}` lies in the fixed field `L`, on which `Gal(L/K)` is detected
  by its `G₀`-component: `KFixedField.zeta_mem`, `KFixedField.res_injOn`): an element of `Gal(E/K)`
  with trivial `G₀`-component fixes `ζ^{N/N_pr}`. Used at the prime `d` (readable (7.15)). -/
  galEquiv_snd : ∀ g : E ≃ₐ[QuadField P.d] E, (galEquiv g).2 = 1 →
    g (ζ ^ (P.Ns S c A / P.Npr)) = ζ ^ (P.Ns S c A / P.Npr)
  ϖ : 𝓞 E
  star_ϖ : star ϖ = -ϖ
  different_eq : differentIdeal ℤ (𝓞 E) = Ideal.span {ϖ}
  /-- `|ϖ|_v ≤ C_rd N²` (readable (5.18): `|σ(g_N)| ≤ N rad(N) / 4^{ω(N)} ≤ N²`). A bound
  `|ϖ|_v ≤ C_rd N` with a fixed `C_rd` is false once `ω(N) → ∞` (the auxiliary primes): the factor
  `∏_{p ∣ N} |1 − σ(ζ_p)|⁻¹` is unbounded, and no unit of `E` compensates it uniformly. -/
  varpi_le : ∀ v : InfinitePlace E, v (ϖ : E) ≤ P.Crd * (P.Ns S c A : ℝ) ^ 2
  /-- `q^S ≤ C_rd |ϖ|_v` (readable (5.18): `|σ(g_N)| ≥ N / 2^{ω(N)} ≥ q^S / 2`). -/
  le_varpi : ∀ v : InfinitePlace E, (P.q : ℝ) ^ S ≤ P.Crd * v (ϖ : E)
  /-- `rd(E) ≤ C_rd N` (readable (5.20)). -/
  rootDiscr_le : rootDiscr E ≤ P.Crd * P.Ns S c A
  γ : 𝓞 E
  differentK_eq : differentIdeal (𝓞 (QuadField P.d)) (𝓞 E) = Ideal.span {γ}
  associated_star_γ : Associated (star γ) γ
  /-- `γ = η g_N` divides an integer supported on the primes of `N₀ A` (the support of `η` is in
  the old ramified set, that of `g_N` in the primes of `N`). -/
  γ_dvd : ∃ M : ℕ, 0 < M ∧ (∀ p : ℕ, p.Prime → p ∣ M → p ∣ P.N₀ * A) ∧ γ ∣ (M : 𝓞 E)
  /-- `γ = η g_N` divides an integer of size at most `C_rd N` (readable (5.15), (5.17): `g_N ∣ N`,
  and `η` divides a fixed integer, absorbed in `C_rd`). The columns and the class numbers use the
  integer `M d` of the absolute different (compact: `N₁ d`, `Parameters.cycloConductor_mem_different`);
  its size enters through `log (M d) ≤ 2c + log Q`. -/
  γ_dvd_le : ∃ M : ℕ, 0 < M ∧ (M : ℝ) ≤ P.Crd * P.Ns S c A ∧ γ ∣ (M : 𝓞 E)
  /-- The half selector `c_N = (1 + t_N √-d)/2` of readable §5.6: `c_N + c̄_N = 1` and
  `rad(N) ∣ c_N c̄_N` (compact: `c₀ = (1 + √-d)/2`, whose norm `(d+1)/4` is divisible by every
  prime of `N₁`; the new primes `q_i` need `t_N ≠ 1`). -/
  cN : 𝓞 (QuadField P.d)
  cN_add_star : cN + star cN = 1
  cN_norm : ∃ n : ℕ, cN * star cN = n ∧ ∀ p : ℕ, p.Prime → p ∣ P.N₀ * A → p ∣ n
  /-- Restriction to `M = M₀' ℚ(ζ_N)` followed by `Gal(M/ℚ) ≅ C × G₀` (readable §12.1:
  `Gal(E/ℚ) = ⟨c_K⟩ × G_s`, `G_s = Gal(M/ℚ)`, `E = M K`). -/
  resM : (E ≃ₐ[ℚ] E) →* P.C S c A × P.G₀
  /-- On `Gal(E/K)` the restriction is the isomorphism `galEquiv` (`K ∩ M = ℚ`). -/
  resM_restrictScalars : ∀ g : E ≃ₐ[QuadField P.d] E, resM (g.restrictScalars ℚ) = galEquiv g
  /-- Complex conjugation of `E` restricts to `c_M = (−1, c₀)` (readable §12.1). -/
  resM_conj : resM ((NumberField.IsCMField.complexConj E).restrictScalars ℚ) = P.cM S c A
  /-- **Frobenius compatibility** (readable §12.1, (12.3)): for a prime `p ∤ N₀ d A` (unramified in
  `E`) and an arithmetic Frobenius `Fr` of a place `w ∣ p` (`Fr x ≡ x^p mod w` on `𝓞_E`), the
  restriction of `Fr` to `M` is `(p mod q^S, p mod rt^c, p mod A)` on the towers and a conjugate
  of the fixed Frobenius `frob₀ p` of `p` in `M₀'`. -/
  frob_spec : ∀ p : ℕ, p.Prime → ¬p ∣ P.N₀ * P.d * A → ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.1 →
    ∀ Fr : E ≃ₐ[ℚ] E, (∀ x : 𝓞 E, Fr • x - x ^ p ∈ w.1) →
      ∃ τ : P.G₀, resM Fr = (P.frobC S c A p, τ * P.frob₀ p * τ⁻¹)
  /-- The `G₀`-component of the Frobenius at the designated place of the host above `p`
  (readable §10.4: "fix a prime-adic embedding `f₀`"; the partners of the datum use it). -/
  frobH : ℕ → P.G₀
  frobH_conj : ∀ p : ℕ, ∃ τ : P.G₀, frobH p = τ * P.frob₀ p * τ⁻¹
  /-- **The specification of `frobH`: the partners at the designated place** (readable §10.4,
  (10.13)–(10.15); §12.1, (12.3)–(12.4)). For a prime `p` nonsplit in `K` and prime to `N₀ A`
  (so unramified in `M`) there is a place `w ∣ p` of `E` (the place of the fixed prime-adic
  embedding `f₀`) such that for every live exponent `j` (`j` odd, or any `j` when `p = d`) the
  partner `T_j = c_M F^j ∈ Gal(E/K)`, `F = (p mod C, frobH p)`, satisfies `T_j(x̄) ≡ x^{p^j}`
  modulo `w` on `𝓞_E`. For inert `p`, `T_j = F_w^j c_E` with `F_w` the arithmetic Frobenius of `w`
  (readable (10.13)); at `p = d`, `T_j = ȷ_K F_w^j c_E` with `ȷ_K = (c_K, 1)` the inertia involution
  and `F_w` the Frobenius lift fixing `K` (readable (10.15), (12.4)). Thus `frobH p` is the
  `G₀`-component of the Frobenius at `w`. The places of the other `p`-adic embeddings `ιₚ` are
  `Gal(E/ℚ)`-conjugates of `w`; there the Frobenius is conjugated
  (`KHost.exists_frob_at_padicEmb`, `K/Curve/RelThetaProducts.lean`). -/
  frobH_spec : ∀ p : ℕ, p.Prime → chiK P.d p ≠ 1 → ¬p ∣ P.N₀ * A → ∃ w : FinPlace E,
    (p : 𝓞 E) ∈ w.1 ∧ ∀ j : ℕ, (Odd j ∨ p = P.d) → ∃ ρ : E ≃ₐ[QuadField P.d] E,
      (∀ x : 𝓞 E, ρ • star x - x ^ p ^ j ∈ w.1) ∧
      galEquiv ρ = P.cM S c A * (P.frobC S c A p, frobH p) ^ j

attribute [instance] KHost.instGalQ

namespace KHost

variable {P : KParams} {S c A : ℕ} (H : KHost P S c A)

/-- `frobH p ^ e = 1 ↔ frob₀ p ^ e = 1` (conjugates). -/
lemma frobH_pow_eq_one_iff (p e : ℕ) : H.frobH p ^ e = 1 ↔ P.frob₀ p ^ e = 1 := by
  obtain ⟨τ, hτ⟩ := H.frobH_conj p
  rw [hτ, conj_pow, mul_inv_eq_one, mul_eq_left]

/-- The primes `p ≡ 1 mod N d` that split completely in `M₀'` (`frob₀ p = 1`) split completely in
`E` (readable §7.6, §8.5: "P splits completely in `L_fix` and in `ℚ(ζ_N)` and hence in `E`").
This is a consequence of `frob_spec` (the Frobenius of such a prime restricts to `1` on `M` and on
`K`, so it is trivial, and the decomposition groups are generated by it); it is recorded here as
the property of the host family that Fact F5 uses, together with the existence of the family. -/
def SplitCompatible : Prop :=
  ∀ p : ℕ, p.Prime → P.frob₀ p = 1 → p ≡ 1 [MOD P.Ns S c A * P.d] → H.SplitsAt p

end KHost

/-- Admissible relative data (port of compact `Data`, `New/Data/AdmissibleData.lean:22`, for the
host of readable (5.6)): scales `x, x₁, b` and the host envelope `Q`; tower exponents `S, cr`, the
auxiliary primes `aux` (readable §6.3) and numbers `m, r`; the thick set `Θ ⊆ C` (thick places
`Θ × {c₀}`), with `r`-component `−1`, a three-term condition on the `q`-component and
`#C ≤ log b · #Θ`; primes `g₀ ≠ g₁` split completely in the host and an integer of `ℚ(√-d)` of norm
`g₀g₁`; primes `≡ 1 mod M_ω²` in short windows. -/
structure KData (P : KParams) where
  /-- `logX = log x`, `logB = log b`, `logX₁ = log x₁`, `logQ = log Q` (readable (5.7):
  `Q = Q_size`, the host envelope). -/
  (logX logB logX₁ logQ : ℝ) (S cr m r : ℕ)
  /-- The auxiliary primes `q_1, …, q_{K_x}` (readable §6.3). -/
  aux : Finset ℕ
  [aux_neZero : NeZero (∏ q ∈ aux, q)]
  /-- The short-return horizon `H_arc` (readable (7.3)). -/
  harc : ℕ
  thick : Finset (P.C S cr (∏ q ∈ aux, q))
  g : Fin 2 → ℕ
  piG : 𝓞 (QuadField P.d)
  /-- The relative CM host (readable §5). -/
  host : KHost P S cr (∏ q ∈ aux, q)
  /-- The scales: `log b ≪ x ≪ Q ≪ x₁ ≪ b` (compact `Data.scale`, with the host envelope `Q` of
  readable (5.7) between `x` and `x₁`: `x₁ ≥ Q^{10⁶}`, readable §9.1 `x₁ ≥ Q_size^{304}`). -/
  scale : 1e12 * P.c ≤ log logB ∧ 100 * log logB ≤ logX ∧ 1e6 * logQ ≤ logX₁ ∧
    1e6 * logX₁ ≤ logB ∧ 6 * log logX₁ ≤ log logB ∧ 100 * logX ≤ logQ
  S_le : (S : ℝ) ≤ logQ
  m_mem : ↑m ∈ Icc (exp (logX / 2)) (2 * exp (logX / 2))
  r_mem : ↑r ∈ Icc (exp (5 * logX)) (3 * exp (5 * logX))
  m_pow : ∃ e, m = 2 ^ (e + 1)
  r_pow : ∃ e, r = 3 ^ (e + 1)
  /-- `x¹¹ ≤ #C ≤ Q` (readable (5.8), §9.1: `f ≍ N ≤ Q_size`; the core tower gives `f ≫ x¹¹`). -/
  card_C_mem : (Fintype.card (P.C S cr (∏ q ∈ aux, q)) : ℝ) ∈ Icc (exp (11 * logX)) (exp logQ)
  /-- `N ≤ Q` (readable (5.8)). -/
  Ns_le_Q : (P.Ns S cr (∏ q ∈ aux, q) : ℝ) ≤ exp logQ
  /-- `|Thick| ≥ f / L` (readable (7.13)). -/
  card_thick : (Fintype.card (P.C S cr (∏ q ∈ aux, q)) : ℝ) ≤ logB * #thick
  /-- The thick set lies in `c_M ⟨u⟩`, `u` trivial on the `rt`-tower (readable §7.2): its
  `rt`-component is `−1`. -/
  thick_rt : ∀ σ ∈ thick, σ.1.2 = -1
  /-- The weighted three-term exclusion on the `q`-component (readable (7.10), for coefficients up
  to `L_rel = 12 H_arc`). -/
  three_term : ∀ i j : ℕ, 0 < i → i < j → j ≤ 12 * harc → ∀ σ ∈ thick, ∀ τ ∈ thick, ∀ ρ ∈ thick,
    (τ / σ).1.1 ^ j = (ρ / σ).1.1 ^ i → (τ / σ).1.1 = 1
  /-- `H_arc = ⌈C_H (log x)²⌉` with `C_H > 10⁶ C₀` (readable (7.3)): `10⁶ log Q ≤ H_arc ≤ 2·10⁶ log Q`. -/
  harc_mem : (harc : ℝ) ∈ Icc (1e6 * logQ) (2e6 * logQ)
  /-- The `q`-tower is large: `x^{11(q−1)} ≤ q^S` (readable (7.4), `Q_q ≍ x^{11(q−1)}`). -/
  q_pow_ge : exp (11 * (P.q - 1) * logX) ≤ (P.q : ℝ) ^ S
  /-- The `rt`-tower separates the powers of `q²` up to the horizon (readable (7.5)). -/
  rt_order : harc < orderOf ((P.q : ZMod (P.rt ^ cr)) ^ 2)
  /-- The auxiliary primes (readable §6.3, (6.1)–(6.7)). -/
  aux_prime : ∀ q ∈ aux, q.Prime
  aux_modEq : ∀ q ∈ aux, q ≡ 1 [MOD P.N₀ * P.d]
  /-- `v₂(q_i − 1) = J₂ + 1`, `m = 2^{J₂}` (readable (6.7)). -/
  aux_two : ∀ q ∈ aux, q ≡ 1 + 2 * m [MOD 4 * m]
  aux_mem : ∀ q ∈ aux, (q : ℝ) ∈ Icc (exp (4 * logX)) (2 * exp (4 * logX))
  card_aux : (#aux : ℝ) ≤ 1000 * logX + 1
  /-- The exceptional active primes below `x₁` (no `q_i` at which `p` is a nonresidue) carry
  `∑ log p / p ≤ x^{−49}` (readable (6.6), (6.10): they all exceed `Y_aux = x¹⁰⁰`). -/
  aux_bad : ∑ p ∈ (Finset.range ⌈exp logX₁⌉₊).filter (fun p : ℕ ↦ p.Prime ∧ chiK P.d p = -1 ∧
      ∀ q ∈ aux, jacobiSym (p : ℤ) q ≠ -1), Real.log p / p ≤ exp (-49 * logX)
  g_prime i : (g i).Prime
  g_modEq_one i : g i ≡ 1 [MOD P.Ns S cr (∏ q ∈ aux, q) * P.d]
  dvd_g_sub_one i : P.Mω S cr (∏ q ∈ aux, q) ^ 2 ∣ g i - 1
  g_injective : g.Injective
  g_mem i : ↑(g i) ∈ Icc (exp logB ^ 10) (exp logB ^ 11)
  norm_piG : piG * star piG = g 0 * g 1
  /-- The chosen primes split completely in the host (readable §9.1: "distinct completely split
  primes `g₀, g₁`", by Proposition 8.1; compact: `g ≡ 1 mod N₁ d` in the cyclotomic host). -/
  g_split i : host.SplitsAt (g i)
  /-- Primes ≡ 1 mod M_ω² in short windows, split completely in the host (readable §7.6, the
  fixing-prime window). -/
  exists_prime_window : ∀ U ∈ Icc (100 * logB) (exp (11 * logX)), ∃ p, p.Prime ∧
    p ≡ 1 [MOD P.Mω S cr (∏ q ∈ aux, q) ^ 2] ∧ log p ∈ Icc U (U + √logB) ∧ host.SplitsAt p

namespace KData

variable {P : KParams} (D : KData P) (y : ℝ) (j : ℕ)

/-- The product `A = ∏ q_i` of the auxiliary primes. -/
abbrev A : ℕ := ∏ q ∈ D.aux, q

instance : NeZero D.A := D.aux_neZero

lemma A_pos : 0 < D.A := Nat.pos_of_ne_zero (NeZero.ne _)

/-- The scale x = exp(logX). -/
abbrev x := D.logX.exp

/-- The scale x₁ = exp(logX₁). -/
abbrev x₁ := D.logX₁.exp

/-- The scale b = exp(logB). -/
abbrev b := D.logB.exp

/-- The host envelope `Q = exp(logQ)` (readable (5.7)). -/
abbrev Q := D.logQ.exp

/-- The central group `C` of the datum. -/
abbrev C := P.C D.S D.cr D.A

/-- The group `Γ = C × G₀` of infinite places of the host `E` (compact `Data.Φ`, the places of
`K(ζ_{N₁})`). -/
abbrev Γ := D.C × P.G₀

/-- The conductor `N = N_pr q^S rt^c A` of the datum (compact `Data.N₁`). -/
abbrev N₁ := P.Ns D.S D.cr D.A

/-- The host field `E` of the datum (compact `Data.E`). -/
abbrev E := D.host.E

/-- The root discriminant of the host (compact `Data.rootDisc`). -/
abbrev rootDisc := rootDiscr D.E

/-- `log rd(E)`. -/
def logRootDisc : ℝ := Real.log D.rootDisc

lemma rootDisc_pos : 0 < D.rootDisc := rootDiscr_pos _

lemma exp_logRootDisc : Real.exp D.logRootDisc = D.rootDisc := Real.exp_log D.rootDisc_pos

lemma logRootDisc_nonneg : 0 ≤ D.logRootDisc := Real.log_nonneg (one_le_rootDiscr _)

/-- The places of the host form the group `Γ = C × G₀` (`CMHost.placeEquiv`). -/
def placeEquiv : InfinitePlace D.E ≃* D.Γ := D.host.placeEquiv

/-- The number of infinite places of the host (compact `Data.f = numInfPlaces E`). It is `#Γ`
(`card_Γ`); it is kept as the number of places, as in compact, so that simp and grind keep it as
an atom (the product `Γ = C × G₀` would otherwise be split by `Fintype.card_prod`). -/
abbrev f := numInfPlaces D.E

lemma card_places : Fintype.card (InfinitePlace D.E) = D.f := rfl

/-- `f = #Γ` (`CMHost.card_places`). -/
lemma card_Γ : Fintype.card D.Γ = D.f := D.host.card_places.symm

/-- The rank k = r + 1 − m. -/
def k := D.r + 1 - D.m

/-- t = 5r. -/
def t := 5 * D.r

/-- The least multiple of N₁ that is at least y. -/
def roundUp := D.N₁ * ⌈y / D.N₁⌉₊

/-- The half-gap `h₂ = ⌈Q¹⁰⁰⌉` (readable (5.7); compact `r⁸`). -/
def h₂ := ⌈D.Q ^ 100⌉₊

/-- The gap h = 2h₂. -/
def h := 2 * D.h₂

/-- h₂ − ⌊(t+1)/2⌋. -/
def reducedHalfGap := D.h₂ - (D.t + 1) / 2

/-- The long order a: the least multiple of N₁ that is at least xb. -/
def a := D.roundUp (D.x * D.b)

/-- The least multiple of N₁ that is at least a/x. -/
def b₁ := D.roundUp (D.a / D.x)

/-- The least multiple of N₁ that is at least a/x₁. -/
def b₂ := D.roundUp (D.a / D.x₁)

/-- The Frobenius of the integer ν on the places: `(class of ν in C, frobOnNat frobH ν)` (compact
`Data.placeOfInt ν`). -/
def frob (ν : ℕ) : D.Γ := (P.frobC D.S D.cr D.A ν, Endgame.frobOnNat D.host.frobH ν)

/-- The complex conjugation `c_M = (−1, c₀)` in the place group. -/
abbrev cM : D.Γ := P.cM D.S D.cr D.A

/-- The partner element `T ν = c_M F_ν` of the prime power `ν` (readable (10.13), (10.15), (12.3),
(12.4); compact `Data.placeOfInt (−ν)`). -/
def T (ν : ℕ) : D.Γ := D.cM * D.frob ν

/-- The rank n_j = k + j(t + 1). -/
def n := D.k + j * (D.t + 1)

/-- k + j − 1. -/
abbrev posRank := D.k + j - 1

instance (i : Fin 2) : Fact (D.g i).Prime := ⟨D.g_prime _⟩

/-- The product g = g₀g₁. -/
def gProd := D.g 0 * D.g 1

/-- The tops: the central kernel `C × {1}` (compact: the places ≡ 1 mod N₀). -/
def tops : Finset D.Γ := (Finset.univ : Finset D.C) ×ˢ ({1} : Finset P.G₀)

/-- The thick places: `Θ × {c₀}`, inside the central coset of `c_M` (readable (12.2)). -/
def thickΓ : Finset D.Γ := D.thick ×ˢ ({P.c₀} : Finset P.G₀)

/-- The scale at a place: x at thick places, x₁ elsewhere. -/
def scaleAt (σ : D.Γ) : ℝ := if σ ∈ D.thickΓ then D.x else D.x₁

/-- The weight w_j(σ) = (b₁ or b₂) + jh + h₂. -/
def w (σ : D.Γ) := ite (σ ∈ D.thickΓ) D.b₁ D.b₂ + j * D.h + D.h₂

/-- The real weight a/x at thick places, a/x₁ elsewhere. -/
def nominalWeight (σ : D.Γ) := D.a / D.scaleAt σ

/-- For real y and a place σ, ∑_{1 ≤ ν ≤ a} w₁(ν) max(y/ν − w(T ν · σ), 0) (compact
`Data.primeSum`, with partner `placeOfInt (−ν) · σ`). -/
def primeSum (σ : D.Γ) := ∑ ν ∈ Finset.Icc 1 D.a,
  P.w₁ ν * max (y / ν - D.nominalWeight (D.T ν * σ)) 0

/-- The error budget f·a·(log b)³. -/
abbrev budget := D.f * D.a * D.logB ^ 3

/-- The period scale Ω = exp(ℓ)·2π/rd_E (compact `Parameters.bigOmega`); `exp (log rd) = rd`
(`exp_logRootDisc`). -/
def bigOmega : ℝ := P.ℓ.exp * (2 * π / D.logRootDisc.exp)

/-- log j! − j·log(Ω/g) (compact `Data.jetSize`). -/
def jetSize := log (Nat.factorial j) - j * (D.bigOmega / D.gProd).log

/-- The cost of one direction (compact `Data.dirCost`). -/
def dirCost := ∑ σ, (D.jetSize (D.w 0 σ) - D.primeSum (D.nominalWeight σ) σ)

/-- The main term h_main = m·k·𝖴 (compact `Data.mainHeight`). -/
def mainHeight := D.m * D.k * D.dirCost

/-- a(log a − 1 − ℓ − w̄), w̄ the mean of log w(τ) (compact `Data.mainAsk`). -/
def mainAsk := D.a * (log D.a - 1 - P.ℓ - (∑ τ, (D.nominalWeight τ).log) / D.f)

/-- The remainder: ∑_{tops} (Ask(a, τ) − mainAsk) (compact `Data.remainder`). -/
def remainder := ∑ τ ∈ D.tops, (D.primeSum D.a τ - D.mainAsk)

/-! ### Basic facts -/

lemma N₁_pos : 0 < D.N₁ := P.Ns_pos _ _ _

/-- The four logarithmic scales are positive, and log x ≤ log x₁ ≤ log b. -/
lemma scale_pos : 0 < log D.logB ∧ 0 < D.logX ∧ 0 < D.logX₁ ∧ 0 < D.logB ∧ D.logX ≤ D.logX₁ ∧
    D.logX₁ ≤ D.logB := by
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := D.scale
  have := P.c_ge.1
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

lemma logX_le_logQ : 100 * D.logX ≤ D.logQ := D.scale.2.2.2.2.2

lemma logQ_pos : 0 < D.logQ := by linarith [D.logX_le_logQ, D.scale_pos.2.1]

lemma le_roundUp {y : ℝ} (hy : 0 ≤ y) : y ≤ D.roundUp y := by
  have hN : (0 : ℝ) < D.N₁ := by exact_mod_cast D.N₁_pos
  unfold roundUp
  push_cast
  have h := Nat.le_ceil (y / D.N₁)
  calc y = D.N₁ * (y / D.N₁) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h hN.le

lemma x_pos : 0 < D.x := exp_pos _

lemma x₁_pos : 0 < D.x₁ := exp_pos _

lemma b_pos : 0 < D.b := exp_pos _

lemma xb_le_a : D.x * D.b ≤ D.a := D.le_roundUp (by positivity)

lemma a_pos : (0 : ℝ) < D.a := lt_of_lt_of_le (by positivity) D.xb_le_a

lemma card_tops : #D.tops = Fintype.card D.C := by simp [tops]

lemma card_thickΓ : #D.thickΓ = #D.thick := by simp [thickΓ]

lemma f_eq : (D.f : ℝ) = Fintype.card D.C * Fintype.card P.G₀ := by
  rw [← D.card_Γ, Fintype.card_prod, Nat.cast_mul]

lemma f_pos : (0 : ℝ) < D.f := by
  have : 0 < D.f := D.card_Γ ▸ Fintype.card_pos
  exact_mod_cast this

lemma scaleAt_pos (σ : D.Γ) : 0 < D.scaleAt σ := by
  unfold scaleAt; split_ifs <;> exact exp_pos _

lemma nominalWeight_pos (σ : D.Γ) : 0 < D.nominalWeight σ :=
  div_pos D.a_pos (D.scaleAt_pos σ)

/-- Tops and thick places are disjoint (readable (12.2): their images in the fixed quotient are
`1` and `c₀ ≠ 1`). -/
lemma disjoint_tops_thickΓ : Disjoint D.tops D.thickΓ := by
  rw [Finset.disjoint_left]
  intro σ h1 h2
  simp only [tops, thickΓ, Finset.mem_product, Finset.mem_singleton, Finset.mem_univ,
    true_and] at h1 h2
  exact P.c₀_ne_one (h2.2.symm.trans h1)

/-- Upper truncation: `⌊x⌋₊ ≤ a` and `⌊x₁⌋₊ ≤ a`, since a ≥ xb ≥ x, x₁ (x₁ ≤ b). -/
lemma floor_x_le_a : ⌊D.x⌋₊ ≤ D.a := by
  have h1 : D.x ≤ D.x * D.b := le_mul_of_one_le_right D.x_pos.le (one_le_exp D.scale_pos.2.2.2.1.le)
  exact Nat.floor_le_of_le (h1.trans D.xb_le_a)

lemma floor_x₁_le_a : ⌊D.x₁⌋₊ ≤ D.a := by
  have h1 : D.x₁ ≤ D.x * D.b :=
    (exp_le_exp.2 D.scale_pos.2.2.2.2.2).trans
      (le_mul_of_one_le_left D.b_pos.le (one_le_exp D.scale_pos.2.1.le))
  exact Nat.floor_le_of_le (h1.trans D.xb_le_a)

/-! ### Fact F4: the remainder in terms of the two prime sums -/

/-- A top `τ = (t, 1)` and `T ν = c_M F_ν`: `T ν · τ` is thick iff `(F_C ν)⁻¹ ... ` in the form of
`Endgame.top_ask_remainder_eq`: `T ν · τ ∈ Θ × {c₀}` iff `(u, g)⁻¹ · τ ∈ Θ × {1}` with
`u = (negC · frobC ν)⁻¹`, `g = (c₀ · F_G ν)⁻¹ · c₀`. -/
lemma T_mul_mem_thickΓ_iff (ν : ℕ) {τ : D.Γ} (hτ : τ ∈ D.tops) :
    D.T ν * τ ∈ D.thickΓ ↔ ((P.negC D.S D.cr D.A * P.frobC D.S D.cr D.A ν)⁻¹,
      (P.c₀ * Endgame.frobOnNat D.host.frobH ν)⁻¹ * P.c₀)⁻¹ * τ ∈
        D.thick ×ˢ ({1} : Finset P.G₀) := by
  obtain ⟨t, g⟩ := τ
  simp only [tops, Finset.mem_product, Finset.mem_univ, Finset.mem_singleton, true_and] at hτ
  subst hτ
  have key : ∀ F : P.G₀, P.c₀ * F * 1 = P.c₀ ↔ ((P.c₀ * F)⁻¹ * P.c₀)⁻¹ * 1 = 1 := fun F ↦ by
    rw [mul_one, mul_one, inv_eq_one, inv_mul_eq_one, eq_comm]
  simp only [T, cM, KParams.cM, frob, thickΓ, Finset.mem_product, Finset.mem_singleton,
    Prod.mk_mul_mk, Prod.inv_mk, inv_inv]
  exact and_congr Iff.rfl (key _)

/-- The `G₀`-trivial weight: `frobOnNat frobH n = 1 ↔ frobOnNat frob₀ n = 1` (conjugates). -/
lemma frobOnNat_frobH_eq_one_iff (n : ℕ) :
    Endgame.frobOnNat D.host.frobH n = 1 ↔ Endgame.frobOnNat P.frob₀ n = 1 := by
  unfold Endgame.frobOnNat
  split_ifs
  · exact D.host.frobH_pow_eq_one_iff _ _
  · exact Iff.rfl

/-- The sum of the asks over the tops is the `AskSum` of `Endgame.top_ask_remainder_eq`. -/
lemma sum_primeSum_tops : ∑ τ ∈ D.tops, D.primeSum D.a τ =
    ∑ τ ∈ D.tops, ∑ n ∈ Finset.Icc 1 D.a, (D.a : ℝ) * P.w₁ n *
      max (1 / (n : ℝ) - 1 / (if ((P.negC D.S D.cr D.A * P.frobC D.S D.cr D.A n)⁻¹,
        (P.c₀ * Endgame.frobOnNat D.host.frobH n)⁻¹ * P.c₀)⁻¹ * τ ∈
          D.thick ×ˢ ({1} : Finset P.G₀) then D.x else D.x₁)) 0 := by
  refine Finset.sum_congr rfl fun τ hτ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  have ha := D.a_pos
  have hsc : D.scaleAt (D.T n * τ) = if ((P.negC D.S D.cr D.A * P.frobC D.S D.cr D.A n)⁻¹,
      (P.c₀ * Endgame.frobOnNat D.host.frobH n)⁻¹ * P.c₀)⁻¹ * τ ∈
        D.thick ×ˢ ({1} : Finset P.G₀) then D.x else D.x₁ := by
    unfold scaleAt
    rw [if_congr (D.T_mul_mem_thickΓ_iff n hτ) rfl rfl]
  have hrw : (D.a : ℝ) / n - D.nominalWeight (D.T n * τ) = (D.a : ℝ) *
      (1 / (n : ℝ) - 1 / D.scaleAt (D.T n * τ)) := by
    simp only [nominalWeight]
    ring
  have hm := mul_max_of_nonneg (1 / (n : ℝ) - 1 / D.scaleAt (D.T n * τ)) 0 ha.le
  rw [mul_zero] at hm
  rw [hrw, ← hm, ← hsc]
  ring

/-- `#tops · mainAsk` is the main term of `Endgame.top_ask_remainder_eq` with `G = #G₀` and
`κ₁ = -1 - ℓ`. -/
lemma card_tops_mul_mainAsk : (#D.tops : ℝ) * D.mainAsk = (D.a : ℝ) *
    ((#D.thick : ℝ) * ((Real.log D.x - Real.log D.x₁) / (Fintype.card P.G₀ : ℝ)) +
      (Fintype.card D.C : ℝ) * (Real.log D.x₁ + P.κ₁)) := by
  have ha := D.a_pos
  have hlog : ∀ σ : D.Γ, (D.nominalWeight σ).log = log D.a -
      (if σ ∈ D.thickΓ then D.logX else D.logX₁) := by
    intro σ
    simp only [nominalWeight, scaleAt]
    rw [Real.log_div ha.ne' (by split_ifs <;> exact (exp_pos _).ne')]
    split_ifs <;> simp
  have hsum : ∑ σ : D.Γ, (D.nominalWeight σ).log = D.f * log D.a -
      (#D.thick * D.logX + (D.f - #D.thick) * D.logX₁) := by
    simp_rw [hlog]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, D.card_Γ, nsmul_eq_mul,
      Finset.sum_ite,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hc : (#(Finset.univ.filter (fun σ : D.Γ ↦ σ ∈ D.thickΓ)) : ℝ) = #D.thick := by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter, D.card_thickΓ]
    have hc' : (#(Finset.univ.filter (fun σ : D.Γ ↦ σ ∉ D.thickΓ)) : ℝ) = D.f - #D.thick := by
      rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
      rw [Nat.cast_sub (Finset.card_le_card (Finset.filter_subset _ _)), Finset.card_univ,
        D.card_Γ, Finset.filter_mem_eq_inter, Finset.univ_inter, D.card_thickΓ]
    rw [hc, hc']
    try ring
  have hf := D.f_pos
  have hG : (0 : ℝ) < Fintype.card P.G₀ := by exact_mod_cast Fintype.card_pos
  rw [D.card_tops, mainAsk, hsum, KParams.κ₁]
  simp only [Real.log_exp]
  rw [D.f_eq] at hf ⊢
  field_simp
  try ring

/-- **Fact F4** (compact `Data.remainder_eq`, `New/Endgame/ShortAndEnough.lean:86`), with the
partners `T ν = c_M F_ν` and thick places in the coset of `c_M` (readable (12.6)–(12.13)):
rem = a·(#Θ·(R_{G₀}(x) − R_{G₀}(x₁)) + #C·R₁(x₁)). -/
theorem remainder_eq : D.remainder = D.a * (#D.thick * (P.RG D.x - P.RG D.x₁) +
    Fintype.card D.C * P.R1 D.x₁) := by
  have hx₁a := D.floor_x₁_le_a
  have key := Endgame.top_ask_remainder_eq D.thick
    (fun n ↦ (P.negC D.S D.cr D.A * P.frobC D.S D.cr D.A n)⁻¹)
    (fun n ↦ (P.c₀ * Endgame.frobOnNat D.host.frobH n)⁻¹ * P.c₀) P.w₁
    (Fintype.card P.G₀ : ℝ) P.κG P.κ₁ D.x_pos D.x₁_pos D.floor_x_le_a hx₁a
  have hg : ∀ n, ((P.c₀ * Endgame.frobOnNat D.host.frobH n)⁻¹ * P.c₀ = 1 ↔
      Endgame.frobOnNat P.frob₀ n = 1) := fun n ↦ by
    rw [inv_mul_eq_one, mul_eq_left]
    exact D.frobOnNat_frobH_eq_one_iff n
  simp only [hg, KParams.w₁, Endgame.frobOnNat_weight_eq] at key
  have hrem : D.remainder = ∑ τ ∈ D.tops, D.primeSum D.a τ - (#D.tops : ℝ) * D.mainAsk := by
    rw [remainder, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [hrem, D.sum_primeSum_tops, D.card_tops_mul_mainAsk]
  simp only [KParams.RG, KParams.R1, KParams.wG, KParams.w₁, Packet.centeredRemainder,
    Packet.weightedPartialSum, div_one] at key ⊢
  exact key

end KData

end RealQuadraticHecke
