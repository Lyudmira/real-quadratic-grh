import K.Curve.RelFrameSections
import New.Curve.LiveSum

/-!
# Asked divisibility, losses, served primes and column counts (port of compact
`New/Curve/LiveSum.lean`)

Definitions on the relative datum `KData` with the compact names. The partner of a place `σ` under
the prime power `ν = p^e` is left multiplication by `T ν = c_M F_ν` (`KData.T`, readable (10.13),
(10.15), (12.3)–(12.5)), the convention of `KData.primeSum` (Facts F3, F4); compact writes
`placeOfInt (−p^e) · σ`. The order `o₀ p` of the class of `−p` modulo `N₀` (the fixed quotient)
becomes the order of the image of `u = T p = c_E F_p` in `G₀` (readable (6.12)).

Short primes. Compact's short primes `p ≡ ±1 mod m` are those at which its `2`-tower does not
give `m ∣ ord(−p)`; for the relative host the even order comes from the auxiliary primes
(readable (6.13)), and it fails exactly at the exceptional primes, at which `p` is a quadratic
residue modulo every `q_i` (readable §6.4, (6.15): their marking is omitted and their loss carries
the factor `m`). `IsShortPrime` is that condition for active (inert) `p`.

The generic `couplingCount` and `hasSum_live_inv_pow` of the compact file are reused by import.
-/

noncomputable section

open Real Finset

namespace RealQuadraticHecke

namespace KData

variable {P : KParams} (D : KData P) (p : ℕ) (τ : D.Γ) (h : ℕ)

/-- The partner of the place `σ` under the integer `ν`: `T ν · σ` (compact `placeOfInt (−ν) * σ`). -/
def partner (ν : ℕ) (σ : D.Γ) : D.Γ := D.T ν * σ

/-- The ask at `p`: `((1 − (p/d))/2) ∑ (y/p^e − w(partner(p^e) σ))⁺` over `e ≥ 1` with `e` odd or
`p = d` (compact `Data.localAsk`). -/
def localAsk (y : ℝ) (σ : D.Γ) : ℝ := (1 - chiK P.d p) / 2 * ∑' e : ℕ, ite (0 < e ∧ (Odd e ∨ p = P.d))
    (max (y / p ^ e - D.nominalWeight (D.partner (p ^ e) σ)) 0) 0

/-- The forced divisibility `F(p) = ∑_σ ask_p(w(σ), σ)` (compact `Data.forcedPart`). -/
def forcedPart : ℝ := ∑ σ, D.localAsk p (D.nominalWeight σ) σ

/-- The divisibility asked of the chain of lifts at `p` (compact `Data.gain`). -/
def gain : ℝ := D.m * (∑ τ ∈ D.tops, D.localAsk p D.a τ + D.k * D.forcedPart p)

/-- `p < x₁` and `χ_K(p) ≠ 1` (compact `Data.IsSmallNonsplit`). -/
abbrev IsSmallNonsplit : Prop := (p : ℝ) < D.x₁ ∧ chiK P.d p ≠ 1

/-- `p` is an active exceptional prime: inert in `K` and a quadratic residue modulo every auxiliary
prime (readable §6.4, the active primes of `𝓑_x`; compact `Data.IsShortPrime`, `p ≡ ±1 mod m`).
Only active primes carry the factor `m` in the loss (readable (6.15)); in particular `d`, which is a
residue modulo every `q_i ≡ 1 mod d`, is not exceptional (compact: `d ≢ ±1 mod m`). -/
def IsShortPrime : Prop := chiK P.d p = -1 ∧ ∀ q ∈ D.aux, jacobiSym (p : ℤ) q ≠ -1

/-- The unit of allowed loss at `p` (compact `Data.loss`). -/
def loss : ℝ := D.f * D.logB ^ 2 * (D.a / p * ite (D.IsShortPrime p) D.m 1)

/-- The least `𝔯` with `m ≤ p^𝔯` (compact `Data.ceilLogM`). -/
def ceilLogM : ℕ := p.clog D.m

/-- `δ_p = 𝔯 f (n_m + 𝔯)` (compact `Data.deltaP`). -/
def deltaP : ℕ := D.ceilLogM p * D.f * (D.n D.m + D.ceilLogM p)

/-- `j_p = ⌈2 m f a/p⌉` (compact `Data.jetCeil`). -/
def jetCeil : ℕ := ⌈(D.m * (2 * D.f * D.a / p) : ℝ)⌉₊

/-- The order of the image of `u = T p = c_E F_p` in the fixed quotient `G₀` (readable (6.12);
compact `Data.o₀`, the order of `−p` in `(ℤ/N₀)ˣ`). -/
def o₀ : ℕ := orderOf (D.T p).2

/-- `p` is served (compact `Data.IsServed`). -/
def IsServed : Prop := chiK P.d p = -1 ∧ ¬D.IsShortPrime p ∧ Odd (D.o₀ p) ∧ D.o₀ p ≤ D.ceilLogM p

/-- The number of columns of height `h` at `τ` (compact `Data.κ`). -/
def κ : ℕ := ite (h = 1) (ite (τ ∈ D.tops) D.a 0) (ite (h = D.k) (D.w 1 τ - (D.k + D.t + 1) / 2)
    (ite (D.k < h ∧ D.t + 1 ∣ h - D.k) (D.h - (D.t + 1)) 0))

lemma κ_le (a : ℕ) :
    ite (h = 1) a (D.κ τ h) ≤ ite (h = 1) a 0 + ite (h = D.k) (D.w 1 τ) 0 + D.h := by
  unfold κ
  split_ifs <;> omega

/-- The determinant exponent of the weight at stage `j` and place `τ` (compact `Data.lastEntry`). -/
def lastEntry (j : ℕ) (τ : D.Γ) : ℤ := ite (j = 0) 0 (D.n (j - 1) / 2 - D.w j τ : ℤ)

/-- The columns of height `h` that keep their height under branching to `Y_m` (compact
`Data.keptColumns`). -/
def keptColumns : ℕ := ite (D.k ≤ h ∧ D.t + 1 ∣ h - D.k) D.reducedHalfGap 0

/-- Columns of height `h` at `τ` of the weight on `Y_m` (compact `Data.columnsY`). -/
def columnsY : ℕ := D.keptColumns h + (D.κ τ (h + 1) - D.keptColumns (h + 1))

end KData

end RealQuadraticHecke
