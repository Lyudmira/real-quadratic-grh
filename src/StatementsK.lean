import Mathlib

/-!
# Finite-order Hecke characters of real quadratic fields: the public statements

This file imports only `Mathlib`. It contains the definitions needed to state the theorem and the
statement itself; nothing in it is specific to the proof.

## Finite-order Hecke characters

A finite-order Hecke character is given in its ray-class form. A modulus consists of an integral
ideal `conductor` (the finite part; it need not be the exact conductor) and a set
`infiniteConductor` of real places. `coeff` is a character of the ideals prime to the modulus,
extended by zero to all other ideals, and `principal_trivial` says it is trivial on the principal
ideals `(a)` with `a ≡ 1 mod conductor` and `a` positive at the places of `infiniteConductor`.
(Since every `α ∈ K^×` with `α ≡ 1 mod^× 𝔪` is a quotient `a / b` of two such integral elements, this
is exactly the condition of being trivial on the ray `P_{𝔪,1}`.) These are precisely the characters
of the ray class groups `I^𝔪 / P_{𝔪,1}`, that is, the finite-order Hecke characters, each recorded
together with a modulus divisible by its conductor.

## The infinity type

On a principal ideal `(a)` with `a ≡ 1 mod conductor`, a finite-order Hecke character of a real
quadratic field takes the value `sgn(v₁ a)^{e₁} sgn(v₂ a)^{e₂}`, where `(e₁, e₂) ∈ {0,1}²` is its
infinity type. The signs are parallel (`e₁ = e₂`) exactly when this value is `1` whenever
`N_{K/ℚ}(a) > 0`; `HasParallelInfinityType` uses this description, which does not depend on the
chosen modulus.

## The L-function

The Dirichlet series is `∑_n a_n n^{-s}` with `a_n = ∑_{N 𝔞 = n} ψ(𝔞)`, as for Mathlib's
`NumberField.dedekindZeta`. Its continuation (Hecke) is holomorphic on `ℂ` except for a simple pole
at `s = 1` when `ψ` is the principal (trivial) character. `IsLFunction ψ L` says that `L` agrees
with the series on `re s > 1` and is complex differentiable at every `s ≠ 1`, and also at `s = 1`
unless `ψ` is principal. Such an `L` is unique at every point except `s = 1` for principal `ψ`
(identity theorem; see `RealQuadraticHecke.FiniteOrderHeckeCharacter.IsLFunction.eq` in
`src/K/Basic.lean`), and that point is excluded in the statements below. `LFunction ψ` is this
function; its existence is Hecke's theorem.

Because the modulus need not be the conductor, `LFunction ψ` is the imprimitive L-function; the
finitely many missing Euler factors have their zeros on `re s = 0` and do not affect the
statements.
-/

noncomputable section

open NumberField

universe u

namespace RealQuadraticHecke

/-- A number field is real quadratic when it has degree two over `ℚ` and every infinite place is
real. -/
def IsRealQuadraticField (K : Type u) [Field K] [NumberField K] : Prop :=
  Module.finrank ℚ K = 2 ∧ ∀ v : InfinitePlace K, v.IsReal

/-- A finite-order Hecke character in ray-class form: a character of the ray class group of the
modulus `conductor · infiniteConductor`, extended by zero to the ideals not prime to `conductor`. -/
structure FiniteOrderHeckeCharacter (K : Type u) [Field K] [NumberField K] where
  /-- The finite part of the modulus, a nonzero integral ideal. -/
  conductor : Ideal (𝓞 K)
  conductor_ne_bot : conductor ≠ ⊥
  /-- The real places in the infinite part of the modulus. -/
  infiniteConductor : Set (InfinitePlace K)
  infiniteConductor_isReal : ∀ v ∈ infiniteConductor, v.IsReal
  /-- The values on integral ideals; zero on the ideals that are zero or not prime to the
  modulus. -/
  coeff : Ideal (𝓞 K) → ℂ
  coeff_top : coeff ⊤ = 1
  coeff_mul : ∀ I J, coeff (I * J) = coeff I * coeff J
  coeff_eq_zero_iff : ∀ I, coeff I = 0 ↔ I = ⊥ ∨ ¬IsCoprime I conductor
  /-- Triviality on the ray: `ψ((a)) = 1` if `a ≡ 1 mod conductor` and `a` is positive at every
  place of `infiniteConductor`. -/
  principal_trivial : ∀ a : 𝓞 K, a ≠ 0 → a - 1 ∈ conductor →
    (∀ v ∈ infiniteConductor, 0 < (v.embedding (a : K)).re) → coeff (Ideal.span {a}) = 1
  /-- Finite order (automatic for a character of the finite ray class group). -/
  finite_order : ∃ n : ℕ, 0 < n ∧ ∀ I, I ≠ ⊥ → IsCoprime I conductor → coeff I ^ n = 1

namespace FiniteOrderHeckeCharacter

variable {K : Type u} [Field K] [NumberField K]

/-- The signs of `ψ` at the real places are parallel: `ψ((a)) = 1` for every `a ≡ 1 mod conductor`
of positive norm. For a real quadratic field this says that the infinity type `(e₁, e₂)` has
`e₁ = e₂`, independently of the chosen modulus. -/
def HasParallelInfinityType (ψ : FiniteOrderHeckeCharacter K) : Prop :=
  ∀ a : 𝓞 K, a ≠ 0 → a - 1 ∈ ψ.conductor → 0 < Algebra.norm ℚ (a : K) →
    ψ.coeff (Ideal.span {a}) = 1

/-- `ψ` is the principal character of its modulus, i.e. the trivial Hecke character: it is `1` on
every nonzero ideal prime to the modulus. -/
def IsPrincipal (ψ : FiniteOrderHeckeCharacter K) : Prop :=
  ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I ψ.conductor → ψ.coeff I = 1

/-- The contragredient (complex conjugate, equivalently inverse) character, on the same modulus. -/
def dual (ψ : FiniteOrderHeckeCharacter K) : FiniteOrderHeckeCharacter K where
  conductor := ψ.conductor
  conductor_ne_bot := ψ.conductor_ne_bot
  infiniteConductor := ψ.infiniteConductor
  infiniteConductor_isReal := ψ.infiniteConductor_isReal
  coeff I := star (ψ.coeff I)
  coeff_top := by rw [ψ.coeff_top, star_one]
  coeff_mul I J := by rw [ψ.coeff_mul, star_mul, mul_comm]
  coeff_eq_zero_iff I := by rw [star_eq_zero, ψ.coeff_eq_zero_iff]
  principal_trivial a ha hmod hpos := by rw [ψ.principal_trivial a ha hmod hpos, star_one]
  finite_order := by
    obtain ⟨n, hn, hpow⟩ := ψ.finite_order
    exact ⟨n, hn, fun I hI hcop ↦ by rw [← star_pow, hpow I hI hcop, star_one]⟩

/-- The coefficient `a_n = ∑_{N 𝔞 = n} ψ(𝔞)` of the Dirichlet series. -/
def coeffSeq (ψ : FiniteOrderHeckeCharacter K) (n : ℕ) : ℂ :=
  ∑ᶠ I ∈ {I : Ideal (𝓞 K) | Ideal.absNorm I = n}, ψ.coeff I

/-- The Hecke L-series `∑_𝔞 ψ(𝔞) N𝔞^{-s} = ∑_n a_n n^{-s}`, absolutely convergent for `re s > 1`. -/
def dirichletSeries (ψ : FiniteOrderHeckeCharacter K) (s : ℂ) : ℂ :=
  LSeries ψ.coeffSeq s

/-- `L` is the Hecke L-function of `ψ`: it equals the L-series for `re s > 1` and is complex
differentiable at every `s ≠ 1`, and at `s = 1` too unless `ψ` is principal. -/
def IsLFunction (ψ : FiniteOrderHeckeCharacter K) (L : ℂ → ℂ) : Prop :=
  (∀ s : ℂ, 1 < s.re → L s = ψ.dirichletSeries s) ∧
  (∀ s : ℂ, s ≠ 1 → DifferentiableAt ℂ L s) ∧
  (¬ψ.IsPrincipal → DifferentiableAt ℂ L 1)

/-- The Hecke L-function `L(s, ψ)`: the analytic continuation of the L-series. -/
noncomputable def LFunction (ψ : FiniteOrderHeckeCharacter K) : ℂ → ℂ :=
  Classical.epsilon (fun L : ℂ → ℂ ↦ ψ.IsLFunction L)

end FiniteOrderHeckeCharacter

open FiniteOrderHeckeCharacter

/-- No zero in `re s > 1/2`: for every real quadratic field `K` and every finite-order Hecke
character `ψ` of `K` with parallel signs, `L(s, ψ) ≠ 0` when `re s > 1/2`, the pole `s = 1` of the
trivial character excepted. -/
def HeckeLNonvanishingRightOfHalf : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K], IsRealQuadraticField K →
    ∀ ψ : FiniteOrderHeckeCharacter K, ψ.HasParallelInfinityType →
      ∀ s : ℂ, 1 / 2 < s.re → (¬ψ.IsPrincipal ∨ s ≠ 1) → ψ.LFunction s ≠ 0

/-- The generalized Riemann hypothesis for these L-functions: every zero in the open critical strip
has real part `1/2`. -/
def HeckeLZerosOnCriticalLine : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K], IsRealQuadraticField K →
    ∀ ψ : FiniteOrderHeckeCharacter K, ψ.HasParallelInfinityType →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → ψ.LFunction s = 0 → s.re = 1 / 2

/-- Both forms together. -/
def RealQuadraticGRH : Prop :=
  HeckeLNonvanishingRightOfHalf.{u} ∧ HeckeLZerosOnCriticalLine.{u}

end RealQuadraticHecke
