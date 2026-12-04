import K.ClassField.Artin

/-!
# Analytic input for prime ideal windows

Thorner--Zaman, *A unified and improved Chebotarev density theorem*, Algebra &
Number Theory 13 (2019), 1039--1068, DOI 10.2140/ant.2019.13.1039.
-/

noncomputable section

open NumberField
open scoped Classical

namespace RealQuadraticHecke.Imported

variable (K : Type*) [Field K] [NumberField K]

/-- The prime ideal powers occurring in the Chebyshev function up to `X`.
We index by the underlying nonzero prime ideal and its positive exponent. -/
def primePowerSet (X : ℝ) : Set (Ideal (𝓞 K) × ℕ) :=
  {a | a.1.IsPrime ∧ a.1 ≠ ⊥ ∧ 0 < a.2 ∧ (a.1.absNorm : ℝ) ^ a.2 ≤ X}

/-- The weighted Chebyshev function, in the notation of Thorner--Zaman (2-2),
(2-3). The coefficient `w P j` is their `1_C(P^j)`. -/
def weightedPrimePsi (w : Ideal (𝓞 K) → ℕ → ℝ) (X : ℝ) : ℝ :=
  ∑ᶠ a ∈ primePowerSet K X, w a.1 a.2 * Real.log a.1.absNorm

/-- The prime-ideal (rather than prime-power) sum `θ_C(x)` of §2A. -/
def primeIdealSet (X : ℝ) : Set (Ideal (𝓞 K)) :=
  {P | P.IsPrime ∧ P ≠ ⊥ ∧ (P.absNorm : ℝ) ≤ X}

def weightedPrimeTheta (w : Ideal (𝓞 K) → ℕ → ℝ) (X : ℝ) : ℝ :=
  ∑ᶠ P ∈ primeIdealSet K X, w P 1 * Real.log P.absNorm

/-- An upper bound for the analytic conductor scale (3-1) of an abelian extension
whose Artin map has finite modulus `m`. The extra factor 2 ensures a positive
logarithm even for the trivial extension of ℚ. -/
def primeWindowScale (m : Ideal (𝓞 K)) : ℝ :=
  2 * (discr K).natAbs * (Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K * m.absNorm

/-- **Thorner--Zaman (2019), proof of Theorem 5.1, p. 1057**, the displayed
relative-error formula for the unsmoothed `ψ_C(x)` immediately before (5-3),
together with its main-term bound (4-12). In an abelian extension the conjugacy
class is a singleton. Equations (2-2)--(2-4) give the prime-power weights: they
lie in `[0,1]` and equal the indicated Artin-symbol indicator at unramified primes.

Here we retain only those properties of the weights, and only the value
`s = χ₁(C)` of the real exceptional character (zero if absent). The exponent
`β` and `s` are fixed for the extension and class, independently of `X`.
The analytic scale `Q = D_K maxχ N(fχ) n_K^n_K` in (3-1) is bounded above by
`primeWindowScale K D.𝔪`: all the Hecke characters obtained from an Artin map
modulo `D.𝔪` have primitive conductor dividing that modulus. Replacing `Q` by
this upper bound restricts the range and enlarges the error bound. The constants
and the threshold exponent absorb the absolute implied constants in the paper.
The additional main-term inequality is precisely (4-12). The comparison with
`θ_C(x)` is the estimate at the end of the proof of Lemma 2.1, p. 1046;
its implied constant times `n_K` is absorbed into `C` for the fixed field. -/
axiom thorner_zaman_psi (K : Type*) [Field K] [NumberField K] [IsTotallyComplex K] :
    ∃ A c C b : ℝ, 0 < A ∧ 0 < c ∧ 0 < C ∧ 0 < b ∧
      ∀ (E : Type) [Field E] [NumberField E] [Algebra K E] [IsGalois K E]
        (_hab : ∀ σ τ : E ≃ₐ[K] E, σ * τ = τ * σ)
        (D : ClassField.ArtinData K E) (σ : E ≃ₐ[K] E),
        ∃ (w : Ideal (𝓞 K) → ℕ → ℝ) (s β : ℝ),
          (s = -1 ∨ s = 0 ∨ s = 1) ∧ 1 / 2 < β ∧ β < 1 ∧
          (∀ P j, 0 ≤ w P j ∧ w P j ≤ 1) ∧
          (∀ P : Ideal (𝓞 K), P.IsPrime → P ≠ ⊥ → IsCoprime P D.𝔪 →
            ∀ j : ℕ, 0 < j → w P j = if D.Art P ^ j = σ then 1 else 0) ∧
          (∀ X : ℝ, 2 ≤ X → |weightedPrimeTheta K w X - weightedPrimePsi K w X| ≤
            C * Real.sqrt X) ∧
          ∀ X : ℝ, primeWindowScale K D.𝔪 ^ A ≤ X → 2 ≤ X →
            let g := X - s * X ^ β / β
            b * X ^ (3 / 4 : ℝ) ≤ g ∧
            |(Nat.card (E ≃ₐ[K] E) : ℝ) * weightedPrimePsi K w X - g| ≤
              C * g * (Real.exp (-(c * Real.log X / Real.log (primeWindowScale K D.𝔪))) +
                Real.exp (-Real.sqrt (c * Real.log X / Module.finrank ℚ K)))

/-- The ray class degree bound of Weiss (1983), Lemma 1.16, in the form explicitly
used by Thorner--Zaman (2019), proof of Lemma 2.4, p. 1050:
`[E:K] ≤ [E':K] ≪ D_K Q e^{O(n_K)}`, where `E'` is the ray class field of a
modulus of norm `Q` containing `E`. For fixed `K` we absorb its discriminant and
degree into the constant, and use the given Artin modulus as the upper bound.
Equivalently this follows from the usual exact sequence of ray class groups.
-/
axiom weiss_ray_class_degree (K : Type*) [Field K] [NumberField K] :
    ∃ B : ℝ, 0 < B ∧ ∀ (E : Type) [Field E] [NumberField E] [Algebra K E]
      [IsGalois K E] (_hab : ∀ σ τ : E ≃ₐ[K] E, σ * τ = τ * σ)
      (D : ClassField.ArtinData K E),
        (Nat.card (E ≃ₐ[K] E) : ℝ) ≤ B * D.𝔪.absNorm

end RealQuadraticHecke.Imported
