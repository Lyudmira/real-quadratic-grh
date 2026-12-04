import K.Data.RelDataExist
import K.Host.RelCompositum

/-! Fixed-field data for the relative frame construction. These conditions concern
only the fixed extension L/K and its half-codifferent, not the varying tower.

The first frame contains 1 and the fixed reserve (the conjugate of the old selector
to a fixed power, divided by the relative different generator). The second frame
has a coprime scalar. See CHECKPOINT §5b for the trace-dual construction.
-/

noncomputable section

open NumberField IntermediateField ComplexConjugate

namespace RealQuadraticHecke.Host

/-- A uniform constant for the cyclotomic Gram scalar, in terms of the fixed
parameters. The deliberately loose exponent is sufficient for the `N^18` bound. -/
def cycloFrameBound (d N₀ : ℕ) : ℕ := 4 * (d * N₀ ^ 2 + 2) ^ 2

/-- A pair of partial frames of the fixed field. `L` is an actual number field
inside `ℂ`; `hK` is its inclusion of the imaginary quadratic base. The Gram
identity is taken on embeddings over that base. All integrality tests are in L.
The constants can be chosen before building `KParams`. -/
structure FixedRelativeFrames (d : ℕ) [Fact (d % 4 = 3)] [Fact d.Prime] (L : IntermediateField ℚ ℂ)
    (hK : QuadField d ≤ L) (γ : 𝓞 L) (M : ℕ) where
  Q : ℕ
  R : ℕ
  one_lt_Q : 1 < Q
  coprime : Q.Coprime R
  I : Type
  J : Type
  [finiteI : Fintype I]
  [finiteJ : Fintype J]
  u : I → L
  v : J → L
  /-- A power of the fixed selector clears all denominators on its unselected half. -/
  clearPower : ℕ
  integral_u : ∀ i, IsIntegral ℤ ((γ : L) * u i)
  integral_v : ∀ i, IsIntegral ℤ ((γ : L) * v i)
  clear_u : ∀ i, IsIntegral ℤ ((inclusion hK (QuadField.c₀ d : QuadField d)) ^ clearPower * u i)
  clear_v : ∀ i, IsIntegral ℤ ((inclusion hK (QuadField.c₀ d : QuadField d)) ^ clearPower * v i)
  gram_u : ∀ φ ψ : L →+* ℂ,
    (∀ x : QuadField d, φ (inclusion hK x) = (x : ℂ)) →
    (∀ x : QuadField d, ψ (inclusion hK x) = (x : ℂ)) →
    ∑ i, φ (u i) * conj (ψ (u i)) = if φ = ψ then (Q : ℂ) else 0
  gram_v : ∀ φ ψ : L →+* ℂ,
    (∀ x : QuadField d, φ (inclusion hK x) = (x : ℂ)) →
    (∀ x : QuadField d, ψ (inclusion hK x) = (x : ℂ)) →
    ∑ i, φ (v i) * conj (ψ (v i)) = if φ = ψ then (R : ℂ) else 0
  one_mem : ∃ i, u i = 1
  reserve_mem : ∃ i, u i = inclusion hK ((star (QuadField.c₀ d) : 𝓞 (QuadField d)) : QuadField d) ^ M / (γ : L)
  sizeBound : ℕ
  card_le : Q * Fintype.card I ≤ sizeBound
  norm_le : ∀ i (φ : L →+* ℂ), ‖φ (u i)‖ ≤ sizeBound

attribute [instance] FixedRelativeFrames.finiteI FixedRelativeFrames.finiteJ

/-- Enough room for the four scalar coefficients and the repeated vacuum frame. -/
def FixedRelativeFrames.constant {d : ℕ} [Fact (d % 4 = 3)] [Fact d.Prime] {L : IntermediateField ℚ ℂ}
    {hK : QuadField d ≤ L} {γ : 𝓞 L} {M : ℕ} (F : FixedRelativeFrames d L hK γ M) (N₀ : ℕ) : ℕ :=
  F.sizeBound + F.Q * F.R + (F.Q + F.R) * (2 * cycloFrameBound d N₀ + 1)

end RealQuadraticHecke.Host
