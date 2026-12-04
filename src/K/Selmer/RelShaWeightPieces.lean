import K.Selmer.RelShaInterface
import K.Selmer.RelShaEquivariant
import K.Selmer.RelShaStickelberger

/-! The three remaining positive-weight arithmetic obligations. These are
propositions, not imported facts. They are deliberately independent of the
proof drafts for the finite-layer comparison and the Kummer congruence.
The hypotheses on E and e of the eventual theorem are in force when proving
each obligation. In particular E contains a primitive 5040th root and e ≥ 1.
-/

noncomputable section
open NumberField IsDiscreteValuationRing
open scoped BigOperators

namespace RealQuadraticHecke.RelSha

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The finite places above a rational prime, with no choice of a layer. -/
def weightPlaces (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] :
    Finset (FinPlace F) := by
  classical
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  letI : Fintype (placesDividing F p) := (finite_natCast_mem (K := F) p).fintype
  exact (Finset.univ : Finset (placesDividing F p)).map ⟨Subtype.val, Subtype.val_injective⟩

@[simp] theorem mem_weightPlaces (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] (v : FinPlace F) :
    v ∈ weightPlaces F p ↔ v ∈ placesDividing F p := by
  classical
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  letI : Fintype (placesDividing F p) := (finite_natCast_mem (K := F) p).fintype
  unfold weightPlaces
  constructor
  · intro hv
    obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hv
    rw [← hx]
    exact x.property
  · intro hv
    exact Finset.mem_map.mpr ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩

variable (E : Type) [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]
variable (e : ℕ)

/-- Use the actual quadratic Galois group of E over its maximal real subfield. -/
abbrev weightQuadCommGroup : CommGroup Gal(E/Ep E) :=
  { (inferInstance : Group Gal(E/Ep E)) with
    mul_comm := by
      intro x y
      rcases gal_eq_one_or_complexConj E x with rfl | rfl <;>
        rcases gal_eq_one_or_complexConj E y with rfl | rfl <;> simp }

/-- Signed integer value of the twice-smoothed, dual quadratic Stickelberger
element at s = -e. The unique character has parity (-1)^(e+1). In this
fixed value only the places above 2 are removed, NOT the places above the
coefficient prime. An absolute value is taken only after evaluation. -/
def QuadraticWeightValue (v w : FinPlace (Ep E)) (a : ℤ) : Prop :=
  letI : CommGroup Gal(E/Ep E) := weightQuadCommGroup E
  letI : Fintype Gal(E/Ep E) := Fintype.ofFinite _
  ∃ θ : MonoidAlgebra ℤ Gal(E/Ep E),
    IsDualStickelberger (Ep E) E _ (MulEquiv.refl _) (weightPlaces (Ep E) 2)
      {v, w} (e + 1) θ ∧
    ∃ χ : Gal(E/Ep E) →* ℂˣ,
      (χ (IsCMField.complexConj E) : ℂ) = (-1) ^ (e + 1) ∧
      (a : ℂ) = ∑ g, (θ.coeff g : ℂ) * (χ g : ℂ)

/-- Piece 1 (fixed quadratic values). Choose one place over each of 3, 5, 7
and take the three unordered pairs, indexed by Fin 3. Every coefficient
prime avoids at least one pair. E contains i, so E/E⁺ is unramified off 2
(use `mem_GE_of_cycCharMod_four_eq_one` and the inertia cyclotomic formula,
or its proof in `RelShaLayerGalois`). E⁺ has degree > 1 from the primitive
5040th root. Use `RelShaQuadValue.exists_smoothedStickelberger_value`
(Deligne–Ribet and the quadratic functional equation); take the character
that is 1 at the identity and (-1)^(e+1) at conjugation. Its integral
evaluation is nonzero. For d = [E:Q], k = e+1 and Δ = |disc E|,
the explicit bound there implies Δ^k (e+2)^(dk) 2^(12dk): the product of
norms over 2 is ≤ 2^[E⁺:Q] by the sum of ramification times residue
degrees, the number of those places is ≤ [E⁺:Q], and each smoothing norm
is ≤ 7^[E⁺:Q]. The coarse power of 2 absorbs the constants 3, 4 and 7.
No logarithmic estimate or coefficient-ring transfer belongs here. -/
def WeightQuadraticPiece : Prop :=
  ∃ (v w : Fin 3 → FinPlace (Ep E)) (a : Fin 3 → ℤ),
    (∀ i, v i ∉ weightPlaces (Ep E) 2 ∧ w i ∉ weightPlaces (Ep E) 2 ∧
      Nat.Coprime (v i).q (w i).q ∧ a i ≠ 0 ∧
      QuadraticWeightValue E e (v i) (w i) (a i) ∧
      ((a i).natAbs : ℝ) ≤ |(discr E : ℝ)| ^ (e + 1) *
        ((e + 2 : ℕ) : ℝ) ^ (Module.finrank ℚ E * (e + 1)) *
        (2 : ℝ) ^ (12 * (Module.finrank ℚ E * (e + 1)))) ∧
    ∀ (l : ℕ) [ThePrime l], ∃ i : Fin 3,
      v i ∉ weightPlaces (Ep E) l ∧ w i ∉ weightPlaces (Ep E) l

/-- Piece 2 (finite-layer specialization). For ANY layer depth M and ANY
dual s=0 Stickelberger element at S = S₂ ∪ S_l, the finite contragredient
character has the stated evaluation modulo l^M. It is the inverse of
`shaOddChar`, i.e. cyc^e times the quadratic sign^(e+1). In particular it
has value -1 at complex conjugation, including at 2. Use
`RelShaWeightCongruence` and `RelShaSmoothedSpecialization` with
`Imported.deligne_ribet_kummer`: lift the finite character as a test
function, not as a characteristic-zero multiplicative character. The
second smoothing uses the same two places at both weights, and the ideal
test at weight e+1 is the quadratic parity character. Identify the
truncated quadratic partial zeta values by `partialZeta_proj` and
continuation uniqueness (`RelShaLSeries`, `RelShaQuadValue`). The extra
Euler factors are 1 - χ(Frob_v) q_v^e for v | l outside S₂, hence units
because e ≥ 1; when l = 2 there are no additional factors. The sign of a
can likewise be absorbed into the unit. The coefficient sum is the
specialization of `toMinus ... θ` (no further involution of θ). This
formulation needs no integral Selmer module or finite-layer generator. -/
def WeightCongruencePiece : Prop :=
  ∀ (v w : FinPlace (Ep E)) (a : ℤ),
    v ∉ weightPlaces (Ep E) 2 → w ∉ weightPlaces (Ep E) 2 →
    Nat.Coprime v.q w.q → a ≠ 0 → QuadraticWeightValue E e v w a →
    ∀ (l : ℕ) [ThePrime l],
      v ∉ weightPlaces (Ep E) l → w ∉ weightPlaces (Ep E) l →
      ∀ (M : ℕ) (G : Type) [CommGroup G] [Fintype G]
        (j : G ≃* Gal(LM E l M/Ep E))
        (ψ : G →* (QuotSpan ((l : ℤ_[l]) ^ M))ˣ),
        (∀ σ : Gal(Ω/Ep E), ψ (resG (Ep E) (LM E l M) G j σ) =
          ((Units.map (Ideal.Quotient.mk _).toMonoidHom)
            (twistChar E l ℤ_[l] e σ))⁻¹) →
        ∀ θ : MonoidAlgebra ℤ G,
          IsDualStickelberger (Ep E) (LM E l M) G j
            (weightPlaces (Ep E) 2 ∪ weightPlaces (Ep E) l) {v, w} 1 θ →
          ∃ u : ℤ_[l]ˣ,
            (∑ g : G, (θ.coeff g : QuotSpan ((l : ℤ_[l]) ^ M)) *
              (ψ g : QuotSpan ((l : ℤ_[l]) ^ M))) =
              Ideal.Quotient.mk _ ((u : ℤ_[l]) * (a.natAbs : ℤ_[l]))

/-- Piece 3 (the integral eigenvector comparison), conditional on piece 2.
Use `RelShaLayerGalois`, `RelShaUniformLayer`, `RelShaRayEigen`,
`RelShaModuleAction`, `RelShaSelmerFinite`, `RelShaEigenComparison`, and
`RelShaCyclicFitting`. Take S on E to be the places over 2 or l, so the
simultaneous local-splitting lemma applies to precisely the pullback of
S₂ ∪ S_l. Choose M ≥ n with l^M having strictly greater valuation than
the nonzero integer |a|, increasing it to achieve uniform splitting.
Both T places are away from S and of different residue characteristics;
`fieldOneAt_torsion_eq_one` supplies the T-torsion-free hypothesis of
`Imported.kurihara_integral_selmer_fitting`. The additive ray dual map
followed by the equivariant injection into the integral Selmer module
has eigencharacter inverse to the cocycle character. Project to the
integral sign quotient (kernel killed by four on the ORIGINAL raw
module), then use its image in the integral cyclic kernel for a lift t
of ψ(γ) modulo l^M, with γ and c the two generators. Apply the existing
cyclic kernel/cardinality and Fitting bounds, using piece 2 for the
specialized generator. The image is a quotient of the raw l^n-torsion
module; the additive kernel is a Z_l-submodule since every scalar
reduces to an integer modulo l^n. Cardinal comparison gives the quotient
length bound. Do not reduce the integral torsion at the original depth
or assume exactness of sign/cyclic coinvariants. The remaining kernel
length (including the dyadic class number/local-unit loss) is handled
by the assembly, not by this piece. Only odd l: the Kurihara input is
imported for odd primes only (at 2 it rests on a preprint). -/
def WeightComparisonPiece : Prop :=
  WeightCongruencePiece E e →
  ∀ (v w : FinPlace (Ep E)) (a : ℤ),
    v ∉ weightPlaces (Ep E) 2 → w ∉ weightPlaces (Ep E) 2 →
    Nat.Coprime v.q w.q → a ≠ 0 → QuadraticWeightValue E e v w a →
    ∀ (l : ℕ) [ThePrime l], l ≠ 2 →
      v ∉ weightPlaces (Ep E) l → w ∉ weightPlaces (Ep E) l →
      ∀ n : ℕ,
        ∃ Z : Submodule ℤ_[l] (Gal(Ω/E) → Unit → QuotSpan ((l : ℤ_[l]) ^ n)),
          Z ≤ shaOdd l E ℤ_[l] e n ∧
          (∀ z ∈ Z, (4 : ℕ) • z = 0) ∧
          relLength (shaOdd l E ℤ_[l] e n) Z ≤ addVal ℤ_[l] (a.natAbs : ℤ_[l])

/-- Piece 4 (the prime 2). A single nonzero integer bounds the length of
the raw odd cocycle module at the prime 2, for every depth, with half of
the weight budget. Only published results may be imported for it. -/
def WeightDyadicPiece : Prop :=
  letI : ThePrime 2 := @ThePrime.mk 2 ⟨Nat.prime_two⟩
  ∃ A₂ : ℕ, A₂ ≠ 0 ∧ Real.log (A₂ : ℝ) ≤ weightBudget E e / 2 ∧
    ∀ n : ℕ, Module.length ℤ_[2] (shaOdd 2 E ℤ_[2] e n) ≤ addVal ℤ_[2] (A₂ : ℤ_[2])

end RealQuadraticHecke.RelSha
