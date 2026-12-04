import Lib.ClassField.Places.SelmerDefs
import Lib.General.Algebra.FittingDuality

/-!
# Objects for the relative odd Tate–Shafarevich bound

Standard objects of algebraic number theory, defined from Mathlib and `src/Lib`, in terms of which
the published inputs of `K/Imported.lean` §6b are stated:

* for a finite Galois extension `H/F` of number fields embedded in `Ω`, with Galois group
  identified with an abstract finite commutative group `G` (`e : G ≃* Gal(H/F)`): the restriction
  `Gal(Ω/F) → G`, Frobenius elements at the chosen places of `Ω` (`placeOver`), the value
  `χ(𝔭)` of a character at a prime (`0` when `χ` is ramified at `𝔭`, Artin's convention), its
  multiplicative extension to ideals, the Artin symbol of an ideal, the imprimitive Artin
  `L`-series `L_S(χ, s)` and the partial zeta functions `ζ_𝔣(σ, s)`, as Dirichlet series over
  the ideals of `𝓞 F` (their values at `s ≤ 0` are those of the continuation, whose existence is
  part of the published statements);
* the wild inertia group at a place of `Ω`;
* the cocycle data of Dasgupta–Kakde–Silliman–Wang, Theorem 4.16 (`RWTuple`), the minus quotient
  `ℤ_p[G]⁻ = ℤ_p[G]/(1 + c)` of the group ring and the relations of a presentation.
-/

noncomputable section

open NumberField IsDedekindDomain

namespace RealQuadraticHecke

namespace RelSha

section Galois

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  [Algebra F Ω] [Algebra H Ω] [IsScalarTower F H Ω] [Normal F H]
  (G : Type) [CommGroup G] (e : G ≃* Gal(H/F))

/-- The restriction `Gal(Ω/F) → G`, `G ≅ Gal(H/F)` through `e`. -/
def resG : Gal(Ω/F) →* G := e.symm.toMonoidHom.comp (AlgEquiv.restrictNormalHom H)

/-- A chosen arithmetic Frobenius at the chosen place `placeOver v` of `Ω` above the finite place
`v` of `F`: an element of `Gal(Ω/F)` stabilising `placeOver v` and acting on its residue field
as `x ↦ x ^ N v`. -/
def frobAt (v : FinPlace F) : Gal(Ω/F) :=
  Classical.epsilon fun σ : Gal(Ω/F) ↦ IsFrob (placeOver v) v.q σ

/-- The character `χ` of `G = Gal(H/F)` is unramified at `v`: it is trivial on the image of the
inertia group of the chosen place of `Ω` above `v`. -/
def CharUnramifiedAt (χ : G →* ℂˣ) (v : FinPlace F) : Prop :=
  ∀ σ ∈ inertiaGroup Gal(Ω/F) (placeOver v), χ (resG F H G e σ) = 1

open Classical in
/-- Artin's convention: `χ(v) = χ(Frob_v)` if `χ` is unramified at `v`, and `0` otherwise. -/
def charAt (χ : G →* ℂˣ) (v : FinPlace F) : ℂ :=
  if CharUnramifiedAt F H G e χ v then (χ (resG F H G e (frobAt F v)) : ℂ) else 0

open Classical in
/-- `charAt` on the ideals that are nonzero primes not in `S`, and `0` on all other ideals. -/
def charAtIdeal (χ : G →* ℂˣ) (S : Set (FinPlace F)) (P : Ideal (𝓞 F)) : ℂ :=
  if h : P.IsPrime ∧ P ≠ ⊥ then
    (if (⟨P, h.1, h.2⟩ : FinPlace F) ∈ S then 0 else charAt F H G e χ ⟨P, h.1, h.2⟩)
  else 0

open Classical in
/-- The completely multiplicative extension `𝔞 ↦ ∏_{𝔭 ∣ 𝔞} χ(𝔭)^{v_𝔭(𝔞)}` of `χ` to the ideals of
`𝓞 F`, with the primes of `S` removed (value `0` on the `𝔞` divisible by a prime of `S`, and on
the zero ideal). -/
def charIdeal (χ : G →* ℂˣ) (S : Set (FinPlace F)) (𝔞 : Ideal (𝓞 F)) : ℂ :=
  if 𝔞 = ⊥ then 0 else
    ((UniqueFactorizationMonoid.normalizedFactors 𝔞).map (charAtIdeal F H G e χ S)).prod

/-- The imprimitive Artin `L`-series `L_S(χ, s) = ∏_{𝔭 ∉ S} (1 - χ(𝔭) N𝔭^{-s})^{-1}
= ∑_𝔞 χ(𝔞) N𝔞^{-s}`, the sum over the nonzero ideals of `𝓞 F` prime to `S` (for `re s > 1`). -/
def artinL (χ : G →* ℂˣ) (S : Set (FinPlace F)) (s : ℂ) : ℂ :=
  ∑' 𝔞 : Ideal (𝓞 F), charIdeal F H G e χ S 𝔞 * ((Ideal.absNorm 𝔞 : ℕ) : ℂ) ^ (-s)

open Classical in
/-- The Frobenius of a nonzero prime ideal (and `1` on other ideals), in `G`. -/
def frobIdeal (P : Ideal (𝓞 F)) : G :=
  if h : P.IsPrime ∧ P ≠ ⊥ then resG F H G e (frobAt F ⟨P, h.1, h.2⟩) else 1

/-- The Artin symbol `σ_𝔞 = ∏_{𝔭 ∣ 𝔞} Frob_𝔭^{v_𝔭(𝔞)} ∈ G` of an ideal `𝔞` of `𝓞 F` (meaningful
for `𝔞` prime to the ramified primes). -/
def artinSymbol (𝔞 : Ideal (𝓞 F)) : G :=
  ((UniqueFactorizationMonoid.normalizedFactors 𝔞).map (frobIdeal F H G e)).prod

/-- The ideal `𝔞` of `𝓞 F` is nonzero and prime to every place in `S`. -/
def IdealPrimeTo (S : Set (FinPlace F)) (𝔞 : Ideal (𝓞 F)) : Prop :=
  𝔞 ≠ ⊥ ∧ ∀ v ∈ S, ¬ 𝔞 ≤ v.asIdeal

open Classical in
/-- The partial zeta function `ζ_𝔣(σ, s) = ∑_{𝔞 prime to 𝔣, σ_𝔞 = σ} N𝔞^{-s}` of
Banaszak–Popescu §2: the sum over the nonzero ideals of `𝓞 F` prime to the primes of `S` (the
support of `𝔣`) with Artin symbol `σ`, for `re s > 1`. -/
def partialZeta (S : Set (FinPlace F)) (σ : G) (s : ℂ) : ℂ :=
  ∑' 𝔞 : Ideal (𝓞 F),
    if IdealPrimeTo F S 𝔞 ∧ artinSymbol F H G e 𝔞 = σ then ((Ideal.absNorm 𝔞 : ℕ) : ℂ) ^ (-s)
    else 0

/-- The finite place `v` of `F` is unramified in `H`: the inertia group of every place of `Ω` above
`v` acts trivially on `H`. -/
def IsUnramifiedIn (v : FinPlace F) : Prop :=
  ∀ A : ClosurePlace, IsPlaceOver A v → ∀ σ ∈ inertiaGroup Gal(Ω/F) A,
    AlgEquiv.restrictNormalHom H σ = 1

end Galois

/-- The wild inertia group at the place `A` of `Ω`: the elements `σ` of the inertia group with
`σ x / x ≡ 1` modulo the maximal ideal of `A` for every `x ∈ Ω^×`. -/
def wildInertiaGroup (Γ : Type*) [Group Γ] [MulSemiringAction Γ Ω] (A : ClosurePlace) : Set Γ :=
  {σ | σ ∈ inertiaGroup Γ A ∧ ∀ x : Ω, x ≠ 0 → A.valuation (σ • x / x - 1) < 1}

section Tuples

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  [Algebra F Ω] [Algebra H Ω] [IsScalarTower F H Ω] [Normal F H]
  (G : Type) [CommGroup G] (e : G ≃* Gal(H/F))

/-- `σ` lies in the decomposition group at the place `v` of `F` (for the chosen places): for a
finite place, the stabiliser of the place `Av v` of `Ω`; for an infinite place, `σ = 1` or `σ` is
the complex conjugation of the embedding `jv v` of `Ω` into `ℂ`. -/
def InDecomp (Av : FinPlace F → ClosurePlace) (jv : InfinitePlace F → (Ω →+* ℂ)) :
    FinPlace F ⊕ InfinitePlace F → Gal(Ω/F) → Prop
  | .inl v, σ => σ ∈ decompGroup Gal(Ω/F) (Av v)
  | .inr w, σ => σ = 1 ∨ ∀ y, jv w (σ y) = starRingEnd ℂ (jv w y)

/-- The data of Dasgupta–Kakde–Silliman–Wang, *The Brumer–Stark conjecture over ℤ*, Theorem 4.16,
for the sets `S` (places of `F`) and `T` (finite part `Tf`), the place `v₀ ∈ S`, the chosen places
`Av`, `jv` above the places of `F`, and the `G`-module `A`: a continuous (locally constant)
`1`-cocycle `κ : G_F → A` (`G_F = Gal(Ω/F)` acting on `A` through `G`) and elements `x_v ∈ A`
(`v ∈ S ∖ {v₀}`; `x` is `0` elsewhere) with
1. `κ(σ) = (σ - 1) x_v` for `σ` in the decomposition group at `v ∈ S ∖ {v₀}`;
2. `κ` vanishes on the decomposition group at `v₀`;
3. `κ|_{G_H}` vanishes on the wild inertia groups at the places above the finite places of `T`
   (`κ` is tamely ramified there);
4. `κ|_{G_H}` vanishes on the inertia groups at the places above the finite places outside
   `S ∪ T` (`κ` is unramified there). -/
structure RWTuple (S : Set (FinPlace F ⊕ InfinitePlace F)) (Tf : Set (FinPlace F))
    (v₀ : FinPlace F ⊕ InfinitePlace F) (Av : FinPlace F → ClosurePlace)
    (jv : InfinitePlace F → (Ω →+* ℂ)) (A : Type) [AddCommGroup A] [DistribMulAction G A] where
  /-- The cocycle. -/
  κ : Gal(Ω/F) → A
  /-- The elements `x_v`. -/
  x : FinPlace F ⊕ InfinitePlace F → A
  isLocallyConstant : IsLocallyConstant κ
  cocycle : ∀ g h, κ (g * h) = κ g + resG F H G e g • κ h
  x_eq_zero : ∀ v, (v ∉ S ∨ v = v₀) → x v = 0
  at_S : ∀ v ∈ S, v ≠ v₀ → ∀ σ, InDecomp F Av jv v σ → κ σ = resG F H G e σ • x v - x v
  at_v₀ : ∀ σ, InDecomp F Av jv v₀ σ → κ σ = 0
  tame : ∀ v ∈ Tf, ∀ A' : ClosurePlace, IsPlaceOver A' v →
    ∀ σ ∈ wildInertiaGroup Gal(Ω/F) A', AlgEquiv.restrictNormalHom H σ = 1 → κ σ = 0
  unram : ∀ v : FinPlace F, Sum.inl v ∉ S → v ∉ Tf → ∀ A' : ClosurePlace, IsPlaceOver A' v →
    ∀ σ ∈ inertiaGroup Gal(Ω/F) A', AlgEquiv.restrictNormalHom H σ = 1 → κ σ = 0

end Tuples

section GroupRing

variable (G : Type) [CommGroup G] (M : Type) [AddCommGroup M] [Module (MonoidAlgebra ℤ G) M]
  (A : Type) [AddCommGroup A] [DistribMulAction G A]

/-- The `G`-equivariant additive maps `M → A`, `M` a `ℤ[G]`-module and `A` a `G`-module. -/
def GHom := {f : M →+ A // ∀ (g : G) (m : M), f (MonoidAlgebra.of ℤ G g • m) = g • f m}

variable (p : ℕ) [Fact p.Prime] (c : G)

/-- The minus quotient `ℤ_p[G]⁻ = ℤ_p[G] / (1 + c)` of the group ring. -/
abbrev minusRing := MonoidAlgebra ℤ_[p] G ⧸ Ideal.span {MonoidAlgebra.of ℤ_[p] G c + 1}

/-- The ring map `ℤ[G] → ℤ_p[G]⁻`. -/
def toMinus : MonoidAlgebra ℤ G →+* minusRing G p c :=
  (Ideal.Quotient.mk _).comp (MonoidAlgebra.mapRingHom G (Int.castRingHom ℤ_[p]))

/-- For a family `m : ι → M` of generators of the `ℤ[G]`-module `M`, the submodule of
`(ℤ_p[G]⁻)^ι` spanned by the images of the `ℤ[G]`-relations `r` (`∑ r_i m_i = 0`) among them:
the module of relations of the presentation `(ℤ_p[G]⁻)^ι → ℤ_p[G]⁻ ⊗_{ℤ[G]} M`, `e_i ↦ 1 ⊗ m_i`
(tensor products are right exact). -/
def minusRelations {ι : Type} (m : ι → M) : Submodule (minusRing G p c) (ι → minusRing G p c) :=
  Submodule.span _
    ((fun r : ι → MonoidAlgebra ℤ G ↦ fun i ↦ toMinus G p c (r i)) ''
      {r | ∑ᶠ i, r i • m i = 0})

end GroupRing

end RelSha

end RealQuadraticHecke
