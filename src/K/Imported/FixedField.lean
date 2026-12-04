import K.Imported
import K.Host.RelCyclo

/-! Literature inputs for the fixed field; kept separate from the old analytic route. -/

noncomputable section

open NumberField

universe u

namespace RealQuadraticHecke.Imported

/-- Takagi's ray class field, including reciprocity at the real places. See T. Takagi,
*Über eine Theorie des relativ Abel'schen Zahlkörpers*, J. Coll. Sci. Imp. Univ. Tokyo
41 (1920), 1–133; J. S. Milne, *Class Field Theory*, v4.03, Ch. V, Thm. 3.6,
Prop. 5.2, Thm. 5.3, Summary 5.10 and Ex. 8.2. Real places not in the modulus
remain real. For an element congruent to 1 modulo the finite conductor, negative
at exactly one of the real places of the modulus, the principal idele has trivial
global Artin symbol. The finite places off the modulus contribute the ideal Artin
symbol, those on the modulus contribute 1, and the sole negative real place
contributes complex conjugation (its own inverse). This gives the last clause.
The finite clauses are the same integral-ideal encoding as `takagi_ray_class_field`. -/
axiom takagi_ray_class_field_real
    (K : Type u) [Field K] [NumberField K] (𝔪 : Ideal (𝓞 K)) (h𝔪 : 𝔪 ≠ ⊥)
    (S : Set (InfinitePlace K)) (hS : ∀ v ∈ S, v.IsReal) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : IsGalois K L)
      (Art : Ideal (𝓞 K) → (L ≃ₐ[K] L)),
      (∀ σ τ : L ≃ₐ[K] L, σ * τ = τ * σ) ∧
      (∀ P : Ideal (𝓞 K), P.IsPrime → P ≠ ⊥ → IsCoprime P 𝔪 →
        Algebra.IsUnramifiedIn (𝓞 L) P) ∧
      (∀ P : Ideal (𝓞 K), P.IsPrime → P ≠ ⊥ → IsCoprime P 𝔪 →
        ∀ Q : Ideal (𝓞 L), Q.IsPrime → Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) Q = P →
          ∀ x : 𝓞 L, Art P • x - x ^ Ideal.absNorm P ∈ Q) ∧
      (∀ I J : Ideal (𝓞 K), I ≠ ⊥ → J ≠ ⊥ → IsCoprime I 𝔪 → IsCoprime J 𝔪 →
        Art (I * J) = Art I * Art J) ∧
      (∀ σ : L ≃ₐ[K] L, ∃ I : Ideal (𝓞 K), I ≠ ⊥ ∧ IsCoprime I 𝔪 ∧ Art I = σ) ∧
      (∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I 𝔪 →
        (Art I = 1 ↔ ∃ a b : 𝓞 K, a ≠ 0 ∧ b ≠ 0 ∧ a - 1 ∈ 𝔪 ∧ b - 1 ∈ 𝔪 ∧
          (∀ v ∈ S, 0 < (v.embedding (a : K)).re) ∧ (∀ v ∈ S, 0 < (v.embedding (b : K)).re) ∧
          I * Ideal.span {b} = Ideal.span {a})) ∧
      (∀ w : InfinitePlace K, w.IsReal → w ∉ S → ∀ φ : L →+* ℂ,
        φ.comp (algebraMap K L) = w.embedding → ∀ x : L, starRingEnd ℂ (φ x) = φ x) ∧
      (∀ v ∈ S, ∀ a : 𝓞 K, a ≠ 0 → a - 1 ∈ 𝔪 → (v.embedding (a : K)).re < 0 →
        (∀ w ∈ S, w ≠ v → 0 < (w.embedding (a : K)).re) → ∀ φ : L →+* ℂ,
        φ.comp (algebraMap K L) = v.embedding → ∀ x : L,
        starRingEnd ℂ (φ x) = φ (Art (Ideal.span {a}) x))

/-- J.-F. Jaulent, *Capitulation abélienne des groupes de classes de rayons*,
J. Number Theory 231 (2022), 316–332, Th. 5 with its construction (Lemma 6 and
Prop. 4 in arXiv:1801.07173), applied to the trivial finite modulus over `ℚ`.
For a finite list of ordinary ideal classes of a totally real Galois field, apply
the construction to the primary components of each class. For each class prime
`ℓ`, first compose with the maximal unramified layer of the cyclotomic
`ℤ_ℓ`-extension, and then with real abelian extensions of prime conductor
chosen away from the prescribed primes and `ℓ`. The initial layers for distinct
class primes have unramified compositum over `L`; all the subsequent extensions
are contained in a real subfield of a cyclotomic field of squarefree conductor
prime to the prescribed primes. The resulting compositum principalizes the
given ideals. The layer is specified by its degree, containment in the appropriate
prime-power cyclotomic field, and reality, rather than by a choice of generators. -/
axiom jaulent_real_cyclotomic_principalization
    (L : IntermediateField ℚ ℂ) [NumberField L] [IsGalois ℚ L] [IsTotallyReal L]
    (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime)
    (J : Finset (Ideal (𝓞 L))) (hJ : ∀ I ∈ J, I ≠ ⊥) :
    ∃ (U : Finset ℕ) (a : ℕ → ℕ) (layer : ℕ → IntermediateField ℚ ℂ)
      (n₁ : ℕ) (C₁ : IntermediateField ℚ ℂ),
      (∀ ℓ ∈ U, ℓ.Prime ∧
        layer ℓ ≤ Host.cycloC (ℓ ^ (a ℓ + if ℓ = 2 then 2 else 1)) ∧
        Module.finrank ℚ (layer ℓ) = ℓ ^ a ℓ ∧
        (∀ x ∈ layer ℓ, starRingEnd ℂ x = x)) ∧
      0 < n₁ ∧ Squarefree n₁ ∧ (∀ p ∈ T, ¬p ∣ n₁) ∧
      C₁ ≤ Host.cycloC n₁ ∧ (∀ x ∈ C₁, starRingEnd ℂ x = x) ∧
      (let E := L ⊔ U.sup layer
       letI : Algebra L E := (IntermediateField.inclusion (le_sup_left : L ≤ E)).toAlgebra
       ∀ P : Ideal (𝓞 L), P.IsPrime → P ≠ ⊥ → Algebra.IsUnramifiedIn (𝓞 E) P) ∧
      (let E := (L ⊔ U.sup layer) ⊔ C₁
       let i := RingOfIntegers.mapRingHom
         (IntermediateField.inclusion (le_sup_left.trans le_sup_left : L ≤ E)).toRingHom
       ∀ I ∈ J, ∃ z : 𝓞 E, I.map i = Ideal.span {z})

/-- The global Kronecker–Weber theorem: every finite abelian extension of the
rationals lies in a cyclotomic field. J. Neukirch, *Algebraic Number Theory*,
Grundlehren der mathematischen Wissenschaften 322, Springer (1999), Ch. V,
§1, Theorem (1.10), p. 324. Both fields are embedded in `ℂ`, and a root of
unity of order `n` generates the same field as the chosen primitive root.
-/
axiom kronecker_weber (A : IntermediateField ℚ ℂ) [NumberField A]
    [IsAbelianGalois ℚ A] : ∃ n : ℕ, 0 < n ∧ A ≤ Host.cycloC n

/-- **Artin's reciprocity law**, with the support of the modulus (same source as
`artin_reciprocity_law`: E. Artin, Abh. Math. Sem. Univ. Hamburg 5 (1927), 353–363; J. S. Milne,
*Class Field Theory*, Ch. V, Theorem 3.5, where the modulus admitted by the Artin map is the one
whose finite part is divisible exactly by the primes ramifying in `L`). The clauses are those of
`artin_reciprocity_law`, plus the half of the support statement used here: every prime dividing the
finite part `𝔪` ramifies in `L`. -/
axiom artin_reciprocity_law_support
    (K : Type u) [Field K] [NumberField K] (L : Type*) [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (hab : ∀ σ τ : L ≃ₐ[K] L, σ * τ = τ * σ) :
    ∃ (𝔪 : Ideal (𝓞 K)) (Art : Ideal (𝓞 K) → (L ≃ₐ[K] L)), 𝔪 ≠ ⊥ ∧
      (∀ P : Ideal (𝓞 K), P.IsPrime → P ≠ ⊥ → IsCoprime P 𝔪 →
        Algebra.IsUnramifiedIn (𝓞 L) P) ∧
      (∀ P : Ideal (𝓞 K), P.IsPrime → P ≠ ⊥ → IsCoprime P 𝔪 →
        ∀ Q : Ideal (𝓞 L), Q.IsPrime → Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) Q = P →
          ∀ x : 𝓞 L, Art P • x - x ^ Ideal.absNorm P ∈ Q) ∧
      (∀ I J : Ideal (𝓞 K), I ≠ ⊥ → J ≠ ⊥ → IsCoprime I 𝔪 → IsCoprime J 𝔪 →
        Art (I * J) = Art I * Art J) ∧
      (∀ σ : L ≃ₐ[K] L, ∃ I : Ideal (𝓞 K), I ≠ ⊥ ∧ IsCoprime I 𝔪 ∧ Art I = σ) ∧
      (∀ a : 𝓞 K, a ≠ 0 → a - 1 ∈ 𝔪 →
        (∀ v : InfinitePlace K, v.IsReal → 0 < (v.embedding (a : K)).re) →
        Art (Ideal.span {a}) = 1) ∧
      (∀ P : Ideal (𝓞 K), P.IsPrime → P ≠ ⊥ → 𝔪 ≤ P → ¬Algebra.IsUnramifiedIn (𝓞 L) P)

end RealQuadraticHecke.Imported
