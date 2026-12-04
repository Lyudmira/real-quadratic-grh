import K.ClassField.Closure
import K.ClassField.EulerFactor

/-!
# The Artin map of an abelian extension and the Hecke characters it defines

`ArtinData K L` packages the conclusion of Artin's reciprocity law for a finite abelian extension
`L / K`: a modulus `𝔪` and the Artin map on the ideals prime to `𝔪`. From it:

* `ArtinData.eq_art`: a Frobenius element at a prime over an unramified prime is its Artin symbol;
* `ArtinData.exists_art_eq`: every element of `Gal(L/K)` is the Artin symbol of an ideal prime to
  any given nonzero ideal;
* `heckeOfGal D ξ`: the Hecke character `ξ ∘ Art` of a character `ξ` of `Gal(L/K)`, modulo `𝔪`
  times all real places.
-/

noncomputable section

open NumberField

universe u v

namespace RealQuadraticHecke.ClassField

open FiniteOrderHeckeCharacter

variable {K : Type u} [Field K] [NumberField K]

/-- Two functions on ideals, multiplicative on the ideals prime to `𝔫`, that agree on the primes
prime to `𝔫`, agree on every nonzero ideal prime to `𝔫`. -/
lemma eq_of_eq_on_primes {G : Type*} [Group G] {𝔫 : Ideal (𝓞 K)} (f g : Ideal (𝓞 K) → G)
    (hf : ∀ I J, I ≠ ⊥ → J ≠ ⊥ → IsCoprime I 𝔫 → IsCoprime J 𝔫 → f (I * J) = f I * f J)
    (hg : ∀ I J, I ≠ ⊥ → J ≠ ⊥ → IsCoprime I 𝔫 → IsCoprime J 𝔫 → g (I * J) = g I * g J)
    (hP : ∀ P : Ideal (𝓞 K), P.IsPrime → P ≠ ⊥ → IsCoprime P 𝔫 → f P = g P)
    {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hIc : IsCoprime I 𝔫) : f I = g I := by
  have htop : ∀ h : Ideal (𝓞 K) → G,
      (∀ I J, I ≠ ⊥ → J ≠ ⊥ → IsCoprime I 𝔫 → IsCoprime J 𝔫 → h (I * J) = h I * h J) →
        h ⊤ = 1 := by
    intro h hh
    have := hh ⊤ ⊤ top_ne_bot top_ne_bot (isCoprime_top_left 𝔫) (isCoprime_top_left 𝔫)
    rw [Ideal.top_mul] at this
    exact (mul_eq_left.mp this.symm)
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hI
  | h₂ x hx =>
    rw [Ideal.isUnit_iff.mp hx, htop f hf, htop g hg]
  | h₃ a p ha hp ih =>
    have hc := IsCoprime.mul_left_iff.mp hIc
    have hpP : p.IsPrime := (Ideal.prime_iff_isPrime (Prime.ne_zero hp)).mp hp
    rw [hf p a (Prime.ne_zero hp) ha hc.1 hc.2, hg p a (Prime.ne_zero hp) ha hc.1 hc.2,
      hP p hpP (Prime.ne_zero hp) hc.1, ih ha hc.2]

variable (K) in
/-- The conclusion of Artin's reciprocity law for a finite abelian extension `L / K`. -/
structure ArtinData (L : Type v) [Field L] [NumberField L] [Algebra K L] where
  /-- The modulus (finite part). -/
  𝔪 : Ideal (𝓞 K)
  /-- The Artin map. -/
  Art : Ideal (𝓞 K) → (L ≃ₐ[K] L)
  ne_bot : 𝔪 ≠ ⊥
  unram : ∀ P : Ideal (𝓞 K), P.IsPrime → P ≠ ⊥ → IsCoprime P 𝔪 → Algebra.IsUnramifiedIn (𝓞 L) P
  frob : ∀ P : Ideal (𝓞 K), P.IsPrime → P ≠ ⊥ → IsCoprime P 𝔪 →
    ∀ Q : Ideal (𝓞 L), Q.IsPrime → Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) Q = P →
      IsFrobAt (Art P) Q (Ideal.absNorm P)
  mul : ∀ I J : Ideal (𝓞 K), I ≠ ⊥ → J ≠ ⊥ → IsCoprime I 𝔪 → IsCoprime J 𝔪 →
    Art (I * J) = Art I * Art J
  surj : ∀ σ : L ≃ₐ[K] L, ∃ I : Ideal (𝓞 K), I ≠ ⊥ ∧ IsCoprime I 𝔪 ∧ Art I = σ
  principal : ∀ a : 𝓞 K, a ≠ 0 → a - 1 ∈ 𝔪 →
    (∀ v : InfinitePlace K, v.IsReal → 0 < (v.embedding (a : K)).re) → Art (Ideal.span {a}) = 1

/-- The Artin data given by Artin's reciprocity law. -/
def artinData (L : Type v) [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (hab : ∀ σ τ : L ≃ₐ[K] L, σ * τ = τ * σ) : ArtinData K L :=
  let h := Imported.artin_reciprocity_law K L hab
  { 𝔪 := h.choose
    Art := h.choose_spec.choose
    ne_bot := h.choose_spec.choose_spec.1
    unram := h.choose_spec.choose_spec.2.1
    frob := h.choose_spec.choose_spec.2.2.1
    mul := h.choose_spec.choose_spec.2.2.2.1
    surj := h.choose_spec.choose_spec.2.2.2.2.1
    principal := h.choose_spec.choose_spec.2.2.2.2.2 }

namespace ArtinData

variable {L : Type v} [Field L] [NumberField L] [Algebra K L] (D : ArtinData K L)

lemma art_top : D.Art ⊤ = 1 := by
  have := D.mul ⊤ ⊤ top_ne_bot top_ne_bot (isCoprime_top_left _) (isCoprime_top_left _)
  rw [Ideal.top_mul] at this
  exact mul_eq_left.mp this.symm

lemma art_pow (I : Ideal (𝓞 K)) (hI0 : I ≠ ⊥) (hI : IsCoprime I D.𝔪) (n : ℕ) :
    D.Art (I ^ n) = D.Art I ^ n := by
  induction n with
  | zero => simp [D.art_top, Ideal.one_eq_top]
  | succ n ih =>
    rw [pow_succ, D.mul _ _ (pow_ne_zero n hI0) hI0 (IsCoprime.pow_left hI) hI, ih, pow_succ]

/-- A Frobenius element at a prime over an unramified prime `P` prime to `𝔪` is `Art P`. -/
lemma eq_art [IsGalois K L] {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hP0 : P ≠ ⊥)
    (hPc : IsCoprime P D.𝔪) {Q : Ideal (𝓞 L)} [Q.IsPrime]
    (hQ : Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) Q = P) {σ : L ≃ₐ[K] L}
    (hσ : IsFrobAt σ Q (Ideal.absNorm P)) : σ = D.Art P :=
  isFrobAt_unique (D.unram P hP hP0 hPc) hQ hσ (D.frob P hP hP0 hPc Q inferInstance hQ)

/-- Every element of the Galois group is the Artin symbol of an ideal prime to `𝔪 𝔫`. -/
lemma exists_art_eq (σ : L ≃ₐ[K] L) {𝔫 : Ideal (𝓞 K)} (h𝔫 : 𝔫 ≠ ⊥) :
    ∃ I : Ideal (𝓞 K), I ≠ ⊥ ∧ IsCoprime I (D.𝔪 * 𝔫) ∧ D.Art I = σ := by
  obtain ⟨I, hI, hIc, rfl⟩ := D.surj σ
  obtain ⟨I', z, y, hI', hI'c, hz, hz1, hy, hy1, e⟩ :=
    exists_mover (mul_ne_zero D.ne_bot h𝔫) (Ideal.mul_le_left) hI hIc
  refine ⟨I', hI', hI'c, ?_⟩
  have hz1' : z - 1 ∈ D.𝔪 := Ideal.mul_le_left hz1
  have hzc := isCoprime_span_of_sub_one_mem hz1'
  have hyc := isCoprime_span_of_sub_one_mem hy1
  have hI'c' : IsCoprime I' D.𝔪 := isCoprime_of_le_right hI'c Ideal.mul_le_left
  have h := congrArg D.Art e
  rw [D.mul _ _ hI (span_singleton_ne_bot hz.1) hIc hzc,
    D.mul _ _ hI' (span_singleton_ne_bot hy.1) hI'c' hyc, D.principal z hz.1 hz1' hz.2,
    D.principal y hy.1 hy1 hy.2, mul_one, mul_one] at h
  exact h.symm

end ArtinData

/-- The Hecke character `ξ ∘ Art` of a character `ξ` of `Gal(L/K)`, modulo `𝔪` and every real
place. -/
def heckeOfGal {L : Type v} [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
    (D : ArtinData K L) (ξ : (L ≃ₐ[K] L) →* ℂˣ) : FiniteOrderHeckeCharacter K where
  conductor := D.𝔪
  conductor_ne_bot := D.ne_bot
  infiniteConductor := {v | v.IsReal}
  infiniteConductor_isReal _ hv := hv
  coeff I := by
    classical
    exact if I ≠ ⊥ ∧ IsCoprime I D.𝔪 then ((ξ (D.Art I) : ℂˣ) : ℂ) else 0
  coeff_top := by
    classical
    rw [if_pos ⟨top_ne_bot, isCoprime_top_left _⟩, D.art_top, map_one, Units.val_one]
  coeff_mul I J := by
    classical
    by_cases hI : I ≠ ⊥ ∧ IsCoprime I D.𝔪
    · by_cases hJ : J ≠ ⊥ ∧ IsCoprime J D.𝔪
      · rw [if_pos hI, if_pos hJ, if_pos ⟨mul_ne_zero hI.1 hJ.1, hI.2.mul_left hJ.2⟩,
          D.mul I J hI.1 hJ.1 hI.2 hJ.2, map_mul, Units.val_mul]
      · rw [if_neg hJ, mul_zero, if_neg (fun h ↦ hJ ⟨right_ne_zero_of_mul h.1,
          (IsCoprime.mul_left_iff.mp h.2).2⟩)]
    · rw [if_neg hI, zero_mul, if_neg (fun h ↦ hI ⟨left_ne_zero_of_mul h.1,
        (IsCoprime.mul_left_iff.mp h.2).1⟩)]
  coeff_eq_zero_iff I := by
    classical
    by_cases h : I ≠ ⊥ ∧ IsCoprime I D.𝔪
    · rw [if_pos h]
      simp only [Units.ne_zero, false_iff]
      tauto
    · rw [if_neg h]
      simp only [true_iff]
      tauto
  principal_trivial a ha hmod hpos := by
    classical
    rw [if_pos ⟨span_singleton_ne_bot ha, isCoprime_span_of_sub_one_mem hmod⟩,
      D.principal a ha hmod (fun v hv ↦ hpos v hv), map_one, Units.val_one]
  finite_order := by
    classical
    refine ⟨Fintype.card (L ≃ₐ[K] L), Fintype.card_pos, fun I hI hc ↦ ?_⟩
    rw [if_pos ⟨hI, hc⟩, ← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one,
      Units.val_one]

lemma heckeOfGal_coeff {L : Type v} [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] (D : ArtinData K L) (ξ : (L ≃ₐ[K] L) →* ℂˣ) {I : Ideal (𝓞 K)}
    (hI : I ≠ ⊥) (hc : IsCoprime I D.𝔪) :
    (heckeOfGal D ξ).coeff I = ((ξ (D.Art I) : ℂˣ) : ℂ) := by
  classical
  exact if_pos ⟨hI, hc⟩

lemma heckeOfGal_isPrincipal_iff {L : Type v} [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] (D : ArtinData K L) (ξ : (L ≃ₐ[K] L) →* ℂˣ) :
    (heckeOfGal D ξ).IsPrincipal ↔ ξ = 1 := by
  constructor
  · intro h
    ext σ
    obtain ⟨I, hI, hc, rfl⟩ := D.surj σ
    have := h I hI hc
    rw [heckeOfGal_coeff D ξ hI hc] at this
    simpa using this
  · rintro rfl I hI hc
    show (heckeOfGal D 1).coeff I = 1
    rw [heckeOfGal_coeff D 1 hI hc]
    simp

end RealQuadraticHecke.ClassField
