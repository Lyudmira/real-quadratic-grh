import K.Host.RelCompositum

/-!
# Discriminant and different of a compositum with coprime discriminants

For finite subfields `F₁, F₂ ⊆ ℂ`, `F₂/ℚ` Galois, with coprime discriminants, inside the number
field `F₁ ⊔ F₂` (Mathlib, `NumberField.Discriminant.Different`,
`RingTheory.DedekindDomain.LinearDisjoint`):
* `|disc(F₁ ⊔ F₂)| = |disc F₂|^{[F₁:ℚ]} |disc F₁|^{[F₂:ℚ]}` (`natAbs_discr_sup`);
* `𝔇(F₁ ⊔ F₂) = (δ₁ δ₂)` if `𝔇(F₁) = (δ₁)`, `𝔇(F₂) = (δ₂)` (`differentIdeal_sup`).
Also: the different is transported by isomorphisms (`differentIdeal_eq_span_of_algEquiv`).
-/

noncomputable section

open NumberField IntermediateField Polynomial

namespace RealQuadraticHecke

namespace Host

/-- The different ideal is transported by an isomorphism of number fields. -/
lemma differentIdeal_eq_map_of_algEquiv {F F' : Type*} [Field F] [NumberField F] [Field F']
    [NumberField F'] (e : F ≃ₐ[ℚ] F') :
    letI : Algebra F F' := e.toRingHom.toAlgebra
    differentIdeal ℤ (𝓞 F') =
      (differentIdeal ℤ (𝓞 F)).map (algebraMap (𝓞 F) (𝓞 F')) := by
  letI : Algebra F F' := e.toRingHom.toAlgebra
  have htr := differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 F) (𝓞 F')
  have htop : differentIdeal (𝓞 F) (𝓞 F') = ⊤ := by
    have hsurj : Function.Surjective (algebraMap F F') := e.surjective
    have hx : Algebra.adjoin F {algebraMap (𝓞 F') F' 1} = ⊤ := by
      rw [map_one, Algebra.adjoin_singleton_one]
      exact Algebra.eq_top_iff.2 fun x ↦ (Algebra.mem_bot).2 (hsurj x)
    have h := conductor_mul_differentIdeal (𝓞 F) F F' (1 : 𝓞 F') hx
    have hmin : minpoly (𝓞 F) (1 : 𝓞 F') = X - C 1 := by
      have := minpoly.eq_X_sub_C_of_algebraMap_inj (B := 𝓞 F') (1 : 𝓞 F)
        (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 F'))
      rwa [map_one] at this
    rw [hmin, derivative_sub, derivative_X, derivative_C, sub_zero, map_one,
      Ideal.span_singleton_one] at h
    exact eq_top_iff.2 (h.symm.trans_le Ideal.mul_le_right)
  rw [htr, htop, Ideal.top_mul]

/-- The transported generator. -/
lemma differentIdeal_eq_span_of_algEquiv {F F' : Type*} [Field F] [NumberField F] [Field F']
    [NumberField F'] (e : F ≃ₐ[ℚ] F') {δ : 𝓞 F} (h : differentIdeal ℤ (𝓞 F) = Ideal.span {δ}) :
    differentIdeal ℤ (𝓞 F') = Ideal.span {RingOfIntegers.mapRingHom (e : F →+* F') δ} := by
  letI : Algebra F F' := e.toRingHom.toAlgebra
  rw [differentIdeal_eq_map_of_algEquiv e, h, Ideal.map_span, Set.image_singleton]
  rfl

/-- The inclusion of rings of integers of subfields of `ℂ`. -/
def intIncl {F F' : IntermediateField ℚ ℂ} (h : F ≤ F') : 𝓞 F →+* 𝓞 F' :=
  RingOfIntegers.mapRingHom (inclusion h : F →+* F')

@[simp] lemma coe_intIncl {F F' : IntermediateField ℚ ℂ} (h : F ≤ F') (x : 𝓞 F) :
    (((intIncl h x : 𝓞 F') : F') : ℂ) = ((x : F) : ℂ) := rfl

section Sup

variable (F₁ F₂ : IntermediateField ℚ ℂ) [NumberField F₁] [NumberField F₂]

instance numberField_sup : NumberField ↥(F₁ ⊔ F₂) := numberField_of_fd _

/-- `F₁` inside `F₁ ⊔ F₂`. -/
abbrev R₁ : IntermediateField ℚ ↥(F₁ ⊔ F₂) := restrict (le_sup_left : F₁ ≤ F₁ ⊔ F₂)

/-- `F₂` inside `F₁ ⊔ F₂`. -/
abbrev R₂ : IntermediateField ℚ ↥(F₁ ⊔ F₂) := restrict (le_sup_right : F₂ ≤ F₁ ⊔ F₂)

lemma R₁_sup_R₂ : R₁ F₁ F₂ ⊔ R₂ F₁ F₂ = ⊤ := by
  apply lift_injective
  rw [lift_sup, lift_restrict, lift_restrict, lift_top]

lemma R₂_sup_R₁ : R₂ F₁ F₂ ⊔ R₁ F₁ F₂ = ⊤ := by
  rw [sup_comm (R₂ F₁ F₂) (R₁ F₁ F₂)]; exact R₁_sup_R₂ F₁ F₂

lemma discr_R₁ : discr (R₁ F₁ F₂) = discr F₁ :=
  (discr_eq_discr_of_algEquiv _ (restrictAlgEquiv _)).symm

lemma discr_R₂ : discr (R₂ F₁ F₂) = discr F₂ :=
  (discr_eq_discr_of_algEquiv _ (restrictAlgEquiv _)).symm

variable [IsGalois ℚ F₂]

instance : IsGalois ℚ (R₂ F₁ F₂) := IsGalois.of_algEquiv (restrictAlgEquiv _)

variable {F₁ F₂}

lemma linearDisjoint_R₂_R₁ (hc : IsCoprime (discr F₁) (discr F₂)) :
    (R₂ F₁ F₂).LinearDisjoint (R₁ F₁ F₂) :=
  linearDisjoint_of_isGalois_isCoprime_discr _ (R₂ F₁ F₂) (R₁ F₁ F₂)
    (by rw [discr_R₁, discr_R₂]; exact hc.symm)

lemma isCoprime_differentIdeal_R (hc : IsCoprime (discr F₁) (discr F₂)) :
    IsCoprime ((differentIdeal ℤ (𝓞 (R₂ F₁ F₂))).map
        (algebraMap (𝓞 (R₂ F₁ F₂)) (𝓞 ↥(F₁ ⊔ F₂))))
      ((differentIdeal ℤ (𝓞 (R₁ F₁ F₂))).map (algebraMap (𝓞 (R₁ F₁ F₂)) (𝓞 ↥(F₁ ⊔ F₂)))) :=
  isCoprime_differentIdeal_of_isCoprime_discr _ (by rw [discr_R₁, discr_R₂]; exact hc.symm)

/-- `|disc(F₁ ⊔ F₂)| = |disc F₂|^{[F₁:ℚ]} |disc F₁|^{[F₂:ℚ]}`. -/
theorem natAbs_discr_sup (hc : IsCoprime (discr F₁) (discr F₂)) :
    (discr ↥(F₁ ⊔ F₂)).natAbs =
      (discr F₂).natAbs ^ Module.finrank ℚ F₁ * (discr F₁).natAbs ^ Module.finrank ℚ F₂ := by
  rw [natAbs_discr_eq_natAbs_discr_pow_mul_natAbs_discr_pow _ (R₂ F₁ F₂) (R₁ F₁ F₂)
    (linearDisjoint_R₂_R₁ hc) (R₂_sup_R₁ F₁ F₂) (isCoprime_differentIdeal_R hc),
    discr_R₁, discr_R₂, ← (restrictAlgEquiv (le_sup_left : F₁ ≤ F₁ ⊔ F₂)).toLinearEquiv.finrank_eq,
    ← (restrictAlgEquiv (le_sup_right : F₂ ≤ F₁ ⊔ F₂)).toLinearEquiv.finrank_eq]

/-- A prime dividing `disc(F₁ ⊔ F₂)` divides `disc F₁` or `disc F₂`. -/
theorem prime_dvd_discr_sup (hc : IsCoprime (discr F₁) (discr F₂)) {p : ℕ} (hp : p.Prime)
    (h : (p : ℤ) ∣ discr ↥(F₁ ⊔ F₂)) : (p : ℤ) ∣ discr F₁ ∨ (p : ℤ) ∣ discr F₂ := by
  have h1 : p ∣ (discr ↥(F₁ ⊔ F₂)).natAbs := Int.natCast_dvd.1 h
  rw [natAbs_discr_sup hc] at h1
  rcases (Nat.Prime.dvd_mul hp).1 h1 with h2 | h2
  · exact Or.inr (Int.natCast_dvd.2 (hp.dvd_of_dvd_pow h2))
  · exact Or.inl (Int.natCast_dvd.2 (hp.dvd_of_dvd_pow h2))

/-- `𝔇(F₁ ⊔ F₂) = (δ₁ δ₂)`. -/
theorem differentIdeal_sup (hc : IsCoprime (discr F₁) (discr F₂)) {δ₁ : 𝓞 F₁} {δ₂ : 𝓞 F₂}
    (h₁ : differentIdeal ℤ (𝓞 F₁) = Ideal.span {δ₁})
    (h₂ : differentIdeal ℤ (𝓞 F₂) = Ideal.span {δ₂}) :
    differentIdeal ℤ (𝓞 ↥(F₁ ⊔ F₂)) =
      Ideal.span {intIncl le_sup_left δ₁ * intIncl le_sup_right δ₂} := by
  have hR₁ := differentIdeal_eq_span_of_algEquiv
    (restrictAlgEquiv (le_sup_left : F₁ ≤ F₁ ⊔ F₂)) h₁
  have hR₂ := differentIdeal_eq_span_of_algEquiv
    (restrictAlgEquiv (le_sup_right : F₂ ≤ F₁ ⊔ F₂)) h₂
  rw [IsDedekindDomain.differentIdeal_eq_differentIdeal_mul_differentIdeal_of_isCoprime ℤ
    (𝓞 ↥(F₁ ⊔ F₂)) (𝓞 (R₁ F₁ F₂)) (𝓞 (R₂ F₁ F₂)) (linearDisjoint_R₂_R₁ hc).symm
    (R₁_sup_R₂ F₁ F₂) (isCoprime_differentIdeal_R hc).symm,
    IsDedekindDomain.differentIdeal_eq_map_differentIdeal ℤ (𝓞 ↥(F₁ ⊔ F₂)) (𝓞 (R₁ F₁ F₂))
      (𝓞 (R₂ F₁ F₂)) (linearDisjoint_R₂_R₁ hc).symm (R₁_sup_R₂ F₁ F₂)
      (isCoprime_differentIdeal_R hc).symm,
    IsDedekindDomain.differentIdeal_eq_map_differentIdeal ℤ (𝓞 ↥(F₁ ⊔ F₂)) (𝓞 (R₂ F₁ F₂))
      (𝓞 (R₁ F₁ F₂)) (linearDisjoint_R₂_R₁ hc) (R₂_sup_R₁ F₁ F₂) (isCoprime_differentIdeal_R hc),
    hR₁, hR₂, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
    Ideal.span_singleton_mul_span_singleton, mul_comm]
  rfl

end Sup

end Host

end RealQuadraticHecke
