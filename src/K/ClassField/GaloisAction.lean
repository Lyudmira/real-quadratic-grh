import K.ClassField.VonMangoldt

/-!
# Galois action on ideals, and compatibility of Artin maps

* the action of `Gal(K/ℚ)` on the ideals of `𝓞 K` (`g • I`): products, coprimality, primes;
* `restrict_art_eq`: for `K ⊆ L ⊆ F` abelian over `K`, the restriction to `L` of the Artin symbol
  of `F / K` is the Artin symbol of `L / K` (on ideals prime to both moduli);
* `art_smul_eq_conj`: for `F` Galois over `ℚ`, `s₀ ∈ Gal(F/ℚ)` restricting to `σ` on `K`, the Artin
  symbol of `σ I` is the conjugate by `s₀` of that of `I`.
-/

noncomputable section

open NumberField
open scoped Pointwise

universe u v w

namespace RealQuadraticHecke.ClassField

section action

variable {K : Type u} [Field K] [NumberField K]

lemma smul_ideal_mul (g : K ≃ₐ[ℚ] K) (I J : Ideal (𝓞 K)) : g • (I * J) = g • I * g • J := by
  simp only [Ideal.pointwise_smul_def, Ideal.map_mul]

lemma smul_ideal_sup (g : K ≃ₐ[ℚ] K) (I J : Ideal (𝓞 K)) : g • (I ⊔ J) = g • I ⊔ g • J := by
  simp only [Ideal.pointwise_smul_def, Ideal.map_sup]

lemma smul_ideal_top (g : K ≃ₐ[ℚ] K) : g • (⊤ : Ideal (𝓞 K)) = ⊤ := by
  simp only [Ideal.pointwise_smul_def, Ideal.map_top]

lemma smul_ideal_bot (g : K ≃ₐ[ℚ] K) : g • (⊥ : Ideal (𝓞 K)) = ⊥ := by
  simp only [Ideal.pointwise_smul_def, Ideal.map_bot]

lemma inv_smul_smul_ideal (g : K ≃ₐ[ℚ] K) (I : Ideal (𝓞 K)) : g⁻¹ • g • I = I := by
  rw [smul_smul, inv_mul_cancel, one_smul]

lemma isCoprime_smul_iff (g : K ≃ₐ[ℚ] K) {I J : Ideal (𝓞 K)} :
    IsCoprime (g • I) (g • J) ↔ IsCoprime I J := by
  rw [Ideal.isCoprime_iff_sup_eq, Ideal.isCoprime_iff_sup_eq, ← smul_ideal_sup]
  constructor
  · intro h
    rw [← inv_smul_smul_ideal g (I ⊔ J), h, smul_ideal_top]
  · intro h; rw [h, smul_ideal_top]

lemma smul_ideal_ne_bot (g : K ≃ₐ[ℚ] K) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) : g • I ≠ ⊥ := by
  intro h
  apply hI
  rw [← inv_smul_smul_ideal g I, h, smul_ideal_bot]

lemma smul_ideal_isPrime (g : K ≃ₐ[ℚ] K) {P : Ideal (𝓞 K)} [P.IsPrime] : (g • P).IsPrime := by
  rw [Ideal.pointwise_smul_def]
  exact Ideal.map_isPrime_of_equiv (MulSemiringAction.toRingEquiv _ (𝓞 K) g)

lemma smul_span_singleton (g : K ≃ₐ[ℚ] K) (x : 𝓞 K) :
    g • Ideal.span {x} = Ideal.span {g • x} := by
  rw [Ideal.pointwise_smul_def, Ideal.map_span, Set.image_singleton]
  rfl

end action

lemma algebraMap_ringOfIntegers_injective {K : Type u} [Field K] [NumberField K]
    {L : Type v} [Field L] [NumberField L] [Algebra K L] :
    Function.Injective (algebraMap (𝓞 K) (𝓞 L)) := by
  intro x y h
  apply RingOfIntegers.ext
  apply (algebraMap K L).injective
  exact congrArg (fun z : 𝓞 L ↦ (z : L)) h

lemma exists_maximal_over {K : Type u} [Field K] [NumberField K]
    {L : Type v} [Field L] [NumberField L] [Algebra K L] (P : Ideal (𝓞 K)) [P.IsMaximal] :
    ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.comap (algebraMap (𝓞 K) (𝓞 L)) = P := by
  refine Ideal.exists_ideal_over_maximal_of_isIntegral P fun x hx ↦ ?_
  rw [RingHom.mem_ker, ← map_zero (algebraMap (𝓞 K) (𝓞 L))] at hx
  rw [algebraMap_ringOfIntegers_injective hx]
  exact P.zero_mem

section restrict

variable {K : Type u} [Field K] [NumberField K]
variable {L : Type v} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
variable {F : Type w} [Field F] [NumberField F] [Algebra K F] [Algebra L F] [IsScalarTower K L F]
  [IsGalois K F]

lemma comap_comap_ringOfIntegers (Q : Ideal (𝓞 F)) :
    (Q.comap (algebraMap (𝓞 L) (𝓞 F))).comap (algebraMap (𝓞 K) (𝓞 L)) =
      Q.comap (algebraMap (𝓞 K) (𝓞 F)) := by
  rw [Ideal.comap_comap]
  congr 1
  ext x
  show algebraMap L F (algebraMap K L (x : K)) = algebraMap K F (x : K)
  exact (IsScalarTower.algebraMap_apply K L F (x : K)).symm

/-- The restriction to `L` of the Artin symbol of `F / K` is the Artin symbol of `L / K`. -/
theorem restrict_art_eq (D : ArtinData K F) (𝔪L : Ideal (𝓞 K)) (ArtL : Ideal (𝓞 K) → (L ≃ₐ[K] L))
    (hunL : ∀ P : Ideal (𝓞 K), P.IsPrime → P ≠ ⊥ → IsCoprime P 𝔪L →
      Algebra.IsUnramifiedIn (𝓞 L) P)
    (hfrL : ∀ P : Ideal (𝓞 K), P.IsPrime → P ≠ ⊥ → IsCoprime P 𝔪L →
      ∀ Q : Ideal (𝓞 L), Q.IsPrime → Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) Q = P →
        ∀ x : 𝓞 L, ArtL P • x - x ^ Ideal.absNorm P ∈ Q)
    (hmulL : ∀ I J : Ideal (𝓞 K), I ≠ ⊥ → J ≠ ⊥ → IsCoprime I 𝔪L → IsCoprime J 𝔪L →
      ArtL (I * J) = ArtL I * ArtL J)
    {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hIc : IsCoprime I (𝔪L * D.𝔪)) :
    AlgEquiv.restrictNormalHom L (D.Art I) = ArtL I := by
  have hc := IsCoprime.mul_right_iff.mp hIc
  refine eq_of_eq_on_primes (𝔫 := 𝔪L * D.𝔪) (fun J ↦ AlgEquiv.restrictNormalHom L (D.Art J)) ArtL
    (fun J₁ J₂ n₁ n₂ h₁ h₂ ↦ by
      rw [D.mul _ _ n₁ n₂ (IsCoprime.mul_right_iff.mp h₁).2 (IsCoprime.mul_right_iff.mp h₂).2,
        map_mul])
    (fun J₁ J₂ n₁ n₂ h₁ h₂ ↦
      hmulL _ _ n₁ n₂ (IsCoprime.mul_right_iff.mp h₁).1 (IsCoprime.mul_right_iff.mp h₂).1)
    (fun P hP hP0 hPc ↦ ?_) hI hIc
  have hPc' := IsCoprime.mul_right_iff.mp hPc
  haveI : P.IsMaximal := hP.isMaximal hP0
  obtain ⟨Q, hQm, hQ⟩ := exists_maximal_over (L := F) P
  have hfr := D.frob P hP hP0 hPc'.2 Q hQm.isPrime hQ
  have hres := IsFrobAt.restrictNormal (L := L) hfr
  have hQ' : (Q.comap (algebraMap (𝓞 L) (𝓞 F))).comap (algebraMap (𝓞 K) (𝓞 L)) = P := by
    rw [comap_comap_ringOfIntegers, hQ]
  haveI : (Q.comap (algebraMap (𝓞 L) (𝓞 F))).IsPrime := Ideal.comap_isPrime _ Q
  exact isFrobAt_unique (hunL P hP hP0 hPc'.1) hQ' hres
    (hfrL P hP hP0 hPc'.1 _ inferInstance hQ')

end restrict

section conj

variable {K : Type u} [Field K] [NumberField K] (hK : IsRealQuadraticField K)
variable {F : Type w} [Field F] [NumberField F] [IsGalois ℚ F] [Algebra K F] [IsScalarTower ℚ K F]

include hK in
lemma inv_apply_algebraMap_of_conj {s₀ : F ≃ₐ[ℚ] F}
    (hs₀K : ∀ k : K, s₀ (algebraMap K F k) = algebraMap K F (conjK hK k)) (k : K) :
    s₀⁻¹ (algebraMap K F k) = algebraMap K F (conjK hK k) := by
  have := hs₀K (conjK hK k)
  rw [← AlgEquiv.mul_apply, conjK_mul_self, AlgEquiv.one_apply] at this
  rw [← this]
  exact s₀.symm_apply_apply _

lemma comap_smul_eq {s₀ : F ≃ₐ[ℚ] F}
    (hs₀K : ∀ k : K, s₀ (algebraMap K F k) = algebraMap K F (conjK hK k)) (Q : Ideal (𝓞 F)) :
    (s₀ • Q).comap (algebraMap (𝓞 K) (𝓞 F)) =
      conjK hK • (Q.comap (algebraMap (𝓞 K) (𝓞 F))) := by
  ext x
  rw [Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem,
    Ideal.mem_pointwise_smul_iff_inv_smul_mem, conjK_inv, Ideal.mem_comap]
  have : s₀⁻¹ • algebraMap (𝓞 K) (𝓞 F) x = algebraMap (𝓞 K) (𝓞 F) (conjK hK • x) := by
    apply RingOfIntegers.ext
    exact inv_apply_algebraMap_of_conj hK hs₀K (x : K)
  rw [this]

variable [IsGalois K F] [Normal ℚ K]

lemma isFrobAt_coe_symm (σ : F ≃ₐ[K] F) {Q : Ideal (𝓞 F)} {q : ℕ} (h : IsFrobAt σ Q q) :
    IsFrobAt ((fixKEquiv K F).symm σ).1 Q q := by
  intro x
  have : ((fixKEquiv K F).symm σ).1 • x = σ • x := RingOfIntegers.ext rfl
  rw [this]; exact h x

/-- The Artin symbol of `σ I` is the conjugate by `s₀` of that of `I`. -/
theorem art_smul_eq_conj (D : ArtinData K F) {s₀ : F ≃ₐ[ℚ] F}
    (hs₀K : ∀ k : K, s₀ (algebraMap K F k) = algebraMap K F (conjK hK k))
    {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hIc : IsCoprime I (D.𝔪 * (conjK hK • D.𝔪))) :
    ((fixKEquiv K F).symm (D.Art (conjK hK • I))).1 =
      s₀ * ((fixKEquiv K F).symm (D.Art I)).1 * s₀⁻¹ := by
  have hσσ : ∀ J : Ideal (𝓞 K), conjK hK • (conjK hK • J) = J := fun J ↦ by
    rw [smul_smul, conjK_mul_self, one_smul]
  have hcopσ : ∀ J : Ideal (𝓞 K), IsCoprime J (conjK hK • D.𝔪) → IsCoprime (conjK hK • J) D.𝔪 :=
    fun J hJ ↦ by rw [← isCoprime_smul_iff (conjK hK), hσσ]; exact hJ
  let f : Ideal (𝓞 K) → fixK K F := fun J ↦ (fixKEquiv K F).symm (D.Art (conjK hK • J))
  let h : Ideal (𝓞 K) → fixK K F := fun J ↦
    ⟨s₀ * ((fixKEquiv K F).symm (D.Art J)).1 * s₀⁻¹,
      (fixK_normal K F).conj_mem _ ((fixKEquiv K F).symm (D.Art J)).2 s₀⟩
  have key := eq_of_eq_on_primes (𝔫 := D.𝔪 * (conjK hK • D.𝔪)) f h
    (fun J₁ J₂ n₁ n₂ h₁ h₂ ↦ by
      simp only [f]
      rw [smul_ideal_mul, D.mul _ _ (smul_ideal_ne_bot _ n₁) (smul_ideal_ne_bot _ n₂)
        (hcopσ _ (IsCoprime.mul_right_iff.mp h₁).2)
        (hcopσ _ (IsCoprime.mul_right_iff.mp h₂).2), map_mul])
    (fun J₁ J₂ n₁ n₂ h₁ h₂ ↦ by
      apply Subtype.ext
      simp only [h, Subgroup.coe_mul]
      rw [D.mul _ _ n₁ n₂ (IsCoprime.mul_right_iff.mp h₁).1 (IsCoprime.mul_right_iff.mp h₂).1,
        map_mul, Subgroup.coe_mul]
      group)
    (fun P hP hP0 hPc ↦ ?_) hI hIc
  · exact congrArg Subtype.val key
  have hPc' := IsCoprime.mul_right_iff.mp hPc
  haveI : P.IsMaximal := hP.isMaximal hP0
  obtain ⟨Q, hQm, hQ⟩ := exists_maximal_over (L := F) P
  have hfr := isFrobAt_coe_symm _ (D.frob P hP hP0 hPc'.1 Q hQm.isPrime hQ)
  set g := ((fixKEquiv K F).symm (D.Art P)).1 with hg
  have hfr' : IsFrobAt (s₀ * g * s₀⁻¹) (s₀ • Q) (Ideal.absNorm P) := by
    have h1 : s₀ • Q = Q.comap (MulSemiringAction.toRingHom _ (𝓞 F) s₀⁻¹) := by
      ext x; rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_comap]; rfl
    rw [h1]; exact hfr.conj s₀
  haveI : (s₀ • Q).IsMaximal := by
    rw [Ideal.pointwise_smul_def]
    exact Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv _ (𝓞 F) s₀)
  have hcomap : (s₀ • Q).comap (algebraMap (𝓞 K) (𝓞 F)) = conjK hK • P := by
    rw [comap_smul_eq hK hs₀K, hQ]
  haveI : (conjK hK • P).IsPrime := smul_ideal_isPrime _
  have hσP0 : conjK hK • P ≠ ⊥ := smul_ideal_ne_bot _ hP0
  have hσPc : IsCoprime (conjK hK • P) D.𝔪 := hcopσ P hPc'.2
  have hgmem : s₀ * g * s₀⁻¹ ∈ fixK K F :=
    (fixK_normal K F).conj_mem _ ((fixKEquiv K F).symm (D.Art P)).2 s₀
  rw [← absNorm_conj (conjK hK) P] at hfr'
  have heq := D.eq_art inferInstance hσP0 hσPc hcomap
    (isFrobAt_fixKEquiv (g := ⟨s₀ * g * s₀⁻¹, hgmem⟩) hfr')
  simp only [f, h]
  rw [← heq, MulEquiv.symm_apply_apply]

end conj

end RealQuadraticHecke.ClassField
