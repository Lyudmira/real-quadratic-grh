import K.Host.RelFixedLemma51
import K.Host.RelFixedCompletion
import K.ClassField.PacketGeneral

/-! Existence of the fixed packet: the CM field cut out by `ψ` (readable §5.1), enlarged by
Lemma 5.1, with the Artin packet of `ψ` over the enlarged field `M₀' = F ℚ(ζ_N)`. -/

noncomputable section

open NumberField IntermediateField

universe u

namespace RealQuadraticHecke

namespace ClassField

variable {K : Type u} [Field K] [NumberField K]

/-- The cut-out data of `exists_cutOut_conj`, with the Artin map of the ray class field
packaged as `ArtinData` (modulus `cond(ψ)`). -/
theorem exists_cutOut_artinData (hK : IsRealQuadraticField K) (ψ : FiniteOrderHeckeCharacter K)
    (hpar : ψ.HasParallelInfinityType) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : IsGalois K L)
      (ξ : (L ≃ₐ[K] L) →* ℂˣ) (j : L ≃ₐ[K] L) (D : ArtinData K L),
      D.𝔪 = ψ.conductor ∧
      (∀ σ τ : L ≃ₐ[K] L, σ * τ = τ * σ) ∧
      (∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I ψ.conductor → ψ.coeff I = ξ (D.Art I)) ∧
      (∀ φ : L →+* ℂ, ∀ x : IntermediateField.fixedField ξ.ker,
        starRingEnd ℂ (φ (x : L)) = φ (j (x : L))) := by
  obtain ⟨L, iFL, iNFL, iAlgL, iGalL, Art, hab, hun, hfr, hmul, hsurj, hker, hr, hc⟩ :=
    Imported.takagi_ray_class_field_real K ψ.conductor ψ.conductor_ne_bot ψ.infiniteConductor
      ψ.infiniteConductor_isReal
  letI := iFL; letI := iNFL; letI := iAlgL; letI := iGalL
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  obtain ⟨ξ, hξ⟩ := exists_galChar_of_rayClass ψ Art hmul hsurj hker
  obtain ⟨j, hj⟩ := common_conj_on_kernel ξ (exists_common_real_artin hK ψ hpar Art ξ hξ hr hc)
  let D : ArtinData K L :=
    { 𝔪 := ψ.conductor
      Art := Art
      ne_bot := ψ.conductor_ne_bot
      unram := hun
      frob := hfr
      mul := hmul
      surj := hsurj
      principal := fun a ha ha1 hpos ↦ (hker _ (span_singleton_ne_bot ha)
        (isCoprime_span_of_sub_one_mem ha1)).2 ⟨a, 1, ha, one_ne_zero, ha1, by simp,
          fun v hv ↦ hpos v (ψ.infiniteConductor_isReal v hv), fun v _ ↦ by simp, by simp⟩ }
  exact ⟨L, iFL, iNFL, iAlgL, iGalL, ξ, j, D, rfl, hab, hξ, hj⟩

section CutOut

variable {L : Type} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]

/-- The character descends to the field it cuts out. -/
lemma exists_char_cutOut (ξ : (L ≃ₐ[K] L) →* ℂˣ) :
    haveI : IsGalois K (IntermediateField.fixedField ξ.ker) :=
      IsGalois.of_fixedField_normal_subgroup ξ.ker
    ∃ ξ' : (IntermediateField.fixedField ξ.ker ≃ₐ[K] IntermediateField.fixedField ξ.ker) →* ℂˣ,
      ∀ σ : L ≃ₐ[K] L,
        ξ' (AlgEquiv.restrictNormalHom (IntermediateField.fixedField ξ.ker) σ) = ξ σ := by
  haveI : IsGalois K (IntermediateField.fixedField ξ.ker) :=
    IsGalois.of_fixedField_normal_subgroup ξ.ker
  haveI : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  let r := AlgEquiv.restrictNormalHom (F := K) (K₁ := L) (IntermediateField.fixedField ξ.ker)
  have hsurj : Function.Surjective r :=
    AlgEquiv.restrictNormalHom_surjective (F := K)
      (K₁ := IntermediateField.fixedField ξ.ker) L
  have hwd : ∀ σ₁ σ₂ : L ≃ₐ[K] L, r σ₁ = r σ₂ → ξ σ₁ = ξ σ₂ := by
    intro σ₁ σ₂ h
    have h1 : r (σ₁⁻¹ * σ₂) = 1 := by rw [map_mul, map_inv, h, inv_mul_cancel]
    have hfix : σ₁⁻¹ * σ₂ ∈ (IntermediateField.fixedField ξ.ker).fixingSubgroup := by
      rw [← IntermediateField.restrictNormalHom_ker]
      exact MonoidHom.mem_ker.2 h1
    rw [IntermediateField.fixingSubgroup_fixedField] at hfix
    have h2 := MonoidHom.mem_ker.1 hfix
    rw [map_mul, map_inv, inv_mul_eq_one] at h2
    exact h2
  let s := Function.surjInv hsurj
  have hs : ∀ a, r (s a) = a := Function.surjInv_eq hsurj
  let χ : (IntermediateField.fixedField ξ.ker ≃ₐ[K] IntermediateField.fixedField ξ.ker) →* ℂˣ :=
    { toFun := fun a ↦ ξ (s a)
      map_one' := by
        rw [hwd (s 1) 1 (by rw [hs, map_one]), map_one]
      map_mul' := fun a b ↦ by
        rw [← map_mul]
        exact hwd _ _ (by rw [hs, map_mul, hs, hs]) }
  refine ⟨χ, fun σ ↦ ?_⟩
  change ξ (s (r σ)) = ξ σ
  exact hwd _ _ (hs _)

end CutOut

/-- Automorphisms over `K` commute on the image of a normal extension of `K` with abelian
group. -/
lemma comm_on_normal {B M : Type*} [Field B] [Field M] [Algebra K B] [Algebra K M]
    [Algebra B M] [IsScalarTower K B M] [Normal K B] (hab : ∀ a b : B ≃ₐ[K] B, a * b = b * a)
    (σ τ : M ≃ₐ[K] M) (x : B) :
    σ (τ (algebraMap B M x)) = τ (σ (algebraMap B M x)) := by
  calc
    σ (τ (algebraMap B M x)) = σ (algebraMap B M (τ.restrictNormal B x)) :=
      congrArg σ (AlgEquiv.restrictNormal_commutes τ B x).symm
    _ = algebraMap B M ((σ.restrictNormal B * τ.restrictNormal B) x) :=
      (AlgEquiv.restrictNormal_commutes σ B (τ.restrictNormal B x)).symm
    _ = algebraMap B M ((τ.restrictNormal B * σ.restrictNormal B) x) := by
      rw [hab (σ.restrictNormal B) (τ.restrictNormal B)]
    _ = τ (algebraMap B M (σ.restrictNormal B x)) :=
      AlgEquiv.restrictNormal_commutes τ B (σ.restrictNormal B x)
    _ = τ (σ (algebraMap B M x)) :=
      congrArg τ (AlgEquiv.restrictNormal_commutes σ B x)

/-- The same, for ring automorphisms fixing the image of `K` under an embedding of `B`. -/
lemma comm_on_embedding {B M : Type*} [Field B] [Field M] [Algebra K B] [Normal K B]
    (hab : ∀ a b : B ≃ₐ[K] B, a * b = b * a) (f : B →+* M) (σ τ : M ≃+* M)
    (hσ : ∀ k : K, σ (f (algebraMap K B k)) = f (algebraMap K B k))
    (hτ : ∀ k : K, τ (f (algebraMap K B k)) = f (algebraMap K B k)) (x : B) :
    σ (τ (f x)) = τ (σ (f x)) := by
  letI : Algebra K M := (f.comp (algebraMap K B)).toAlgebra
  letI : Algebra B M := f.toAlgebra
  haveI : IsScalarTower K B M := IsScalarTower.of_algebraMap_eq' rfl
  exact comm_on_normal hab (AlgEquiv.ofRingEquiv (f := σ) hσ) (AlgEquiv.ofRingEquiv (f := τ) hτ) x

/-- A ramified prime divides the absolute discriminant. -/
lemma prime_dvd_discr_of_ramified {M : Type*} [Field M] [NumberField M] [Algebra K M]
    {P : Ideal (𝓞 K)} (hram : ¬Algebra.IsUnramifiedIn (𝓞 M) P) {p : ℕ} (hp : p.Prime)
    (hpP : (p : 𝓞 K) ∈ P) : (p : ℤ) ∣ discr M := by
  by_contra hnd
  apply hram
  intro Q hQ hQP
  haveI := hQ
  have hpQ : ((p : ℕ) : 𝓞 M) ∈ Q := by
    have h1 : (p : 𝓞 K) ∈ Q.under (𝓞 K) := by rw [← hQP.over]; exact hpP
    simpa [Ideal.under] using h1
  have hu : Algebra.IsUnramifiedAt ℤ Q :=
    (NumberField.not_dvd_discr_iff_forall_mem M (𝓞 M) (Nat.prime_iff_prime_int.mp hp)).mp
      hnd Q hQ (by simpa using hpQ)
  apply not_dvd_differentIdeal_iff.mp
  intro hdvd
  apply not_dvd_differentIdeal_iff.mpr hu
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 K) (𝓞 M)]
  exact hdvd.trans (dvd_mul_right _ _)

end ClassField

namespace Host

open ClassField

/-- The rational prime support of a modulus supported on ramified primes is
contained in the support of the discriminant of the extension. -/
private theorem prime_dvd_discr_of_modulus {K : Type u} [Field K] [NumberField K]
    {M : Type*} [Field M] [NumberField M]
    [Algebra K M] (hK : IsRealQuadraticField K) (D : ArtinData K M)
    (hDsupport : ∀ P : Ideal (𝓞 K), P.IsPrime → P ≠ ⊥ → D.𝔪 ≤ P →
      ¬Algebra.IsUnramifiedIn (𝓞 M) P)
    {p : ℕ} (hp : p.Prime) (h : p ∣ Ideal.absNorm D.𝔪) : (p : ℤ) ∣ discr M := by
  have hnc := (dvd_absNorm_iff_not_isCoprime hK hp).1 h
  rw [Ideal.isCoprime_iff_sup_eq] at hnc
  obtain ⟨P, hPm, hPle⟩ := Ideal.exists_le_maximal _ hnc
  have hpP : (p : 𝓞 K) ∈ P :=
    hPle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  have hP0 : P ≠ ⊥ := by
    rintro rfl
    have h0 : ((p : ℕ) : 𝓞 K) = 0 := Ideal.mem_bot.1 hpP
    exact hp.ne_zero (by exact_mod_cast h0)
  exact prime_dvd_discr_of_ramified (hDsupport P hPm.isPrime hP0
    (le_sup_left.trans hPle)) hp hpP

/-- Combine the base discriminant and modulus support over abstract fields. -/
private theorem packet_modulus_support {K : Type u} [Field K] [NumberField K]
    {M : Type*} [Field M] [NumberField M] [Algebra K M]
    (hK : IsRealQuadraticField K) (D : ArtinData K M) (N : ℕ)
    (hdKN : (discr K).natAbs ∣ N)
    (hs : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr M → p ∣ N)
    (hDsupport : ∀ P : Ideal (𝓞 K), P.IsPrime → P ≠ ⊥ → D.𝔪 ≤ P →
      ¬Algebra.IsUnramifiedIn (𝓞 M) P) :
    ∀ p : ℕ, p.Prime → p ∣ (discr K).natAbs * Ideal.absNorm D.𝔪 → p ∣ N := by
  intro p hp h
  rcases (Nat.Prime.dvd_mul hp).1 h with h | h
  · exact h.trans hdKN
  · exact hs p hp (prime_dvd_discr_of_modulus hK D hDsupport hp h)

/-- A field generated by the conjugate images of a normal abelian extension
of the quadratic base and by a root of unity has abelian relative Galois
group. The ambient field is kept abstract for the kernel. -/
private theorem comm_of_normalClosure_cyclo {K : Type u} [Field K] [NumberField K]
    [IsGalois ℚ K] (B : Type) [Field B] [NumberField B] [Algebra K B] [IsGalois K B]
    (M : IntermediateField ℚ ℂ) [NumberField M] [Algebra K M] [IsScalarTower ℚ K M]
    (N : ℕ) [NeZero N] (hFM : normalClosure ℚ B ℂ ≤ M) (hCM : cycloC N ≤ M)
    (hgen : M ≤ normalClosure ℚ B ℂ ⊔ cycloC N)
    (habB : ∀ a b : B ≃ₐ[K] B, a * b = b * a) :
    ∀ σ τ : M ≃ₐ[K] M, σ * τ = τ * σ := by
  intro σ τ
  have hfixK (g : M ≃ₐ[K] M) (e : K →ₐ[ℚ] M) (k : K) : g (e k) = e k := by
    have he : e k = algebraMap K M (e.restrictNormal K k) :=
      (AlgHom.restrictNormal_commutes e K k).symm
    rw [he, g.commutes]
  have hcommB (f : B →ₐ[ℚ] ℂ) (x : B) :
      σ (τ (inclusion hFM ((normalClosure.algHomEquiv ℚ B ℂ).symm f x))) =
      τ (σ (inclusion hFM ((normalClosure.algHomEquiv ℚ B ℂ).symm f x))) := by
    let fM : B →ₐ[ℚ] M := (inclusion hFM).comp ((normalClosure.algHomEquiv ℚ B ℂ).symm f)
    change σ (τ (fM x)) = τ (σ (fM x))
    exact comm_on_embedding habB fM.toRingHom σ.toRingEquiv τ.toRingEquiv
      (fun k ↦ hfixK σ (fM.comp (algebraMap K B).toRatAlgHom) k)
      (fun k ↦ hfixK τ (fM.comp (algebraMap K B).toRatAlgHom) k) x
  let z : M := ⟨zetaC N, hCM (zetaC_mem_cycloC N)⟩
  have hz : IsPrimitiveRoot z N :=
    IsPrimitiveRoot.coe_submonoidClass_iff.1 (isPrimitiveRoot_zetaC N)
  have hpow (g : M ≃ₐ[K] M) : ∃ i : ℕ, g z = z ^ i := by
    obtain ⟨i, -, hi⟩ := hz.eq_pow_of_pow_eq_one (ξ := g z)
      (by rw [← map_pow, hz.pow_eq_one, map_one])
    exact ⟨i, hi.symm⟩
  have hcommζ : σ (τ z) = τ (σ z) := by
    obtain ⟨a, ha⟩ := hpow σ
    obtain ⟨b, hb⟩ := hpow τ
    calc
      σ (τ z) = z ^ (a * b) := by rw [hb, map_pow, ha, ← pow_mul]
      _ = z ^ (b * a) := by rw [mul_comm a b]
      _ = τ (σ z) := by rw [ha, map_pow, hb, ← pow_mul]
  let k : M ≃ₐ[ℚ] M := ((τ * σ)⁻¹ * (σ * τ)).restrictScalars ℚ
  have hk (x : M) (hx : σ (τ x) = τ (σ x)) :
      x ∈ IntermediateField.fixedField (Subgroup.zpowers k) := by
    refine (IntermediateField.mem_fixedField_iff _ _).2 fun g hg ↦
      smul_eq_self_of_mem_zpowers hg ?_
    show ((τ * σ)⁻¹ * (σ * τ)) x = x
    apply (τ * σ).injective
    calc
      (τ * σ) (((τ * σ)⁻¹ * (σ * τ)) x) = (σ * τ) x := by
        rw [← AlgEquiv.mul_apply, mul_inv_cancel_left]
      _ = (τ * σ) x := hx
  have hle : M ≤ (IntermediateField.fixedField (Subgroup.zpowers k)).map M.val := by
    refine hgen.trans (sup_le ?_ ?_)
    · rw [normalClosure_le_iff]
      rintro f _ ⟨x, rfl⟩
      exact ⟨inclusion hFM ((normalClosure.algHomEquiv ℚ B ℂ).symm f x),
        hk _ (hcommB f x), rfl⟩
    · show ℚ⟮zetaC N⟯ ≤ _
      rw [adjoin_simple_le_iff]
      exact ⟨z, hk z hcommζ, rfl⟩
  refine AlgEquiv.ext fun x ↦ ?_
  obtain ⟨y, hy, hyx⟩ := hle x.2
  have hxy : y = x := Subtype.ext hyx
  have hkx := (IntermediateField.mem_fixedField_iff _ _).1 hy k (Subgroup.mem_zpowers k)
  rw [hxy] at hkx
  change ((τ * σ)⁻¹ * (σ * τ)) x = x at hkx
  calc (σ * τ) x = (τ * σ) (((τ * σ)⁻¹ * (σ * τ)) x) := by
        rw [← AlgEquiv.mul_apply, mul_inv_cancel_left]
    _ = (τ * σ) x := by rw [hkx]

/-- The character attached via a common normal subextension. The two Artin
restriction comparisons are made over abstract fields, rather than expanding
a kernel fixed field inside a normal closure and a cyclotomic compositum. -/
private theorem exists_attached_char {K : Type u} [Field K] [NumberField K]
    {B L M : Type} [Field B] [NumberField B] [Algebra K B] [IsGalois K B]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [Algebra B L] [IsScalarTower K B L]
    [Field M] [NumberField M] [Algebra K M] [IsGalois K M]
    [Algebra B M] [IsScalarTower K B M] [IsScalarTower ℚ K M]
    (ψ : FiniteOrderHeckeCharacter K) (ξ : (L ≃ₐ[K] L) →* ℂˣ)
    (ξB : (B ≃ₐ[K] B) →* ℂˣ)
    (hξB : ∀ σ : L ≃ₐ[K] L, ξB (AlgEquiv.restrictNormalHom B σ) = ξ σ)
    (DL : ArtinData K L) (hDL : DL.𝔪 = ψ.conductor)
    (hξ : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I ψ.conductor → ψ.coeff I = ξ (DL.Art I))
    (DB : ArtinData K B) (D : ArtinData K M) :
    ∃ ξψ : fixK K M →* ℂˣ,
      (∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I (ψ.conductor * D.𝔪) →
        ψ.coeff I = ξψ ((fixKEquiv K M).symm (D.Art I))) ∧
      (ψ.IsPrincipal ↔ ξψ = 1) := by
  haveI : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  haveI : FiniteDimensional K M := Module.Finite.of_restrictScalars_finite ℚ K M
  let rM := AlgEquiv.restrictNormalHom (F := K)
    (K₁ := M)
    B
  let ξψ : fixK K M →* ℂˣ :=
    ξB.comp (rM.comp (fixKEquiv K _).toMonoidHom)
  have hlarge : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I (ψ.conductor * D.𝔪 * DB.𝔪) →
      ψ.coeff I = (ξB.comp rM) (D.Art I) := by
    intro I hI hIc
    have hc := IsCoprime.mul_right_iff.mp hIc
    have hc' := IsCoprime.mul_right_iff.mp hc.1
    have hcL : IsCoprime I DL.𝔪 := by rw [hDL]; exact hc'.1
    have h1 := restrict_art_eq (L := B) (F := L) DL DB.𝔪 DB.Art
      DB.unram DB.frob DB.mul hI (IsCoprime.mul_right hc.2 hcL)
    have h2 := restrict_art_eq (L := B)
      (F := M) D DB.𝔪
      DB.Art DB.unram DB.frob DB.mul hI (IsCoprime.mul_right hc.2 hc'.2)
    have heq : ξ (DL.Art I) = (ξB.comp rM) (D.Art I) := by
      change ξ (DL.Art I) = ξB (rM (D.Art I))
      exact (hξB (DL.Art I)).symm.trans
        ((congrArg ξB h1).trans (congrArg ξB h2.symm))
    exact (hξ I hI hc'.1).trans (congrArg (fun u : ℂˣ ↦ (u : ℂ)) heq)
  have hψArt : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I (ψ.conductor * D.𝔪) →
      ψ.coeff I = ξψ ((fixKEquiv K _).symm (D.Art I)) := by
    intro I hI hIc
    rw [coeff_eq_art_of_larger ψ D (ξB.comp rM) DB.ne_bot hlarge I hI hIc]
    show ((ξB (rM (D.Art I)) : ℂˣ) : ℂ) =
      ((ξB (rM ((fixKEquiv K _) ((fixKEquiv K _).symm (D.Art I)))) : ℂˣ) : ℂ)
    rw [MulEquiv.apply_symm_apply]
  have hψprinc : ψ.IsPrincipal ↔ ξψ = 1 := by
    have hξ1 : ψ.IsPrincipal ↔ ξ = 1 := by
      constructor
      · intro hP
        refine MonoidHom.ext fun σ ↦ ?_
        obtain ⟨I, hI, hIc, rfl⟩ := DL.surj σ
        rw [hDL] at hIc
        apply Units.ext
        rw [← hξ I hI hIc, hP I hI hIc] <;> rfl
      · intro h I hI hc
        rw [hξ I hI hc, h] <;> rfl
    rw [hξ1]
    constructor
    · intro h
      refine MonoidHom.ext fun a ↦ ?_
      obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := B)
        L (rM (fixKEquiv K _ a))
      show ξB (rM (fixKEquiv K _ a)) = 1
      rw [← hσ, hξB, h, MonoidHom.one_apply]
    · intro h
      refine MonoidHom.ext fun σ ↦ ?_
      obtain ⟨τ, hτ⟩ := AlgEquiv.restrictNormalHom_surjective (F := K)
        (K₁ := B) M
        (AlgEquiv.restrictNormalHom B σ)
      have h1 := DFunLike.congr_fun h ((fixKEquiv K _).symm τ)
      have h2 : ξψ ((fixKEquiv K _).symm τ) = ξ σ := by
        show ξB (rM (fixKEquiv K _ ((fixKEquiv K _).symm τ))) = ξ σ
        rw [MulEquiv.apply_symm_apply]
        show ξB (AlgEquiv.restrictNormalHom B τ) = ξ σ
        rw [hτ, hξB]
      have ht : ξψ ((fixKEquiv K _).symm τ) = 1 := by
        simpa only [MonoidHom.one_apply] using h1
      simpa only [MonoidHom.one_apply] using h2.symm.trans ht
  exact ⟨ξψ, hψArt, hψprinc⟩

/-- Convert failure of invariance into a witness at the abstract group level,
without elaborating conjugation in the concrete automorphism group. -/
private theorem exists_noninvariant_of_not {G : Type*} [Group G]
    (A : Subgroup G) (hA : A.Normal) (s : G) (ξ : A →* ℂˣ)
    {P : Prop}
    (hinv : P ↔ ∀ a : A, ξ ⟨s * a.1 * s⁻¹, hA.conj_mem a.1 a.2 s⟩ = ξ a)
    (hn : ¬P) :
    ∃ a : A, ξ ⟨s * a.1 * s⁻¹, hA.conj_mem a.1 a.2 s⟩ ≠ ξ a := by
  classical
  by_contra! hall
  exact hn (hinv.mpr hall)

set_option maxHeartbeats 800000 in
/-- Assemble the analytic host over an abstract number field. The cyclotomic
compositum is not unfolded when checking the dependent Artin and twist data. -/
private theorem exists_baseHostData_of_char {K : Type u} [Field K] [NumberField K] [IsGalois ℚ K]
    (hK : IsRealQuadraticField K) (ψ : FiniteOrderHeckeCharacter K) (hninv : ¬IsGaloisInvariant ψ)
    (M : Type) [Field M] [NumberField M] [IsGalois ℚ M]
    [Algebra K M] [IsScalarTower ℚ K M]
    (N : ℕ) [NeZero N] (h55N : 55440 ∣ N)
    (habM : ∀ σ τ : M ≃ₐ[K] M, σ * τ = τ * σ)
    (D : ArtinData K M)
    (hsuppN : ∀ p : ℕ, p.Prime →
      p ∣ (NumberField.discr K).natAbs * Ideal.absNorm D.𝔪 → p ∣ N)
    (ξψ : fixK K M →* ℂˣ)
    (hψArt : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I (ψ.conductor * D.𝔪) →
      ψ.coeff I = ξψ ((fixKEquiv K M).symm (D.Art I)))
    (hψprinc : ψ.IsPrincipal ↔ ξψ = 1) :
    ∃ (B : BaseHostData K ψ) (e : B.F ≃ₐ[ℚ] M), B.N_pr = N ∧
      ∀ p, e.toAlgHom.comp (B.galEquiv (B.frob p)).toAlgHom =
        (frobRat M p).toAlgHom.comp e.toAlgHom := by
  classical
  obtain ⟨s₀, N_ram, condMax, charOfArtin, twistChar, twistType, hNr, -, hNdvd, hcond, hA, hs₀,
      hcov, hArt, hinf, hinv, hprinc, ⟨hψnp, hzero⟩, htwist, hfrob⟩ :=
    artin_packet_of_char hK ψ M habM D ξψ hψArt hψprinc
  have hninvξ := exists_noninvariant_of_not (fixK K M) (fixK_normal K M)
    s₀ ξψ hinv hninv
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  let B : BaseHostData K ψ := {
      G₀ := M ≃ₐ[ℚ] M
      instGroupG₀ := inferInstance
      instFintypeG₀ := inferInstance
      instDecEqG₀ := Classical.decEq _
      A₀ := fixK K M
      instNormalA₀ := fixK_normal K M
      instDecPredA₀ := Classical.decPred _
      abelian_A₀ := hA
      s₀ := s₀
      s₀_not_mem := hs₀
      index_two_A₀ := hcov
      ξ₀ := ξψ
      noninvariant_ξ₀ := hninvξ
      N_ram := N_ram
      condMax := condMax
      N_ram_pos := hNr
      one_le_condMax := hcond
      frob := frobRat M
      charOfArtin := charOfArtin
      twistChar := twistChar
      twistType := twistType
      infType_charOfArtin := hinf
      triv_charOfArtin := hprinc
      zero_iff_charOfArtin := ⟨hψnp, hzero⟩
      twist_spec := htwist
      N_pr := N
      dvd_18480_N_pr := (by norm_num : 18480 ∣ 55440).trans h55N
      dvd_N_ram_N_pr := hNdvd N hsuppN
      N_pr_pos := hNpos
      L_pr := ℚ
      instFieldLpr := inferInstance
      instNumberFieldLpr := inferInstance
      totallyReal_Lpr := rat_isReal
      η_norm_bound := max 2 (N : ℝ)
      η_norm_bound_pos := le_trans (by norm_num) (le_max_left 2 (N : ℝ))
      F := M
      instFieldF := inferInstance
      instNumberFieldF := inferInstance
      instIsGaloisF := inferInstance
      instAlgebraKF := inferInstance
      galEquiv := MulEquiv.refl _
      mem_A₀_iff := fun g ↦ Iff.rfl
      frob_isFrobenius := hfrob
      artin_charOfArtin := fun ξ' ↦ hArt ξ' }
  refine ⟨B, AlgEquiv.refl, rfl, fun p ↦ ?_⟩
  change (AlgEquiv.refl : M ≃ₐ[ℚ] M).toAlgHom.comp (frobRat M p).toAlgHom =
    (frobRat M p).toAlgHom.comp (AlgEquiv.refl : M ≃ₐ[ℚ] M).toAlgHom
  ext x <;> rfl

/-- Assemble the geometric packet with the analytic record already abstracted. -/
private theorem fixedPacket_of_baseHost {K : Type u} [Field K] [NumberField K]
    {ψ : FiniteOrderHeckeCharacter K} (B : BaseHostData K ψ)
    (F : IntermediateField ℚ ℂ) [NumberField F] [IsGalois ℚ F]
    [NeZero B.N_pr]
    (h5040 : 5040 ∣ B.N_pr)
    (hcF : ∀ g : F ≃ₐ[ℚ] F, conjQ.restrictNormal F * g = g * conjQ.restrictNormal F)
    (habN : abelianPart F ≤ cycloC B.N_pr)
    (Y : PrincipalizedQuotient (fixedCyclo F B.N_pr) B.N_pr)
    (e : B.F ≃ₐ[ℚ] fixedCyclo F B.N_pr)
    (he : ∀ p, e.toAlgHom.comp (B.galEquiv (B.frob p)).toAlgHom =
      (frobRat (fixedCyclo F B.N_pr) p).toAlgHom.comp e.toAlgHom) :
    Nonempty (FixedPacket ψ) :=
  ⟨{
    B := B
    F := F
    instNF := inferInstance
    instGal := inferInstance
    instNeZero := inferInstance
    divisible := h5040
    central := hcF
    abelian_le := habN
    quotient := Y
    fieldEquiv := e
    frob_eq := he
  }⟩

/-- Transport the conductor before constructing the dependent packet. -/
private theorem fixedPacket_of_baseHost_eq {K : Type u} [Field K] [NumberField K]
    {ψ : FiniteOrderHeckeCharacter K} (B : BaseHostData K ψ)
    (F : IntermediateField ℚ ℂ) [NumberField F] [IsGalois ℚ F]
    (N : ℕ) [NeZero N] (hN : B.N_pr = N) (h5040 : 5040 ∣ N)
    (hcF : ∀ g : F ≃ₐ[ℚ] F, conjQ.restrictNormal F * g = g * conjQ.restrictNormal F)
    (habN : abelianPart F ≤ cycloC N)
    (Y : PrincipalizedQuotient (fixedCyclo F N) N)
    (e : B.F ≃ₐ[ℚ] fixedCyclo F N)
    (he : ∀ p, e.toAlgHom.comp (B.galEquiv (B.frob p)).toAlgHom =
      (frobRat (fixedCyclo F N) p).toAlgHom.comp e.toAlgHom) :
    Nonempty (FixedPacket ψ) := by
  subst N
  exact fixedPacket_of_baseHost B F h5040 hcF habN Y e he

/-- Build the dependent packet once the arithmetic field, real different and
character attachment have been obtained. -/
private theorem fixedPacket_of_char {K : Type u} [Field K] [NumberField K] [IsGalois ℚ K]
    (hK : IsRealQuadraticField K) (ψ : FiniteOrderHeckeCharacter K) (hninv : ¬IsGaloisInvariant ψ)
    (F : IntermediateField ℚ ℂ) [NumberField F] [IsGalois ℚ F]
    (hcF : ∀ g : F ≃ₐ[ℚ] F, conjQ.restrictNormal F * g = g * conjQ.restrictNormal F)
    (N : ℕ) [NeZero N] [Algebra K (fixedCyclo F N)] [IsScalarTower ℚ K (fixedCyclo F N)]
    (hdKN : (NumberField.discr K).natAbs ∣ N) (h55N : 55440 ∣ N)
    (hdiscN : (discr F).natAbs ∣ N) (habN : abelianPart F ≤ cycloC N)
    (γ : 𝓞 (fixedCyclo F N))
    (hγr : starRingEnd ℂ ((γ : fixedCyclo F N) : ℂ) = ((γ : fixedCyclo F N) : ℂ))
    (hγD : differentIdeal ℤ (𝓞 (fixedCyclo F N)) = Ideal.span {γ})
    (habM : ∀ σ τ : fixedCyclo F N ≃ₐ[K] fixedCyclo F N, σ * τ = τ * σ)
    (D : ArtinData K (fixedCyclo F N))
    (hDsupport : ∀ P : Ideal (𝓞 K), P.IsPrime → P ≠ ⊥ → D.𝔪 ≤ P →
      ¬Algebra.IsUnramifiedIn (𝓞 (fixedCyclo F N)) P)
    (ξψ : fixK K (fixedCyclo F N) →* ℂˣ)
    (hψArt : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I (ψ.conductor * D.𝔪) →
      ψ.coeff I = ξψ ((fixKEquiv K (fixedCyclo F N)).symm (D.Art I)))
    (hψprinc : ψ.IsPrincipal ↔ ξψ = 1) : Nonempty (FixedPacket ψ) := by
  have hs : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr (fixedCyclo F N) → p ∣ N :=
    fixedCyclo_discr_support F N hdiscN
  have hsuppN := packet_modulus_support hK D N hdKN hs hDsupport
  obtain ⟨B, e, hN, he⟩ := exists_baseHostData_of_char hK ψ hninv
    (fixedCyclo F N) N h55N habM D hsuppN ξψ hψArt hψprinc
  have hzM : zetaC N ∈ fixedCyclo F N :=
    (le_sup_right : cycloC N ≤ fixedCyclo F N) (zetaC_mem_cycloC N)
  exact fixedPacket_of_baseHost_eq B F N hN ((by norm_num : 5040 ∣ 55440).trans h55N)
    hcF habN (principalizedQuotientOfDifferent _ N hzM hs γ hγr hγD) e he

set_option maxHeartbeats 1600000 in
/-- Obtain the enlarged normal closure and its packet from the descended
character of an abstract cut-out field. -/
private theorem exists_fixedPacket_of_cutOut {K : Type u} [Field K] [NumberField K] [IsGalois ℚ K]
    (hK : IsRealQuadraticField K) (ψ : FiniteOrderHeckeCharacter K) (hninv : ¬IsGaloisInvariant ψ)
    {B L : Type} [Field B] [NumberField B] [Algebra K B] [IsGalois K B]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [Algebra B L] [IsScalarTower K B L]
    (habB : ∀ a b : B ≃ₐ[K] B, a * b = b * a)
    (ξ : (L ≃ₐ[K] L) →* ℂˣ) (ξB : (B ≃ₐ[K] B) →* ℂˣ)
    (hξB : ∀ σ : L ≃ₐ[K] L, ξB (AlgEquiv.restrictNormalHom B σ) = ξ σ)
    (DL : ArtinData K L) (hDL : DL.𝔪 = ψ.conductor)
    (hξ : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I ψ.conductor → ψ.coeff I = ξ (DL.Art I))
    (hcF : ∀ g : normalClosure ℚ B ℂ ≃ₐ[ℚ] normalClosure ℚ B ℂ,
      conjQ.restrictNormal (normalClosure ℚ B ℂ) * g = g * conjQ.restrictNormal (normalClosure ℚ B ℂ)) :
    Nonempty (FixedPacket ψ) := by
  classical
  let F := normalClosure ℚ B ℂ
  letI : NumberField F := { to_finiteDimensional := inferInstance }
  haveI : IsGalois ℚ F := ⟨⟩
  obtain ⟨N, hNZ, hdKN, h55N, hdiscN, habN, γ, hγr, hγD⟩ :=
    exists_real_different F hcF (discr K).natAbs (Int.natAbs_pos.mpr (discr_ne_zero K))
  haveI := hNZ
  obtain ⟨f₀⟩ : Nonempty (B →ₐ[ℚ] ℂ) := ⟨IsAlgClosed.lift⟩
  let φ₀ : B →ₐ[ℚ] F := (normalClosure.algHomEquiv ℚ B ℂ).symm f₀
  let ι : B →ₐ[ℚ] fixedCyclo F N :=
    (inclusion (le_sup_left : F ≤ fixedCyclo F N)).comp φ₀
  letI : Algebra B (fixedCyclo F N) := ι.toRingHom.toAlgebra
  letI : Algebra K (fixedCyclo F N) :=
    ((algebraMap B (fixedCyclo F N)).comp (algebraMap K B)).toAlgebra
  haveI : IsScalarTower K B (fixedCyclo F N) := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower ℚ K (fixedCyclo F N) :=
    IsScalarTower.of_algebraMap_eq (fun q ↦ by simp [map_ratCast])
  haveI : IsGalois K (fixedCyclo F N) := IsGalois.tower_top_of_isGalois ℚ K _
  have habM := comm_of_normalClosure_cyclo (K := K) B (fixedCyclo F N) N
    le_sup_left le_sup_right le_rfl habB
  let DB := artinData B habB
  let D := artinDataSupp (fixedCyclo F N) habM
  obtain ⟨ξψ, hψArt, hψprinc⟩ :=
    exists_attached_char (B := B) (L := L) (M := fixedCyclo F N) ψ ξ ξB hξB DL hDL hξ DB D
  exact fixedPacket_of_char hK ψ hninv F hcF N hdKN h55N hdiscN habN γ hγr hγD
    habM D (artinDataSupp_support (fixedCyclo F N) habM) ξψ hψArt hψprinc

/-- **The fixed packet exists** (readable §§5.1–5.2): the CM field cut out by `ψ`, enlarged by
Lemma 5.1 to `M₀' = F ℚ(ζ_N)` with a real different generator, carries the Artin packet of `ψ`. -/
theorem exists_fixedPacket {K : Type u} [Field K] [NumberField K] (hK : IsRealQuadraticField K)
    (ψ : FiniteOrderHeckeCharacter K) (hpar : ψ.HasParallelInfinityType)
    (hninv : ¬IsGaloisInvariant ψ) : Nonempty (FixedPacket ψ) := by
  classical
  haveI hGalK : IsGalois ℚ K := isGalois_of_quadratic hK
  obtain ⟨L, iFL, iNFL, iAlgL, iGalL, ξ, j, DL, hDL, habL, hξ, hj⟩ :=
    exists_cutOut_artinData hK ψ hpar
  letI := iFL; letI := iNFL; letI := iAlgL; letI := iGalL
  haveI : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  -- the cut-out field `B`
  letI : NumberField (IntermediateField.fixedField ξ.ker) :=
    { to_finiteDimensional := Module.Finite.of_injective
        ((IntermediateField.fixedField ξ.ker).val.restrictScalars ℚ).toLinearMap
        (IntermediateField.fixedField ξ.ker).val.injective }
  haveI : IsGalois K (IntermediateField.fixedField ξ.ker) :=
    IsGalois.of_fixedField_normal_subgroup ξ.ker
  have habB : ∀ a b : IntermediateField.fixedField ξ.ker ≃ₐ[K] IntermediateField.fixedField ξ.ker,
      a * b = b * a := fun a b ↦ by
    obtain ⟨a', rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K)
      (K₁ := IntermediateField.fixedField ξ.ker) L a
    obtain ⟨b', rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K)
      (K₁ := IntermediateField.fixedField ξ.ker) L b
    rw [← map_mul, ← map_mul, habL]
  obtain ⟨ξB, hξB⟩ := exists_char_cutOut ξ
  have hcent := cutOut_normalClosure_central ξ j hj
  exact exists_fixedPacket_of_cutOut (B := IntermediateField.fixedField ξ.ker) (L := L)
    hK ψ hninv habB ξ ξB hξB DL hDL hξ hcent.2

end Host

namespace Endgame

/-- The relative inputs, given only the uniform Selmer bound. -/
theorem relativeInputs_of_selmer
    (hselmer : ∀ (P : KParams) (D : KData P), D.SelmerBound) : RelativeInputs.{u} :=
  relativeInputs_of_fixedPackets (fun K _ _ hK ψ hpar hninv ↦
    Host.exists_fixedPacket hK ψ hpar hninv) hselmer

end Endgame

end RealQuadraticHecke
