import K.ClassField.Packet
import K.Imported.FixedField

/-!
# The Artin packet of a given abelian extension

`takagi_artin_packet` takes for the Galois field the Galois closure of the ray class field. The
same construction works for any finite Galois `F / ℚ` containing `K` with `Gal(F/K)` abelian, once
`ψ` is attached to a character `ξψ` of `Gal(F/K)` through an Artin map of `F / K`
(`artin_packet_of_char`). The bad integer `N_ram` is the product of the primes dividing
`disc K · N(𝔪)`.
-/

noncomputable section

open NumberField
open scoped Pointwise

universe u

namespace RealQuadraticHecke.ClassField

open FiniteOrderHeckeCharacter

variable {K : Type u} [Field K] [NumberField K]

/-- The Artin data of Artin's reciprocity law, with a modulus supported on ramified primes. -/
def artinDataSupp (L : Type*) [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (hab : ∀ σ τ : L ≃ₐ[K] L, σ * τ = τ * σ) : ArtinData K L :=
  let h := Imported.artin_reciprocity_law_support K L hab
  { 𝔪 := h.choose
    Art := h.choose_spec.choose
    ne_bot := h.choose_spec.choose_spec.1
    unram := h.choose_spec.choose_spec.2.1
    frob := h.choose_spec.choose_spec.2.2.1
    mul := h.choose_spec.choose_spec.2.2.2.1
    surj := h.choose_spec.choose_spec.2.2.2.2.1
    principal := h.choose_spec.choose_spec.2.2.2.2.2.1 }

lemma artinDataSupp_support (L : Type*) [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (hab : ∀ σ τ : L ≃ₐ[K] L, σ * τ = τ * σ) (P : Ideal (𝓞 K)) (hP : P.IsPrime) (hP0 : P ≠ ⊥)
    (hle : (artinDataSupp L hab).𝔪 ≤ P) : ¬Algebra.IsUnramifiedIn (𝓞 L) P :=
  (Imported.artin_reciprocity_law_support K L hab).choose_spec.choose_spec.2.2.2.2.2.2 P hP hP0 hle

/-- An attachment of `ψ` to a character of `Gal(F/K)` off a larger modulus holds off
`cond(ψ) 𝔪`. -/
lemma coeff_eq_art_of_larger (ψ : FiniteOrderHeckeCharacter K) {F : Type*} [Field F]
    [NumberField F] [Algebra K F] (D : ArtinData K F) (χ : (F ≃ₐ[K] F) →* ℂˣ)
    {𝔫 : Ideal (𝓞 K)} (h𝔫 : 𝔫 ≠ ⊥)
    (h : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I (ψ.conductor * D.𝔪 * 𝔫) →
      ψ.coeff I = χ (D.Art I)) :
    ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I (ψ.conductor * D.𝔪) →
      ψ.coeff I = χ (D.Art I) := by
  intro I hI hIc
  have hJ0 : ψ.conductor * D.𝔪 ≠ ⊥ := mul_ne_zero ψ.conductor_ne_bot D.ne_bot
  obtain ⟨I', z, y, hI'0, hI'c, hz, hz1, hy, hy1, heq⟩ :=
    exists_mover (mul_ne_zero hJ0 h𝔫) (Ideal.mul_le_left) hI hIc
  have hz1' : z - 1 ∈ ψ.conductor * D.𝔪 := Ideal.mul_le_left hz1
  have hzψ : z - 1 ∈ ψ.conductor := Ideal.mul_le_left hz1'
  have hzD : z - 1 ∈ D.𝔪 := Ideal.mul_le_right hz1'
  have hyψ : y - 1 ∈ ψ.conductor := Ideal.mul_le_left hy1
  have hyD : y - 1 ∈ D.𝔪 := Ideal.mul_le_right hy1
  have hpos : ∀ {w : 𝓞 K}, IsTotPos w →
      ∀ v ∈ ψ.infiniteConductor, 0 < (v.embedding (w : K)).re :=
    fun hw v hv ↦ hw.2 v (ψ.infiniteConductor_isReal v hv)
  have hII' : ψ.coeff I = ψ.coeff I' := by
    have := congrArg ψ.coeff heq
    rwa [ψ.coeff_mul, ψ.coeff_mul, ψ.principal_trivial z hz.1 hzψ (hpos hz),
      ψ.principal_trivial y hy.1 hyψ (hpos hy), mul_one, mul_one] at this
  have hIcD : IsCoprime I D.𝔪 := isCoprime_of_le_right hIc Ideal.mul_le_right
  have hI'cD : IsCoprime I' D.𝔪 :=
    isCoprime_of_le_right hI'c (Ideal.mul_le_left.trans Ideal.mul_le_right)
  have hArt : D.Art I = D.Art I' := by
    have := congrArg D.Art heq
    rwa [D.mul _ _ hI (span_singleton_ne_bot hz.1) hIcD (isCoprime_span_of_sub_one_mem hzD),
      D.mul _ _ hI'0 (span_singleton_ne_bot hy.1) hI'cD (isCoprime_span_of_sub_one_mem hyD),
      D.principal z hz.1 hzD hz.2,
      D.principal y hy.1 hyD hy.2, mul_one, mul_one] at this
  rw [hII', hArt, h I' hI'0 hI'c]

/-- The packet of `ψ` over a given finite Galois field `F ⊇ K`, abelian over `K`, to which `ψ`
is attached through the Artin map `D` (manuscript §§1.4, 1.5, 4.1–4.2, 5.1). -/
theorem artin_packet_of_char [IsGalois ℚ K] (hK : IsRealQuadraticField K)
    (ψ : FiniteOrderHeckeCharacter K)
    (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] [Algebra K F] [IsScalarTower ℚ K F]
    (habF : ∀ σ τ : F ≃ₐ[K] F, σ * τ = τ * σ) (D : ArtinData K F)
    (ξψ : fixK K F →* ℂˣ)
    (hψArt : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I (ψ.conductor * D.𝔪) →
      ψ.coeff I = ξψ ((fixKEquiv K F).symm (D.Art I)))
    (hψprinc : ψ.IsPrincipal ↔ ξψ = 1) :
    ∃ (s₀ : F ≃ₐ[ℚ] F) (N_ram condMax : ℕ)
      (charOfArtin : (fixK K F →* ℂˣ) → FiniteOrderHeckeCharacter K)
      (twistChar : (fixK K F →* ℂˣ) → ℕ → FiniteOrderHeckeCharacter K)
      (twistType : (fixK K F →* ℂˣ) → InfinitePlace K → Fin 2),
      0 < N_ram ∧ (∀ p : ℕ, p.Prime → p ∣ N_ram →
        p ∣ (NumberField.discr K).natAbs * Ideal.absNorm D.𝔪) ∧
      (∀ m : ℕ, (∀ p : ℕ, p.Prime → p ∣ (NumberField.discr K).natAbs * Ideal.absNorm D.𝔪 →
        p ∣ m) → N_ram ∣ m) ∧ 1 ≤ condMax ∧
      (∀ x y : fixK K F, x * y = y * x) ∧
      s₀ ∉ fixK K F ∧
      (∀ g : F ≃ₐ[ℚ] F, g ∈ fixK K F ∨ s₀⁻¹ * g ∈ fixK K F) ∧
      (∀ ξ : fixK K F →* ℂˣ, IsArtinHeckeCharacter (fixK K F) (charOfArtin ξ) ξ) ∧
      (∀ ξ : fixK K F →* ℂˣ,
        (charOfArtin ξ).HasInfinityType (fun v ↦ ((twistType ξ v).rev : ℕ))) ∧
      (IsGaloisInvariant ψ ↔
        ∀ a : fixK K F, ξψ ⟨s₀ * a.1 * s₀⁻¹, (fixK_normal K F).conj_mem a.1 a.2 s₀⟩ = ξψ a) ∧
      (∀ ξ : fixK K F →* ℂˣ, (charOfArtin ξ).IsPrincipal ↔ ξ = 1) ∧
      ((¬ψ.IsPrincipal ↔ ξψ ≠ 1) ∧
        ∀ s : ℂ, 0 < s.re → (¬ψ.IsPrincipal ∨ s ≠ 1) →
          (ψ.LFunction s = 0 ↔ (charOfArtin ξψ).LFunction s = 0)) ∧
      (∀ (ξ : fixK K F →* ℂˣ) (d : ℕ) (hd : d.Prime), d % 8 = 7 → N_ram.Coprime d →
        haveI : Fact d.Prime := ⟨hd⟩
        (twistChar ξ d).IsPrimitive ∧ ¬(twistChar ξ d).IsPrincipal ∧
        (twistChar ξ d).conductor.absNorm ≤ condMax * d ^ 2 ∧
        (twistChar ξ d).HasInfinityType (fun v ↦ (twistType ξ v : ℕ)) ∧
        (∀ n : ℕ, 1 ≤ n →
          heckeNormCoeff (twistChar ξ d) n =
            heckeNormCoeff (charOfArtin ξ) n * (legendreSym d (n : ℤ) : ℂ) ∧
          heckeNormCoeff (twistChar ξ d).dual n =
            heckeNormCoeff (charOfArtin ξ).dual n * (legendreSym d (n : ℤ) : ℂ) ∧
          heckeMobiusCoeff (twistChar ξ d) n =
            heckeMobiusCoeff (charOfArtin ξ) n * (legendreSym d (n : ℤ) : ℂ)) ∧
        (∀ p : ℕ, p.Prime → p ∣ N_ram → legendreSym d (p : ℤ) = 1 →
          ∀ e : ℕ, 1 ≤ e →
            heckeVonMangoldt (charOfArtin ξ) (p ^ e) =
              heckeVonMangoldt (twistChar ξ d) (p ^ e)) ∧
        (∀ p : ℕ, p.Prime → ¬(p ∣ N_ram) → ∀ e : ℕ, 1 ≤ e →
          heckeVonMangoldt (charOfArtin ξ) (p ^ e) -
            heckeVonMangoldt (twistChar ξ d) (p ^ e) =
          (if hg : frobRat F p ^ e ∈ fixK K F then
            ((ξ ⟨frobRat F p ^ e, hg⟩ : ℂˣ) : ℂ) +
              ((ξ ⟨s₀ * (frobRat F p ^ e) * s₀⁻¹, (fixK_normal K F).conj_mem _ hg s₀⟩ : ℂˣ) : ℂ)
          else 0) *
            (Real.log (p : ℝ) : ℂ) *
            (if p = d then 1 else (1 - (legendreSym d (p : ℤ) : ℂ) ^ e)))) ∧
      (∀ p : ℕ, p.Prime → ∃ Q : Ideal (𝓞 F), Q.IsMaximal ∧ (p : 𝓞 F) ∈ Q ∧
        IsFrobeniusAt (frobRat F p) Q p) := by
  classical
  haveI : IsGalois K F := IsGalois.tower_top_of_isGalois ℚ K F
  haveI : FiniteDimensional K F := Module.Finite.of_restrictScalars_finite ℚ K F
  have hA : ∀ x y : fixK K F, x * y = y * x := by
    intro x y
    apply (fixKEquiv K F).injective
    rw [map_mul, map_mul, habF]
  -- `s₀`
  let s₀ : F ≃ₐ[ℚ] F := (conjK hK).liftNormal F
  have hs₀K : ∀ k : K, s₀ (algebraMap K F k) = algebraMap K F (conjK hK k) :=
    AlgEquiv.liftNormal_commutes (conjK hK) F
  have hs₀A : s₀ ∉ fixK K F := by
    intro h
    apply conjK_ne_one hK
    ext k
    apply (algebraMap K F).injective
    rw [← hs₀K, h k, AlgEquiv.one_apply]
  have hcov : ∀ g : F ≃ₐ[ℚ] F, g ∈ fixK K F ∨ s₀⁻¹ * g ∈ fixK K F := by
    intro g
    rcases eq_one_or_conjK hK (g.restrictNormal K) with h | h
    · exact Or.inl ((mem_fixK_iff_restrictNormal hK g).mpr h)
    · right
      intro k
      rw [AlgEquiv.mul_apply, apply_algebraMap_eq_restrictNormal K F g, h,
        inv_apply_algebraMap_of_conj hK hs₀K, ← AlgEquiv.mul_apply, conjK_mul_self,
        AlgEquiv.one_apply]
  -- characters
  let e := fixKEquiv K F
  let χ₀ : (fixK K F →* ℂˣ) → FiniteOrderHeckeCharacter K :=
    fun ξ ↦ heckeOfGal D (ξ.comp e.symm.toMonoidHom)
  let charOfArtin : (fixK K F →* ℂˣ) → FiniteOrderHeckeCharacter K :=
    fun ξ ↦ (exists_isPrimitive (χ₀ ξ)).choose
  have hcA := fun ξ ↦ (exists_isPrimitive (χ₀ ξ)).choose_spec
  have hχ₀ : ∀ ξ (P : Ideal (𝓞 K)), P ≠ ⊥ → IsCoprime P D.𝔪 →
      (χ₀ ξ).coeff P = ξ (e.symm (D.Art P)) := fun ξ P hP hc ↦ heckeOfGal_coeff D _ hP hc
  have hcoef : ∀ ξ (P : Ideal (𝓞 K)), P ≠ ⊥ → IsCoprime P D.𝔪 →
      (charOfArtin ξ).coeff P = ξ (e.symm (D.Art P)) := fun ξ P hP hc ↦ by
    rw [(hcA ξ).2.2.2.1 P hc, hχ₀ ξ P hP hc]
  have hcond : ∀ ξ, D.𝔪 ≤ (charOfArtin ξ).conductor := fun ξ ↦ (hcA ξ).2.1
  -- infinity types
  obtain ⟨eξ, heξ⟩ : ∃ eξ : (fixK K F →* ℂˣ) → InfinitePlace K → ℕ, ∀ ξ,
      (∀ v, eξ ξ v < 2) ∧ (charOfArtin ξ).HasInfinityType (eξ ξ) :=
    ⟨fun ξ ↦ (exists_hasInfinityType hK (charOfArtin ξ)).choose,
      fun ξ ↦ (exists_hasInfinityType hK (charOfArtin ξ)).choose_spec⟩
  obtain ⟨twistType, htt⟩ : ∃ t : (fixK K F →* ℂˣ) → InfinitePlace K → Fin 2,
      ∀ ξ v, t ξ v = if eξ ξ v = 0 then 1 else 0 := ⟨_, fun _ _ ↦ rfl⟩
  let twistChar : (fixK K F →* ℂˣ) → ℕ → FiniteOrderHeckeCharacter K :=
    fun ξ d ↦ if hd : d.Prime then @twist K _ _ hK (charOfArtin ξ) d ⟨hd⟩ else charOfArtin ξ
  -- the bad integer: the primes dividing `disc K · N(𝔪)`
  let N₁ : ℕ := (NumberField.discr K).natAbs * Ideal.absNorm D.𝔪
  let N_ram : ℕ := ∏ p ∈ N₁.primeFactors, p
  let condMax : ℕ := Ideal.absNorm D.𝔪
  have hm0 : 0 < Ideal.absNorm D.𝔪 := absNorm_pos_of_ne_bot D.ne_bot
  have hN₁ : N₁ ≠ 0 :=
    mul_ne_zero (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K)) hm0.ne'
  have hN_ram_pos : 0 < N_ram :=
    Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos
  have hrad : ∀ p : ℕ, p.Prime → p ∣ N₁ → p ∣ N_ram := fun p hp h ↦
    Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, h, hN₁⟩)
  have hrad' : ∀ p : ℕ, p.Prime → p ∣ N_ram → p ∣ N₁ := by
    intro p hp h
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finset_prod_iff hp.prime _).1 h
    rw [(Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq)).1 hpq]
    exact Nat.dvd_of_mem_primeFactors hq
  have hσσ : ∀ J : Ideal (𝓞 K), conjK hK • (conjK hK • J) = J := fun J ↦ by
    rw [smul_smul, conjK_mul_self, one_smul]
  have hcopσ : ∀ J X : Ideal (𝓞 K), IsCoprime J (conjK hK • X) → IsCoprime (conjK hK • J) X :=
    fun J X h ↦ by rw [← hσσ X]; exact (isCoprime_smul_iff (conjK hK)).mpr h
  -- principal characters
  have hprinc : ∀ ξ : fixK K F →* ℂˣ, (charOfArtin ξ).IsPrincipal ↔ ξ = 1 := by
    intro ξ
    constructor
    · intro hP
      have hχ₀P : (χ₀ ξ).IsPrincipal := by
        intro I hI hc
        rw [← (hcA ξ).2.2.2.1 I hc]
        exact hP I hI (isCoprime_of_le_right hc (hcond ξ))
      have h1 := (heckeOfGal_isPrincipal_iff D _).mp hχ₀P
      ext a
      have := DFunLike.congr_fun h1 (e a)
      simpa using congrArg Units.val this
    · rintro rfl I hI hc
      obtain ⟨I', hI', hI'c, hval⟩ := (hcA 1).2.2.2.2 I hI hc
      rw [hval, heckeOfGal_coeff D _ hI' hI'c]
      simp
  have hdvdm : ∀ m : ℕ, (∀ p : ℕ, p.Prime → p ∣ N₁ → p ∣ m) → N_ram ∣ m := fun m hm ↦
    Finset.prod_primes_dvd m (fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).prime)
      (fun p hp ↦ hm p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
  refine ⟨s₀, N_ram, condMax, charOfArtin, twistChar, twistType, hN_ram_pos, hrad', hdvdm, hm0, hA,
    hs₀A, hcov, ?_, ?_, ?_, hprinc, ⟨?_, ?_⟩, ?_, ?_⟩
  · -- the Artin correspondence
    intro ξ
    refine ⟨Ideal.absNorm D.𝔪, hm0, fun P hP hP0 hN Q hQ hQP g hg ↦ ?_⟩
    have hPc : IsCoprime P D.𝔪 := by
      rw [Ideal.isCoprime_iff_sup_eq]
      by_contra hne
      haveI := hP.isMaximal hP0
      have hle : D.𝔪 ≤ P :=
        le_sup_right.trans ((Ideal.IsMaximal.eq_of_le inferInstance hne le_sup_left).symm.le)
      exact hN (hle (Ideal.absNorm_mem _))
    rw [hcoef ξ P hP0 hPc]
    have := D.eq_art hP hP0 hPc hQP (isFrobAt_fixKEquiv (g := g) (isFrobAt_of_isFrobeniusAt hg))
    rw [← this, MulEquiv.symm_apply_apply]
  · -- the infinity type of `charOfArtin ξ`
    intro ξ
    refine HasInfinityType.congr (heξ ξ).2 (fun v ↦ ?_)
    have hlt := (heξ ξ).1 v
    rw [htt]
    split_ifs with h
    · rw [h]; rfl
    · have : eξ ξ v = 1 := by omega
      rw [this]; rfl
  · -- Galois invariance
    have hconj := fun (I : Ideal (𝓞 K)) (hI : I ≠ ⊥)
      (hc : IsCoprime I (D.𝔪 * (conjK hK • D.𝔪))) ↦ art_smul_eq_conj hK D hs₀K hI hc
    constructor
    · rintro ⟨τ, hτ, hinv⟩ a
      obtain rfl : τ = MulSemiringAction.toRingEquiv _ (𝓞 K) (conjK hK) :=
        RingEquiv.ext (ringEquiv_eq_conjK hK hτ)
      simp only [map_toRingEquiv_eq_smul] at hinv
      have h𝔫 : ψ.conductor * (conjK hK • ψ.conductor) * (conjK hK • D.𝔪) ≠ ⊥ :=
        mul_ne_zero (mul_ne_zero ψ.conductor_ne_bot (smul_ideal_ne_bot _ ψ.conductor_ne_bot))
          (smul_ideal_ne_bot _ D.ne_bot)
      obtain ⟨I, hI, hIc, hIa⟩ := D.exists_art_eq (e a) h𝔫
      have hc := IsCoprime.mul_right_iff.mp hIc
      have hc2 := IsCoprime.mul_right_iff.mp hc.2
      have hc3 := IsCoprime.mul_right_iff.mp hc2.1
      have ha : a = e.symm (D.Art I) := by rw [hIa, MulEquiv.symm_apply_apply]
      have hconja : (⟨s₀ * a.1 * s₀⁻¹, (fixK_normal K F).conj_mem a.1 a.2 s₀⟩ : fixK K F) =
          e.symm (D.Art (conjK hK • I)) := by
        apply Subtype.ext
        rw [hconj I hI (IsCoprime.mul_right hc.1 hc2.2), ← ha]
      rw [hconja]
      have h1 : ψ.coeff I = ξψ (e.symm (D.Art I)) := hψArt I hI (IsCoprime.mul_right hc3.1 hc.1)
      have h2 : ψ.coeff (conjK hK • I) = ξψ (e.symm (D.Art (conjK hK • I))) :=
        hψArt _ (smul_ideal_ne_bot _ hI)
          (IsCoprime.mul_right (hcopσ _ _ hc3.2) (hcopσ _ _ hc2.2))
      have h3 : ψ.coeff (conjK hK • I) = ψ.coeff I := hinv I hc3.1 hc3.2
      apply Units.ext
      rw [← h2, h3, h1, ← ha]
    · intro hinv
      refine ⟨MulSemiringAction.toRingEquiv _ (𝓞 K) (conjK hK), toRingEquiv_conjK_ne_refl hK, ?_⟩
      intro I hI1 hI2
      rw [map_toRingEquiv_eq_smul] at hI2 ⊢
      by_cases hI0 : I = ⊥
      · rw [hI0, smul_ideal_bot]
      set J₀ := ψ.conductor * (conjK hK • ψ.conductor) with hJ₀
      have hIJ₀ : IsCoprime I J₀ := IsCoprime.mul_right hI1 hI2
      have h𝔪' : J₀ * (D.𝔪 * (conjK hK • D.𝔪)) ≠ ⊥ :=
        mul_ne_zero (mul_ne_zero ψ.conductor_ne_bot (smul_ideal_ne_bot _ ψ.conductor_ne_bot))
          (mul_ne_zero D.ne_bot (smul_ideal_ne_bot _ D.ne_bot))
      obtain ⟨I', z, y, hI'0, hI'c, hz, hz1, hy, hy1, heq⟩ :=
        exists_mover h𝔪' (Ideal.mul_le_left : J₀ * (D.𝔪 * (conjK hK • D.𝔪)) ≤ J₀) hI0 hIJ₀
      have hJ₀le : J₀ ≤ ψ.conductor := by rw [hJ₀]; exact Ideal.mul_le_left
      have hz1' : z - 1 ∈ J₀ := Ideal.mul_le_left hz1
      have hσJ₀ : conjK hK • J₀ ≤ ψ.conductor := by
        rw [hJ₀, smul_ideal_mul, hσσ]; exact Ideal.mul_le_right
      have hpos : ∀ {w : 𝓞 K}, IsTotPos w →
          ∀ v ∈ ψ.infiniteConductor, 0 < (v.embedding (w : K)).re :=
        fun hw v hv ↦ hw.2 v (ψ.infiniteConductor_isReal v hv)
      have hσmem : ∀ {w : 𝓞 K}, w - 1 ∈ J₀ → conjK hK • w - 1 ∈ ψ.conductor := by
        intro w hw
        have := Ideal.smul_mem_pointwise_smul (conjK hK) _ J₀ hw
        rw [smul_sub, smul_one] at this
        exact hσJ₀ this
      have hII' : ψ.coeff I = ψ.coeff I' := by
        have := congrArg ψ.coeff heq
        rwa [ψ.coeff_mul, ψ.coeff_mul, ψ.principal_trivial z hz.1 (hJ₀le hz1') (hpos hz),
          ψ.principal_trivial y hy.1 (hJ₀le hy1) (hpos hy), mul_one, mul_one] at this
      have hσII' : ψ.coeff (conjK hK • I) = ψ.coeff (conjK hK • I') := by
        have := congrArg (fun J ↦ ψ.coeff (conjK hK • J)) heq
        simp only [smul_ideal_mul, smul_span_singleton] at this
        rwa [ψ.coeff_mul, ψ.coeff_mul,
          ψ.principal_trivial _ (isTotPos_conjK hK hz).1 (hσmem hz1') (hpos (isTotPos_conjK hK hz)),
          ψ.principal_trivial _ (isTotPos_conjK hK hy).1 (hσmem hy1) (hpos (isTotPos_conjK hK hy)),
          mul_one, mul_one] at this
      have hc := IsCoprime.mul_right_iff.mp hI'c
      have hc1 := IsCoprime.mul_right_iff.mp hc.1
      have hc2 := IsCoprime.mul_right_iff.mp hc.2
      have h1 : ψ.coeff I' = ξψ (e.symm (D.Art I')) :=
        hψArt I' hI'0 (IsCoprime.mul_right hc1.1 hc2.1)
      have h2 : ψ.coeff (conjK hK • I') = ξψ (e.symm (D.Art (conjK hK • I'))) :=
        hψArt _ (smul_ideal_ne_bot _ hI'0)
          (IsCoprime.mul_right (hcopσ _ _ hc1.2) (hcopσ _ _ hc2.2))
      have h3 : e.symm (D.Art (conjK hK • I')) =
          ⟨s₀ * (e.symm (D.Art I')).1 * s₀⁻¹,
            (fixK_normal K F).conj_mem _ (e.symm (D.Art I')).2 s₀⟩ :=
        Subtype.ext (hconj I' hI'0 (IsCoprime.mul_right hc2.1 hc2.2))
      rw [hσII', h2, h3, hinv, ← h1, hII']
  · -- non-principality
    rw [not_iff_not]; exact hψprinc
  · -- zeros of `ψ` and of `charOfArtin ξψ`
    intro s hs hpole
    by_cases hs1 : 1 ≤ s.re
    · have h1 := Imported.heckeLFunction_ne_zero_of_one_le_re ψ s hs1 hpole
      have h2 : (charOfArtin ξψ).LFunction s ≠ 0 :=
        Imported.heckeLFunction_ne_zero_of_one_le_re _ s hs1
          (hpole.imp (fun h hP ↦ h (hψprinc.mpr ((hprinc ξψ).mp hP))) id)
      exact ⟨fun h ↦ absurd h h1, fun h ↦ absurd h h2⟩
    · have hs1' : s ≠ 1 := fun h ↦ hs1 (by rw [h]; simp)
      refine LFunction_eq_zero_iff_of_coeff_eq (𝔫 := ψ.conductor * D.𝔪)
        (mul_ne_zero ψ.conductor_ne_bot D.ne_bot) (fun I hI ↦ ?_) hs hs1'
      by_cases hI0 : I = ⊥
      · rw [hI0, coeff_bot, coeff_bot]
      · rw [hψArt I hI0 hI, hcoef ξψ I hI0 (IsCoprime.mul_right_iff.mp hI).2]
  · -- the twists
    intro ξ d hd hd8 hcop
    haveI : Fact d.Prime := ⟨hd⟩
    have htw : twistChar ξ d = twist hK (charOfArtin ξ) d := dif_pos hd
    rw [htw]
    have hd4 : d % 4 = 3 := by omega
    have hdN : ¬ d ∣ N_ram := fun h ↦ by
      have := Nat.Coprime.eq_one_of_dvd hcop.symm h
      exact hd.one_lt.ne' this
    have hdisc : ¬ (d : ℤ) ∣ discr K := fun h ↦
      hdN (hrad d hd (dvd_mul_of_dvd_left (Int.ofNat_dvd_left.mp h) _))
    have hdm : ¬ d ∣ Ideal.absNorm D.𝔪 := fun h ↦ hdN (hrad d hd (dvd_mul_of_dvd_right h _))
    have hcondvd : Ideal.absNorm (charOfArtin ξ).conductor ∣ Ideal.absNorm D.𝔪 :=
      Ideal.absNorm_dvd_absNorm_of_le (hcond ξ)
    have hcopc : IsCoprime (charOfArtin ξ).conductor (Ideal.span {(d : 𝓞 K)}) := by
      by_contra h
      exact hdm (((dvd_absNorm_iff_not_isCoprime hK hd).mpr h).trans hcondvd)
    refine ⟨twist_isPrimitive hK _ (hcA ξ).1 d hd4 hdisc hcopc,
      twist_not_isPrincipal hK _ (hcA ξ).1 d hd4 hdisc hcopc, ?_, ?_,
      fun n _ ↦ ⟨heckeNormCoeff_twist hK _ d n, heckeNormCoeff_twist_dual hK _ d n,
        heckeMobiusCoeff_twist hK _ d n⟩, ?_, ?_⟩
    · rw [absNorm_twist_conductor]
      exact Nat.mul_le_mul_right _ (Nat.le_of_dvd hm0 hcondvd)
    · refine HasInfinityType.congr (hasInfinityType_twist hK _ d hd4 (heξ ξ).2) (fun v ↦ ?_)
      have hlt := (heξ ξ).1 v
      rw [htt]
      split_ifs with h
      · rw [h]; rfl
      · have : eξ ξ v = 1 := by omega
        rw [this]; rfl
    · intro p _ _ hleg e' _
      rw [heckeVonMangoldt_twist, Nat.cast_pow, legendreSym_pow, hleg, one_pow, Int.cast_one,
        one_mul]
    · intro p hp hpN e' he'
      have hpdisc : ¬ (p : ℤ) ∣ discr K := fun h ↦
        hpN (hrad p hp (dvd_mul_of_dvd_left (Int.ofNat_dvd_left.mp h) _))
      have hpm : ¬ p ∣ Ideal.absNorm D.𝔪 := fun h ↦ hpN (hrad p hp (dvd_mul_of_dvd_right h _))
      rw [heckeVonMangoldt_twist, vonMangoldt_eq_trace hK D hs₀K hA hcov ξ (charOfArtin ξ)
        (fun P _ hP0 hPc ↦ hcoef ξ P hP0 hPc) hp hpdisc hpm he', Nat.cast_pow, legendreSym_pow]
      by_cases hpd : p = d
      · rw [if_pos hpd]
        have h0 : legendreSym d (p : ℤ) = 0 := (legendreSym.eq_zero_iff d _).mpr (by simp [hpd])
        rw [h0, zero_pow (by omega), Int.cast_zero]
        ring
      · rw [if_neg hpd]
        push_cast
        ring
  · -- `frobRat F p` is a Frobenius element at a prime above `p`
    intro p hp
    obtain ⟨Q, hQm, hpQ, hfr⟩ := frobRat_spec F hp
    refine ⟨Q, hQm, hpQ, fun x ↦ ⟨frobRat F p • x, rfl, hfr x⟩⟩

end RealQuadraticHecke.ClassField
