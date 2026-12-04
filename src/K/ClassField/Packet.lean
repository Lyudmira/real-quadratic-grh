import K.ClassField.GaloisAction
import K.ClassField.TwistPrim

/-!
# The Artin packet of a parallel Hecke character of a real quadratic field

`takagi_artin_packet` derives, from the two class field theory theorems of `K/Imported.lean`
(Artin's reciprocity law and Takagi's ray class field), everything the analytic argument uses:
the Galois closure `F` of the class field of `ψ`, `A = Gal(F/k)` abelian of index two, the Hecke
characters `charOfArtin ξ` (primitive) attached to the characters `ξ` of `A`, their quadratic twists
by `χ_{-d} ∘ N_{k/ℚ}`, and the coefficient and von Mangoldt identities (manuscript §§1.4, 1.5,
4.1–4.2, 5.1).
-/

noncomputable section

open NumberField
open scoped Pointwise

universe u v

namespace RealQuadraticHecke.ClassField

open FiniteOrderHeckeCharacter

variable {K : Type u} [Field K] [NumberField K]

/-- A character of a ray class group is a character of the Galois group of the ray class field. -/
lemma exists_galChar_of_rayClass (ψ : FiniteOrderHeckeCharacter K) {L : Type v} [Field L]
    [NumberField L] [Algebra K L] [Fintype (L ≃ₐ[K] L)] (Art : Ideal (𝓞 K) → (L ≃ₐ[K] L))
    (hmul : ∀ I J : Ideal (𝓞 K), I ≠ ⊥ → J ≠ ⊥ → IsCoprime I ψ.conductor →
      IsCoprime J ψ.conductor → Art (I * J) = Art I * Art J)
    (hsurj : ∀ σ : L ≃ₐ[K] L, ∃ I : Ideal (𝓞 K), I ≠ ⊥ ∧ IsCoprime I ψ.conductor ∧ Art I = σ)
    (hker : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I ψ.conductor →
      (Art I = 1 ↔ ∃ a b : 𝓞 K, a ≠ 0 ∧ b ≠ 0 ∧ a - 1 ∈ ψ.conductor ∧ b - 1 ∈ ψ.conductor ∧
        (∀ v ∈ ψ.infiniteConductor, 0 < (v.embedding (a : K)).re) ∧
        (∀ v ∈ ψ.infiniteConductor, 0 < (v.embedding (b : K)).re) ∧
        I * Ideal.span {b} = Ideal.span {a})) :
    ∃ ξ₀ : (L ≃ₐ[K] L) →* ℂˣ, ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I ψ.conductor →
      ψ.coeff I = ξ₀ (Art I) := by
  classical
  have hone : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I ψ.conductor → Art I = 1 →
      ψ.coeff I = 1 := by
    intro I hI hc h1
    obtain ⟨a, b, ha, hb, ha1, hb1, hpa, hpb, e⟩ := (hker I hI hc).mp h1
    have := congrArg ψ.coeff e
    rw [ψ.coeff_mul, ψ.principal_trivial a ha ha1 hpa, ψ.principal_trivial b hb hb1 hpb,
      mul_one] at this
    exact this
  have htop : Art ⊤ = 1 := by
    have := hmul ⊤ ⊤ top_ne_bot top_ne_bot (isCoprime_top_left _) (isCoprime_top_left _)
    rw [Ideal.top_mul] at this
    exact mul_eq_left.mp this.symm
  set n := Fintype.card (L ≃ₐ[K] L) with hn
  have hn1 : 1 ≤ n := Fintype.card_pos
  have hwd : ∀ I J : Ideal (𝓞 K), I ≠ ⊥ → J ≠ ⊥ → IsCoprime I ψ.conductor →
      IsCoprime J ψ.conductor → Art I = Art J → ψ.coeff I = ψ.coeff J := by
    intro I J hI hJ hIc hJc hIJ
    have hJn : ∀ m, IsCoprime (J ^ m) ψ.conductor := fun m ↦ IsCoprime.pow_left hJc
    have hArtpow : ∀ m, Art (J ^ m) = Art J ^ m := by
      intro m
      induction m with
      | zero => simp [htop, Ideal.one_eq_top]
      | succ m ih => rw [pow_succ, hmul _ _ (pow_ne_zero m hJ) hJ (hJn m) hJc, ih, pow_succ]
    have h1 : Art (I * J ^ (n - 1)) = 1 := by
      rw [hmul _ _ hI (pow_ne_zero _ hJ) hIc (hJn _), hArtpow, hIJ, ← pow_succ',
        Nat.sub_add_cancel hn1, hn, pow_card_eq_one]
    have h2 : Art (J * J ^ (n - 1)) = 1 := by
      rw [hmul _ _ hJ (pow_ne_zero _ hJ) hJc (hJn _), hArtpow, ← pow_succ',
        Nat.sub_add_cancel hn1, hn, pow_card_eq_one]
    have hJne : J ^ (n - 1) ≠ ⊥ := pow_ne_zero _ hJ
    have e1 := hone _ (mul_ne_zero hI hJne) (hIc.mul_left (hJn _)) h1
    have e2 := hone _ (mul_ne_zero hJ hJne) (hJc.mul_left (hJn _)) h2
    rw [ψ.coeff_mul] at e1 e2
    exact mul_right_cancel₀ (coeff_ne_zero ψ hJne (hJn _)) (e1.trans e2.symm)
  let pick : (L ≃ₐ[K] L) → Ideal (𝓞 K) := fun σ ↦ (hsurj σ).choose
  have hpick : ∀ σ, pick σ ≠ ⊥ ∧ IsCoprime (pick σ) ψ.conductor ∧ Art (pick σ) = σ :=
    fun σ ↦ (hsurj σ).choose_spec
  let ξ₀ : (L ≃ₐ[K] L) →* ℂˣ :=
    { toFun := fun σ ↦ Units.mk0 (ψ.coeff (pick σ)) (coeff_ne_zero ψ (hpick σ).1 (hpick σ).2.1)
      map_one' := by
        apply Units.ext
        simp only [Units.val_mk0, Units.val_one]
        rw [hwd _ ⊤ (hpick 1).1 top_ne_bot (hpick 1).2.1 (isCoprime_top_left _)
          ((hpick 1).2.2.trans htop.symm), ψ.coeff_top]
      map_mul' := by
        intro σ τ
        apply Units.ext
        simp only [Units.val_mk0, Units.val_mul]
        rw [← ψ.coeff_mul]
        refine hwd _ _ (hpick _).1 (mul_ne_zero (hpick σ).1 (hpick τ).1) (hpick _).2.1
          ((hpick σ).2.1.mul_left (hpick τ).2.1) ?_
        rw [hmul _ _ (hpick σ).1 (hpick τ).1 (hpick σ).2.1 (hpick τ).2.1, (hpick σ).2.2,
          (hpick τ).2.2, (hpick _).2.2] }
  refine ⟨ξ₀, fun I hI hc ↦ ?_⟩
  show ψ.coeff I = ψ.coeff (pick (Art I))
  exact hwd _ _ hI (hpick _).1 hc (hpick _).2.1 (hpick _).2.2.symm

/-- A nontrivial ring automorphism of `𝓞 K` is the action of the nontrivial automorphism of `K`. -/
lemma ringEquiv_eq_conjK (hK : IsRealQuadraticField K) {τ : 𝓞 K ≃+* 𝓞 K}
    (hτ : τ ≠ RingEquiv.refl (𝓞 K)) (x : 𝓞 K) : τ x = conjK hK • x := by
  let τK : K ≃+* K := IsFractionRing.ringEquivOfRingEquiv (A := 𝓞 K) (K := K) (B := 𝓞 K) (L := K) τ
  have hτK : ∀ y : 𝓞 K, τK (y : K) = ((τ y : 𝓞 K) : K) := by
    intro y
    simp only [RingOfIntegers.coe_eq_algebraMap]
    exact IsFractionRing.ringEquivOfRingEquiv_algebraMap τ y
  let g : K ≃ₐ[ℚ] K := AlgEquiv.ofRingEquiv (f := τK) (fun q ↦ by
    rw [eq_ratCast (algebraMap ℚ K), map_ratCast])
  rcases eq_one_or_conjK hK g with h | h
  · exfalso
    apply hτ
    ext y
    rw [← hτK]
    exact DFunLike.congr_fun h (y : K)
  · apply RingOfIntegers.ext
    rw [← hτK]
    exact DFunLike.congr_fun h (x : K)

lemma toRingEquiv_conjK_ne_refl (hK : IsRealQuadraticField K) :
    MulSemiringAction.toRingEquiv _ (𝓞 K) (conjK hK) ≠ RingEquiv.refl (𝓞 K) := by
  intro h
  apply conjK_ne_one hK
  haveI := isGalois_of_quadratic hK
  ext x
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  have hfix : ∀ y : 𝓞 K, conjK hK (y : K) = y := fun y ↦ by
    have := congrArg (fun z : 𝓞 K ↦ (z : K)) (RingEquiv.congr_fun h y)
    exact this
  rw [map_div₀, ← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap, hfix,
    hfix, AlgEquiv.one_apply]

lemma isTotPos_conjK (hK : IsRealQuadraticField K) {z : 𝓞 K} (hz : IsTotPos z) :
    IsTotPos (conjK hK • z) := by
  refine ⟨fun h ↦ hz.1 ?_, fun v hv ↦ ?_⟩
  · have := congrArg (fun y ↦ (conjK hK)⁻¹ • y) h
    simpa using this
  · obtain ⟨w, hwv, hall⟩ := exists_other_place hK v
    rw [re_embedding_eq_rv hK]
    show 0 < rv hK v (conjK hK (z : K))
    rw [rv_conjK hK hwv hall, ← re_embedding_eq_rv hK]
    exact hz.2 w (hK.2 w)

lemma rat_isReal (v : InfinitePlace ℚ) : v.IsReal := by
  rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
  exact Subsingleton.elim _ _

lemma map_toRingEquiv_eq_smul (g : K ≃ₐ[ℚ] K) (I : Ideal (𝓞 K)) :
    Ideal.map (MulSemiringAction.toRingEquiv _ (𝓞 K) g) I = g • I := by
  rw [Ideal.pointwise_smul_def]; rfl

lemma isFrobAt_of_isFrobeniusAt {F : Type v} [Field F] [NumberField F] {g : F ≃ₐ[ℚ] F}
    {Q : Ideal (𝓞 F)} {q : ℕ} (h : IsFrobeniusAt g Q q) : IsFrobAt g Q q := by
  intro x
  obtain ⟨y, hy, hyQ⟩ := h x
  have : g • x = y := RingOfIntegers.ext hy.symm
  rw [this]; exact hyQ

/-- The packet: all the class field theory consequences used by the analytic argument, derived
from Artin's reciprocity law and Takagi's ray class field. -/
theorem takagi_artin_packet {K : Type u} [Field K] [NumberField K]
    (hK : IsRealQuadraticField K)
    (ψ : FiniteOrderHeckeCharacter K)
    (_hpar : ψ.HasParallelInfinityType) :
    ∃ (F L₀ : Type) (_ : Field F) (_ : NumberField F) (_ : IsGalois ℚ F) (_ : Algebra K F)
      (_ : Field L₀) (_ : NumberField L₀) (_ : IsGalois ℚ L₀)
      (hL₀_real : ∀ v : InfinitePlace L₀, v.IsReal)
      (A : Subgroup (F ≃ₐ[ℚ] F)) (_ : A.Normal)
      (s₀ : F ≃ₐ[ℚ] F) (ξ_ψ : A →* ℂˣ)
      (N_ram condMax : ℕ)
      (frob : ℕ → (F ≃ₐ[ℚ] F))
      (charOfArtin : (A →* ℂˣ) → FiniteOrderHeckeCharacter K)
      (twistChar : (A →* ℂˣ) → ℕ → FiniteOrderHeckeCharacter K)
      (twistType : (A →* ℂˣ) → InfinitePlace K → Fin 2),
      0 < N_ram ∧ 1 ≤ condMax ∧
      (∀ x y : A, x * y = y * x) ∧
      s₀ ∉ A ∧
      (∀ g : F ≃ₐ[ℚ] F, g ∈ A ∨ s₀⁻¹ * g ∈ A) ∧
      (∀ g : F ≃ₐ[ℚ] F, g ∈ A ↔ ∀ k : K, g (algebraMap K F k) = algebraMap K F k) ∧
      (∀ ξ : A →* ℂˣ, IsArtinHeckeCharacter A (charOfArtin ξ) ξ) ∧
      (∀ ξ : A →* ℂˣ,
        (charOfArtin ξ).HasInfinityType (fun v ↦ ((twistType ξ v).rev : ℕ))) ∧
      (IsGaloisInvariant ψ ↔
        ∀ a : A, ξ_ψ ⟨s₀ * a.1 * s₀⁻¹, ‹A.Normal›.conj_mem a.1 a.2 s₀⟩ = ξ_ψ a) ∧
      (∀ ξ : A →* ℂˣ, (charOfArtin ξ).IsPrincipal ↔ ξ = 1) ∧
      ((¬ψ.IsPrincipal ↔ ξ_ψ ≠ 1) ∧
        ∀ s : ℂ, 0 < s.re → (¬ψ.IsPrincipal ∨ s ≠ 1) →
          (ψ.LFunction s = 0 ↔ (charOfArtin ξ_ψ).LFunction s = 0)) ∧
      (∀ (ξ : A →* ℂˣ) (d : ℕ) (hd : d.Prime), d % 8 = 7 → N_ram.Coprime d →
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
          (if hg : frob p ^ e ∈ A then
            ((ξ ⟨frob p ^ e, hg⟩ : ℂˣ) : ℂ) +
              ((ξ ⟨s₀ * (frob p ^ e) * s₀⁻¹, ‹A.Normal›.conj_mem _ hg s₀⟩ : ℂˣ) : ℂ)
          else 0) *
            (Real.log (p : ℝ) : ℂ) *
            (if p = d then 1 else (1 - (legendreSym d (p : ℤ) : ℂ) ^ e)))) ∧
      (∀ p : ℕ, p.Prime → ∃ Q : Ideal (𝓞 F), Q.IsMaximal ∧ (p : 𝓞 F) ∈ Q ∧
        IsFrobeniusAt (frob p) Q p) := by
  classical
  haveI hGalK : IsGalois ℚ K := isGalois_of_quadratic hK
  -- the ray class field of `ψ`
  obtain ⟨L, iFL, iNFL, iAlgL, iGalL, ArtL, habL, hunL, hfrL, hmulL, hsurjL, hkerL⟩ :=
    Imported.takagi_ray_class_field K ψ.conductor ψ.conductor_ne_bot ψ.infiniteConductor
      ψ.infiniteConductor_isReal
  letI := iFL; letI := iNFL; letI := iAlgL; haveI := iGalL
  haveI : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  obtain ⟨ξ₀, hξ₀⟩ := exists_galChar_of_rayClass ψ ArtL hmulL hsurjL hkerL
  -- the Galois closure `F` and `A = Gal(F/K)`
  let F : Type := galClosure L
  haveI : FiniteDimensional K F := Module.Finite.of_restrictScalars_finite ℚ K F
  have hA : ∀ x y : fixK K F, x * y = y * x := fixK_comm L habL
  have habF : ∀ σ τ : F ≃ₐ[K] F, σ * τ = τ * σ := by
    intro σ τ
    apply (fixKEquiv K F).symm.injective
    rw [map_mul, map_mul, hA]
  let D : ArtinData K F := artinData F habF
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
  let res : fixK K F →* (L ≃ₐ[K] L) := (AlgEquiv.restrictNormalHom L).comp e.toMonoidHom
  let ξψ : fixK K F →* ℂˣ := ξ₀.comp res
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
  -- ψ is attached to ξψ
  have hψArt : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I (ψ.conductor * D.𝔪) →
      ψ.coeff I = ξψ (e.symm (D.Art I)) := by
    intro I hI hc
    have hc' := IsCoprime.mul_right_iff.mp hc
    rw [hξ₀ I hI hc'.1]
    show ((ξ₀ (ArtL I) : ℂˣ) : ℂ) =
      ((ξ₀ (AlgEquiv.restrictNormalHom L (e (e.symm (D.Art I)))) : ℂˣ) : ℂ)
    rw [MulEquiv.apply_symm_apply, restrict_art_eq D ψ.conductor ArtL hunL hfrL hmulL hI hc]
  -- infinity types
  obtain ⟨eξ, heξ⟩ : ∃ eξ : (fixK K F →* ℂˣ) → InfinitePlace K → ℕ, ∀ ξ,
      (∀ v, eξ ξ v < 2) ∧ (charOfArtin ξ).HasInfinityType (eξ ξ) :=
    ⟨fun ξ ↦ (exists_hasInfinityType hK (charOfArtin ξ)).choose,
      fun ξ ↦ (exists_hasInfinityType hK (charOfArtin ξ)).choose_spec⟩
  obtain ⟨twistType, htt⟩ : ∃ t : (fixK K F →* ℂˣ) → InfinitePlace K → Fin 2,
      ∀ ξ v, t ξ v = if eξ ξ v = 0 then 1 else 0 := ⟨_, fun _ _ ↦ rfl⟩
  let twistChar : (fixK K F →* ℂˣ) → ℕ → FiniteOrderHeckeCharacter K :=
    fun ξ d ↦ if hd : d.Prime then @twist K _ _ hK (charOfArtin ξ) d ⟨hd⟩ else charOfArtin ξ
  let N_ram : ℕ := (NumberField.discr K).natAbs * Ideal.absNorm D.𝔪
  let condMax : ℕ := Ideal.absNorm D.𝔪
  have hm0 : 0 < Ideal.absNorm D.𝔪 := absNorm_pos_of_ne_bot D.ne_bot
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
  have hψprinc : ψ.IsPrincipal ↔ ξψ = 1 := by
    constructor
    · intro hP
      ext a
      obtain ⟨I, hI, hc, hIa⟩ := hsurjL (res a)
      have := hξ₀ I hI hc
      rw [hP I hI hc, hIa] at this
      exact this.symm
    · intro h I hI hc
      obtain ⟨τ, hτ⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) F (ArtL I)
      rw [hξ₀ I hI hc, ← hτ]
      have : ξψ (e.symm τ) = 1 := by rw [h]; rfl
      have h2 : ξψ (e.symm τ) = ξ₀ (AlgEquiv.restrictNormalHom L τ) := by
        show ξ₀ (AlgEquiv.restrictNormalHom L (e (e.symm τ))) = _
        rw [MulEquiv.apply_symm_apply]
      rw [← h2, this, Units.val_one]
  refine ⟨F, ℚ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, rat_isReal, fixK K F, inferInstance, s₀, ξψ, N_ram, condMax,
    frobRat F, charOfArtin, twistChar, twistType,
    Nat.mul_pos (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)) hm0, hm0, hA, hs₀A, hcov,
    fun g ↦ Iff.rfl, ?_, ?_, ?_, hprinc, ⟨?_, ?_⟩, ?_, ?_⟩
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
    have hconj := fun (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) (hc : IsCoprime I (D.𝔪 * (conjK hK • D.𝔪))) ↦
      art_smul_eq_conj hK D hs₀K hI hc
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
      hdN (dvd_mul_of_dvd_left (Int.ofNat_dvd_left.mp h) _)
    have hdm : ¬ d ∣ Ideal.absNorm D.𝔪 := fun h ↦ hdN (dvd_mul_of_dvd_right h _)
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
        hpN (dvd_mul_of_dvd_left (Int.ofNat_dvd_left.mp h) _)
      have hpm : ¬ p ∣ Ideal.absNorm D.𝔪 := fun h ↦ hpN (dvd_mul_of_dvd_right h _)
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
  · -- `frob p` is a Frobenius element at a prime above `p`
    intro p hp
    obtain ⟨Q, hQm, hpQ, hfr⟩ := frobRat_spec F hp
    refine ⟨Q, hQm, hpQ, fun x ↦ ⟨frobRat F p • x, rfl, hfr x⟩⟩

end RealQuadraticHecke.ClassField
