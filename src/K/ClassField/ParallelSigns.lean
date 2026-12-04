import K.ClassField.Packet
import K.Imported.FixedField

/-! Equality of the images of the two real inertia elements under a parallel character. -/

noncomputable section

open NumberField

namespace RealQuadraticHecke.ClassField

variable {K : Type*} [Field K] [NumberField K]

/-- The two single-negative sign elements have equal character values. -/
lemma parallel_sign_values (hK : IsRealQuadraticField K) (ψ : FiniteOrderHeckeCharacter K)
    (hpar : ψ.HasParallelInfinityType) {v w : InfinitePlace K} (hwv : w ≠ v)
    (a b : 𝓞 K) (ha : a - 1 ∈ ψ.conductor) (hb : b - 1 ∈ ψ.conductor)
    (haNeg : rv hK v (a : K) < 0) (haPos : 0 < rv hK w (a : K))
    (hbNeg : rv hK w (b : K) < 0) (hbPos : 0 < rv hK v (b : K)) :
    ψ.coeff (Ideal.span {a}) = ψ.coeff (Ideal.span {b}) := by
  have ha0 : a ≠ 0 := by intro h; simp [h] at haNeg
  have hb0 : b ≠ 0 := by intro h; simp [h] at hbNeg
  have hall : ∀ u : InfinitePlace K, u = v ∨ u = w := by
    obtain ⟨z, hz, h⟩ := exists_other_place hK v
    rcases h w with h' | h'
    · exact (hwv h').elim
    · subst z; exact h
  have hmod (x y : 𝓞 K) (hx : x - 1 ∈ ψ.conductor) (hy : y - 1 ∈ ψ.conductor) :
      x * y - 1 ∈ ψ.conductor := by
    rw [show x * y - 1 = x * (y - 1) + (x - 1) by ring]
    exact ψ.conductor.add_mem (ψ.conductor.mul_mem_left _ hy) hx
  have hnorm : 0 < Algebra.norm ℚ ((a * b : 𝓞 K) : K) := by
    exact_mod_cast (show (0 : ℝ) < ((Algebra.norm ℚ ((a * b : 𝓞 K) : K) : ℚ) : ℝ) by
      rw [norm_eq_mul_rv hK hwv hall]
      change 0 < rv hK v ((a : K) * (b : K)) * rv hK w ((a : K) * (b : K))
      rw [map_mul, map_mul]
      exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos haNeg hbPos)
        (mul_neg_of_pos_of_neg haPos hbNeg))
  have hab := hpar (a * b) (mul_ne_zero ha0 hb0) (hmod a b ha hb) hnorm
  rw [← Ideal.span_singleton_mul_span_singleton, ψ.coeff_mul] at hab
  have hbb := ψ.principal_trivial (b * b) (mul_ne_zero hb0 hb0) (hmod b b hb hb) (by
    intro u _
    rw [re_embedding_eq_rv hK]
    push_cast
    rw [map_mul]
    exact mul_self_pos.mpr (rv_ne_zero hK u (by exact_mod_cast hb0)))
  rw [← Ideal.span_singleton_mul_span_singleton, ψ.coeff_mul] at hbb
  exact mul_right_cancel₀ (coeff_ne_zero ψ (span_singleton_ne_bot hb0)
    (isCoprime_span_of_sub_one_mem hb)) (hab.trans hbb.symm)

/-- All the chosen single-negative elements have the same value, including the case of
an omitted real place (where that value is `1`). -/
theorem exists_parallel_sign (hK : IsRealQuadraticField K) (ψ : FiniteOrderHeckeCharacter K)
    (hpar : ψ.HasParallelInfinityType) :
    ∃ (a : InfinitePlace K → 𝓞 K) (s : ℂ),
      (∀ v, a v ≠ 0 ∧ a v - 1 ∈ ψ.conductor ∧ (v.embedding (a v : K)).re < 0 ∧
        ∀ w, w ≠ v → 0 < (w.embedding (a v : K)).re) ∧
      (∀ v, ψ.coeff (Ideal.span {a v}) = s) ∧
      (∀ v, v ∉ ψ.infiniteConductor → s = 1) := by
  classical
  choose a ham han hap using fun v ↦ exists_sign_element hK ψ.conductor_ne_bot v
  have ha0 : ∀ v, a v ≠ 0 := fun v h ↦ by have := han v; simp [h] at this
  obtain ⟨v₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  refine ⟨a, ψ.coeff (Ideal.span {a v₀}), ?_, ?_, ?_⟩
  · intro v
    refine ⟨ha0 v, ham v, ?_, fun w hw ↦ ?_⟩
    · rw [re_embedding_eq_rv hK]; exact han v
    · rw [re_embedding_eq_rv hK]; exact hap v w hw
  · intro v
    by_cases hv : v = v₀
    · rw [hv]
    · exact parallel_sign_values hK ψ hpar (Ne.symm hv) _ _ (ham v) (ham v₀)
        (han v) (hap v v₀ (Ne.symm hv)) (han v₀) (hap v₀ v hv)
  · intro v hv
    have h : ψ.coeff (Ideal.span {a v}) = 1 := ψ.principal_trivial _ (ha0 v) (ham v) (by
      intro w hw
      rw [re_embedding_eq_rv hK]
      exact hap v w (fun e ↦ hv (e ▸ hw)))
    by_cases he : v = v₀
    · simpa [he] using h
    · rw [← h]
      exact (parallel_sign_values hK ψ hpar (Ne.symm he) _ _ (ham v) (ham v₀)
        (han v) (hap v v₀ (Ne.symm he)) (han v₀) (hap v₀ v he)).symm

section RealArtin

variable {L : Type*} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]

/-- At every embedding of the ray class field there is a real inertia automorphism;
its image under the character is independent of the embedding. -/
theorem exists_common_real_artin (hK : IsRealQuadraticField K) (ψ : FiniteOrderHeckeCharacter K)
    (hpar : ψ.HasParallelInfinityType) (Art : Ideal (𝓞 K) → (L ≃ₐ[K] L))
    (ξ : (L ≃ₐ[K] L) →* ℂˣ)
    (hξ : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I ψ.conductor → ψ.coeff I = ξ (Art I))
    (hreal : ∀ w : InfinitePlace K, w.IsReal → w ∉ ψ.infiniteConductor → ∀ φ : L →+* ℂ,
      φ.comp (algebraMap K L) = w.embedding → ∀ x : L, starRingEnd ℂ (φ x) = φ x)
    (hconj : ∀ v ∈ ψ.infiniteConductor, ∀ a : 𝓞 K, a ≠ 0 → a - 1 ∈ ψ.conductor →
      (v.embedding (a : K)).re < 0 →
      (∀ w ∈ ψ.infiniteConductor, w ≠ v → 0 < (w.embedding (a : K)).re) → ∀ φ : L →+* ℂ,
      φ.comp (algebraMap K L) = v.embedding → ∀ x : L,
      starRingEnd ℂ (φ x) = φ (Art (Ideal.span {a}) x)) :
    ∃ s : ℂ, ∀ φ : L →+* ℂ, ∃ g : L ≃ₐ[K] L,
      (ξ g : ℂ) = s ∧ ∀ x : L, starRingEnd ℂ (φ x) = φ (g x) := by
  classical
  obtain ⟨a, s, ha, hs, hout⟩ := exists_parallel_sign hK ψ hpar
  refine ⟨s, fun φ ↦ ?_⟩
  let φK := φ.comp (algebraMap K L)
  let v := InfinitePlace.mk φK
  have hvreal : v.IsReal := hK.2 v
  have hφK : φK = v.embedding := by
    rcases InfinitePlace.embedding_mk_eq φK with h | h
    · exact h.symm
    · have hreal' : ComplexEmbedding.IsReal φK := InfinitePlace.isReal_mk_iff.mp hvreal
      rw [ComplexEmbedding.isReal_iff.mp hreal'] at h
      exact h.symm
  by_cases hv : v ∈ ψ.infiniteConductor
  · refine ⟨Art (Ideal.span {a v}), ?_, ?_⟩
    · rw [← hξ _ (span_singleton_ne_bot (ha v).1) (isCoprime_span_of_sub_one_mem (ha v).2.1)]
      exact hs v
    · exact hconj v hv _ (ha v).1 (ha v).2.1 (ha v).2.2.1 (fun w _ ↦ (ha v).2.2.2 w) φ hφK
  · refine ⟨1, ?_, ?_⟩
    · rw [hout v hv, map_one, Units.val_one]
    · simpa using hreal v hvreal hv φ hφK

end RealArtin

/-- Equal conjugations under every embedding force central conjugation on a Galois field. -/
theorem central_of_common_conj {F : Type*} [Field F] [NumberField F] [IsGalois ℚ F]
    (c : F ≃ₐ[ℚ] F) (hc : ∀ φ : F →+* ℂ, ∀ x : F,
      starRingEnd ℂ (φ x) = φ (c x)) :
    c * c = 1 ∧ ∀ g : F ≃ₐ[ℚ] F, c * g = g * c := by
  obtain ⟨φ⟩ : Nonempty (F →+* ℂ) := inferInstance
  refine ⟨?_, fun g ↦ ?_⟩
  · ext x
    apply φ.injective
    change φ (c (c x)) = φ x
    rw [← hc φ, ← hc φ]
    exact star_star _
  · ext x
    apply φ.injective
    change φ (c (g x)) = φ (g (c x))
    exact (hc φ (g x)).symm.trans (hc (φ.comp g.toRingHom) x)

/-- The normal closure in `ℂ` is normal, even though `ℂ/ℚ` is not algebraic. -/
instance normalClosure_complex_normal (B : Type*) [Field B] [NumberField B] :
    Normal ℚ (IntermediateField.normalClosure ℚ B ℂ) := by
  letI : IsNormalClosure ℚ B (IntermediateField.normalClosure ℚ B ℂ) :=
    Algebra.IsAlgebraic.isNormalClosure_normalClosure (fun x : B ↦ IsAlgClosed.splits _)
  exact IsNormalClosure.normal (K := B)

/-- Centrality passes to the normal closure inside `ℂ`: the conjugate images of `B`
generate the normal closure, and the two compositions agree on every one of them. -/
theorem central_conj_normalClosure (B : Type*) [Field B] [NumberField B]
    (j : B ≃ₐ[ℚ] B) (hj : ∀ φ : B →+* ℂ, ∀ x : B,
      starRingEnd ℂ (φ x) = φ (j x)) :
    let F := IntermediateField.normalClosure ℚ B ℂ
    let c := (Complex.conjAe.restrictScalars ℚ).restrictNormal F
    c * c = 1 ∧ ∀ g : F ≃ₐ[ℚ] F, c * g = g * c := by
  let F := IntermediateField.normalClosure ℚ B ℂ
  letI : NumberField F := { to_finiteDimensional := inferInstance }
  let c := (Complex.conjAe.restrictScalars ℚ).restrictNormal F
  have hc (x : F) : (c x : ℂ) = starRingEnd ℂ (x : ℂ) :=
    AlgEquiv.restrictNormal_commutes (Complex.conjAe.restrictScalars ℚ) F x
  change c * c = 1 ∧ ∀ g : F ≃ₐ[ℚ] F, c * g = g * c
  refine ⟨?_, fun g ↦ ?_⟩
  · ext x
    change (c (c x) : ℂ) = (x : ℂ)
    rw [hc, hc]; exact star_star _
  · let k := (g * c)⁻¹ * (c * g)
    have hk (f : B →ₐ[ℚ] F) (x : B) : k (f x) = f x := by
      have h1 : c (f x) = f (j x) := by
        apply Subtype.val_injective
        rw [hc]
        exact hj (F.val.comp f).toRingHom x
      have h2 : c (g (f x)) = g (f (j x)) := by
        apply Subtype.val_injective
        rw [hc]
        exact hj (F.val.comp (g.toAlgHom.comp f)).toRingHom x
      change ((g * c)⁻¹ * (c * g)) (f x) = f x
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, h2, ← h1, ← AlgEquiv.mul_apply]
      exact (g * c).symm_apply_apply _
    have hle : F ≤ (IntermediateField.fixedField (Subgroup.zpowers k)).map F.val := by
      rw [normalClosure_le_iff]
      rintro f _ ⟨x, rfl⟩
      let f' := (normalClosure.algHomEquiv ℚ B ℂ).symm f
      refine ⟨f' x, ?_, rfl⟩
      rintro ⟨_, n, rfl⟩
      show (k ^ n) (f' x) = f' x
      induction n using Int.induction_on with
      | zero => rfl
      | succ n ih => rw [zpow_add_one, AlgEquiv.mul_apply, hk, ih]
      | pred n ih =>
        have hi : k⁻¹ (f' x) = f' x := by
          conv_lhs => rw [← hk f' x]
          rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
        rw [zpow_sub_one, AlgEquiv.mul_apply, hi, ih]
    have hk1 : k = 1 := by
      ext x
      obtain ⟨y, hy, he⟩ := hle x.2
      have hxy : y = x := Subtype.ext he
      rw [← hxy]
      exact congrArg Subtype.val (hy ⟨k, Subgroup.mem_zpowers k⟩)
    change (g * c)⁻¹ * (c * g) = 1 at hk1
    exact (inv_mul_eq_one.mp hk1).symm

/-- On the field cut out by a character, complex conjugation is independent of the
embedding. Two lifts whose character values coincide differ by an element of the kernel. -/
theorem common_conj_on_kernel {L : Type*} [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (ξ : (L ≃ₐ[K] L) →* ℂˣ)
    (hs : ∃ s : ℂ, ∀ φ : L →+* ℂ, ∃ g : L ≃ₐ[K] L,
      (ξ g : ℂ) = s ∧ ∀ x : L, starRingEnd ℂ (φ x) = φ (g x)) :
    ∃ j : L ≃ₐ[K] L, ∀ φ : L →+* ℂ, ∀ x : IntermediateField.fixedField ξ.ker,
      starRingEnd ℂ (φ (x : L)) = φ (j (x : L)) := by
  obtain ⟨s, hs⟩ := hs
  obtain ⟨φ₀⟩ : Nonempty (L →+* ℂ) := inferInstance
  obtain ⟨j, hj, -⟩ := hs φ₀
  refine ⟨j, fun φ x ↦ ?_⟩
  obtain ⟨g, hg, hφ⟩ := hs φ
  have hξ : ξ g = ξ j := Units.ext (hg.trans hj.symm)
  have hker : j⁻¹ * g ∈ ξ.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hξ, inv_mul_cancel]
  have hx := (IntermediateField.mem_fixedField_iff _ _).mp x.2 (j⁻¹ * g) hker
  have hx' := congrArg j hx
  change j (j.symm (g (x : L))) = j (x : L) at hx'
  rw [j.apply_symm_apply] at hx'
  rw [hφ, hx']

/-! The common conjugation acts on every complex embedding of the cut-out field, not merely
those extending the same real place. -/
theorem exists_cutOut_conj (hK : IsRealQuadraticField K) (ψ : FiniteOrderHeckeCharacter K)
    (hpar : ψ.HasParallelInfinityType) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : IsGalois K L)
      (ξ : (L ≃ₐ[K] L) →* ℂˣ) (j : L ≃ₐ[K] L)
      (Art : Ideal (𝓞 K) → (L ≃ₐ[K] L)),
      (∀ σ τ : L ≃ₐ[K] L, σ * τ = τ * σ) ∧
      (∀ P : Ideal (𝓞 K), P.IsPrime → P ≠ ⊥ → IsCoprime P ψ.conductor →
        Algebra.IsUnramifiedIn (𝓞 L) P) ∧
      (∀ P : Ideal (𝓞 K), P.IsPrime → P ≠ ⊥ → IsCoprime P ψ.conductor →
        ∀ Q : Ideal (𝓞 L), Q.IsPrime → Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) Q = P →
          ∀ x : 𝓞 L, Art P • x - x ^ Ideal.absNorm P ∈ Q) ∧
      (∀ I J : Ideal (𝓞 K), I ≠ ⊥ → J ≠ ⊥ → IsCoprime I ψ.conductor →
        IsCoprime J ψ.conductor → Art (I * J) = Art I * Art J) ∧
      (∀ σ : L ≃ₐ[K] L, ∃ I : Ideal (𝓞 K), I ≠ ⊥ ∧ IsCoprime I ψ.conductor ∧ Art I = σ) ∧
      (∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I ψ.conductor → ψ.coeff I = ξ (Art I)) ∧
      (∀ φ : L →+* ℂ, ∀ x : IntermediateField.fixedField ξ.ker,
        starRingEnd ℂ (φ (x : L)) = φ (j (x : L))) := by
  obtain ⟨L, iFL, iNFL, iAlgL, iGalL, Art, hab, hun, hfr, hmul, hsurj, hker, hr, hc⟩ :=
    Imported.takagi_ray_class_field_real K ψ.conductor ψ.conductor_ne_bot ψ.infiniteConductor
      ψ.infiniteConductor_isReal
  letI := iFL; letI := iNFL; letI := iAlgL; letI := iGalL
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  obtain ⟨ξ, hξ⟩ := exists_galChar_of_rayClass ψ Art hmul hsurj hker
  obtain ⟨j, hj⟩ := common_conj_on_kernel ξ (exists_common_real_artin hK ψ hpar Art ξ hξ hr hc)
  exact ⟨L, iFL, iNFL, iAlgL, iGalL, ξ, j, Art, hab, hun, hfr, hmul, hsurj, hξ, hj⟩

/-- Restrict the common lift to the kernel fixed field, and take its normal closure. -/
theorem cutOut_normalClosure_central {L : Type*} [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (ξ : (L ≃ₐ[K] L) →* ℂˣ) (j : L ≃ₐ[K] L)
    (hj : ∀ φ : L →+* ℂ, ∀ x : IntermediateField.fixedField ξ.ker,
      starRingEnd ℂ (φ (x : L)) = φ (j (x : L))) :
    letI : NumberField (IntermediateField.fixedField ξ.ker) :=
      { to_finiteDimensional := Module.Finite.of_injective
          ((IntermediateField.fixedField ξ.ker).val.restrictScalars ℚ).toLinearMap
          (IntermediateField.fixedField ξ.ker).val.injective }
    let F := IntermediateField.normalClosure ℚ (IntermediateField.fixedField ξ.ker) ℂ
    let c := (Complex.conjAe.restrictScalars ℚ).restrictNormal F
    c * c = 1 ∧ ∀ g : F ≃ₐ[ℚ] F, c * g = g * c := by
  let B := IntermediateField.fixedField ξ.ker
  letI : NumberField B := {
    to_finiteDimensional := Module.Finite.of_injective
      (B.val.restrictScalars ℚ).toLinearMap B.val.injective }
  letI : IsGalois K B := IsGalois.of_fixedField_normal_subgroup ξ.ker
  let jB := j.restrictNormal B
  apply central_conj_normalClosure B (jB.restrictScalars ℚ)
  intro φ x
  have : FiniteDimensional B L := Module.Finite.of_restrictScalars_finite ℚ B L
  obtain ⟨Φ, hΦ⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic
    (K := ℚ) (L := B) (M := ℂ) (E := L) φ.toRatAlgHom
  have he (y : B) : Φ (y : L) = φ y := DFunLike.congr_fun hΦ y
  change starRingEnd ℂ (φ x) = φ (jB x)
  rw [← he x, ← he (jB x)]
  change starRingEnd ℂ (Φ (x : L)) = Φ (algebraMap B L (j.restrictNormal B x))
  rw [AlgEquiv.restrictNormal_commutes]
  exact hj Φ.toRingHom x

end RealQuadraticHecke.ClassField
