import K.ClassField.ParallelSigns
import K.Host.RelHostDiff
import K.Host.RelFixedParamBuild

/-! Central conjugation and roots of unity of the fixed cyclotomic compositum. -/

noncomputable section

open NumberField IntermediateField

namespace RealQuadraticHecke.Host

variable (F : IntermediateField ℚ ℂ) [NumberField F] [IsGalois ℚ F]
variable (n : ℕ) [NeZero n]

abbrev fixedCyclo : IntermediateField ℚ ℂ := F ⊔ cycloC n

instance : NumberField (fixedCyclo F n) := numberField_of_fd _
instance : IsGalois ℚ (fixedCyclo F n) := ⟨⟩

lemma conjQ_sq (A : IntermediateField ℚ ℂ) [Normal ℚ A] :
    conjQ.restrictNormal A * conjQ.restrictNormal A = 1 := by
  refine AlgEquiv.ext fun x ↦ Subtype.val_injective ?_
  have hc (y : A) : ((conjQ.restrictNormal A y : A) : ℂ) = starRingEnd ℂ (y : ℂ) :=
    AlgEquiv.restrictNormal_commutes conjQ A y
  change ((conjQ.restrictNormal A (conjQ.restrictNormal A x) : A) : ℂ) = x
  rw [hc, hc]
  exact star_star _

lemma fixedCyclo_central (hF : ∀ g : F ≃ₐ[ℚ] F,
    conjQ.restrictNormal F * g = g * conjQ.restrictNormal F)
    (g : fixedCyclo F n ≃ₐ[ℚ] fixedCyclo F n) :
    conjQ.restrictNormal (fixedCyclo F n) * g = g * conjQ.restrictNormal (fixedCyclo F n) := by
  let ρ := restrictNormalHomSupProd F (cycloC n)
  have hρ : ρ (conjQ.restrictNormal (fixedCyclo F n)) =
      (conjQ.restrictNormal F, KFixedField.conjB n) := by
    refine Prod.ext (AlgEquiv.ext fun x ↦ Subtype.val_injective ?_)
      (AlgEquiv.ext fun x ↦ Subtype.val_injective ?_)
    · letI : Algebra F (fixedCyclo F n) := (inclusion le_sup_left).toAlgebra
      change (((conjQ.restrictNormal (fixedCyclo F n)).restrictNormal F x : F) : ℂ) = _
      have h := AlgEquiv.restrictNormal_commutes (conjQ.restrictNormal (fixedCyclo F n)) F x
      have h' := congrArg Subtype.val h
      change (((conjQ.restrictNormal (fixedCyclo F n)).restrictNormal F x : F) : ℂ) =
        ((conjQ.restrictNormal (fixedCyclo F n) (inclusion le_sup_left x) : fixedCyclo F n) : ℂ) at h'
      exact h'.trans ((AlgEquiv.restrictNormal_commutes conjQ (fixedCyclo F n) _).trans
        (AlgEquiv.restrictNormal_commutes conjQ F x).symm)
    · letI : Algebra (cycloC n) (fixedCyclo F n) := (inclusion le_sup_right).toAlgebra
      change (((conjQ.restrictNormal (fixedCyclo F n)).restrictNormal (cycloC n) x : cycloC n) : ℂ) = _
      have h := AlgEquiv.restrictNormal_commutes (conjQ.restrictNormal (fixedCyclo F n)) (cycloC n) x
      have h' := congrArg Subtype.val h
      change (((conjQ.restrictNormal (fixedCyclo F n)).restrictNormal (cycloC n) x : cycloC n) : ℂ) =
        ((conjQ.restrictNormal (fixedCyclo F n) (inclusion le_sup_right x) : fixedCyclo F n) : ℂ) at h'
      exact h'.trans ((AlgEquiv.restrictNormal_commutes conjQ (fixedCyclo F n) _).trans
        (AlgEquiv.restrictNormal_commutes conjQ (cycloC n) x).symm)
  apply restrictNormalHomSupProd_injective F (cycloC n)
  change ρ (_ * _) = ρ (_ * _)
  rw [map_mul, map_mul, hρ]
  exact Prod.ext (hF _) (KFixedField.gal_cyclo_comm n _ _)

/-- The chosen root of unity belongs to the fixed compositum as an algebraic integer. -/
def fixedZeta : 𝓞 (fixedCyclo F n) := intOf (zetaC n)
    ((le_sup_right : cycloC n ≤ fixedCyclo F n) (zetaC_mem_cycloC n))
    (isIntegral_of_pow_eq_one' (NeZero.pos n) (isPrimitiveRoot_zetaC n).pow_eq_one)

lemma fixedZeta_primitive : IsPrimitiveRoot (fixedZeta F n) n := by
  apply IsPrimitiveRoot.coe_submonoidClass_iff.1
  exact IsPrimitiveRoot.coe_submonoidClass_iff.1 (isPrimitiveRoot_zetaC n)

lemma fixedZeta_conj :
    (conjQ.restrictNormal (fixedCyclo F n) • fixedZeta F n) * fixedZeta F n = 1 := by
  apply RingOfIntegers.ext
  apply Subtype.val_injective
  change ((conjQ.restrictNormal (fixedCyclo F n) (fixedZeta F n : fixedCyclo F n) : fixedCyclo F n) : ℂ) * zetaC n = 1
  have hc : ((conjQ.restrictNormal (fixedCyclo F n) (fixedZeta F n : fixedCyclo F n) : fixedCyclo F n) : ℂ) =
      starRingEnd ℂ (zetaC n) := AlgEquiv.restrictNormal_commutes conjQ (fixedCyclo F n) _
  rw [hc]
  change starRingEnd ℂ (zetaC n) * zetaC n = 1
  rw [conj_zetaC, inv_mul_cancel₀ ((isPrimitiveRoot_zetaC n).ne_zero (NeZero.ne n))]

lemma fixedCyclo_totallyComplex (h4 : 4 ∣ n) : IsTotallyComplex (fixedCyclo F n) := by
  constructor
  intro v
  rw [← InfinitePlace.not_isReal_iff_isComplex]
  intro hr
  let i : fixedCyclo F n := ⟨Complex.I, by
    rw [← zetaC_pow_quarter h4]; exact pow_mem ((le_sup_right : cycloC n ≤ fixedCyclo F n) (zetaC_mem_cycloC n)) _⟩
  have hi : i ^ 2 = -1 := Subtype.ext Complex.I_sq
  have hv := ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_iff.mp hr)
  have he : starRingEnd ℂ (v.embedding i) = v.embedding i := DFunLike.congr_fun hv i
  have hs : (v.embedding i) ^ 2 = -1 := by rw [← map_pow, hi, map_neg, map_one]
  have him : (v.embedding i).im = 0 := by
    have := congrArg Complex.im he
    simp at this
    linarith
  have hre := congrArg Complex.re hs
  simp [pow_two, Complex.mul_re, him] at hre
  nlinarith [sq_nonneg (v.embedding i).re]

lemma fixedCyclo_conj_ne_one (h4 : 4 ∣ n) :
    conjQ.restrictNormal (fixedCyclo F n) ≠ 1 := by
  intro h
  have hz := fixedZeta_conj F n
  rw [h, one_smul, ← pow_two] at hz
  have hn := ((fixedZeta_primitive F n).pow_eq_one_iff_dvd 2).mp hz
  exact (by decide : ¬4 ∣ 2) (h4.trans hn)

/-- The balanced cyclotomic generator is real also at the fixed (even) conductor:
the prime `2` contributes the real factor `1/2`, with no balancing unit needed. -/
theorem exists_real_cyclo_different (h4 : 4 ∣ n) :
    ∃ θ : 𝓞 (cycloC n), differentIdeal ℤ (𝓞 (cycloC n)) = Ideal.span {θ} ∧
      starRingEnd ℂ ((θ : cycloC n) : ℂ) = ((θ : cycloC n) : ℂ) := by
  classical
  let S := n.primeFactors.erase 2
  let u : ℂ := ∏ p ∈ S, Complex.I * zetaC p ^ ((p + 1) / 2)
  have hI : Complex.I ∈ cycloC n := by
    rw [← zetaC_pow_quarter h4]
    exact pow_mem (zetaC_mem_cycloC n) _
  have hu : u ∈ cycloC n := prod_mem fun p hp ↦
    mul_mem hI (pow_mem (zetaC_prime_mem (Finset.mem_erase.mp hp).2) _)
  have hupow : u ^ (4 * n) = 1 := by
    unfold u
    rw [← Finset.prod_pow]
    refine Finset.prod_eq_one fun p hp ↦ ?_
    have hp' := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
    haveI : NeZero p := ⟨hp'.ne_zero⟩
    have hζ : zetaC p ^ (4 * n) = 1 := ((isPrimitiveRoot_zetaC p).pow_eq_one_iff_dvd _).2
      (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp hp).2) 4)
    rw [mul_pow, pow_mul Complex.I 4 n, Complex.I_pow_four, one_pow, one_mul, ← pow_mul,
      mul_comm, pow_mul, hζ, one_pow]
  let U : 𝓞 (cycloC n) := intOf u hu (isIntegral_of_pow_eq_one' (by have := NeZero.pos n; omega) hupow)
  have hU : IsUnit U := by
    apply IsUnit.of_pow_eq_one (n := 4 * n) _ (by have := NeZero.pos n; omega)
    apply RingOfIntegers.ext; apply Subtype.val_injective
    exact hupow
  obtain ⟨δ, hδ, hδcoe⟩ := differentIdeal_cycloC n
  refine ⟨U * δ, ?_, ?_⟩
  · rw [Ideal.span_singleton_mul_left_unit hU, hδ]
  · change starRingEnd ℂ (u * ((δ : cycloC n) : ℂ)) = u * ((δ : cycloC n) : ℂ)
    rw [hδcoe]
    have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, (by decide : 2 ∣ 4).trans h4, NeZero.ne n⟩
    have hz2 : zetaC 2 = -1 := (isPrimitiveRoot_zetaC 2).eq_neg_one_of_two_right
    have hbal : u * gC n = (n : ℂ) / 2 * ∏ p ∈ S, tC p := by
      unfold gC u tC S
      rw [← Finset.mul_prod_erase _ _ h2, hz2, Finset.prod_div_distrib]
      norm_num
      ring
    rw [hbal, map_mul, map_div₀, map_natCast, map_ofNat, map_prod]
    congr 1
    exact Finset.prod_congr rfl fun p hp ↦ conj_tC
      (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2) (Finset.mem_erase.mp hp).1

end RealQuadraticHecke.Host
