import K.ClassField.Frobenius
import K.ClassField.Signs

/-!
# Frobenius elements over `ℚ` and the decomposition of primes in a quadratic field

* `exists_isFrobAt_rat`: in a Galois number field `F`, every nonzero prime `Q ∋ p` has a Frobenius
  element `g ∈ Gal(F/ℚ)`, `g x ≡ x ^ p mod Q`, and `g Q = Q`.
* For a quadratic field `K` with nontrivial automorphism `σ = conjK hK` and a prime `p ∤ disc K`:
  `quad_split` (if `σ P ≠ P`: `N P = p`, `(p) = P · σ P`, and these are the primes over `p`) and
  `quad_inert` (if `σ P = P`: `(p) = P`, `N P = p²`, and `σ` is the Frobenius at `P`).
-/

noncomputable section

open NumberField
open scoped Pointwise

universe u v

namespace RealQuadraticHecke.ClassField

section rat

variable (F : Type v) [Field F] [NumberField F] [IsGalois ℚ F]

instance smulCommClass_int_ringOfIntegers : SMulCommClass (F ≃ₐ[ℚ] F) ℤ (𝓞 F) :=
  ⟨fun g n x ↦ map_zsmul (MulSemiringAction.toRingHom _ (𝓞 F) g) n x⟩

variable {F} in
lemma smul_eq_galRestrict_int (σ : F ≃ₐ[ℚ] F) (x : 𝓞 F) :
    σ • x = galRestrict ℤ ℚ F (𝓞 F) σ x := by
  apply RingOfIntegers.ext
  rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap,
    algebraMap_galRestrict_apply]
  rfl

instance isInvariant_int_ringOfIntegers : Algebra.IsInvariant ℤ (𝓞 F) (F ≃ₐ[ℚ] F) := by
  have h := Algebra.isInvariant_of_isGalois' ℤ ℚ F (𝓞 F)
  refine ⟨fun b hb ↦ h.isInvariant b fun σ' ↦ ?_⟩
  have := hb ((galRestrict ℤ ℚ F (𝓞 F)).symm σ')
  rw [smul_eq_galRestrict_int, MulEquiv.apply_symm_apply] at this
  exact this

variable {F}

lemma under_eq_span_of_mem {Q : Ideal (𝓞 F)} [Q.IsMaximal] {p : ℕ} (hp : p.Prime)
    (hpQ : (p : 𝓞 F) ∈ Q) : Q.under ℤ = Ideal.span {(p : ℤ)} := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have hle : Ideal.span {(p : ℤ)} ≤ Q.under ℤ := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.under, Ideal.mem_comap]
    simpa using hpQ
  exact (hmax.eq_of_le (Ideal.IsPrime.ne_top inferInstance) hle).symm

lemma intCast_mem_iff {Q : Ideal (𝓞 F)} [Q.IsMaximal] {p : ℕ} (hp : p.Prime)
    (hpQ : (p : 𝓞 F) ∈ Q) (n : ℤ) : (n : 𝓞 F) ∈ Q ↔ (p : ℤ) ∣ n := by
  have h := under_eq_span_of_mem hp hpQ
  rw [← Ideal.mem_span_singleton, ← h, Ideal.under, Ideal.mem_comap]
  simp

/-- Frobenius elements over `ℚ`. -/
lemma exists_isFrobAt_rat (Q : Ideal (𝓞 F)) [Q.IsMaximal] {p : ℕ} (hp : p.Prime)
    (hpQ : (p : 𝓞 F) ∈ Q) : ∃ g : F ≃ₐ[ℚ] F, IsFrobAt g Q p ∧ g • Q = Q := by
  obtain ⟨g, hg⟩ := IsArithFrobAt.exists_of_isInvariant ℤ (F ≃ₐ[ℚ] F) Q
  have hcard : Nat.card (ℤ ⧸ Q.under ℤ) = p := by
    rw [under_eq_span_of_mem hp hpQ, Int.card_ideal_quot]
  refine ⟨g, fun x ↦ ?_, IsArithFrobAt.mem_stabilizer hg⟩
  have := hg x
  rw [hcard] at this
  exact this

end rat

section quad

variable {K : Type u} [Field K] [NumberField K]

lemma isGalois_of_quadratic (hK : IsRealQuadraticField K) : IsGalois ℚ K := by
  haveI : Algebra.IsQuadraticExtension ℚ K := ⟨hK.1⟩
  infer_instance

lemma card_gal_quadratic (hK : IsRealQuadraticField K) : Fintype.card (K ≃ₐ[ℚ] K) = 2 := by
  haveI := isGalois_of_quadratic hK
  rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hK.1]

/-- The nontrivial automorphism of a quadratic field. -/
def conjK (hK : IsRealQuadraticField K) : K ≃ₐ[ℚ] K :=
  (Fintype.exists_ne_of_one_lt_card (by rw [card_gal_quadratic hK]; norm_num) 1).choose

lemma conjK_ne_one (hK : IsRealQuadraticField K) : conjK hK ≠ 1 :=
  (Fintype.exists_ne_of_one_lt_card (by rw [card_gal_quadratic hK]; norm_num) 1).choose_spec

lemma eq_one_or_conjK (hK : IsRealQuadraticField K) (g : K ≃ₐ[ℚ] K) :
    g = 1 ∨ g = conjK hK := by
  classical
  by_contra h
  push_neg at h
  have h3 : ({1, conjK hK, g} : Finset (K ≃ₐ[ℚ] K)).card = 3 :=
    Finset.card_eq_three.mpr ⟨1, conjK hK, g, (conjK_ne_one hK).symm, h.1.symm, h.2.symm, rfl⟩
  have := Finset.card_le_univ ({1, conjK hK, g} : Finset (K ≃ₐ[ℚ] K))
  rw [h3, card_gal_quadratic hK] at this
  omega

lemma conjK_mul_self (hK : IsRealQuadraticField K) : conjK hK * conjK hK = 1 := by
  rcases eq_one_or_conjK hK (conjK hK * conjK hK) with h | h
  · exact h
  · exfalso
    apply conjK_ne_one hK
    have := congrArg (· * (conjK hK)⁻¹) h
    simpa using this

lemma conjK_inv (hK : IsRealQuadraticField K) : (conjK hK)⁻¹ = conjK hK :=
  inv_eq_of_mul_eq_one_left (conjK_mul_self hK)

lemma univ_gal_quadratic (hK : IsRealQuadraticField K) :
    (Finset.univ : Finset (K ≃ₐ[ℚ] K)) = {1, conjK hK} := by
  classical
  ext g
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact eq_one_or_conjK hK g

/-- `N(x) = x · σ(x)`. -/
lemma algebraMap_norm_eq_mul_conj (hK : IsRealQuadraticField K) (x : 𝓞 K) :
    algebraMap ℤ (𝓞 K) (Algebra.norm ℤ x) = x * conjK hK • x := by
  classical
  haveI := isGalois_of_quadratic hK
  apply RingOfIntegers.ext
  have h1 : ((algebraMap ℤ (𝓞 K) (Algebra.norm ℤ x) : 𝓞 K) : K) =
      algebraMap ℚ K (Algebra.norm ℚ (x : K)) := by
    rw [← Algebra.coe_norm_int]
    simp
  rw [h1, Algebra.norm_eq_prod_automorphisms, univ_gal_quadratic hK,
    Finset.prod_pair (conjK_ne_one hK).symm, AlgEquiv.one_apply]
  rfl

/-- `σ` permutes the primes over `p`: they are `P` and `σ P`. -/
lemma eq_or_eq_conj_of_mem (hK : IsRealQuadraticField K) {p : ℕ} (hp : p.Prime)
    {P P' : Ideal (𝓞 K)} [P.IsMaximal] [P'.IsMaximal] (hpP : (p : 𝓞 K) ∈ P)
    (hpP' : (p : 𝓞 K) ∈ P') : P' = P ∨ P' = conjK hK • P := by
  haveI := isGalois_of_quadratic hK
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq ℤ (𝓞 K) (K ≃ₐ[ℚ] K) P P'
    ((under_eq_span_of_mem hp hpP).trans (under_eq_span_of_mem hp hpP').symm)
  rcases eq_one_or_conjK hK g with rfl | rfl
  · left; rw [hg, one_smul]
  · right; exact hg

lemma absNorm_span_natCast (hK : IsRealQuadraticField K) (p : ℕ) :
    Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) = p ^ 2 := by
  rw [Ideal.absNorm_span_singleton]
  have : ((p : 𝓞 K)) = algebraMap ℤ (𝓞 K) (p : ℤ) := by simp
  rw [this, Algebra.norm_algebraMap, RingOfIntegers.rank, hK.1]
  simp

lemma absNorm_conj (g : K ≃ₐ[ℚ] K) (P : Ideal (𝓞 K)) :
    Ideal.absNorm (g • P) = Ideal.absNorm P := by
  rw [Ideal.pointwise_smul_def, Ideal.absNorm_apply, Ideal.absNorm_apply,
    Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact (Nat.card_congr (Ideal.quotientEquiv P _ (MulSemiringAction.toRingEquiv _ (𝓞 K) g)
    rfl).toEquiv).symm

lemma isMaximal_smul (g : K ≃ₐ[ℚ] K) (P : Ideal (𝓞 K)) [P.IsMaximal] : (g • P).IsMaximal := by
  rw [Ideal.pointwise_smul_def]
  exact Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv _ (𝓞 K) g)

lemma natCast_mem_smul (g : K ≃ₐ[ℚ] K) {P : Ideal (𝓞 K)} {p : ℕ} (hpP : (p : 𝓞 K) ∈ P) :
    (p : 𝓞 K) ∈ g • P := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have : g⁻¹ • (p : 𝓞 K) = p := map_natCast (MulSemiringAction.toRingHom _ (𝓞 K) g⁻¹) p
  rw [this]; exact hpP

/-- At a prime over `p ∤ disc K`, the square of the prime does not divide `p`. -/
lemma not_sq_dvd_span (hK : IsRealQuadraticField K) {p : ℕ} (hp : p.Prime)
    (hdisc : ¬ (p : ℤ) ∣ discr K) {P : Ideal (𝓞 K)} [P.IsMaximal] (hpP : (p : 𝓞 K) ∈ P) :
    ¬ P ^ 2 ∣ Ideal.span {(p : 𝓞 K)} := by
  intro h
  haveI : Fact p.Prime := ⟨hp⟩
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have hmap : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 K)) = Ideal.span {(p : 𝓞 K)} := by
    rw [Ideal.map_span, Set.image_singleton]; simp
  have hne : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hp.ne_zero
  have h' : P ^ 2 ∣ (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 K)) := by rw [hmap]; exact h
  have hd := pow_sub_one_dvd_differentIdeal ℤ P 2 hne h'
  rw [show 2 - 1 = 1 from rfl, pow_one] at hd
  have hunr := (NumberField.not_dvd_discr_iff_forall_mem K (𝓞 K)
    (Nat.prime_iff_prime_int.mp hp)).mp hdisc P inferInstance (by simpa using hpP)
  exact (dvd_differentIdeal_iff.mp hd) hunr

/-- If the identity is a Frobenius element at `P ∋ p`, then `N P = p`. -/
lemma absNorm_eq_of_isFrobAt_one (hK : IsRealQuadraticField K) {p : ℕ} (hp : p.Prime)
    {P : Ideal (𝓞 K)} [hPm : P.IsMaximal] (hpP : (p : 𝓞 K) ∈ P)
    (h : IsFrobAt (1 : K ≃ₐ[ℚ] K) P p) : Ideal.absNorm P = p := by
  classical
  have hdvd : Ideal.absNorm P ∣ p ^ 2 := by
    rw [← absNorm_span_natCast hK p]
    exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem P).mpr hpP)
  obtain ⟨i, hi, hiP⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hne1 : Ideal.absNorm P ≠ 1 := fun h1 ↦ hPm.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
  letI := Ideal.Quotient.field P
  letI : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _
  have hcard : Fintype.card (𝓞 K ⧸ P) ≤ p := by
    have hp1 : 1 < p := hp.one_lt
    have hroots : (Finset.univ : Finset (𝓞 K ⧸ P)).val ⊆
        (Polynomial.X ^ p - Polynomial.X : Polynomial (𝓞 K ⧸ P)).roots := by
      intro z _
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [Polynomial.mem_roots (FiniteField.X_pow_card_sub_X_ne_zero _ hp1)]
      simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X]
      rw [← map_pow, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      have := h x
      rw [one_smul] at this
      have h2 : x ^ p - x = -(x - x ^ p) := by ring
      rw [h2]; exact P.neg_mem this
    have := Polynomial.card_le_degree_of_subset_roots hroots
    rwa [FiniteField.X_pow_card_sub_X_natDegree_eq _ hp1, Finset.card_univ] at this
  have hN : Ideal.absNorm P = Fintype.card (𝓞 K ⧸ P) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  interval_cases i
  · rw [pow_zero] at hiP; exact absurd hiP hne1
  · simpa using hiP
  · exfalso
    rw [hN] at hiP
    rw [hiP] at hcard
    nlinarith [hp.one_lt]

/-- The decomposition of an unramified prime in a quadratic field: the split case. -/
theorem quad_split (hK : IsRealQuadraticField K) {p : ℕ} (hp : p.Prime)
    (hdisc : ¬ (p : ℤ) ∣ discr K) {P : Ideal (𝓞 K)} [P.IsMaximal] (hpP : (p : 𝓞 K) ∈ P)
    (hs : conjK hK • P ≠ P) :
    Ideal.absNorm P = p ∧ Ideal.span {(p : 𝓞 K)} = P * (conjK hK • P) ∧
      ∀ P' : Ideal (𝓞 K), P'.IsMaximal → (p : 𝓞 K) ∈ P' → P' = P ∨ P' = conjK hK • P := by
  haveI := isGalois_of_quadratic hK
  haveI := isMaximal_smul (conjK hK) P
  obtain ⟨g, hg, hgP⟩ := exists_isFrobAt_rat P hp hpP
  have hg1 : g = 1 := by
    rcases eq_one_or_conjK hK g with h | h
    · exact h
    · exact absurd (h ▸ hgP) hs
  subst hg1
  have hN := absNorm_eq_of_isFrobAt_one hK hp hpP hg
  refine ⟨hN, ?_, fun P' hP' hpP' ↦ eq_or_eq_conj_of_mem hK hp hpP hpP'⟩
  have hcop : IsCoprime P (conjK hK • P) := Ideal.isCoprime_of_isMaximal (Ne.symm hs)
  have hle : Ideal.span {(p : 𝓞 K)} ≤ P * (conjK hK • P) := by
    rw [Ideal.mul_eq_inf_of_isCoprime hcop, le_inf_iff, Ideal.span_singleton_le_iff_mem,
      Ideal.span_singleton_le_iff_mem]
    exact ⟨hpP, natCast_mem_smul _ hpP⟩
  obtain ⟨C, hC⟩ := Ideal.dvd_iff_le.mpr hle
  have hnorm := congrArg Ideal.absNorm hC
  rw [map_mul, map_mul, absNorm_conj, hN, absNorm_span_natCast hK p, sq] at hnorm
  have hC1 : Ideal.absNorm C = 1 := by
    have hp0 : 0 < p * p := Nat.mul_pos hp.pos hp.pos
    have : p * p * 1 = p * p * Ideal.absNorm C := by rw [mul_one]; exact hnorm
    exact (Nat.eq_of_mul_eq_mul_left hp0 this).symm
  rw [Ideal.absNorm_eq_one_iff.mp hC1, Ideal.mul_top] at hC
  exact hC

/-- The decomposition of an unramified prime in a quadratic field: the inert case. -/
theorem quad_inert (hK : IsRealQuadraticField K) {p : ℕ} (hp : p.Prime)
    (hdisc : ¬ (p : ℤ) ∣ discr K) {P : Ideal (𝓞 K)} [hPm : P.IsMaximal] (hpP : (p : 𝓞 K) ∈ P)
    (hs : conjK hK • P = P) :
    Ideal.span {(p : 𝓞 K)} = P ∧ Ideal.absNorm P = p ^ 2 ∧ IsFrobAt (conjK hK) P p := by
  haveI := isGalois_of_quadratic hK
  have hspan : Ideal.span {(p : 𝓞 K)} = P := by
    obtain ⟨D, hD⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem P).mpr hpP)
    by_cases hDtop : D = ⊤
    · rw [hD, hDtop, Ideal.mul_top]
    · exfalso
      obtain ⟨P'', hP''m, hDP''⟩ := Ideal.exists_le_maximal D hDtop
      have hpD : (p : 𝓞 K) ∈ D := by
        have := Ideal.mem_span_singleton_self (p : 𝓞 K)
        rw [hD] at this
        exact Ideal.mul_le_right this
      have hpP'' : (p : 𝓞 K) ∈ P'' := hDP'' hpD
      have hP''P : P'' = P := by
        rcases eq_or_eq_conj_of_mem hK hp hpP hpP'' with h | h
        · exact h
        · exact h.trans hs
      apply not_sq_dvd_span hK hp hdisc hpP
      rw [hD, sq]
      exact mul_dvd_mul_left P (Ideal.dvd_iff_le.mpr (hP''P ▸ hDP''))
  have hN : Ideal.absNorm P = p ^ 2 := by rw [← hspan, absNorm_span_natCast hK p]
  refine ⟨hspan, hN, ?_⟩
  obtain ⟨g, hg, -⟩ := exists_isFrobAt_rat P hp hpP
  rcases eq_one_or_conjK hK g with h | h
  · exfalso
    subst h
    have := absNorm_eq_of_isFrobAt_one hK hp hpP hg
    rw [hN] at this
    nlinarith [hp.one_lt]
  · exact h ▸ hg

end quad

end RealQuadraticHecke.ClassField
