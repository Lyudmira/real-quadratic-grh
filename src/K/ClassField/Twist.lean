import K.ClassField.QuadDecomp
import K.ClassField.EulerFactor

/-!
# The quadratic twist `χ · (χ_{-d} ∘ N_{K/ℚ})` over a real quadratic field

For a prime `d ≡ 3 mod 4`, `χ_{-d}(n) = (n / d)` on positive integers, so the twist of a Hecke
character `χ` of `K` by `χ_{-d} ∘ N` has values `χ(I) (N I / d)`, modulus `𝔣 · (d)` and every real
place. `twist hK χ d` is this character. Its coefficients are those of `χ` times `(n / d)`
(`heckeNormCoeff_twist` etc.); if `χ` is primitive and `d ∤ N 𝔣 · disc K`, the twist is primitive
(`twist_isPrimitive`).
-/

noncomputable section

open NumberField
open scoped Pointwise

universe u

namespace RealQuadraticHecke.ClassField

open FiniteOrderHeckeCharacter

section legendre

variable (d : ℕ) [Fact d.Prime]

lemma legendreSym_congr {a b : ℤ} (h : (a : ZMod d) = (b : ZMod d)) :
    legendreSym d a = legendreSym d b := by
  unfold legendreSym; rw [h]

lemma legendreSym_neg_one_of_mod_four (hd : d % 4 = 3) : legendreSym d (-1) = -1 :=
  (legendreSym.eq_neg_one_iff d).mpr (by
    rw [Int.cast_neg, Int.cast_one, ZMod.exists_sq_eq_neg_one_iff]; omega)

lemma legendreSym_pow (a : ℤ) (n : ℕ) : legendreSym d (a ^ n) = legendreSym d a ^ n := by
  induction n with
  | zero => simp [legendreSym.at_one]
  | succ n ih => rw [pow_succ, legendreSym.mul, ih, pow_succ]

end legendre

variable {K : Type u} [Field K] [NumberField K]

lemma span_natCast_ne_top (hK : IsRealQuadraticField K) {d : ℕ} (hd : d.Prime) :
    Ideal.span {(d : 𝓞 K)} ≠ ⊤ := by
  intro h
  have := absNorm_span_natCast hK d
  rw [h, Ideal.absNorm_top] at this
  have h1 : 1 < d ^ 2 := Nat.one_lt_pow two_ne_zero hd.one_lt
  omega

lemma span_natCast_ne_bot {d : ℕ} (hd : d.Prime) : Ideal.span {(d : 𝓞 K)} ≠ ⊥ :=
  span_singleton_ne_bot (by exact_mod_cast hd.ne_zero)

/-- `d ∣ N I` exactly when `I` is not prime to `d`. -/
lemma dvd_absNorm_iff_not_isCoprime (hK : IsRealQuadraticField K) {d : ℕ} (hd : d.Prime)
    {I : Ideal (𝓞 K)} :
    d ∣ Ideal.absNorm I ↔ ¬ IsCoprime I (Ideal.span {(d : 𝓞 K)}) := by
  haveI := isGalois_of_quadratic hK
  constructor
  · intro h hc
    obtain ⟨P, hPm, hPu, hPI⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hd I h
    have hdP : (d : 𝓞 K) ∈ P := by
      have : ((d : ℤ)) ∈ P.under ℤ := by rw [hPu]; exact Ideal.mem_span_singleton_self _
      simpa [Ideal.under] using this
    have h1 : I ⊔ Ideal.span {(d : 𝓞 K)} ≤ P :=
      sup_le (Ideal.le_of_dvd hPI) ((Ideal.span_singleton_le_iff_mem P).mpr hdP)
    rw [Ideal.isCoprime_iff_sup_eq.mp hc] at h1
    exact hPm.ne_top (top_unique h1)
  · intro hc
    rw [Ideal.isCoprime_iff_sup_eq] at hc
    obtain ⟨P, hPm, hP⟩ := Ideal.exists_le_maximal _ hc
    have hdP : (d : 𝓞 K) ∈ P := le_sup_right.trans hP (Ideal.mem_span_singleton_self _)
    have hIP : I ≤ P := le_sup_left.trans hP
    have h1 : Ideal.absNorm P ∣ Ideal.absNorm I := Ideal.absNorm_dvd_absNorm_of_le hIP
    have h2 : d ∣ Ideal.absNorm P := by
      have hmem : (((Ideal.absNorm P : ℕ) : ℤ) : 𝓞 K) ∈ P := by
        simpa using Ideal.absNorm_mem P
      exact_mod_cast (intCast_mem_iff hd hdP _).mp hmem
    exact h2.trans h1

lemma legendreSym_absNorm_eq_zero_iff (hK : IsRealQuadraticField K) {d : ℕ} [hd : Fact d.Prime]
    {I : Ideal (𝓞 K)} :
    legendreSym d (Ideal.absNorm I : ℤ) = 0 ↔ ¬ IsCoprime I (Ideal.span {(d : 𝓞 K)}) := by
  rw [legendreSym.eq_zero_iff, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd_natCast,
    dvd_absNorm_iff_not_isCoprime hK hd.out]

/-- Norms of integers congruent modulo `d` are congruent modulo `d`. -/
lemma norm_congr_of_sub_mem (hK : IsRealQuadraticField K) {d : ℕ} (hd : d.Prime) {x y : 𝓞 K}
    (h : x - y ∈ Ideal.span {(d : 𝓞 K)}) :
    ((Algebra.norm ℤ x : ℤ) : ZMod d) = ((Algebra.norm ℤ y : ℤ) : ZMod d) := by
  haveI := isGalois_of_quadratic hK
  obtain ⟨P, hPm, hP⟩ := Ideal.exists_le_maximal _ (span_natCast_ne_top hK hd)
  have hdP : (d : 𝓞 K) ∈ P := hP (Ideal.mem_span_singleton_self _)
  have hmem : ((Algebra.norm ℤ y - Algebra.norm ℤ x : ℤ) : 𝓞 K) ∈ P := by
    have e : ((Algebra.norm ℤ y - Algebra.norm ℤ x : ℤ) : 𝓞 K) =
        -((x - y) * (conjK hK • x) + y * (conjK hK • (x - y))) := by
      rw [smul_sub]
      have h1 := algebraMap_norm_eq_mul_conj hK x
      have h2 := algebraMap_norm_eq_mul_conj hK y
      simp only [algebraMap_int_eq, eq_intCast] at h1 h2
      push_cast
      rw [h1, h2]
      ring
    rw [e]
    refine P.neg_mem (P.add_mem (P.mul_mem_right _ (hP h)) (P.mul_mem_left _ (hP ?_)))
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h
    have hσd : conjK hK • (d : 𝓞 K) = d :=
      map_natCast (MulSemiringAction.toRingHom _ (𝓞 K) (conjK hK)) d
    rw [← hc, smul_mul', hσd]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have := (intCast_mem_iff hd hdP _).mp hmem
  exact ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr this)

/-! ### Real embeddings and the sign of the norm -/

lemma exists_rv_eq (hK : IsRealQuadraticField K) (φ : K →+* ℝ) :
    ∃ u : InfinitePlace K, rv hK u = φ := by
  let ψ : K →+* ℂ := Complex.ofRealHom.comp φ
  have hψ : ComplexEmbedding.IsReal ψ := by
    rw [ComplexEmbedding.isReal_iff]
    ext x
    simp [ψ, ComplexEmbedding.conjugate_coe_eq]
  refine ⟨InfinitePlace.mk ψ, ?_⟩
  ext x
  have h1 := InfinitePlace.embedding_of_isReal_apply (hK.2 (InfinitePlace.mk ψ)) x
  rw [InfinitePlace.embedding_mk_eq_of_isReal hψ] at h1
  simp only [ψ, RingHom.coe_comp, Function.comp_apply, Complex.ofRealHom_eq_coe] at h1
  show (InfinitePlace.embedding_of_isReal (hK.2 _)) x = φ x
  exact_mod_cast h1

lemma rv_conjK (hK : IsRealQuadraticField K) {v w : InfinitePlace K} (hwv : w ≠ v)
    (hall : ∀ u : InfinitePlace K, u = v ∨ u = w) (x : K) :
    rv hK v (conjK hK x) = rv hK w x := by
  obtain ⟨u, hu⟩ := exists_rv_eq hK ((rv hK v).comp (conjK hK : K ≃ₐ[ℚ] K).toRingHom)
  rcases hall u with rfl | rfl
  · exfalso
    apply conjK_ne_one hK
    ext y
    have := DFunLike.congr_fun hu y
    simp only [RingHom.coe_comp, Function.comp_apply] at this
    exact ((rv hK u).injective this).symm
  · have := DFunLike.congr_fun hu x
    simp only [RingHom.coe_comp, Function.comp_apply] at this
    exact this.symm

lemma norm_eq_mul_rv (hK : IsRealQuadraticField K) {v w : InfinitePlace K} (hwv : w ≠ v)
    (hall : ∀ u : InfinitePlace K, u = v ∨ u = w) (x : K) :
    ((Algebra.norm ℚ x : ℚ) : ℝ) = rv hK v x * rv hK w x := by
  classical
  haveI := isGalois_of_quadratic hK
  have h := Algebra.norm_eq_prod_automorphisms ℚ x
  rw [univ_gal_quadratic hK, Finset.prod_pair (conjK_ne_one hK).symm, AlgEquiv.one_apply] at h
  have h2 := congrArg (rv hK v) h
  rw [map_mul, rv_conjK hK hwv hall] at h2
  rw [← h2]
  simp

lemma norm_pos_of_isTotPos (hK : IsRealQuadraticField K) {a : 𝓞 K}
    (ha : ∀ v : InfinitePlace K, 0 < (v.embedding (a : K)).re) :
    0 < Algebra.norm ℤ a := by
  obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace K))
  obtain ⟨w, hwv, hall⟩ := exists_other_place hK v
  have h := norm_eq_mul_rv hK hwv hall (a : K)
  rw [← Algebra.coe_norm_int] at h
  have hv := ha v
  have hw := ha w
  rw [re_embedding_eq_rv hK] at hv hw
  have : (0 : ℝ) < ((Algebra.norm ℤ a : ℤ) : ℝ) := by
    have := mul_pos hv hw
    rw [← h] at this
    exact_mod_cast this
  exact_mod_cast this

/-! ### The twist -/

section twist

variable (hK : IsRealQuadraticField K) (χ : FiniteOrderHeckeCharacter K) (d : ℕ) [hd : Fact d.Prime]

/-- The twist of `χ` by `χ_{-d} ∘ N_{K/ℚ}`: values `χ(I) (N I / d)`, modulus `𝔣 · (d)` and every
real place. -/
def twist : FiniteOrderHeckeCharacter K where
  conductor := χ.conductor * Ideal.span {(d : 𝓞 K)}
  conductor_ne_bot := mul_ne_zero χ.conductor_ne_bot (span_natCast_ne_bot hd.out)
  infiniteConductor := Set.univ
  infiniteConductor_isReal v _ := hK.2 v
  coeff I := χ.coeff I * (legendreSym d (Ideal.absNorm I : ℤ) : ℂ)
  coeff_top := by simp [χ.coeff_top, legendreSym.at_one]
  coeff_mul I J := by
    rw [χ.coeff_mul, map_mul, Nat.cast_mul, legendreSym.mul, Int.cast_mul]
    ring
  coeff_eq_zero_iff I := by
    rw [mul_eq_zero, χ.coeff_eq_zero_iff, Int.cast_eq_zero, IsCoprime.mul_right_iff,
      legendreSym_absNorm_eq_zero_iff hK]
    tauto
  principal_trivial a ha hmod hpos := by
    have h1 : a - 1 ∈ χ.conductor := Ideal.mul_le_left hmod
    have h2 : a - 1 ∈ Ideal.span {(d : 𝓞 K)} := Ideal.mul_le_right hmod
    rw [χ.principal_trivial a ha h1 (fun v _ ↦ hpos v (Set.mem_univ v)), one_mul]
    have hpos' : 0 < Algebra.norm ℤ a := norm_pos_of_isTotPos hK (fun v ↦ hpos v (Set.mem_univ v))
    rw [Ideal.absNorm_span_singleton]
    have hcast : (((Algebra.norm ℤ a).natAbs : ℕ) : ℤ) = Algebra.norm ℤ a :=
      Int.natAbs_of_nonneg hpos'.le
    rw [hcast, legendreSym_congr d (norm_congr_of_sub_mem hK hd.out (x := a) (y := 1) h2),
      map_one, legendreSym.at_one, Int.cast_one]
  finite_order := by
    obtain ⟨n, hn, hpow⟩ := χ.finite_order
    refine ⟨2 * n, by omega, fun I hI hc ↦ ?_⟩
    rw [IsCoprime.mul_right_iff] at hc
    have hleg : (legendreSym d (Ideal.absNorm I : ℤ)) ^ 2 = 1 := by
      apply legendreSym.sq_one
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd_natCast,
        dvd_absNorm_iff_not_isCoprime hK hd.out, not_not]
      exact hc.2
    rw [mul_pow, pow_mul' (χ.coeff I), hpow I hI hc.1, one_pow, one_mul, pow_mul, ← Int.cast_pow,
      hleg, Int.cast_one, one_pow]

lemma twist_coeff (I : Ideal (𝓞 K)) :
    (twist hK χ d).coeff I = χ.coeff I * (legendreSym d (Ideal.absNorm I : ℤ) : ℂ) := rfl

lemma twist_conductor : (twist hK χ d).conductor = χ.conductor * Ideal.span {(d : 𝓞 K)} := rfl

lemma heckeNormCoeff_twist (n : ℕ) :
    heckeNormCoeff (twist hK χ d) n = heckeNormCoeff χ n * (legendreSym d (n : ℤ) : ℂ) := by
  unfold heckeNormCoeff
  split_ifs with hn
  · simp
  · rw [← tsum_mul_right]
    refine tsum_congr fun I ↦ ?_
    rw [twist_coeff, I.2]

lemma heckeNormCoeff_twist_dual (n : ℕ) :
    heckeNormCoeff (twist hK χ d).dual n =
      heckeNormCoeff χ.dual n * (legendreSym d (n : ℤ) : ℂ) := by
  unfold heckeNormCoeff
  split_ifs with hn
  · simp
  · rw [← tsum_mul_right]
    refine tsum_congr fun I ↦ ?_
    show star ((twist hK χ d).coeff I.1) = star (χ.coeff I.1) * _
    rw [twist_coeff, I.2, star_mul']
    exact congrArg _ (map_intCast (starRingEnd ℂ) _)

lemma heckeMobiusCoeff_twist (n : ℕ) :
    heckeMobiusCoeff (twist hK χ d) n = heckeMobiusCoeff χ n * (legendreSym d (n : ℤ) : ℂ) := by
  unfold heckeMobiusCoeff
  split_ifs with hn
  · simp
  · rw [← tsum_mul_right]
    refine tsum_congr fun I ↦ ?_
    rw [twist_coeff, I.2.2]
    ring

lemma heckeVonMangoldt_twist (n : ℕ) :
    heckeVonMangoldt (twist hK χ d) n = (legendreSym d (n : ℤ) : ℂ) * heckeVonMangoldt χ n := by
  unfold heckeVonMangoldt
  split_ifs with hn
  · simp
  · rw [← tsum_mul_left]
    refine tsum_congr fun P ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have he' := (Finset.mem_filter.mp he).2
    rw [twist_coeff, mul_pow, ← Int.cast_pow, ← legendreSym_pow, ← Nat.cast_pow, he']
    ring

lemma absNorm_twist_conductor :
    (twist hK χ d).conductor.absNorm = χ.conductor.absNorm * d ^ 2 := by
  rw [twist_conductor, map_mul, absNorm_span_natCast hK d]

end twist

end RealQuadraticHecke.ClassField
