import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Cyclotomic subfields of `ℂ` and the support of discriminants (host family, readable §5.3–5.5)

* `Host.zetaC n = exp(2πi/n)`, `Host.cycloC n = ℚ(ζ_n) ⊆ ℂ`: cyclotomic, Galois, of degree `φ(n)`,
  with `|disc ℚ(ζ_n)| ∣ n ^ φ(n)`;
* `Host.natAbs_discr_dvd_of_natCast_mem_differentIdeal`: if `n ∈ 𝔇(𝓞_T/𝓞_F)` for a tower `T/F`
  of number fields, then `|disc T| ∣ (n |disc F|)^{[T:ℚ]}`;
* `Host.natCast_mem_differentIdeal_of_pow_eq_one`: if `T = F(ξ)` with `ξ^m = 1`, then
  `m ∈ 𝔇(𝓞_T/𝓞_F)` (the relative different divides the derivative of `X^m − 1` at `ξ`).
-/

noncomputable section

open NumberField Polynomial IntermediateField

namespace RealQuadraticHecke.Host

/-- The primitive `n`-th root of unity `exp(2πi/n)` in `ℂ`. -/
def zetaC (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)

lemma isPrimitiveRoot_zetaC (n : ℕ) [NeZero n] : IsPrimitiveRoot (zetaC n) n :=
  Complex.isPrimitiveRoot_exp n (NeZero.ne n)

lemma isIntegral_zetaC (n : ℕ) [NeZero n] : IsIntegral ℚ (zetaC n) :=
  ((isPrimitiveRoot_zetaC n).isIntegral (NeZero.pos n)).tower_top

/-- The cyclotomic field `ℚ(ζ_n) ⊆ ℂ`. -/
def cycloC (n : ℕ) : IntermediateField ℚ ℂ := ℚ⟮zetaC n⟯

lemma zetaC_mem_cycloC (n : ℕ) : zetaC n ∈ cycloC n := mem_adjoin_simple_self ℚ _

instance (n : ℕ) [NeZero n] : IsCyclotomicExtension {n} ℚ (cycloC n) := by
  change IsCyclotomicExtension {n} ℚ (IntermediateField.adjoin ℚ {zetaC n}).toSubalgebra
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (isIntegral_zetaC n).isAlgebraic]
  exact (isPrimitiveRoot_zetaC n).adjoin_isCyclotomicExtension ℚ

instance (n : ℕ) [NeZero n] : FiniteDimensional ℚ (cycloC n) :=
  adjoin.finiteDimensional (isIntegral_zetaC n)

instance (n : ℕ) [NeZero n] : NumberField (cycloC n) where
  to_finiteDimensional := inferInstance

instance (n : ℕ) [NeZero n] : IsGalois ℚ (cycloC n) := IsCyclotomicExtension.isGalois {n} ℚ _

lemma finrank_cycloC (n : ℕ) [NeZero n] : Module.finrank ℚ (cycloC n) = n.totient :=
  IsCyclotomicExtension.Rat.finrank n _

/-- `|disc ℚ(ζ_n)|` divides `n ^ φ(n)`. -/
lemma natAbs_discr_cycloC_dvd (n : ℕ) [NeZero n] :
    (discr (cycloC n)).natAbs ∣ n ^ n.totient := by
  rw [IsCyclotomicExtension.Rat.natAbs_discr n (cycloC n)]
  exact Nat.div_dvd_of_dvd (Nat.prod_primeFactors_pow_totient_ediv_dvd (NeZero.pos n))

/-- A prime dividing `disc ℚ(ζ_n)` divides `n`. -/
lemma prime_dvd_of_dvd_discr_cycloC (n : ℕ) [NeZero n] {p : ℕ} (hp : p.Prime)
    (h : (p : ℤ) ∣ discr (cycloC n)) : p ∣ n := by
  have h1 : p ∣ (discr (cycloC n)).natAbs := Int.natCast_dvd.1 h
  exact hp.dvd_of_dvd_pow (h1.trans (natAbs_discr_cycloC_dvd n))

/-! ### Powers and products of the roots `ζ_n` -/

lemma zetaC_mul_pow (m n : ℕ) [NeZero m] [NeZero n] :
    zetaC (m * n) ^ m = zetaC n := by
  unfold zetaC
  rw [← Complex.exp_nat_mul]
  congr 1
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  push_cast
  field_simp

lemma zetaC_mul_eq (m n : ℕ) [NeZero m] [NeZero n] {u v : ℤ} (h : u * m + v * n = 1) :
    zetaC (m * n) = zetaC n ^ u * zetaC m ^ v := by
  unfold zetaC
  rw [← Complex.exp_int_mul, ← Complex.exp_int_mul, ← Complex.exp_add]
  congr 1
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have h' : (u : ℂ) * m + v * n = 1 := by exact_mod_cast h
  have e : (u : ℂ) * (2 * Real.pi * Complex.I / n) + v * (2 * Real.pi * Complex.I / m) =
      2 * Real.pi * Complex.I * ((u * m + v * n) / (m * n)) := by
    field_simp
  rw [e, h']
  push_cast
  try ring

lemma conj_zetaC (m : ℕ) [NeZero m] : starRingEnd ℂ (zetaC m) = (zetaC m)⁻¹ := by
  have h := (isPrimitiveRoot_zetaC m).norm'_eq_one (NeZero.ne m)
  rw [Complex.inv_eq_conj h]

/-- `ℚ(ζ_{ab}) = ℚ(ζ_a) ℚ(ζ_b)` for coprime `a, b`. -/
lemma cycloC_mul (a b : ℕ) [NeZero a] [NeZero b] (h : a.Coprime b) :
    cycloC a ⊔ cycloC b = cycloC (a * b) := by
  have : NeZero (a * b) := ⟨mul_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
  apply le_antisymm
  · refine sup_le ?_ ?_
    · show ℚ⟮zetaC a⟯ ≤ cycloC (a * b)
      rw [adjoin_simple_le_iff, ← zetaC_mul_pow b a, mul_comm b a]
      exact pow_mem (zetaC_mem_cycloC _) _
    · show ℚ⟮zetaC b⟯ ≤ cycloC (a * b)
      rw [adjoin_simple_le_iff, ← zetaC_mul_pow a b]
      exact pow_mem (zetaC_mem_cycloC _) _
  · show ℚ⟮zetaC (a * b)⟯ ≤ cycloC a ⊔ cycloC b
    rw [adjoin_simple_le_iff]
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 h
    rw [zetaC_mul_eq a b huv]
    exact mul_mem (zpow_mem (le_sup_right (a := cycloC a) (zetaC_mem_cycloC b)) _)
      (zpow_mem (le_sup_left (b := cycloC b) (zetaC_mem_cycloC a)) _)

/-! ### Discriminants of towers -/

section Tower

variable {F T : Type*} [Field F] [NumberField F] [Field T] [NumberField T] [Algebra F T]

/-- If `n ∈ 𝔇(𝓞_T/𝓞_F)` then `|disc T| ∣ (n · |disc F|)^{[T:ℚ]}`. -/
lemma natAbs_discr_dvd_of_natCast_mem_differentIdeal {n : ℕ}
    (hn : (n : 𝓞 T) ∈ differentIdeal (𝓞 F) (𝓞 T)) :
    (discr T).natAbs ∣ (n * (discr F).natAbs) ^ Module.finrank ℚ T := by
  rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) T (𝓞 T)]
  have h1 : Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 T)) ∣ n ^ Module.finrank ℚ T := by
    have := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hn)
    rw [Ideal.absNorm_span_singleton] at this
    have h2 : Algebra.norm ℤ (n : 𝓞 T) = (n : ℤ) ^ Module.finrank ℤ (𝓞 T) := by
      rw [← map_natCast (algebraMap ℤ (𝓞 T)), Algebra.norm_algebraMap]
    rw [h2, RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast] at this
    exact this
  have h3 : (discr F).natAbs ^ Module.finrank F T ∣ (discr F).natAbs ^ Module.finrank ℚ T :=
    pow_dvd_pow _ (by
      rw [← Module.finrank_mul_finrank ℚ F T]
      exact Nat.le_mul_of_pos_left _ Module.finrank_pos)
  rw [mul_pow]
  exact mul_dvd_mul h1 h3

/-- A prime dividing `disc T` divides `n · disc F` when `n ∈ 𝔇(𝓞_T/𝓞_F)`. -/
lemma prime_dvd_of_dvd_discr_of_natCast_mem_differentIdeal {n : ℕ}
    (hn : (n : 𝓞 T) ∈ differentIdeal (𝓞 F) (𝓞 T)) {p : ℕ} (hp : p.Prime)
    (h : (p : ℤ) ∣ discr T) : p ∣ n ∨ (p : ℤ) ∣ discr F := by
  have h1 : p ∣ (discr T).natAbs := Int.natCast_dvd.1 h
  have h2 := hp.dvd_of_dvd_pow (h1.trans (natAbs_discr_dvd_of_natCast_mem_differentIdeal hn))
  rcases (Nat.Prime.dvd_mul hp).1 h2 with h3 | h3
  · exact Or.inl h3
  · exact Or.inr (Int.natCast_dvd.2 h3)

/-- If `T = F(ξ)` with `ξ ^ m = 1`, then `m ∈ 𝔇(𝓞_T/𝓞_F)`. -/
lemma natCast_mem_differentIdeal_of_pow_eq_one {ξ : T} {m : ℕ} (hm : 0 < m) (hξ : ξ ^ m = 1)
    (hgen : Algebra.adjoin F {ξ} = ⊤) : (m : 𝓞 T) ∈ differentIdeal (𝓞 F) (𝓞 T) := by
  have hint : IsIntegral ℤ ξ := ⟨X ^ m - 1, monic_X_pow_sub_C 1 hm.ne', by simp [hξ]⟩
  set x : 𝓞 T := ⟨ξ, hint⟩ with hx
  have hxm : x ^ m = 1 := by
    apply RingOfIntegers.ext
    rw [RingOfIntegers.coe_eq_algebraMap, map_pow, ← RingOfIntegers.coe_eq_algebraMap]
    exact hξ
  have hx' : Algebra.adjoin F {algebraMap (𝓞 T) T x} = ⊤ := hgen
  have hmem := aeval_derivative_mem_differentIdeal (𝓞 F) F T x hx'
  have hxint : IsIntegral (𝓞 F) x := Algebra.IsIntegral.isIntegral x
  obtain ⟨g, hg⟩ := minpoly.isIntegrallyClosed_dvd hxint (p := X ^ m - 1) (by simp [hxm])
  have hd : aeval x (derivative (X ^ m - 1 : (𝓞 F)[X])) =
      aeval x (derivative (minpoly (𝓞 F) x)) * aeval x g := by
    rw [hg, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero]
  have hd2 : aeval x (derivative (X ^ m - 1 : (𝓞 F)[X])) = (m : 𝓞 T) * x ^ (m - 1) := by
    simp [derivative_X_pow]
  have hunit : x ^ (m - 1) * x = 1 := by rw [← pow_succ, Nat.sub_add_cancel hm, hxm]
  have : (m : 𝓞 T) = aeval x (derivative (minpoly (𝓞 F) x)) * (aeval x g * x) := by
    calc (m : 𝓞 T) = (m : 𝓞 T) * x ^ (m - 1) * x := by rw [mul_assoc, hunit, mul_one]
      _ = _ := by rw [← hd2, hd, mul_assoc]
  rw [this]
  exact Ideal.mul_mem_right _ _ hmem

end Tower

end RealQuadraticHecke.Host
