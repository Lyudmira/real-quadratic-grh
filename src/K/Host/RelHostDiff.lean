import K.Host.RelHostGal
import K.Host.RelCycloBound

/-!
# The different generators of the host (readable (5.15)–(5.18))

`𝔇_{E/ℚ} = (γ₀ √-d) 𝒪_E · (g_n) 𝒪_E` (`Host.differentIdeal_sup`, `Host.differentIdeal_cycloC`).
The balanced generator `g_n = n / ∏_{p ∣ n} (1 − ζ_p)` times the root of unity
`u_n = i^{ω(n)} ∏_p ζ_p^{(p+1)/2}` is real (`θ_n`, readable (5.16)), so
`ϖ = θ_n γ₀ √-d` is a purely imaginary generator of `𝔇_{E/ℚ}`, and `γ = θ_n γ₀` generates `𝔇_{E/K}`.
-/

noncomputable section

open NumberField IntermediateField Polynomial

namespace RealQuadraticHecke

namespace Host

/-- The real factor `i ζ_p^{(p+1)/2} / (1 − ζ_p)` for an odd prime `p`. -/
def tC (p : ℕ) : ℂ := Complex.I * zetaC p ^ ((p + 1) / 2) / (1 - zetaC p)

lemma conj_tC {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : starRingEnd ℂ (tC p) = tC p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hζ := isPrimitiveRoot_zetaC p
  have hodd : (p + 1) / 2 * 2 = p + 1 := by
    have := hp.odd_of_ne_two hp2; obtain ⟨k, hk⟩ := this; omega
  have ha2 : (zetaC p ^ ((p + 1) / 2)) ^ 2 = zetaC p := by
    rw [← pow_mul, hodd, pow_succ, hζ.pow_eq_one, one_mul]
  have hζ0 : zetaC p ≠ 0 := hζ.ne_zero hp.ne_zero
  have h1 : (1 : ℂ) - zetaC p ≠ 0 := sub_ne_zero.2 (Ne.symm (hζ.ne_one hp.one_lt))
  have hconj : starRingEnd ℂ (zetaC p) = (zetaC p)⁻¹ := conj_zetaC p
  unfold tC
  rw [map_div₀, map_mul, map_pow, map_sub, map_one, Complex.conj_I, hconj]
  have h1' : (1 : ℂ) - (zetaC p)⁻¹ ≠ 0 := by
    rw [sub_ne_zero]; intro h; apply h1; rw [← inv_inv (zetaC p), ← h, inv_one, sub_self]
  rw [div_eq_div_iff h1' h1, inv_pow]
  set a := zetaC p ^ ((p + 1) / 2)
  have ha0 : a ≠ 0 := pow_ne_zero _ hζ0
  rw [← ha2]
  field_simp
  ring

/-- `u_n g_n = n ∏_{p ∣ n} t_p`. -/
lemma prod_tC (n : ℕ) :
    (∏ p ∈ n.primeFactors, Complex.I * zetaC p ^ ((p + 1) / 2)) * gC n =
      n * ∏ p ∈ n.primeFactors, tC p := by
  unfold gC tC
  rw [Finset.prod_div_distrib]
  ring

lemma conj_prod_tC_mul (n : ℕ) (hodd : ∀ p ∈ n.primeFactors, p ≠ 2) :
    starRingEnd ℂ ((∏ p ∈ n.primeFactors, Complex.I * zetaC p ^ ((p + 1) / 2)) * gC n) =
      (∏ p ∈ n.primeFactors, Complex.I * zetaC p ^ ((p + 1) / 2)) * gC n := by
  rw [prod_tC, map_mul, map_natCast, map_prod]
  congr 1
  exact Finset.prod_congr rfl fun p hp ↦ conj_tC (Nat.prime_of_mem_primeFactors hp) (hodd p hp)

/-- An algebraic integer of a subfield of `ℂ`, given by its value. -/
def intOf {F : IntermediateField ℚ ℂ} (x : ℂ) (hx : x ∈ F) (hint : IsIntegral ℤ x) : 𝓞 F :=
  ⟨⟨x, hx⟩, (isIntegral_algHom_iff ((F.val : F →ₐ[ℚ] ℂ).restrictScalars ℤ)
    F.val.injective).1 hint⟩

@[simp] lemma coe_intOf {F : IntermediateField ℚ ℂ} (x : ℂ) (hx : x ∈ F) (hint : IsIntegral ℤ x) :
    (((intOf x hx hint : 𝓞 F) : F) : ℂ) = x := rfl

lemma isIntegral_of_pow_eq_one' {x : ℂ} {m : ℕ} (hm : 0 < m) (hx : x ^ m = 1) : IsIntegral ℤ x :=
  ⟨X ^ m - 1, monic_X_pow_sub_C 1 hm.ne', by simp [hx]⟩

lemma zetaC_pow_quarter {m : ℕ} [NeZero m] (h : 4 ∣ m) : zetaC m ^ (m / 4) = Complex.I := by
  obtain ⟨k, rfl⟩ := h
  have : NeZero k := ⟨by rintro rfl; exact NeZero.ne (4 * 0) rfl⟩
  rw [Nat.mul_div_cancel_left _ (by norm_num), mul_comm, zetaC_mul_pow]
  unfold zetaC
  rw [show 2 * (Real.pi : ℂ) * Complex.I / ((4 : ℕ) : ℂ) = Real.pi / 2 * Complex.I by
    push_cast; ring]
  exact Complex.exp_pi_div_two_mul_I

lemma zetaC_prime_mem {n p : ℕ} [NeZero n] (hp : p ∈ n.primeFactors) : zetaC p ∈ cycloC n := by
  have : NeZero p := ⟨(Nat.prime_of_mem_primeFactors hp).ne_zero⟩
  have : NeZero (n / p) := ⟨by
    have := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) (Nat.dvd_of_mem_primeFactors hp))
      (Nat.prime_of_mem_primeFactors hp).pos
    omega⟩
  have h := zetaC_mul_pow (n / p) p
  rw [Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp)] at h
  rw [← h]
  exact pow_mem (zetaC_mem_cycloC n) _

/-- The root of unity `u_n = ∏_{p ∣ n} i ζ_p^{(p+1)/2}`. -/
def uC (n : ℕ) : ℂ := ∏ p ∈ n.primeFactors, Complex.I * zetaC p ^ ((p + 1) / 2)

lemma uC_pow (n : ℕ) [NeZero n] : uC n ^ (4 * n) = 1 := by
  unfold uC
  rw [← Finset.prod_pow]
  refine Finset.prod_eq_one fun p hp ↦ ?_
  have : NeZero p := ⟨(Nat.prime_of_mem_primeFactors hp).ne_zero⟩
  have h1 : zetaC p ^ (4 * n) = 1 := ((isPrimitiveRoot_zetaC p).pow_eq_one_iff_dvd _).2
    (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) 4)
  rw [mul_pow, pow_mul Complex.I 4 n, Complex.I_pow_four, one_pow, one_mul, ← pow_mul,
    mul_comm, pow_mul, h1, one_pow]

lemma norm_uC (n : ℕ) [NeZero n] : ‖uC n‖ = 1 := by
  have h := congrArg (‖·‖) (uC_pow n)
  simp only [norm_pow, norm_one] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by have := NeZero.pos n; omega)).1 h

end Host

namespace KParams

lemma four_dvd_Npr (P : KParams) : 4 ∣ P.Npr := (by norm_num : 4 ∣ 5040).trans P.dvd_5040

end KParams

namespace KFixedField

variable {P : KParams} (X : KFixedField P)

section Level

variable {n : ℕ} [NeZero n]

lemma I_mem : Complex.I ∈ X.Eint n := by
  rw [← Host.zetaC_pow_quarter P.four_dvd_Npr]
  exact pow_mem (X.L_le n X.zeta_mem) _

lemma uC_mem : Host.uC n ∈ X.Eint n :=
  prod_mem fun p hp ↦ mul_mem X.I_mem (pow_mem (X.cyclo_le n (Host.zetaC_prime_mem hp)) _)

/-- The root of unity `u_n` as an integer of `E`. -/
def uE : 𝓞 (X.Eint n) :=
  Host.intOf (Host.uC n) X.uC_mem (Host.isIntegral_of_pow_eq_one' (by
    have := NeZero.pos n; omega) (Host.uC_pow n))

lemma isUnit_uE : IsUnit (X.uE (n := n)) := by
  have h : X.uE (n := n) ^ (4 * n) = 1 := by
    apply RingOfIntegers.ext; apply Subtype.val_injective
    change Host.uC n ^ (4 * n) = 1
    exact Host.uC_pow n
  exact IsUnit.of_pow_eq_one h (by have := NeZero.pos n; omega)

/-- The generator `δ` of `𝔇(ℚ(ζ_n))` with value `g_n`. -/
def δB (n : ℕ) [NeZero n] : 𝓞 (Host.cycloC n) := (Host.differentIdeal_cycloC n).choose

lemma differentIdeal_δB : differentIdeal ℤ (𝓞 (Host.cycloC n)) = Ideal.span {δB n} :=
  (Host.differentIdeal_cycloC n).choose_spec.1

lemma coe_δB : ((δB n : Host.cycloC n) : ℂ) = Host.gC n :=
  (Host.differentIdeal_cycloC n).choose_spec.2

/-- `θ_n = u_n g_n ∈ 𝓞_E`, real (readable (5.16)). -/
def θE : 𝓞 (X.Eint n) := X.uE * Host.intIncl (X.cyclo_le n) (δB n)

/-- The value map `𝓞_E → ℂ` as a ring homomorphism. -/
def valE (n : ℕ) [NeZero n] : 𝓞 (X.Eint n) →+* ℂ :=
  ((X.Eint n).val : X.Eint n →+* ℂ).comp (algebraMap (𝓞 (X.Eint n)) (X.Eint n))

lemma coe_eq_valE (x : 𝓞 (X.Eint n)) : ((x : X.Eint n) : ℂ) = X.valE n x := rfl

lemma coe_uE : ((X.uE (n := n) : X.Eint n) : ℂ) = Host.uC n := by
  rw [uE, Host.coe_intOf]

lemma coe_θE : ((X.θE (n := n) : X.Eint n) : ℂ) = Host.uC n * Host.gC n := by
  rw [coe_eq_valE, θE, map_mul, ← coe_eq_valE, ← coe_eq_valE, coe_uE, Host.coe_intIncl, coe_δB]

lemma conj_θE (hodd : ∀ p ∈ n.primeFactors, p ≠ 2) :
    starRingEnd ℂ ((X.θE (n := n) : X.Eint n) : ℂ) = ((X.θE (n := n) : X.Eint n) : ℂ) := by
  rw [coe_θE]
  exact Host.conj_prod_tC_mul n hodd

/-- `γ₀` in `𝓞_E`. -/
abbrev γ₀E : 𝓞 (X.Eint n) := Host.intIncl (X.L_le n) X.γ₀

/-- `√-d` in `𝓞_E`. -/
abbrev sE : 𝓞 (X.Eint n) := Host.intIncl (X.L_le n) X.sL

/-- `ϖ = θ_n γ₀ √-d`. -/
def ϖE : 𝓞 (X.Eint n) := X.θE * X.γ₀E * X.sE

/-- `γ = θ_n γ₀`. -/
def γE : 𝓞 (X.Eint n) := X.θE * X.γ₀E

lemma coe_ϖE : ((X.ϖE (n := n) : X.Eint n) : ℂ) =
    Host.uC n * Host.gC n * ((X.γ₀ : X.L) : ℂ) * (Complex.I * √(P.d : ℝ)) := by
  rw [coe_eq_valE, ϖE, map_mul, map_mul, ← coe_eq_valE, ← coe_eq_valE, ← coe_eq_valE, coe_θE,
    Host.coe_intIncl, Host.coe_intIncl, X.coe_sL]

/-- **The different of the host** (readable (5.17)): `𝔇_{E/ℚ} = (ϖ)`. -/
theorem differentIdeal_eq_ϖE (hn : n.Coprime (P.Npr * P.d)) :
    differentIdeal ℤ (𝓞 (X.Eint n)) = Ideal.span {X.ϖE (n := n)} := by
  have h := Host.differentIdeal_sup (X.isCoprime_discr hn) X.different₀ (differentIdeal_δB (n := n))
  rw [h]
  have : X.ϖE (n := n) = X.uE * (Host.intIncl le_sup_left (X.γ₀ * X.sL) *
      Host.intIncl le_sup_right (δB n)) := by
    unfold ϖE θE
    rw [map_mul]
    ring
  rw [this, Ideal.span_singleton_mul_left_unit X.isUnit_uE]

/-- Complex conjugation on `𝓞_E` is complex conjugation of the values. -/
lemma coe_star_E (x : 𝓞 (X.Eint n)) :
    (((star x : 𝓞 (X.Eint n)) : X.Eint n) : ℂ) = starRingEnd ℂ ((x : X.Eint n) : ℂ) := by
  have h := congrArg (fun g : X.Eint n ≃ₐ[ℚ] X.Eint n ↦ ((g (x : X.Eint n) : X.Eint n) : ℂ))
    (X.complexConj_eq n)
  simp only [AlgEquiv.restrictScalars_apply, coe_σc] at h
  exact h

lemma star_ϖE (hodd : ∀ p ∈ n.primeFactors, p ≠ 2) : star (X.ϖE (n := n)) = -X.ϖE := by
  apply RingOfIntegers.ext; apply Subtype.val_injective
  rw [coe_star_E, X.coe_eq_valE (-X.ϖE), map_neg, ← coe_eq_valE]
  have h := X.conj_θE hodd
  rw [coe_θE] at h
  rw [coe_ϖE, map_mul, map_mul, h, X.γ₀_real, Host.conj_sqrt_mul_I]
  ring

lemma star_γE (hodd : ∀ p ∈ n.primeFactors, p ≠ 2) : star (X.γE (n := n)) = X.γE := by
  apply RingOfIntegers.ext; apply Subtype.val_injective
  rw [coe_star_E, coe_eq_valE, γE, map_mul, ← coe_eq_valE, ← coe_eq_valE, Host.coe_intIncl,
    map_mul, X.conj_θE hodd, X.γ₀_real]

lemma algebraMap_sqrtNegDInt :
    algebraMap (𝓞 (QuadField P.d)) (𝓞 (X.Eint n)) (QuadField.sqrtNegDInt P.d) = X.sE := by
  apply RingOfIntegers.ext; apply Subtype.val_injective
  change ((((QuadField.sqrtNegDInt P.d : 𝓞 (QuadField P.d)) : QuadField P.d)) : ℂ) =
    ((X.sL : X.L) : ℂ)
  have hK : ((QuadField.sqrtNegDInt P.d : 𝓞 (QuadField P.d)) : QuadField P.d) =
      QuadField.sqrtNegD P.d := by
    simp [QuadField.sqrtNegDInt, two_mul]
  rw [hK, X.coe_sL, QuadField.sqrtNegD_coe]

/-- **The relative different** (readable (5.17)): `𝔇_{E/K} = (γ)`. -/
theorem differentK_eq_γE (hn : n.Coprime (P.Npr * P.d)) :
    differentIdeal (𝓞 (QuadField P.d)) (𝓞 (X.Eint n)) = Ideal.span {X.γE (n := n)} := by
  have htr := differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 (QuadField P.d))
    (𝓞 (X.Eint n))
  rw [X.differentIdeal_eq_ϖE hn, (QuadField.different_eq_span_and_adjoin_c₀ P.d).1,
    Ideal.map_span, Set.image_singleton, X.algebraMap_sqrtNegDInt] at htr
  have hϖ : X.ϖE (n := n) = X.γE * X.sE := rfl
  rw [hϖ, ← Ideal.span_singleton_mul_span_singleton] at htr
  have hs : Ideal.span {X.sE (n := n)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    intro h
    have := congrArg (fun x : 𝓞 (X.Eint n) ↦ (((x : X.Eint n) : ℂ))) h
    simp only [Host.coe_intIncl, X.coe_sL] at this
    have hd : (0 : ℝ) < √(P.d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast P.d_prime.pos)
    have := congrArg Complex.im this
    simp at this
    all_goals linarith
  exact (mul_right_cancel₀ hs htr).symm

end Level

end KFixedField

end RealQuadraticHecke
