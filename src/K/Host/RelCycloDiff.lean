import K.Host.RelCompDiff

/-!
# The different of `ℚ(ζ_n)` and its balanced generator `g_n` (readable (5.15))

`𝔇(ℚ(ζ_n)/ℚ) = (g_n)`, `g_n = n / ∏_{p ∣ n} (1 − ζ_p)` (`Host.differentIdeal_cycloC`): for a
prime power `p^k`, `Φ_{p^k}'(ζ) (ζ_p − 1) = p^k ζ^{-1}` and `ℤ[ζ]` is the ring of integers; for
coprime `a, b`, `ℚ(ζ_{ab}) = ℚ(ζ_a) ℚ(ζ_b)` with coprime discriminants (`differentIdeal_sup`).
-/

noncomputable section

open NumberField IntermediateField Polynomial

namespace RealQuadraticHecke

namespace Host

/-- The coercion `𝓞 F → ℂ` commutes with evaluation of integer polynomials. -/
lemma coe_aeval_int {F : IntermediateField ℚ ℂ} (x : 𝓞 F) (f : ℤ[X]) :
    (((aeval x f : 𝓞 F) : F) : ℂ) = aeval ((x : F) : ℂ) f := by
  let φ : 𝓞 F →+* ℂ := (F.val : F →+* ℂ).comp (algebraMap (𝓞 F) F)
  change φ (aeval x f) = _
  rw [aeval_def, aeval_def, hom_eval₂, RingHom.ext_int (φ.comp (algebraMap ℤ (𝓞 F)))
    (algebraMap ℤ ℂ)]
  rfl

/-- The balanced generator `g_n = n / ∏_{p ∣ n} (1 − ζ_p)` of the cyclotomic different. -/
def gC (n : ℕ) : ℂ := n / ∏ p ∈ n.primeFactors, (1 - zetaC p)

lemma gC_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a.Coprime b) :
    gC (a * b) = gC a * gC b := by
  unfold gC
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union h.disjoint_primeFactors]
  push_cast
  rw [mul_div_mul_comm]

/-- `ζ_m` as a primitive root of unity of `ℚ(ζ_m)`. -/
lemma isPrimitiveRoot_zetaCyc (m : ℕ) [NeZero m] :
    IsPrimitiveRoot (⟨zetaC m, zetaC_mem_cycloC m⟩ : cycloC m) m :=
  IsPrimitiveRoot.coe_submonoidClass_iff.1 (isPrimitiveRoot_zetaC m)

/-- `𝔇(ℚ(ζ_m)) = (Φ_m'(ζ_m))` (`ℤ[ζ_m]` is the ring of integers). -/
lemma differentIdeal_cycloC_eq_derivative (m : ℕ) [NeZero m] :
    differentIdeal ℤ (𝓞 (cycloC m)) =
      Ideal.span {aeval (isPrimitiveRoot_zetaCyc m).toInteger (derivative (cyclotomic m ℤ))} := by
  set hζ := isPrimitiveRoot_zetaCyc m
  have hadj : Algebra.adjoin ℤ {hζ.toInteger} = ⊤ :=
    IsCyclotomicExtension.Rat.adjoin_singleton_eq_top hζ
  have hx : Algebra.adjoin ℚ {algebraMap (𝓞 (cycloC m)) (cycloC m) hζ.toInteger} = ⊤ :=
    IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
  have h := conductor_mul_differentIdeal ℤ ℚ (cycloC m) hζ.toInteger hx
  rw [conductor_eq_top_of_adjoin_eq_top hadj, Ideal.top_mul] at h
  have hmin : minpoly ℤ (hζ.toInteger : cycloC m) = cyclotomic m ℤ :=
    (cyclotomic_eq_minpoly hζ (NeZero.pos m)).symm
  rw [h, ← RingOfIntegers.minpoly_coe, hmin]

/-- The prime-power case: `−ζ Φ_{p^k}'(ζ) = p^k / (1 − ζ_p)`. -/
lemma derivative_cyclotomic_prime_pow {p k : ℕ} (hp : p.Prime) :
    -zetaC (p ^ (k + 1)) * aeval (zetaC (p ^ (k + 1))) (derivative (cyclotomic (p ^ (k + 1)) ℤ)) =
      gC (p ^ (k + 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  set ζ := zetaC (p ^ (k + 1))
  have hζ := isPrimitiveRoot_zetaC (p ^ (k + 1))
  have hroot : aeval ζ (cyclotomic (p ^ (k + 1)) ℤ) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact (hζ.isRoot_cyclotomic (NeZero.pos _))
  have hid := congrArg (fun f : ℤ[X] ↦ aeval ζ (derivative f))
    (cyclotomic_prime_pow_mul_X_pow_sub_one ℤ p k)
  simp only [derivative_mul, map_add, map_mul, hroot, zero_mul, add_zero, derivative_sub,
    derivative_X_pow, derivative_one, sub_zero, map_sub, map_pow, aeval_X, map_one,
    map_natCast, map_mul] at hid
  have hω : ζ ^ p ^ k = zetaC p := by
    show zetaC (p ^ (k + 1)) ^ p ^ k = zetaC p
    rw [pow_succ]
    exact zetaC_mul_pow (p ^ k) p
  have hζp : ζ ^ p ^ (k + 1) = 1 := hζ.pow_eq_one
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (NeZero.ne _)
  have hω1 : zetaC p ≠ 1 := (isPrimitiveRoot_zetaC p).ne_one hp.one_lt
  rw [hω] at hid
  unfold gC
  rw [Nat.primeFactors_prime_pow (Nat.succ_ne_zero k) hp, Finset.prod_singleton]
  have h1 : (1 : ℂ) - zetaC p ≠ 0 := sub_ne_zero.2 (Ne.symm hω1)
  rw [eq_div_iff h1]
  have h2 : ζ ^ (p ^ (k + 1) - 1) * ζ = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ hp.ne_zero)),
      hζp]
  calc -ζ * aeval ζ (derivative (cyclotomic (p ^ (k + 1)) ℤ)) * (1 - zetaC p)
      = ζ * (aeval ζ (derivative (cyclotomic (p ^ (k + 1)) ℤ)) * (zetaC p - 1)) := by ring
    _ = ζ * (((p ^ (k + 1) : ℕ) : ℂ) * ζ ^ (p ^ (k + 1) - 1)) := by rw [hid]
    _ = ((p ^ (k + 1) : ℕ) : ℂ) * (ζ ^ (p ^ (k + 1) - 1) * ζ) := by ring
    _ = ((p ^ (k + 1) : ℕ) : ℂ) := by rw [h2, mul_one]

private lemma differentIdeal_cycloC_aux : ∀ (n : ℕ) (_ : NeZero n),
    ∃ δ : 𝓞 (cycloC n), differentIdeal ℤ (𝓞 (cycloC n)) = Ideal.span {δ} ∧
      ((δ : cycloC n) : ℂ) = gC n := by
  intro n
  induction n using Nat.recOnPrimeCoprime with
  | zero => intro h; exact (NeZero.ne (0 : ℕ) rfl).elim
  | prime_pow p k hp =>
    intro _
    rcases k with _ | k
    · -- `n = 1`
      refine ⟨1, ?_, ?_⟩
      · rw [differentIdeal_cycloC_eq_derivative,
          show cyclotomic (p ^ 0) ℤ = cyclotomic 1 ℤ by rw [pow_zero], cyclotomic_one,
          derivative_sub, derivative_X, derivative_one, sub_zero, map_one]
      · show (1 : ℂ) = gC (p ^ 0)
        simp [gC]
    · set hζ := isPrimitiveRoot_zetaCyc (p ^ (k + 1))
      have hu : IsUnit hζ.toInteger := hζ.toInteger_isPrimitiveRoot.isUnit (NeZero.ne _)
      refine ⟨-hζ.toInteger * aeval hζ.toInteger (derivative (cyclotomic (p ^ (k + 1)) ℤ)), ?_, ?_⟩
      · rw [differentIdeal_cycloC_eq_derivative, Ideal.span_singleton_eq_span_singleton]
        refine ⟨-hu.unit, ?_⟩
        rw [Units.val_neg, IsUnit.unit_spec]
        ring
      · rw [← derivative_cyclotomic_prime_pow hp]
        let φ : 𝓞 (cycloC (p ^ (k + 1))) →+* ℂ :=
          ((cycloC (p ^ (k + 1))).val : cycloC (p ^ (k + 1)) →+* ℂ).comp (algebraMap _ _)
        have hφ : ∀ x : 𝓞 (cycloC (p ^ (k + 1))), ((x : cycloC (p ^ (k + 1))) : ℂ) = φ x :=
          fun x ↦ rfl
        rw [hφ, map_mul, map_neg, ← hφ, ← hφ, coe_aeval_int]
        try rfl
  | coprime a b ha hb hab iha ihb =>
    intro _
    have : NeZero a := ⟨by omega⟩
    have : NeZero b := ⟨by omega⟩
    obtain ⟨δa, hδa, hca⟩ := iha ‹_›
    obtain ⟨δb, hδb, hcb⟩ := ihb ‹_›
    have hc : IsCoprime (discr (cycloC a)) (discr (cycloC b)) :=
      isCoprime_of_prime_dvd hab (fun _ hp h ↦ prime_dvd_of_dvd_discr_cycloC a hp h)
        (fun _ hp h ↦ prime_dvd_of_dvd_discr_cycloC b hp h)
    have hsup := differentIdeal_sup hc hδa hδb
    have heq := cycloC_mul a b hab
    have := differentIdeal_eq_span_of_algEquiv (IntermediateField.equivOfEq heq) hsup
    refine ⟨_, this, ?_⟩
    rw [gC_mul (by omega) (by omega) hab, ← hca, ← hcb]
    rfl

/-- **The cyclotomic different** (readable (5.15)): `𝔇(ℚ(ζ_n)/ℚ) = (g_n)`. -/
theorem differentIdeal_cycloC (n : ℕ) [NeZero n] :
    ∃ δ : 𝓞 (cycloC n), differentIdeal ℤ (𝓞 (cycloC n)) = Ideal.span {δ} ∧
      ((δ : cycloC n) : ℂ) = gC n :=
  differentIdeal_cycloC_aux n ‹_›

end Host

end RealQuadraticHecke
