import K.Data.RelData
import Lib.ClassField.HeckeCharacter.SplittingCharExists

/-!
# Roots of unity, the splitting character and the different of the host (port of compact
`New/Data/Different.lean:185–190, 282–295, 324–332` and `New/Data/WeilDataOfE.lean:222–237`)

For the relative host `E_s` (`KHost`, `K/Data/RelData.lean`):
* `KHost.instStablyUnram` (compact `instance : StablyUnram (P.E s)`): `5040 ∣ N_s`, so
  `ζ^{N_s/5040}` is a primitive `5040`-th root of unity;
* `KHost.star_ζ` (compact `Parameters.star_ζ`);
* `KHost.norm_ζ_pow_mul_sub_one`: `N_{E/K}(ζ^{N/4} (ζ − 1)) = 1`. Compact computes this norm in
  `E = K(ζ)`; here `E_s ⊋ K(ζ)` and the norm goes through the intermediate field `K(ζ)`, which is
  cyclotomic over `K` with irreducible `Φ_N` (field `KHost.irreducible_cyclotomic`), and
  `Φ_N(1) = 1` since `N_s` is not a prime power;
* `KHost.exists_unit_of_isOfFinOrder` (compact: the hypothesis of `nonempty_splittingChar` in
  `Parameters.instWeilDataE`): every root of unity is `δ/δ̄` for a unit `δ` with `∏_w Φ_w δ = 1`;
* `KHost.instSplittingChar`, from `nonempty_splittingChar` (Lib);
* `KHost.different_eq_span_γ_mul` (compact `Parameters.different_eq_span_relDifferentGen_mul`):
  `𝔇_{E/ℚ} = (γ √-d)`, by transitivity of the different.
-/

noncomputable section

open NumberField Polynomial IntermediateField

namespace RealQuadraticHecke

namespace KHost

variable {P : KParams} {S c A : ℕ} [NeZero A] (H : KHost P S c A)

/-- `N_pr ∣ N_s` (formerly `N₀ ∣ N_s`, for the tower modulus `N₀ q^S rt^c`; see `KParams.Npr`). -/
lemma Npr_dvd_Ns : P.Npr ∣ P.Ns S c A := by
  unfold KParams.Ns Host.towerModulus
  exact ((dvd_mul_right _ _).mul_right _).mul_right _

lemma dvd_5040_Ns : 5040 ∣ P.Ns S c A := P.dvd_5040.trans (Npr_dvd_Ns)

lemma two_three_dvd_Ns : 4 ∣ P.Ns S c A ∧ 3 ∣ P.Ns S c A :=
  ⟨(by norm_num : 4 ∣ 5040).trans dvd_5040_Ns, (by norm_num : 3 ∣ 5040).trans dvd_5040_Ns⟩

/-- `N_s` is not a prime power (`6 ∣ N_s`). -/
lemma Ns_not_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : p ^ k ≠ P.Ns S c A := by
  intro h
  obtain ⟨h4, h3⟩ := two_three_dvd_Ns (P := P) (S := S) (c := c) (A := A)
  rw [← h] at h4 h3
  have h2 : 2 ∣ p ^ k := (by norm_num : 2 ∣ 4).trans h4
  have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1
    (Nat.prime_two.dvd_of_dvd_pow h2) |>.symm
  rw [hp2] at h3
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).1
    (Nat.prime_three.dvd_of_dvd_pow h3)
  omega

instance : NeZero (P.Ns S c A) := ⟨(P.Ns_pos S c A).ne'⟩

/-- The host contains a primitive `5040`-th root of unity (compact `instance : StablyUnram`). -/
instance instStablyUnram : StablyUnram H.E :=
  ⟨⟨H.ζ ^ (P.Ns S c A / 5040), H.isPrimitiveRoot_ζ.pow (P.Ns_pos S c A)
    (Nat.div_mul_cancel dvd_5040_Ns).symm⟩⟩

lemma ζ_ne_zero : H.ζ ≠ 0 := H.isPrimitiveRoot_ζ.ne_zero (NeZero.ne _)

/-- The complex conjugate of `ζ` is `ζ⁻¹` (compact `Parameters.star_ζ`). -/
lemma star_ζ : star H.ζ = H.ζ⁻¹ := by
  apply (Φ (1 : H.Φ)).injective
  have hn : ‖Φ (1 : H.Φ) H.ζ‖ = 1 :=
    (H.isPrimitiveRoot_ζ.map_of_injective (Φ _).injective).norm'_eq_one (NeZero.ne _)
  rw [map_star_complex, map_inv₀, Complex.inv_eq_conj hn]
  rfl

/-- `ζ^{2m} = -1`, `m = N_s / 4`. -/
lemma ζ_pow_two_mul : H.ζ ^ (P.Ns S c A / 4) * H.ζ ^ (P.Ns S c A / 4) = -1 := by
  rw [← pow_add]
  have h4 := (two_three_dvd_Ns (P := P) (S := S) (c := c) (A := A)).1
  have hN : P.Ns S c A = (P.Ns S c A / 4 + P.Ns S c A / 4) * 2 := by omega
  exact (H.isPrimitiveRoot_ζ.pow (P.Ns_pos S c A) hN).eq_neg_one_of_two_right

/-- The unit `u = ζ^{N/4} (ζ − 1)` (compact: `ζ^m (ζ − 1)` in `Parameters.instWeilDataE`). -/
def u : H.E := H.ζ ^ (P.Ns S c A / 4) * (H.ζ - 1)

/-- `ζ · ū = u`. -/
lemma ζ_mul_star_u : H.ζ * star H.u = H.u := by
  have hz := H.ζ_ne_zero
  have hm := H.ζ_pow_two_mul
  set m := P.Ns S c A / 4
  have hinv : (H.ζ⁻¹) ^ m = -H.ζ ^ m := by
    rw [inv_pow]
    have hzm : H.ζ ^ m ≠ 0 := pow_ne_zero _ hz
    field_simp
    linear_combination hm
  simp only [u, star_mul, star_pow, star_sub, star_one, H.star_ζ]
  rw [mul_comm (H.ζ⁻¹ - 1), hinv]
  field_simp
  ring

/-- The norm of `u = ζ^{N/4} (ζ − 1)` from `E_s` to `K` is `1`: through `K(ζ)`, cyclotomic over
`K` with irreducible `Φ_N`, `N_{K(ζ)/K}(ζ) = 1` and `N_{K(ζ)/K}(ζ − 1) = Φ_N(1) = 1`. -/
lemma norm_u : Algebra.norm (QuadField P.d) H.u = 1 := by
  set K := QuadField P.d
  let L := K⟮H.ζ⟯
  have hL : IsCyclotomicExtension {P.Ns S c A} K L :=
    H.isPrimitiveRoot_ζ.intermediateField_adjoin_isCyclotomicExtension K
  set ζL : L := AdjoinSimple.gen K H.ζ
  have hζL : IsPrimitiveRoot ζL (P.Ns S c A) :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap L H.E)
      (by rw [AdjoinSimple.algebraMap_gen]; exact H.isPrimitiveRoot_ζ)
      (algebraMap L H.E).injective
  have hN2 : 2 < P.Ns S c A := by
    have h4 := (two_three_dvd_Ns (P := P) (S := S) (c := c) (A := A)).1
    have := P.Ns_pos S c A
    obtain ⟨k, hk⟩ := h4
    omega
  have h1 : Algebra.norm K ζL = 1 := hζL.norm_eq_one (by omega) H.irreducible_cyclotomic
  have h2 : Algebra.norm K (ζL - 1) = 1 := by
    rw [hζL.sub_one_norm_eq_eval_cyclotomic hN2 H.irreducible_cyclotomic]
    rw [eval_one_cyclotomic_not_prime_pow (R := ℤ) (n := P.Ns S c A)
      fun hp k ↦ Ns_not_prime_pow (P := P) (S := S) (c := c) (A := A) hp k, Int.cast_one]
  have hu : H.u = algebraMap L H.E (ζL ^ (P.Ns S c A / 4) * (ζL - 1)) := by
    simp [u, ζL]
  rw [hu, ← Algebra.norm_norm (S := L), Algebra.norm_algebraMap, map_pow, map_mul, map_pow, h1,
    h2]
  simp

/-- `∏_v Φ_v(u) = 1`. -/
lemma prod_phi_u : ∏ v : H.Φ, Φ v H.u = 1 := by
  rw [CMHost.prod_phi_eq_norm, H.norm_u]
  rfl

lemma isIntegral_u : IsIntegral ℤ H.u := by
  have hζ : IsIntegral ℤ H.ζ := H.isPrimitiveRoot_ζ.isIntegral (P.Ns_pos S c A)
  exact (hζ.pow _).mul (hζ.sub isIntegral_one)

/-- The integer `u` of `E_s`. -/
def uInt : 𝓞 H.E := ⟨H.u, H.isIntegral_u⟩

lemma isUnit_uInt : IsUnit H.uInt := by
  rw [← RingOfIntegers.isUnit_norm (K := QuadField P.d)]
  have : (RingOfIntegers.norm (QuadField P.d) H.uInt : QuadField P.d) = 1 := by
    rw [RingOfIntegers.coe_norm]
    exact H.norm_u
  rw [show RingOfIntegers.norm (QuadField P.d) H.uInt = 1 from RingOfIntegers.ext this]
  exact isUnit_one

/-- Every root of unity `y` of `E_s` is `δ/δ̄` for a unit `δ` with `∏_w Φ_w δ = 1`: `y = ζ^k`,
`δ = u^k` (compact: the hypothesis of `nonempty_splittingChar` in `Parameters.instWeilDataE`). -/
lemma exists_unit_of_isOfFinOrder (y : H.E) (hy : IsOfFinOrder y) :
    ∃ δ : (𝓞 H.E)ˣ, ∏ w, Φ w (δ : H.E) = 1 ∧ y * star (δ : H.E) = δ := by
  obtain ⟨k, -, rfl⟩ := H.exists_pow_eq y hy
  refine ⟨H.isUnit_uInt.unit ^ k, ?_, ?_⟩
  · have : ((H.isUnit_uInt.unit ^ k : (𝓞 H.E)ˣ) : H.E) = H.u ^ k := by
      simp only [Units.val_pow_eq_pow_val, map_pow, IsUnit.unit_spec]
      rfl
    rw [this]
    simp_rw [map_pow]
    rw [Finset.prod_pow, H.prod_phi_u, one_pow]
  · have : ((H.isUnit_uInt.unit ^ k : (𝓞 H.E)ˣ) : H.E) = H.u ^ k := by
      simp only [Units.val_pow_eq_pow_val, map_pow, IsUnit.unit_spec]
      rfl
    rw [this, star_pow, ← mul_pow, H.ζ_mul_star_u]

/-- A splitting character of the host (Lib `nonempty_splittingChar`). -/
instance instSplittingChar : SplittingChar H.E :=
  (nonempty_splittingChar H.exists_unit_of_isOfFinOrder).some

/-! ### The different and the self-dual idele -/

/-- The image of `√-d` in `𝓞_E` (compact `Parameters.sqrtNegDInE`). -/
def sqrtNegDInE : 𝓞 H.E := algebraMap (𝓞 (QuadField P.d)) (𝓞 H.E) (QuadField.sqrtNegDInt P.d)

/-- The image of `c₀ = (1 + √-d)/2` in `𝓞_E` (compact `Parameters.c₀InE`). -/
def c₀InE : 𝓞 H.E := algebraMap (𝓞 (QuadField P.d)) (𝓞 H.E) (QuadField.c₀ P.d)

lemma c₀InE_mul_one_sub : H.c₀InE * (1 - H.c₀InE) = ((P.d + 1) / 4 : ℕ) := by
  simpa [c₀InE] using congrArg (algebraMap (𝓞 (QuadField P.d)) (𝓞 H.E))
    (QuadField.c₀_mul_one_sub P.d)

/-- Complex conjugation commutes with `𝓞_K → 𝓞_E` (compact: `← map_star_CM`). -/
lemma star_algebraMap (x : 𝓞 (QuadField P.d)) :
    star (algebraMap (𝓞 (QuadField P.d)) (𝓞 H.E) x) = algebraMap _ (𝓞 H.E) (star x) := by
  ext
  change star (algebraMap (QuadField P.d) H.E (x : QuadField P.d)) =
    algebraMap (QuadField P.d) H.E (star (x : QuadField P.d))
  exact (map_star_CM _ _).symm

lemma star_c₀InE : star H.c₀InE = 1 - H.c₀InE := by
  simp [c₀InE, star_algebraMap]

lemma star_sqrtNegDInE : star H.sqrtNegDInE = -H.sqrtNegDInE := by
  simp only [sqrtNegDInE, star_algebraMap, QuadField.sqrtNegDInt, star_sub, star_mul, star_ofNat,
    QuadField.star_c₀, star_one, map_sub, map_mul, map_ofNat, map_one]
  ring

/-- The different of `E_s/ℚ` is `(γ √-d)`, by transitivity `𝔇_{E/ℚ} = 𝔇_{E/K} 𝔇_{K/ℚ}`
(compact `Parameters.different_eq_span_relDifferentGen_mul`). -/
lemma different_eq_span_γ_mul :
    differentIdeal ℤ (𝓞 H.E) = Ideal.span {H.γ * H.sqrtNegDInE} := by
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 (QuadField P.d)) (𝓞 H.E),
    H.differentK_eq, (QuadField.different_eq_span_and_adjoin_c₀ P.d).1, Ideal.map_span,
    Set.image_singleton, Ideal.span_singleton_mul_span_singleton]
  rfl

lemma γ_ne_zero : H.γ ≠ 0 := by
  intro h
  have := H.differentK_eq
  rw [h, Ideal.span_singleton_eq_bot.2 rfl] at this
  exact differentIdeal_ne_bot this

end KHost

/-- If every prime factor of `M > 0` divides `t > 0`, then `M ∣ t ^ M`. -/
lemma Nat.dvd_pow_self_of_prime_dvd {M t : ℕ} (hM : 0 < M) (ht : 0 < t)
    (h : ∀ p, p.Prime → p ∣ M → p ∣ t) : M ∣ t ^ M := by
  refine (Nat.factorization_le_iff_dvd hM.ne' (pow_ne_zero _ ht.ne')).1 fun p ↦ ?_
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  by_cases hp : p.Prime ∧ p ∣ M
  · have h1 : 1 ≤ t.factorization p := (hp.1.dvd_iff_one_le_factorization ht.ne').1 (h p hp.1 hp.2)
    have h2 : M.factorization p ≤ M := (Nat.factorization_lt p hM.ne').le
    nlinarith
  · have : M.factorization p = 0 := by
      by_cases hpp : p.Prime
      · exact Nat.factorization_eq_zero_of_not_dvd fun hd ↦ hp ⟨hpp, hd⟩
      · exact Nat.factorization_eq_zero_of_not_prime M hpp
    rw [this]; exact Nat.zero_le _

namespace KHost

variable {P : KParams} {S c A : ℕ} [NeZero A] (H : KHost P S c A)

/-- The image of the half selector `c_N` (field `KHost.cN`, readable §5.6) in `𝓞_E`. -/
def cNInE : 𝓞 H.E := algebraMap (𝓞 (QuadField P.d)) (𝓞 H.E) H.cN

lemma star_cNInE : star H.cNInE = 1 - H.cNInE := by
  rw [cNInE, star_algebraMap, eq_sub_iff_add_eq, ← map_add, add_comm, H.cN_add_star, map_one]

/-- A place containing `γ` divides `c_N` or `c̄_N = 1 − c_N`: the relative different is supported
above the primes of `N₀ A`, which divide `c_N c̄_N` (readable §5.6: `rad(N) ∣ c_N c̄_N`; compact:
`relDifferentGen_dvd_N₁`, `dvd_norm_c₀`). -/
lemma cN_mem_of_γ_mem {w : FinPlace H.E} (h : H.γ ∈ w.1) :
    H.cNInE ∈ w.1 ∨ 1 - H.cNInE ∈ w.1 := by
  obtain ⟨M, hM0, hMp, hγM⟩ := H.γ_dvd
  obtain ⟨n, hn, hnp⟩ := H.cN_norm
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · exfalso
      rw [h0, Nat.cast_zero, mul_eq_zero] at hn
      rcases hn with h1 | h1
      · have := H.cN_add_star; simp [h1] at this
      · have := H.cN_add_star; rw [star_eq_zero] at h1; simp [h1] at this
    · exact h0
  have hMt : M ∣ n ^ M :=
    Nat.dvd_pow_self_of_prime_dvd hM0 hn0 fun p hp hpM ↦ hnp p hp (hMp p hp hpM)
  have hmem : ((n : ℕ) : 𝓞 H.E) ^ M ∈ w.1 := by
    have h1 : (M : 𝓞 H.E) ∈ w.1 := w.1.mem_of_dvd hγM h
    have h2 : ((M : ℕ) : 𝓞 H.E) ∣ ((n ^ M : ℕ) : 𝓞 H.E) := Nat.cast_dvd_cast hMt
    have := w.1.mem_of_dvd h2 h1
    simpa using this
  have hc := w.isPrime.mem_of_pow_mem M hmem
  have hnE : ((n : ℕ) : 𝓞 H.E) = H.cNInE * (1 - H.cNInE) := by
    rw [← H.star_cNInE, cNInE, star_algebraMap, ← map_mul, hn, map_natCast]
  rw [hnE] at hc
  exact w.isPrime.mem_or_mem hc

lemma cN_mem_and_star (w : FinPlace H.E) : ¬(H.cNInE ∈ w.1 ∧ 1 - H.cNInE ∈ w.1) := by
  rintro ⟨h1, h2⟩
  have : (1 : 𝓞 H.E) ∈ w.1 := by simpa using w.1.add_mem h1 h2
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 this)

/-- The valuation of `γ̄` at `w` is that of `γ` (`γ̄ = (root of unity) γ`, field
`KHost.associated_star_γ`; compact `valuation_map_relDifferentGen`). -/
lemma intValuation_star_γ (w : FinPlace H.E) : w.intValuation (star H.γ) = w.intValuation H.γ := by
  obtain ⟨u, hu⟩ := H.associated_star_γ
  conv_rhs => rw [← hu]
  rw [map_mul, IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff.2
    (fun hmem ↦ w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem u.isUnit)), mul_one]

end KHost

end RealQuadraticHecke

namespace RealQuadraticHecke

namespace KHost

variable {P : KParams} {S c A : ℕ} [NeZero A] (H : KHost P S c A)

/-- The set of places dividing the half selector `c_N` (readable §5.6: the selected half above
every prime of the support of `𝔇_{E/K}`). -/
def cNPlaces : Set (FinPlace H.E) := {w | H.cNInE ∈ w.1}

/-- The finite idele `α = α_N`: `γ⁻¹` at the places dividing `c_N`, `1` elsewhere (readable §5.6,
(5.21); compact `Parameters.α`, with `c₀`). -/
def α : (𝔸f H.E)ˣ :=
  (Units.mk0 (H.γ : H.E) (RingOfIntegers.coe_ne_zero_iff.2 H.γ_ne_zero))⁻¹.map
    ⟨⟨(idem H.cNPlaces * algebraMap H.E (𝔸f H.E) · + (1 - idem H.cNPlaces)), by simp⟩,
      fun x y ↦ by
        have := idem_mul_self H.cNPlaces
        simp only [map_mul]
        linear_combination (-(algebraMap H.E (𝔸f H.E) x * algebraMap H.E (𝔸f H.E) y -
          algebraMap H.E (𝔸f H.E) x - algebraMap H.E (𝔸f H.E) y + 1)) * this⟩

open IsDedekindDomain HeightOneSpectrum

lemma α_val : H.α.1 = idem H.cNPlaces * algebraMap H.E (𝔸f H.E) (H.γ : H.E)⁻¹ +
    (1 - idem H.cNPlaces) := rfl

lemma v_algebraMap_apply (w : FinPlace H.E) (x : H.E) :
    Valued.v ((algebraMap H.E (𝔸f H.E) x) w) = w.valuation H.E x :=
  v_algebraMap_eq_valuation (w' := w) x

lemma v_coe_apply (w : FinPlace H.E) (x : 𝓞 H.E) :
    Valued.v ((algebraMap H.E (𝔸f H.E) (x : H.E)) w) = w.intValuation x := by
  rw [v_algebraMap_apply]
  exact w.valuation_of_algebraMap x

lemma intValuation_γ_ne_zero (w : FinPlace H.E) : w.intValuation H.γ ≠ 0 :=
  w.intValuation_ne_zero _ H.γ_ne_zero

lemma v_α_apply (w : FinPlace H.E) :
    Valued.v (H.α.1 w) = if H.cNInE ∈ w.1 then (w.intValuation H.γ)⁻¹ else 1 := by
  rw [α_val]
  by_cases h : H.cNInE ∈ w.1
  · have hw : w ∈ H.cNPlaces := h
    rw [if_pos h, finAdele_add_apply, finAdele_mul_apply, finAdele_sub_apply, idem_of_mem hw,
      finAdele_one_apply, one_mul, sub_self, add_zero, v_algebraMap_apply, map_inv₀]
    exact congrArg (·⁻¹) (w.valuation_of_algebraMap H.γ)
  · have hw : w ∉ H.cNPlaces := h
    rw [if_neg h, finAdele_add_apply, finAdele_mul_apply, finAdele_sub_apply, idem_of_notMem hw,
      finAdele_one_apply, zero_mul, sub_zero, zero_add, map_one]

/-- `|γ|_{w̄} = |γ|_w`. -/
lemma intValuation_star_place_γ (w : FinPlace H.E) :
    (star w).intValuation H.γ = w.intValuation H.γ := by
  have h1 := valuation_star w (star (H.γ : H.E))
  rw [star_star] at h1
  rw [← H.intValuation_star_γ w, ← w.valuation_of_algebraMap (K := H.E),
    ← (star w).valuation_of_algebraMap (K := H.E)]
  exact h1

/-- At every finite place, `α ᾱ γ` is a unit (compact `Parameters.v_alpha_mul_relDifferentGen`). -/
lemma v_α_mul_star_mul_γ (w : FinPlace H.E) :
    Valued.v ((H.α.1 * star H.α.1 * algebraMap H.E (𝔸f H.E) (H.γ : H.E)) w) = 1 := by
  rw [finAdele_mul_apply, finAdele_mul_apply, map_mul, map_mul, v_star_apply, v_α_apply,
    v_α_apply, v_coe_apply, H.intValuation_star_place_γ w]
  have hmem : H.cNInE ∈ (star w).1 ↔ 1 - H.cNInE ∈ w.1 := by
    rw [mem_star_place, H.star_cNInE]
  have hne := H.intValuation_γ_ne_zero w
  rw [hmem]
  by_cases h1 : H.cNInE ∈ w.1 <;> by_cases h2 : 1 - H.cNInE ∈ w.1
  · exact absurd ⟨h1, h2⟩ (H.cN_mem_and_star w)
  · rw [if_pos h1, if_neg h2, mul_one, inv_mul_cancel₀ hne]
  · rw [if_neg h1, if_pos h2, one_mul, inv_mul_cancel₀ hne]
  · rw [if_neg h1, if_neg h2, one_mul, one_mul]
    refine intValuation_eq_one_iff.2 fun hγ ↦ ?_
    rcases H.cN_mem_of_γ_mem hγ with h | h
    · exact h1 h
    · exact h2 h

/-! ### The Weil data -/

lemma sqrtNegD_ne_zero : QuadField.sqrtNegD P.d ≠ 0 := by
  intro h
  have h2 := QuadField.sqrtNegD_sq P.d
  rw [h, zero_pow two_ne_zero, eq_comm, neg_eq_zero, Nat.cast_eq_zero] at h2
  exact P.d_prime.ne_zero h2

lemma sqrtNegDInE_coe : ((H.sqrtNegDInE : H.E)) =
    algebraMap (QuadField P.d) H.E (QuadField.sqrtNegD P.d) := by
  change algebraMap (QuadField P.d) H.E ((QuadField.sqrtNegDInt P.d : 𝓞 (QuadField P.d)) :
    QuadField P.d) = _
  congr 1
  simp [two_mul]

lemma c₀InE_coe : ((H.c₀InE : H.E)) =
    algebraMap (QuadField P.d) H.E ((1 + QuadField.sqrtNegD P.d) / 2) := by
  change algebraMap (QuadField P.d) H.E ((QuadField.c₀ P.d : 𝓞 (QuadField P.d)) :
    QuadField P.d) = _
  rw [QuadField.coe_c₀]

lemma sqrtNegDInE_ne_zero : (H.sqrtNegDInE : H.E) ≠ 0 := by
  rw [sqrtNegDInE_coe]
  exact (_root_.map_ne_zero _).2 sqrtNegD_ne_zero

/-- The element `ȷ = −1/√-d` of the Weil data (compact: `-(P.sqrtNegDInE s).val⁻¹`). -/
def j : H.E := -((H.sqrtNegDInE : H.E))⁻¹

lemma j_mul_sqrtNegDInE : H.j * (H.sqrtNegDInE : H.E) = -1 := by
  rw [j, neg_mul, inv_mul_cancel₀ H.sqrtNegDInE_ne_zero]

lemma star_j : star H.j = -H.j := by
  have : star ((H.sqrtNegDInE : 𝓞 H.E) : H.E) = -((H.sqrtNegDInE : 𝓞 H.E) : H.E) := by
    rw [← coe_star_ringOfIntegers, H.star_sqrtNegDInE]; rfl
  rw [j, star_neg, star_inv₀, this, inv_neg, neg_neg]

lemma phi_j (v : H.Φ) : Φ v H.j = Complex.I / √(P.d : ℝ) := by
  rw [j, map_neg, map_inv₀, sqrtNegDInE_coe, CMHost.phi_algebraMap, QuadField.sqrtNegD_coe,
    mul_inv, Complex.inv_I]
  ring

lemma im_phi_j_pos (v : H.Φ) : 0 < (Φ v H.j).im := by
  rw [phi_j]
  have hd : (0 : ℝ) < √(P.d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast P.d_prime.pos)
  rw [Complex.div_ofReal_im, Complex.I_im]
  positivity

lemma isIntegral_traceOne : IsIntegral ℤ ((1 - H.j⁻¹) / 2) := by
  have h : (1 - H.j⁻¹) / 2 = (H.c₀InE : H.E) := by
    rw [c₀InE_coe, map_div₀, map_add, map_one, ← sqrtNegDInE_coe, map_ofNat, j, inv_neg, inv_inv,
      sub_neg_eq_add]
  rw [h]
  exact RingOfIntegers.isIntegral_coe H.c₀InE

/-- The idele `ȷ α ᾱ` has valuation `exp(ord_w 𝔇_{E/ℚ})` at every finite place (the field
`WeilData.self_dual`; compact: `congr($(v_alpha_mul_relDifferentGen ..) / ...)`). -/
lemma self_dual (w : FinPlace H.E) :
    Valued.v ((algebraMap H.E (𝔸f H.E) H.j * H.α.1 * star H.α.1) w) =
      WithZero.exp (multiplicity w.1 (differentIdeal ℤ (𝓞 H.E)) : ℤ) := by
  set g : 𝓞 H.E := H.γ * H.sqrtNegDInE with hgdef
  have hg0 : g ≠ 0 := mul_ne_zero H.γ_ne_zero
    (fun h ↦ H.sqrtNegDInE_ne_zero (by rw [h]; rfl))
  have e : (algebraMap H.E (𝔸f H.E) H.j * H.α.1 * star H.α.1) *
      algebraMap H.E (𝔸f H.E) (g : H.E) =
      -(H.α.1 * star H.α.1 * algebraMap H.E (𝔸f H.E) (H.γ : H.E)) := by
    have hg : (g : H.E) = (H.γ : H.E) * (H.sqrtNegDInE : H.E) := rfl
    have hj : algebraMap H.E (𝔸f H.E) H.j * algebraMap H.E (𝔸f H.E) (H.sqrtNegDInE : H.E) =
        -1 := by
      rw [← map_mul, H.j_mul_sqrtNegDInE, map_neg, map_one]
    rw [hg, map_mul]
    linear_combination (H.α.1 * star H.α.1 * algebraMap H.E (𝔸f H.E) (H.γ : H.E)) * hj
  have ev : Valued.v ((algebraMap H.E (𝔸f H.E) H.j * H.α.1 * star H.α.1) w) *
      w.intValuation g = 1 := by
    have := congrArg (fun x : 𝔸f H.E ↦ Valued.v (x w)) e
    rw [finAdele_mul_apply, map_mul, finAdele_neg_apply, Valuation.map_neg,
      H.v_α_mul_star_mul_γ w, H.v_coe_apply w g] at this
    exact this
  rw [intValuation_eq_exp_neg_multiplicity w hg0] at ev
  rw [H.different_eq_span_γ_mul, eq_inv_of_mul_eq_one_left ev, ← WithZero.exp_neg, neg_neg]

/-- **The Weil data of the host** (compact `Parameters.instWeilDataE`): `ȷ = −1/√-d`, the idele
`α`, the splitting character, the inert sign (Lib `exists_eq_principalIdele_mul_norm`). -/
instance instWeilData : WeilData H.E where
  toStablyUnram := H.instStablyUnram
  toSplittingChar := H.instSplittingChar
  j := H.j
  star_j := H.star_j
  im_pos := H.im_phi_j_pos
  α := H.α
  self_dual := H.self_dual
  isIntegral_traceOne := H.isIntegral_traceOne
  υ_inert := exists_eq_principalIdele_mul_norm.2.2

end KHost

end RealQuadraticHecke
