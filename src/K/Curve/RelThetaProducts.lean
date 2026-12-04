import K.Curve.RelTightFrameExists
import New.Curve.ThetaProducts

/-!
# Theta products along tight frames of the host (port of compact `New/Curve/ThetaProducts.lean`)

The generic lemmas of the compact file (`sum_pow_eq_zero_of_null`, `coeff_sum_frob_ne_zero_iff`)
are used by import. The host-dependent part:
* `KHost.T` (the partner `T ν = c_M F_ν` of the host; `KData.T = KData.host.T`), `KHost.T_pow`
  (`T(p^j) = c_M F^j`, `F = (p mod C, frobH p)`), `KParams.frobC_pow`, `KParams.cM_mul_comm`
  (`c_M` is central), `KParams.cM_mul_cM`;
* `KHost.norm_le_of_mem_placeOfEmb`: elements of the place induced by `f : E → ℂ_p` above a nonsplit
  `p ∤ N₀ A` have `|f(t)| ≤ p^{(χ_K(p)−1)/2}` — the characteristic-`p` quotient of Fact B.33 (the
  uniformizer is `p` for inert `p` and `√-d` at `p = d`; `KHost.sqrtNegDInE_notMem_sq`: `E/K` is
  unramified at `(√-d)`, from `𝔇_{E/K} = (γ)`);
* `KHost.exists_frob_at_padicEmb`: from the specification of `frobH` (field `KHost.frobH_spec`, at a
  designated place), the Frobenius partners at the place of `f₀ = ιₚ ∘ lift` are the conjugates
  `k T(p^j) k⁻¹` for one `k ∈ Γ` depending on `ιₚ` (readable §10.4: "Changing the prime-adic
  embedding conjugates the Frobenius element but does not change its cyclotomic projection");
* `KHost.exists_frame_rows_frob` (compact `Parameters.exists_frame_rows_frob`; readable (10.14)),
  `KHost.thetaProducts` (compact `Parameters.thetaProducts`), `KHost.thetaProducts_normal_form`
  (compact `Parameters.thetaProducts_normal_form`, Fact B.33). The compact partner
  `placeOfInt (−p^j) · v` becomes the left multiplication by `k T(p^j) k⁻¹` (readable (10.13),
  (10.15)); `k` is existential, chosen before the frames; the hypothesis `p ∤ N₀ A` is added (it
  holds at every nonsplit prime of a datum, `KData.not_dvd_N₀_mul_A`). The proof of the normal form
  is compact's.
-/
noncomputable section

open MvPowerSeries Finset ComplexConjugate LinearTopology NumberField IsLocalRing CharP
  IsDedekindDomain HeightOneSpectrum
open scoped Pointwise

namespace RealQuadraticHecke

namespace KParams

variable (P : KParams)

lemma unitOf_pow (m n j : ℕ) {d1 : Decidable (IsUnit ((n ^ j : ℕ) : ZMod m))}
    {d2 : Decidable (IsUnit (n : ZMod m))} :
    (if h : IsUnit ((n ^ j : ℕ) : ZMod m) then h.unit else 1) =
      (if h : IsUnit (n : ZMod m) then h.unit else 1) ^ j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · conv_rhs => rw [pow_zero]
    split_ifs with h1
    · ext; simp
    · simp at h1
  · have hiff : IsUnit ((n ^ j : ℕ) : ZMod m) ↔ IsUnit (n : ZMod m) := by
      rw [Nat.cast_pow]; exact isUnit_pow_iff hj.ne'
    split_ifs with h1 h2 h2
    · ext; simp
    · exact absurd (hiff.1 h1) h2
    · exact absurd (hiff.2 h2) h1
    · simp

lemma frobC_pow (S c A n j : ℕ) : P.frobC S c A (n ^ j) = P.frobC S c A n ^ j := by
  simp only [frobC, unitOf_pow, Prod.pow_mk]

lemma cM_mul_comm (S c A : ℕ) (x : P.C S c A × P.G₀) : P.cM S c A * x = x * P.cM S c A := by
  obtain ⟨a, b⟩ := x
  simp only [cM, Prod.mk_mul_mk, Prod.mk.injEq]
  exact ⟨mul_comm _ _, P.c₀_comm b⟩

lemma cM_mul_cM (S c A : ℕ) : P.cM S c A * P.cM S c A = 1 := by
  simp only [cM, negC, Prod.mk_mul_mk, P.c₀_mul_self, neg_mul_neg, mul_one, Prod.mk_one_one]

end KParams

namespace KHost

variable {P : KParams} {S c A : ℕ} [NeZero A] (H : KHost P S c A)

/-- The partner element `T ν = c_M F_ν` of the host (`KData.T` for the host of a datum). -/
def T (ν : ℕ) : P.C S c A × P.G₀ :=
  P.cM S c A * (P.frobC S c A ν, Endgame.frobOnNat H.frobH ν)

omit [NeZero A] in
lemma T_pow {p : ℕ} (hp : p.Prime) (j : ℕ) :
    H.T (p ^ j) = P.cM S c A * (P.frobC S c A p, H.frobH p) ^ j := by
  rw [T, Prod.pow_mk, P.frobC_pow]
  congr 2
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [Endgame.frobOnNat]
  · exact Endgame.frobOnNat_prime_pow _ hp hj

omit [NeZero A] in
lemma galOfPlace_star (v : H.Φ) (x : H.E) :
    H.galOfPlace v (star x) = star (H.galOfPlace v x) :=
  map_star_CM ((H.galOfPlace v : H.E ≃ₐ[QuadField P.d] H.E) : H.E →+* H.E) x

variable {p : ℕ} [fp : Fact p.Prime]

omit [NeZero A] in
/-- A uniformizer at a place `w` above `p` dominates every element of `w` under an embedding
inducing `w`. -/
lemma norm_le_of_mem_of_uniformizer (f : H.E →+* ℂ_[p]) {π t : 𝓞 H.E}
    (hπ2 : π ∉ (placeOfEmb f).1 ^ 2) (ht : t ∈ (placeOfEmb f).1) :
    ‖f (t : H.E)‖ ≤ ‖f (π : H.E)‖ := by
  set w := placeOfEmb f
  have hπ0 : π ≠ 0 := fun h ↦ hπ2 (by rw [h]; exact Ideal.zero_mem _)
  have h1 : w.intValuation t ≤ WithZero.exp (-((1 : ℕ) : ℤ)) :=
    (intValuation_le_pow_iff_mem w t 1).2 (by rwa [pow_one])
  have h2 : WithZero.exp (-((1 : ℕ) : ℤ)) ≤ w.intValuation π := by
    rw [exp_le_intValuation_iff_emultiplicity_le, ← ENat.lt_natCast_add_one_iff]
    have := (emultiplicity_lt_iff_not_dvd (k := 2)).2
      (show ¬w.asIdeal ^ 2 ∣ Ideal.span {π} by rwa [Ideal.dvd_span_singleton])
    convert this using 2
    norm_num
  have hv : w.valuation H.E (t : H.E) ≤ w.valuation H.E (π : H.E) := by
    rw [valuation_of_algebraMap, valuation_of_algebraMap]
    exact h1.trans h2
  have h3 := ((isEquiv_placeOfEmb f).le_iff_le (x := (t : H.E)) (y := (π : H.E))).2 hv
  rw [Valuation.comap_apply, Valuation.comap_apply, NormedField.valuation_apply,
    NormedField.valuation_apply] at h3
  exact_mod_cast h3

omit [NeZero A] in
/-- `√-d` is a uniformizer at the places above `d` when `d ∤ N₀ A`: `E/K` is unramified at the
prime `(√-d)` of `K`, since `𝔇_{E/K} = (γ)` and `γ` divides an integer supported on `N₀ A`
(readable §5.5, §10.4: "At `p = d`, the extension `M/ℚ` is unramified"). -/
lemma sqrtNegDInE_notMem_sq (hdA : ¬P.d ∣ P.N₀ * A) {w : FinPlace H.E}
    (hw : (P.d : 𝓞 H.E) ∈ w.1) : H.sqrtNegDInE ∉ w.1 ^ 2 := by
  intro h
  set K := QuadField P.d
  set 𝔭 : Ideal (𝓞 K) := Ideal.span {QuadField.sqrtNegDInt P.d}
  have hstar : star (QuadField.sqrtNegDInt P.d) = -QuadField.sqrtNegDInt P.d := by
    simp only [QuadField.sqrtNegDInt, star_sub, star_mul, star_ofNat, QuadField.star_c₀, star_one]
    ring
  have hnorm : Ideal.absNorm 𝔭 = P.d := by
    have h1 := QuadField.absNorm_span_eq_mul_star P.d (QuadField.sqrtNegDInt P.d)
    rw [hstar, mul_neg, ← sq, QuadField.sqrtNegDInt_sq, neg_neg] at h1
    exact_mod_cast h1
  have hne : 𝔭 ≠ ⊥ := fun h0 ↦ by
    rw [h0, Ideal.absNorm_bot] at hnorm
    exact P.d_prime.ne_zero hnorm.symm
  have hprime : 𝔭.IsPrime := Ideal.isPrime_of_irreducible_absNorm (by rw [hnorm]; exact P.d_prime)
  have hmax : 𝔭.IsMaximal := hprime.isMaximal hne
  have hmap : 𝔭.map (algebraMap (𝓞 K) (𝓞 H.E)) = Ideal.span {H.sqrtNegDInE} := by
    rw [Ideal.map_span, Set.image_singleton]; rfl
  have hP : w.1 ^ 2 ∣ 𝔭.map (algebraMap (𝓞 K) (𝓞 H.E)) := by
    rw [hmap, Ideal.dvd_span_singleton]; exact h
  have hd := pow_sub_one_dvd_differentIdeal_aux (𝓞 K) K H.E (p := 𝔭) w.1 two_ne_zero hne hP
  rw [H.differentK_eq, pow_one, Ideal.dvd_span_singleton] at hd
  obtain ⟨M, -, hMp, hγM⟩ := H.γ_dvd
  have hM : (M : 𝓞 H.E) ∈ w.1 := w.1.mem_of_dvd hγM hd
  rw [w.natCast_mem_iff_dvd hw] at hM
  exact hdA (hMp _ P.d_prime hM)

/-- **Elements of a place above a nonsplit prime are small** (readable §10.4: the
characteristic-`p` quotient of Fact B.33): if `χ_K(p) ≠ 1` and `p ∤ N₀ A`, every `t` in the place
induced by `f : E → ℂ_p` has `|f(t)| ≤ p^{(χ_K(p) − 1)/2}` (`p` is a uniformizer for inert `p`,
`√-d` at `p = d`). -/
lemma norm_le_of_mem_placeOfEmb (hp : chiK P.d p ≠ 1) (hpA : ¬p ∣ P.N₀ * A)
    (f : H.E →+* ℂ_[p]) {t : 𝓞 H.E} (ht : t ∈ (placeOfEmb f).1) :
    ‖f (t : H.E)‖ ≤ (p : ℝ) ^ ((chiK P.d p - 1) / 2 : ℝ) := by
  set w := placeOfEmb f
  have hpw : (p : 𝓞 H.E) ∈ w.1 := natCast_mem_placeOfEmb f
  have hp0 : (0 : ℝ) < p := by exact_mod_cast fp.out.pos
  rcases chiK_cases P.d p with ⟨rfl, h0⟩ | ⟨hne, h1 | h1⟩
  · -- `p = d`: the uniformizer `√-d`
    have hsq : H.sqrtNegDInE * H.sqrtNegDInE = -(P.d : 𝓞 H.E) := H.sqrtNegDInE_mul_self
    have hπw : H.sqrtNegDInE ∈ w.1 := by
      have : H.sqrtNegDInE * H.sqrtNegDInE ∈ w.1 := by rw [hsq]; exact neg_mem hpw
      rcases w.isPrime.mem_or_mem this with h | h <;> exact h
    have hπ2 := H.sqrtNegDInE_notMem_sq hpA hpw
    refine (H.norm_le_of_mem_of_uniformizer f hπ2 ht).trans (le_of_eq ?_)
    have hn : ‖f (H.sqrtNegDInE : H.E)‖ ^ 2 = (P.d : ℝ)⁻¹ := by
      rw [sq, ← norm_mul, ← map_mul]
      have : ((H.sqrtNegDInE : H.E) * (H.sqrtNegDInE : H.E)) = -(P.d : H.E) := by
        have := congrArg (fun y : 𝓞 H.E ↦ (y : H.E)) hsq
        simpa using this
      rw [this, map_neg, norm_neg, map_natCast, norm_p_eq_inv]
    rw [h0]
    have hrhs : ((P.d : ℝ) ^ ((((0 : ℤ) : ℝ) - 1) / 2)) ^ 2 = (P.d : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
      norm_num
      rw [Real.rpow_neg_one]
    exact (pow_left_inj₀ (norm_nonneg _) (Real.rpow_nonneg hp0.le _) two_ne_zero).1
      (hn.trans hrhs.symm)
  · exact absurd h1 hp
  · -- inert `p`: the uniformizer `p`
    have hpd : ¬p ∣ P.N₀ * P.d * A := by
      intro h
      rw [mul_right_comm] at h
      rcases (Nat.Prime.dvd_mul fp.out).1 h with h | h
      · exact hpA h
      · exact hne ((Nat.prime_dvd_prime_iff_eq fp.out P.d_prime).1 h)
    have hπ2 := H.natCast_notMem_sq hpd hpw
    refine (H.norm_le_of_mem_of_uniformizer f hπ2 ht).trans (le_of_eq ?_)
    rw [h1]
    have : ((p : 𝓞 H.E) : H.E) = (p : H.E) := by simp
    rw [this, map_natCast, norm_p_eq_inv]
    norm_num
    rw [Real.rpow_neg_one]

omit [NeZero A] in
/-- `x ↦ conj (ρ (conj x))` for `ρ ∈ Gal(E/K)` (conjugation by the central complex conjugation
of `E/ℚ`). -/
def starConj (ρ : H.E ≃ₐ[QuadField P.d] H.E) : H.E ≃ₐ[QuadField P.d] H.E :=
  AlgEquiv.ofRingEquiv
    (f := ((starRingAut : RingAut H.E).trans ρ.toRingEquiv).trans (starRingAut : RingAut H.E))
    (fun y ↦ by
      change star (ρ (star (algebraMap (QuadField P.d) H.E y))) = algebraMap (QuadField P.d) H.E y
      rw [← map_star_CM (algebraMap (QuadField P.d) H.E), AlgEquiv.commutes,
        map_star_CM (algebraMap (QuadField P.d) H.E), star_star])

omit [NeZero A] in
lemma starConj_apply (ρ : H.E ≃ₐ[QuadField P.d] H.E) (x : H.E) :
    H.starConj ρ x = star (ρ (star x)) := rfl

omit [NeZero A] in
lemma galEquiv_starConj (ρ : H.E ≃ₐ[QuadField P.d] H.E) :
    H.galEquiv (H.starConj ρ) = H.galEquiv ρ := by
  set cQ : H.E ≃ₐ[ℚ] H.E := (NumberField.IsCMField.complexConj H.E).restrictScalars ℚ
  have h1 : (H.starConj ρ).restrictScalars ℚ = cQ * ρ.restrictScalars ℚ * cQ := by
    ext x; rfl
  rw [← H.resM_restrictScalars, h1, map_mul, map_mul, H.resM_conj, H.resM_restrictScalars,
    P.cM_mul_comm, mul_assoc, P.cM_mul_cM, mul_one]

/-- The `p`-adic embedding `f₀ = ιₚ ∘ lift` of the host (readable §10.4: "fix a prime-adic
embedding `f₀`"; the CM embeddings are `ιₚ ∘ Φ_v = f₀ ∘ σ_v`). -/
def padicEmb [PadicPlace p] : H.E →+* ℂ_[p] := (ιₚ : ℂ →+* ℂ_[p]).comp (H.lift : H.E →+* ℂ)

omit [NeZero A] in
lemma padicEmb_galOfPlace [PadicPlace p] (v : H.Φ) (x : H.E) :
    H.padicEmb (H.galOfPlace v x) = ιₚ (Φ v x) := by
  rw [padicEmb, RingHom.comp_apply, CMHost.phi_def]; rfl

omit [NeZero A] in
lemma galOfPlace_placeEquiv_symm_mul (X : P.C S c A × P.G₀) (v : H.Φ) :
    H.galOfPlace (H.placeEquiv.symm X * v) = H.galEquiv.symm X * H.galOfPlace v := by
  rw [map_mul]
  congr 1
  show H.galOfPlace (H.galOfPlace.symm (H.galEquiv.symm X)) = _
  exact MulEquiv.apply_symm_apply _ _

omit [NeZero A] in
variable (p) in
/-- The Frobenius property of a conjugator `k` at `p` (readable §10.4): for every live `j` the
element `ρ_j ∈ Gal(E/K)` with `galEquiv ρ_j = k T(p^j) k⁻¹` satisfies `ρ_j(x̄) ≡ x^{p^j}` modulo
the place of `ιₚ ∘ lift`. -/
def IsFrobConj [PadicPlace p] (k : P.C S c A × P.G₀) : Prop :=
  ∀ j : ℕ, (Odd j ∨ p = P.d) → ∃ ρ : H.E ≃ₐ[QuadField P.d] H.E,
    (∀ x : 𝓞 H.E, ρ • star x - x ^ p ^ j ∈ (placeOfEmb H.padicEmb).1) ∧
    H.galEquiv ρ = k * H.T (p ^ j) * k⁻¹

omit [NeZero A] in
/-- **The Frobenius at the place of `f₀`** (readable §10.4): for a nonsplit `p ∤ N₀ A` there is
`k ∈ Γ` such that for every live `j` the element `ρ_j ∈ Gal(E/K)` with
`galEquiv ρ_j = k T(p^j) k⁻¹` satisfies `ρ_j(x̄) ≡ x^{p^j}` modulo the place of `f₀ = ιₚ ∘ lift`.
Changing the embedding conjugates the designated Frobenius (field `KHost.frobH_spec`); the places above `p`
differ by `Gal(E/K)` and complex conjugation (`CMHost.exists_smul_eq_or_star`). -/
lemma exists_frob_at_padicEmb [PadicPlace p] (hp : chiK P.d p ≠ 1)
    (hpA : ¬p ∣ P.N₀ * A) : ∃ k : P.C S c A × P.G₀, ∀ j : ℕ, (Odd j ∨ p = P.d) →
      ∃ ρ : H.E ≃ₐ[QuadField P.d] H.E,
        (∀ x : 𝓞 H.E, ρ • star x - x ^ p ^ j ∈ (placeOfEmb H.padicEmb).1) ∧
        H.galEquiv ρ = k * H.T (p ^ j) * k⁻¹ := by
  obtain ⟨w₀, hw₀, hρ⟩ := H.frobH_spec p fp.out hp hpA
  have hw₁ : (p : 𝓞 H.E) ∈ (placeOfEmb H.padicEmb).1 := natCast_mem_placeOfEmb _
  obtain ⟨v, hv⟩ := H.exists_smul_eq_or_star hw₀ hw₁
  refine ⟨(H.placeEquiv v)⁻¹, fun j hj ↦ ?_⟩
  obtain ⟨ρ, hρw, hρe⟩ := hρ j hj
  set σ := H.galOfPlace v with hσ
  set ρ' : H.E ≃ₐ[QuadField P.d] H.E := σ⁻¹ * ρ * σ
  have key : ∀ x : 𝓞 H.E, H.galOfPlaceInt v (ρ' • star x) = ρ • star (H.galOfPlaceInt v x) := by
    intro x
    apply RingOfIntegers.ext
    rw [CMHost.coe_galOfPlaceInt, coe_galK_smul, coe_galK_smul, coe_star_ringOfIntegers,
      coe_star_ringOfIntegers, CMHost.coe_galOfPlaceInt]
    simp only [ρ', AlgEquiv.mul_apply, AlgEquiv.aut_inv, ← hσ, AlgEquiv.apply_symm_apply]
    exact congrArg ρ (H.galOfPlace_star v (x : H.E))
  have hρ'w : ∀ x : 𝓞 H.E, ρ' • star x - x ^ p ^ j ∈ (v • w₀).1 := by
    intro x
    rw [CMHost.mem_smul, map_sub, map_pow, key]
    exact hρw _
  have hρ'e : H.galEquiv ρ' = (H.placeEquiv v)⁻¹ * H.T (p ^ j) * (H.placeEquiv v)⁻¹⁻¹ := by
    rw [inv_inv, map_mul, map_mul, map_inv, hρe, H.T_pow fp.out]; rfl
  rcases hv with hv | hv
  · exact ⟨ρ', hv ▸ hρ'w, hρ'e⟩
  · refine ⟨H.starConj ρ', fun x ↦ ?_, by rw [H.galEquiv_starConj, hρ'e]⟩
    rw [← hv, mem_star_place, star_sub, star_pow]
    have key2 : star (H.starConj ρ' • star x) = ρ' • star (star x) := by
      apply RingOfIntegers.ext
      rw [coe_star_ringOfIntegers, coe_galK_smul, coe_galK_smul, starConj_apply,
        coe_star_ringOfIntegers, coe_star_ringOfIntegers, coe_star_ringOfIntegers, star_star,
        star_star]
    rw [key2]
    exact hρ'w (star x)

/-- `M α` is integral for an integer `M` divisible by `γ` (compact `Parameters.N₁_mul_α_mem`, with
`P'(ζ) ∣ N₁`). -/
lemma natCast_mul_α_mem {M : ℕ} (h : H.γ ∣ (M : 𝓞 H.E)) : (M : 𝔸f H.E) * H.α.1 ∈ Ô H.E := by
  rw [mem_Ô]
  intro w
  have hM : (M : 𝔸f H.E) = algebraMap H.E (𝔸f H.E) ((M : 𝓞 H.E) : H.E) := by
    rw [show ((M : 𝓞 H.E) : H.E) = (M : H.E) by simp, map_natCast]
  rw [finAdele_mul_apply, map_mul, H.v_α_apply, hM, H.v_coe_apply]
  obtain ⟨k, hk⟩ := h
  split_ifs
  · rw [hk, map_mul, mul_comm (w.intValuation H.γ), mul_assoc,
      mul_inv_cancel₀ (H.intValuation_γ_ne_zero w), mul_one]
    exact w.intValuation_le_one _
  · rw [mul_one]; exact w.intValuation_le_one _

omit [NeZero A] in
/-- The partner place `k T(p^j) k⁻¹` (as an element of the group of places), acting by left
multiplication: the coupling of `KHost.exists_frame_rows_frob` and
`KHost.thetaProducts_normal_form` (compact `placeOfInt (−p^j)`). -/
def frobPartner (k : P.C S c A × P.G₀) (p j : ℕ) : H.Φ :=
  H.placeEquiv.symm (k * H.T (p ^ j) * k⁻¹)

omit [NeZero A] in
/-- In characteristic `p`, natural numbers are fixed by `x ↦ x^{p^j}`. -/
lemma natCast_pow_prime_pow {Q : Type} [CommRing Q] [CharP Q p] (n j : ℕ) :
    (n : Q) ^ p ^ j = n := by
  rw [← iterateFrobenius_def, map_natCast]

/-- **Frobenius rows** (compact `Parameters.exists_frame_rows_frob`; readable (10.14)): let
`χ_K(p) ≠ 1`, `p ∤ N₀ A`. There is `k ∈ Γ` (the conjugator of the designated Frobenius to the
place of `ιₚ ∘ lift`) such that for every tight frame `(w_i)` of length `M` and `β ∈ 𝔬`,
`z_{v,i} = β ι(conj Φ_v(w_i)) ∈ 𝔬` and, in characteristic `p` modulo elements of valuation
`≥ (1 − (p/d))/2`, `∑_i z_{v,i}^{p^j} z_{v',i}` is `β^{p^j+1} M` if `v' = (k T(p^j) k⁻¹) v` and `0`
otherwise (`j` odd or `p = d`). The partner is the left multiplication by the conjugate
`k T(p^j) k⁻¹` of `T(p^j) = c_M F^j` (readable (10.13), (10.15)); compact: `placeOfInt (−p^j) · v`.
The frame `(w_i)` is quantified after `k`: `k` depends only on `ιₚ`. -/
lemma exists_frame_rows_frob_of [PadicPlace p] (hp : chiK P.d p ≠ 1)
    (hpA : ¬p ∣ P.N₀ * A) (k : P.C S c A × P.G₀) (hk : H.IsFrobConj p k) :
    ∀ {J : Type} [Fintype J] {w : J → H.E}
      {M : ℕ}, IsTightFrame w 1 M → ∀ β : valRingCp p, ∃ z : H.Φ → J → valRingCp p,
      (∀ v i, (z v i : ℂ_[p]) = β.1 * ιₚ (conj (Φ v (w i)))) ∧
      ∀ (Q : Type) [CommRing Q] [CharP Q p] (g : valRingCp p →+* Q),
        (∀ x : valRingCp p, ‖x.1‖ ≤ (p : ℝ) ^ ((chiK P.d p - 1) / 2 : ℝ) → g x = 0) →
        ∀ j, Odd j ∨ p = P.d → ∀ v v' : H.Φ, ∑ i, g (z v i) ^ p ^ j * g (z v' i) =
          if H.frobPartner k p j * v = v' then g β ^ p ^ j * g β * M
            else 0 := by
  intro J _ w M hw β
  obtain ⟨Nγ, -, hNγp, hγNγ⟩ := H.γ_dvd
  have hpN : p.Coprime Nγ := (Nat.Prime.coprime_iff_not_dvd fp.out).2
    (fun h ↦ hpA (hNγp p fp.out h))
  have hxint : ∀ i, IsIntegral ℤ ((Nγ : H.E) * w i) := fun i ↦ by
    rw [← algebraMap_mem_Ô]
    have h' : (H.α⁻¹).1 * algebraMap H.E (𝔸f H.E) (w i) ∈ Ô H.E := hw.1 i
    have h := mul_mem (H.natCast_mul_α_mem hγNγ) h'
    convert h using 1
    rw [map_mul, map_natCast, mul_assoc, ← mul_assoc H.α.1, Units.mul_inv, one_mul]
  let x : J → 𝓞 H.E := fun i ↦ ⟨(Nγ : H.E) * w i, hxint i⟩
  have hx : ∀ i, ((x i : 𝓞 H.E) : H.E) = (Nγ : H.E) * w i := fun _ ↦ rfl
  have hNunit : IsUnit ((Nγ : valRingCp p)) := isUnit_integer_iff_norm_eq_one.2 (by
    simpa using hpN.norm_natCast_eq_one ℂ_[p])
  obtain ⟨α', hα'⟩ : (Nγ : valRingCp p) ∣ β := hNunit.dvd
  let fv : H.Φ → 𝓞 H.E →+* valRingCp p := fun v ↦
    ((ιₚ.comp (Φ v)).comp (algebraMap (𝓞 H.E) H.E)).codRestrict (valRingCp p)
      (fun y ↦ id (norm_ringOfIntegers_le (ιₚ.comp (Φ v)) y))
  have hfv : ∀ v y, ((fv v y : valRingCp p) : ℂ_[p]) = ιₚ (Φ v (y : H.E)) := fun _ _ ↦ rfl
  refine ⟨fun v i ↦ fv v (star (x i)) * α', fun v i ↦ ?_, fun Q _ _ g hg j hj v v' ↦ ?_⟩
  · rw [Subring.coe_mul, hfv, coe_star_ringOfIntegers, hx, star_mul, star_natCast, map_mul,
      map_star_complex, map_natCast, map_mul, map_natCast, hα', Subring.coe_mul,
      Subring.coe_natCast]
    simp only [starRingEnd_apply]
    ring
  obtain ⟨ρ, hρw, hρe⟩ := hk j hj
  set u := H.frobPartner k p j * v with hu
  have hgu : H.galOfPlace u = ρ * H.galOfPlace v := by
    rw [hu, frobPartner, galOfPlace_placeEquiv_symm_mul, ← hρe, MulEquiv.symm_apply_apply]
  -- the Frobenius relation in the quotient
  have hfrob : ∀ y : 𝓞 H.E, g (fv v (star y)) ^ p ^ j = g (fv u y) := by
    intro y
    set Y := H.galOfPlaceInt v y
    set t : 𝓞 H.E := star Y ^ p ^ j - ρ • Y
    have ht : t ∈ (placeOfEmb H.padicEmb).1 := by
      have := hρw (star Y)
      rw [star_star] at this
      have h2 := neg_mem this
      rwa [neg_sub] at h2
    have hsmall : ‖H.padicEmb (t : H.E)‖ ≤ (p : ℝ) ^ ((chiK P.d p - 1) / 2 : ℝ) :=
      H.norm_le_of_mem_placeOfEmb hp hpA _ ht
    have hΦ1z : ∀ z : H.E, Φ (1 : H.Φ) z = H.lift z := fun z ↦ by
      rw [CMHost.phi_def, H.galOfPlace_one_apply]
    have hdiff : fv v (star y) ^ p ^ j - fv u y = fv 1 t := by
      apply Subtype.ext
      rw [AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow, hfv, hfv, hfv]
      simp only [t, Y, map_sub, map_pow, coe_star_ringOfIntegers, CMHost.coe_galOfPlaceInt,
        coe_galK_smul, hΦ1z]
      rw [CMHost.phi_def, CMHost.phi_def, H.galOfPlace_star, hgu, AlgEquiv.mul_apply]
    have hΦ1 : ιₚ (Φ (1 : H.Φ) (t : H.E)) = H.padicEmb t := by
      rw [CMHost.phi_def, H.galOfPlace_one_apply]; rfl
    have h0 : g (fv 1 t) = 0 := hg _ (by rw [hfv, hΦ1]; exact hsmall)
    rw [← sub_eq_zero, ← map_pow, ← map_sub, hdiff, h0]
  have hsum : ∑ i, fv u (x i) * fv v' (star (x i)) =
      if u = v' then ((Nγ ^ 2 * M : ℕ) : valRingCp p) else 0 := by
    apply Subtype.ext
    have htf : ∑ i, Φ u (w i) * conj (Φ v' (w i)) = if u = v' then (M : ℂ) else 0 := by
      simpa using hw.2 u v'
    rw [AddSubmonoidClass.coe_finsetSum]
    simp only [Subring.coe_mul, hfv, coe_star_ringOfIntegers, hx, star_mul, star_natCast,
      map_mul, map_star_complex, map_natCast]
    have e1 : ∀ i, (Nγ : ℂ_[p]) * ιₚ (Φ u (w i)) * (ιₚ (star (Φ v' (w i))) * Nγ) =
        (Nγ : ℂ_[p]) ^ 2 * ιₚ (Φ u (w i) * conj (Φ v' (w i))) := fun i ↦ by
      rw [map_mul]; simp only [starRingEnd_apply]; ring
    rw [Finset.sum_congr rfl (fun i _ ↦ e1 i), ← Finset.mul_sum, ← map_sum, htf]
    split_ifs <;> simp
  simp only [map_mul, mul_pow]
  calc ∑ i, g (fv v (star (x i))) ^ p ^ j * g α' ^ p ^ j * (g (fv v' (star (x i))) * g α')
      = ∑ i, g (fv u (x i) * fv v' (star (x i))) * (g α' ^ p ^ j * g α') := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hfrob, map_mul]; ring
    _ = g (∑ i, fv u (x i) * fv v' (star (x i))) * (g α' ^ p ^ j * g α') := by
        rw [map_sum, Finset.sum_mul]
    _ = _ := by
        rw [hsum, hα']
        split_ifs with h1
        · simp only [map_mul, map_natCast, mul_pow, natCast_pow_prime_pow]
          push_cast; ring
        · simp

/-- `KHost.exists_frame_rows_frob_of` for the conjugator of `KHost.exists_frob_at_padicEmb`. -/
lemma exists_frame_rows_frob [PadicPlace p] (hp : chiK P.d p ≠ 1)
    (hpA : ¬p ∣ P.N₀ * A) : ∃ k : P.C S c A × P.G₀, ∀ {J : Type} [Fintype J] {w : J → H.E}
      {M : ℕ}, IsTightFrame w 1 M → ∀ β : valRingCp p, ∃ z : H.Φ → J → valRingCp p,
      (∀ v i, (z v i : ℂ_[p]) = β.1 * ιₚ (conj (Φ v (w i)))) ∧
      ∀ (Q : Type) [CommRing Q] [CharP Q p] (g : valRingCp p →+* Q),
        (∀ x : valRingCp p, ‖x.1‖ ≤ (p : ℝ) ^ ((chiK P.d p - 1) / 2 : ℝ) → g x = 0) →
        ∀ j, Odd j ∨ p = P.d → ∀ v v' : H.Φ, ∑ i, g (z v i) ^ p ^ j * g (z v' i) =
          if H.frobPartner k p j * v = v' then g β ^ p ^ j * g β * M
            else 0 := by
  obtain ⟨k, hk⟩ := H.exists_frob_at_padicEmb hp hpA
  exact ⟨k, H.exists_frame_rows_frob_of hp hpA k hk⟩

attribute [local simp] subst_comp_subst_apply subst_mul subst_smul constantCoeff_subst_eq_zero
  sum_pow_char_pow smul_sum pderiv_X sum_pow_char smul_pow Real.rpow_neg norm_p_eq_inv

/-- The set of series `∏ ι(U_{y_{j,k}}θ)(ι(b w_j†) z_k)` over `ℂ_p`, over `j` and `k ∈ c`, with
`(w_j)` a tight frame of length `M` of the host, `|ιb| = r`, `nδy_{j,k} ∈ Λ`, `p` prime to `Mn`
(compact `Parameters.thetaProducts`). -/
def thetaProducts [PadicPlace p] (δ : 𝓞 (QuadField P.d)) (r : ℝ) (c : Type) [Fintype c] :
    Set (MvPowerSeries (H.Φ × c) ℂ_[p]) :=
  {Θ | ∃ (J : Type) (_ : Fintype J) (w : J → H.E) (M n : ℕ) (b : ℂ) (y : J × c → ℂ),
    IsTightFrame w 1 M ∧ Θ = ∏ i, (taylorVia ιₚ (P.cmCurve.twistedTranslate 1 (y i)
      P.cmCurve.θ)).subst (linearSeries fun (τ, k) ↦ ite (k = i.2)
        (ιₚ (b * conj (Φ τ (w i.1)))) 0) ∧
    (p.Coprime M ∧ p.Coprime n) ∧ ‖ιₚ b‖ = r ∧ ∀ i, n * δ * y i ∈ P.cmCurve.Λ}

/-- **Normal form of theta series at non-split primes** (compact
`Parameters.thetaProducts_normal_form`; readable §10.4, Fact B.33). For `χ_K(p) ≠ 1`, `p ∤ N₀ A`,
there are a conjugator `k ∈ Γ` (of the designated Frobenius to the place of `ιₚ ∘ lift`) and
`ϖ, π` with `|ϖ| = p^{−ρ_p}`, `|π| = p^{((p/d)−1)/2}` serving all `r ≤ 1` and `Θ` in
`KHost.thetaProducts` (`δ = 1`): `IsIntegralOnNullCone` holds for each `B` with the couplings
`v ↦ (k T(p^j) k⁻¹) v`, `j ≤ log_p B`, `j` odd or `p = d`; and if `(p/d) = −1`, `r = 1`,
`Θ(ϖz) = exp(κΨ)V` with `|κ| = p^{1−1/(p−1)}`, `Ψ, V` integral, `Ψ(0) = 0`, and `∂_xΨ` has unit
coefficients exactly at the `z_y^{p^j}`, `j` odd, `(k T(p^j) k⁻¹) y = x`. Compact couples with
`placeOfInt (−p^j)`; the relative partner is the left multiplication of readable (10.13)–(10.15). -/
lemma thetaProducts_normal_form_of [PadicPlace p] (hp : chiK P.d p ≠ 1)
    (hpA : ¬p ∣ P.N₀ * A) (k : P.C S c A × P.G₀) (hk₀ : H.IsFrobConj p k) :
    ∃ ϖ π, ‖ϖ‖ = p ^ (-nonsplitWeight P.d p) ∧
    ‖π.1‖ = p ^ ((chiK P.d p - 1) / 2 : ℝ) ∧ ∀ {I : Type} [Fintype I], ∀ r ≤ 1,
    ∀ Θ ∈ H.thetaProducts 1 r I, (∀ B, IsIntegralOnNullCone
      (fun j v ↦ H.frobPartner k p j * v) {j ≤ p.log B | Odd j ∨
      p = P.d} ϖ π B Θ) ∧ (chiK P.d p = -1 → r = 1 → ∃ (κ : ℂ_[p]) (Ψ V : MvPowerSeries _
      (valRingCp p)), ‖κ‖ = p ^ (1 - 1 / (p - 1) : ℝ) ∧ constantCoeff Ψ = 0 ∧
      Θ.rescale (fun _ ↦ ϖ) = expSubst (κ • seriesToCp Ψ) * seriesToCp V ∧ ∀ x d,
      (pderiv x (Ψ.map (residue _))).coeff d ≠ 0 ↔ ∃ j y, Odd j ∧
        (H.frobPartner k p j * y.1, y.2) = x ∧ d = .single y (p ^ j)) := by
  have hk {J : Type} [Fintype J] {w : J → H.E} {M : ℕ} (hw : IsTightFrame w 1 M) :=
    H.exists_frame_rows_frob_of hp hpA k hk₀ hw
  obtain ⟨⟨e, ϖ, π, S, E, ⟨-, hϖ, hπ, π1, S0, ε, _⟩, HF⟩, hP⟩ := P.cmCurve.exists_formal_parameter,
    fp.1
  obtain ⟨_, _, _, R, _, hπ', he, ⟨⟩, ψ0, hV⟩ := HF hp
    (P.thirteen_le_of_chiK_ne_one hP hp)
  set ψ := _ + π • R; use ϖ, π, hϖ, hπ'; rintro I _ _ ha Θ ⟨J, _, w, M, n, b, y, hw, _, hM, ⟨⟩, hy⟩
  choose N κ hκ v ev using hV n hM.2
  obtain ⟨z, hz, hF⟩ := hπ' ▸ hk hw ⟨_, mul_mem hκ.1.le ha⟩
  simp [hP.coprime_iff_not_dvd] at hM S0 ψ0 hy
  let c (i : J × I) := @PowerSeries.substAlgHom (valRingCp p) _ _ (valRingCp p) _ _
    (∑ v, z v i.1 • X (v, i.2)) (by simp); let Ψ := ∑ i, c i ψ
  have cX i : c i .X = _ := substAlgHom_X ..
  refine Exists.elim ?_ fun V (⟨Ψ0, eV, cS⟩ : _ ∧ _ ∧ ∀ i, constantCoeff (c i S) = 0) ↦
    ⟨fun B τ Z Z0 hq m hm ↦ ?_, fun h _ ↦ ⟨κ, Ψ, V, by simp [*], Ψ0, eV, fun x d ↦ ?_⟩⟩
  use ∏ i, c i (v (y i) (hy _ _))
  simp (disch := simp [*]) [c, Ψ, map_subst, expSubst_sum, *, PowerSeries.substAlgHom, -map_mul]
  simp [linearSeries, *, PowerSeries.subst, Fintype.sum_prod_type, mul_smul]
  let σ := substAlgHom (R := valRingCp p) (hasSubst_of_constantCoeff_zero Z0)
  have ⟨Q, φ, K⟩ : ∃ Q : CommRingCat, ∃ φ : _ →+* Q, RingHom.ker φ = (basis τ (valRingCp p)
    ((Valuation.leIdeal _ ‖π.1‖₊).toTwoSided, m)).asIdeal := ⟨.of _, _, Ideal.mk_ker⟩
  simp [Ideal.ext_iff, basis, ← NNReal.coe_le_coe] at K
  have hT := (K (σ Ψ)).1 (by
    nontriviality
    have K0 x := by simpa [coeff_C, apply_ite, ite_apply, @forall_comm (_ ≤ m)] using (K (C x)).2
    have := of_eq_zero hP (by simpa [hπ] using K0 p)
    have t0 f e n hn := (K (f ^ p ^ n)).2 fun d h ↦ by
      rw [coeff_eq_zero_of_constantCoeff_nilpotent e (Nat.one_add_le_iff.2 (((d.degree_mono
        h).trans hm).trans_lt (p.lt_pow_of_log_lt hP.one_lt hn)))]; simp
    obtain ⟨E, hq⟩ := (congr(φ <| σ <| c · $ε)), hq φ
    simp [cX, K0, @smul_eq_C_mul τ, -Prod.forall, Fintype.sum_prod_type_right] at E t0 hq
    obtain ⟨hq⟩ := (iff_self_and.2 (sum_pow_eq_zero_of_null (he.imp_right (·.1)) E fun _ ↦ t0 _ (by
      simp [σ, cS, Z0]))).1 fun j h ↦ by
      simp [σ, ↓substAlgHom_X, mul_pow, sum_mul_sum, by simpa using hF _ (φ.comp C) K0 j h,
        mul_mul_mul_comm _ (φ _ ^ _), @sum_comm _ _ J, ← sum_mul, ← mul_sum, Fintype.sum_prod_type]
      by_cases! j ≤ p.log B <;> simp [*]
    simp [ψ, Ψ, *, ← mul_sum, @smul_eq_C_mul τ, sq]
    cases he <;> simp [by simpa using hq 0, *])
  apply_fun subst (seriesToCp <| Z ·) at eV
  simp [σ, ← map_subst, Ψ0, Z0, rescale_eq_subst, PowerSeries.subst] at eV hT
  refine eV ▸ sum_mem fun d h ↦ mul_mem ((PowerSeries.coeff_subst (by simp [*]) ..).symm.subst
    (finsum_induction _ (by simp) @(valRingCp p).add_mem fun k ↦ ?_)) (by simp)
  simp [coeff_pow, mul_sum]; refine sum_mem fun l e ↦ (?_ : ‖_‖ ≤ 1)
  simp at h e ⊢; grw [← rpow_le_norm_factorial, hT] <;> (try simp [*, hP.pos, ← Real.rpow_add,
            ← Real.rpow_mul_natCast, Real.rpow_pos_of_pos]); ring_nf; simp
  grw [← h, ← e.1, ← single_le_sum _ ‹_›] <;> simp
  obtain ⟨⟨⟩⟩ := he.resolve_left (by simp [·, chiK] at h)
  have K (x : valRingCp p) h := (residue_eq_zero_iff x).2 (π1.not_ge <|
    isUnit_integer_iff_norm_eq_one.1 · ▸ h)
  have E i := congr((fun f ↦ (f, pderiv x f)) (map (residue _) (c i $ε)))
  simp [cX, @smul_eq_C_mul (_ × I), K, ← map_natCast C, cast_eq_zero] at E
  simpa [ψ, cast_eq_zero, Ψ, *, ← mul_sum, @smul_eq_C_mul (_ × I), ← map_natCast C, Odd, ite_and,
    Fintype.sum_prod_type, Prod.ext_iff, cast_eq_zero_iff, hF _ _ K] using
    coeff_sum_frob_ne_zero_iff (by simp [cS]) x.1 (E · x.2 |>.1) d

/-- `KHost.thetaProducts_normal_form_of` for the conjugator of `KHost.exists_frob_at_padicEmb`. -/
lemma thetaProducts_normal_form [PadicPlace p] (hp : chiK P.d p ≠ 1)
    (hpA : ¬p ∣ P.N₀ * A) : ∃ k : P.C S c A × P.G₀, ∃ ϖ π, ‖ϖ‖ = p ^ (-nonsplitWeight P.d p) ∧
    ‖π.1‖ = p ^ ((chiK P.d p - 1) / 2 : ℝ) ∧ ∀ {I : Type} [Fintype I], ∀ r ≤ 1,
    ∀ Θ ∈ H.thetaProducts 1 r I, (∀ B, IsIntegralOnNullCone
      (fun j v ↦ H.frobPartner k p j * v) {j ≤ p.log B | Odd j ∨
      p = P.d} ϖ π B Θ) ∧ (chiK P.d p = -1 → r = 1 → ∃ (κ : ℂ_[p]) (Ψ V : MvPowerSeries _
      (valRingCp p)), ‖κ‖ = p ^ (1 - 1 / (p - 1) : ℝ) ∧ constantCoeff Ψ = 0 ∧
      Θ.rescale (fun _ ↦ ϖ) = expSubst (κ • seriesToCp Ψ) * seriesToCp V ∧ ∀ x d,
      (pderiv x (Ψ.map (residue _))).coeff d ≠ 0 ↔ ∃ j y, Odd j ∧
        (H.frobPartner k p j * y.1, y.2) = x ∧ d = .single y (p ^ j)) := by
  obtain ⟨k, hk⟩ := H.exists_frob_at_padicEmb hp hpA
  exact ⟨k, H.thetaProducts_normal_form_of hp hpA k hk⟩

end KHost

namespace KData

variable {P : KParams} (D : KData P)

/-- The partner of the datum is that of its host. -/
lemma T_eq_host_T (ν : ℕ) : D.T ν = D.host.T ν := rfl

/-- At a datum every nonsplit prime is prime to `N₀ A`: the primes of `N₀` and the auxiliary primes
(`≡ 1 mod N₀ d`) split in `K` (readable §5.3, §6.3). This discharges the hypothesis `p ∤ N₀ A` of
the host lemmas (`KHost.thetaProducts_normal_form`, `KHost.norm_iota_periodFactor_eq_one`). -/
lemma not_dvd_N₀_mul_A {p : ℕ} (hp : p.Prime) (h : chiK P.d p ≠ 1) : ¬p ∣ P.N₀ * D.A := by
  intro hdvd
  rcases (Nat.Prime.dvd_mul hp).1 hdvd with h0 | hA
  · apply h
    exact P.chiK_eq_one_of_dvd hp h0
  · obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hA
    have hpq' : p = q := (Nat.prime_dvd_prime_iff_eq hp (D.aux_prime q hq)).1 hpq
    subst hpq'
    apply h
    have hmod : (p : ZMod P.d) = 1 := by
      rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
      exact (D.aux_modEq p hq).of_mul_left _
    rw [hmod, map_one]

end KData
end RealQuadraticHecke
