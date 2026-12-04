import K.Selmer.RelShaWeightPieces
import K.Selmer.RelShaDyadicKernel

/-! Partial dyadic assembly.

The original-field four-torsion loss and the single-value budget are
independent of the 2-primary Stickelberger/Fitting theorem. The remaining
arithmetic assertion is an upper bound for the relative length modulo a
four-torsion submodule at every depth. It is an explicit premise of the
assembly below, not an imported fact. In particular this file does not
establish the unconditional `weightDyadicPiece`.
-/

noncomputable section
open NumberField IsDiscreteValuationRing Module Finset Function Ideal
open IsDedekindDomain.HeightOneSpectrum

namespace RealQuadraticHecke.RelSha

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : ThePrime 2 := @ThePrime.mk 2 ⟨Nat.prime_two⟩

local instance dyadicPadicDVR : DVR ℤ_[2] where
  isUnit_or_isUnit_of_add_one := fun h ↦ IsLocalRing.isUnit_or_isUnit_of_add_one h
  not_a_field' := IsDiscreteValuationRing.not_a_field ℤ_[2]

local instance dyadicPadicIntegerRing : PadicIntegerRing ℤ_[2] 2 where
  finiteQuotient {I} hI := by
    obtain ⟨M, rfl⟩ := PadicInt.ideal_eq_span_pow_p hI
    letI : NeZero (2 ^ M) := ⟨pow_ne_zero _ (by decide)⟩
    let q : QuotSpan ((2 : ℤ_[2]) ^ M) ≃+* ZMod (2 ^ M) :=
      (Ideal.quotEquivOfEq (PadicInt.ker_toZModPow (p := 2) M).symm).trans
        (RingHom.quotientKerEquivOfSurjective
          (ZMod.ringHom_surjective (PadicInt.toZModPow M)))
    exact Finite.of_equiv _ q.symm.toEquiv

variable (E : Type) [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]

/-- The fixed-field cost of a four-torsion kernel. -/
def dyadicKernelFactor : ℕ :=
  classNumber E * (idelesPowAt (placesDividing E 2) 4).index

theorem dyadicKernelFactor_ne_zero : dyadicKernelFactor E ≠ 0 := by
  letI : NeZero (4 : ℕ) := ⟨by decide⟩
  exact mul_ne_zero (classNumber_ne_zero E)
    (index_pow_at_places_le (K := E) 4 (placesDividing E 2)).1

private theorem dyadicPlaces_ncard_le :
    (placesDividing E 2).ncard ≤ Module.finrank ℚ E := by
  classical
  let p : Ideal ℤ := span {(2 : ℤ)}
  have hp : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
  have hp0 : p ≠ ⊥ := by simp [p]
  letI : p.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
  have hc : (placesDividing E 2).ncard =
      (IsDedekindDomain.primesOverFinset p (𝓞 E)).card := by
    rw [← Set.ncard_coe_finset, IsDedekindDomain.coe_primesOverFinset hp0]
    exact Set.ncard_congr' (.trans (.subtypeEquivRight (by
      simp [p, placesDividing, Ideal.map_span, Ideal.dvd_span_singleton]))
      (equivPrimesOver _ (p := p) hp0))
  rw [hc, ← NumberField.RingOfIntegers.rank, ← sum_ramification_inertia_eq_finrank p,
    ← Set.ncard_coe_finset, IsDedekindDomain.coe_primesOverFinset hp0,
    ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_eq_sum_ones]
  exact Finset.sum_le_sum fun q _ ↦ mul_pos (ramificationIdx_pos ..) (inertiaDeg_pos ..)

theorem log_dyadicKernelFactor_le :
    Real.log (dyadicKernelFactor E : ℝ) ≤
      13 * Module.finrank ℚ E + Real.log |(discr E : ℝ)| := by
  letI : NeZero (4 : ℕ) := ⟨by decide⟩
  let d := Module.finrank ℚ E
  let I := (idelesPowAt (placesDividing E 2) 4).index
  obtain ⟨hI, hIb⟩ := index_pow_at_places_le (K := E) 4 (placesDividing E 2)
  have hI4 : I ≤ 4 ^ (3 * d) := hIb.trans (by
    apply Nat.pow_le_pow_right (by decide : 0 < 4)
    have := dyadicPlaces_ncard_le E
    dsimp [d]
    omega)
  have hlog := Real.log_le_log (show 0 < (I : ℝ) by exact_mod_cast Nat.pos_of_ne_zero hI)
    (show (I : ℝ) ≤ (4 : ℝ) ^ (3 * d) by exact_mod_cast hI4)
  rw [Real.log_pow] at hlog
  push_cast at hlog
  have h4 : Real.log 4 ≤ 3 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hmul := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 3 * (d : ℝ) by positivity)
  have hclass := log_classNumber_le E
  change Real.log ((classNumber E * I : ℕ) : ℝ) ≤ _
  rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast classNumber_ne_zero E)
    (by exact_mod_cast hI)]
  change Real.log (classNumber E : ℝ) + Real.log (I : ℝ) ≤ 13 * (d : ℝ) + _
  change Real.log (classNumber E : ℝ) ≤ 4 * (d : ℝ) + _ at hclass
  linarith only [hlog, hmul, hclass]

/-- The unconditional shallow-depth case: at depths at most two the whole
raw module, rather than just the comparison kernel, is killed by four. -/
theorem length_shaOdd_dyadic_le_of_depth_le_two
    (h5040 : ∃ ζ : E, IsPrimitiveRoot ζ 5040) (e n : ℕ) (hn : n ≤ 2) :
    Module.length ℤ_[2] (shaOdd 2 E ℤ_[2] e n) ≤
      addVal ℤ_[2] (dyadicKernelFactor E : ℤ_[2]) := by
  apply length_shaOdd_four_torsion_le E ℤ_[2] (exists_primitive_four E h5040) e n
    (shaOdd 2 E ℤ_[2] e n) le_rfl
  intro z hz
  have h : (2 ^ n : ℕ) • z = 0 := by
    funext g u
    simp [↓nsmul_quot_eq_zero]
  obtain ⟨b, hb⟩ := pow_dvd_pow 2 hn
  change (2 ^ 2 : ℕ) • z = 0
  calc
    (2 ^ 2 : ℕ) • z = (2 ^ n * b) • z := by rw [hb]
    _ = b • ((2 ^ n : ℕ) • z) := by rw [mul_comm, mul_smul]
    _ = 0 := by rw [h, nsmul_zero]

/-- Iterating multiplication by four bounds every submodule killed by
`4^k` by the `k`th power of the original-field factor. This needs no
control of class numbers in varying cyclotomic layers. -/
theorem length_shaOdd_dyadic_le_of_pow_four_killed
    (h5040 : ∃ ζ : E, IsPrimitiveRoot ζ 5040) (e n k : ℕ)
    (Z : Submodule ℤ_[2] (Gal(Ω/E) → Unit → QuotSpan ((2 : ℤ_[2]) ^ n)))
    (hZ : Z ≤ shaOdd 2 E ℤ_[2] e n)
    (hk : ∀ z ∈ Z, (4 ^ k : ℕ) • z = 0) :
    Module.length ℤ_[2] Z ≤ addVal ℤ_[2] ((dyadicKernelFactor E ^ k : ℕ) : ℤ_[2]) := by
  induction k generalizing Z with
  | zero =>
    have hbot : Z = ⊥ := by
      apply le_antisymm _ bot_le
      intro z hz
      exact (Submodule.mem_bot ℤ_[2]).2 (by simpa using hk z hz)
    rw [hbot]
    simp [Module.length_bot]
  | succ k ih =>
    let u : Z →ₗ[ℤ_[2]] Z := (4 : ℤ_[2]) • LinearMap.id
    have hu (z : Z) : u z = (4 : ℕ) • z := by
      change (4 : ℤ_[2]) • z = _
      rw [show (4 : ℤ_[2]) = ((4 : ℕ) : ℤ_[2]) by norm_num,
        Nat.cast_smul_eq_nsmul]
    let K := u.ker.map Z.subtype
    let I := u.range.map Z.subtype
    have hK : K ≤ shaOdd 2 E ℤ_[2] e n := by
      rintro x ⟨z, hz, rfl⟩
      exact hZ z.2
    have hI : I ≤ shaOdd 2 E ℤ_[2] e n := by
      rintro x ⟨z, hz, rfl⟩
      exact hZ z.2
    have hK4 : ∀ x ∈ K, (4 : ℕ) • x = 0 := by
      rintro x ⟨z, hz, rfl⟩
      exact congrArg Subtype.val ((hu z).symm.trans (LinearMap.mem_ker.mp hz))
    have hIk : ∀ x ∈ I, (4 ^ k : ℕ) • x = 0 := by
      rintro x ⟨y, hy, rfl⟩
      obtain ⟨z, rfl⟩ := hy
      change (4 ^ k : ℕ) • ((u z : Z) : Gal(Ω/E) → Unit →
        QuotSpan ((2 : ℤ_[2]) ^ n)) = 0
      rw [hu]
      change (4 ^ k : ℕ) • ((4 : ℕ) • (z : Gal(Ω/E) → Unit →
        QuotSpan ((2 : ℤ_[2]) ^ n))) = 0
      rw [← mul_smul, ← pow_succ]
      exact hk z z.2
    have hlen := Module.length_eq_add_of_exact u.ker.subtype u.rangeRestrict
      (Submodule.subtype_injective _) (by rintro ⟨y, x, rfl⟩; exact ⟨x, rfl⟩)
      (by rw [LinearMap.exact_iff]; simp)
    have hker := (Submodule.equivMapOfInjective Z.subtype
      (Submodule.subtype_injective _) u.ker).length_eq
    have hrange := (Submodule.equivMapOfInjective Z.subtype
      (Submodule.subtype_injective _) u.range).length_eq
    change Module.length ℤ_[2] u.ker = Module.length ℤ_[2] K at hker
    change Module.length ℤ_[2] u.range = Module.length ℤ_[2] I at hrange
    rw [hlen, hker, hrange, pow_succ', Nat.cast_mul, addVal_mul]
    exact add_le_add
      (length_shaOdd_four_torsion_le E ℤ_[2] (exists_primitive_four E h5040) e n K hK hK4)
      (ih I hI hIk)

/-- A depth-dependent bound for the entire raw module. The factor is fixed
over the base field, but its exponent depends on the depth: this does not
yet give `WeightDyadicPiece`. -/
theorem length_shaOdd_dyadic_le_of_depth_le_twice
    (h5040 : ∃ ζ : E, IsPrimitiveRoot ζ 5040) (e n k : ℕ) (hn : n ≤ 2 * k) :
    Module.length ℤ_[2] (shaOdd 2 E ℤ_[2] e n) ≤
      addVal ℤ_[2] ((dyadicKernelFactor E ^ k : ℕ) : ℤ_[2]) := by
  apply length_shaOdd_dyadic_le_of_pow_four_killed E h5040 e n k _ le_rfl
  intro z hz
  have h : (2 ^ n : ℕ) • z = 0 := by
    funext g u
    simp [↓nsmul_quot_eq_zero]
  have hdiv : 2 ^ n ∣ 4 ^ k := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    exact pow_dvd_pow 2 hn
  obtain ⟨b, hb⟩ := hdiv
  rw [hb, mul_comm, mul_smul, h, smul_zero]

/-- An alternative conditional assembly. A uniform annihilator is enough
provided its exponent times the original-field logarithmic factor fits
the budget. Neither of these two hypotheses is supplied by the
four-torsion estimate itself. -/
theorem weightDyadicPiece_of_uniform_pow_four_killed
    (h5040 : ∃ ζ : E, IsPrimitiveRoot ζ 5040) (e k : ℕ)
    (hbudget : (k : ℝ) * Real.log (dyadicKernelFactor E : ℝ) ≤ weightBudget E e / 2)
    (hk : ∀ n (z : shaOdd 2 E ℤ_[2] e n), (4 ^ k : ℕ) • z = 0) :
    WeightDyadicPiece E e := by
  refine ⟨dyadicKernelFactor E ^ k, pow_ne_zero _ (dyadicKernelFactor_ne_zero E), ?_, ?_⟩
  · rw [Nat.cast_pow, Real.log_pow]
    exact hbudget
  · intro n
    apply length_shaOdd_dyadic_le_of_pow_four_killed E h5040 e n k _ le_rfl
    intro z hz
    exact congrArg Subtype.val (hk n ⟨z, hz⟩)



/-- The image estimate and the original-field kernel estimate add, with
no additional loss depending on the layer or the coefficient depth. -/
theorem length_shaOdd_dyadic_of_comparison
    (h5040 : ∃ ζ : E, IsPrimitiveRoot ζ 5040) (e n : ℕ) (a : ℤ)
    (Z : Submodule ℤ_[2] (Gal(Ω/E) → Unit → QuotSpan ((2 : ℤ_[2]) ^ n)))
    (hZ : Z ≤ shaOdd 2 E ℤ_[2] e n) (hkill : ∀ z ∈ Z, (4 : ℕ) • z = 0)
    (hquot : relLength (shaOdd 2 E ℤ_[2] e n) Z ≤ addVal ℤ_[2] (a.natAbs : ℤ_[2])) :
    Module.length ℤ_[2] (shaOdd 2 E ℤ_[2] e n) ≤
      addVal ℤ_[2] ((dyadicKernelFactor E * a.natAbs : ℕ) : ℤ_[2]) := by
  have h := relLength_add_length_inf (shaOdd 2 E ℤ_[2] e n) Z
  rw [inf_eq_right.mpr hZ] at h
  rw [← h, Nat.cast_mul, addVal_mul]
  calc
    _ ≤ addVal ℤ_[2] (a.natAbs : ℤ_[2]) + addVal ℤ_[2] (dyadicKernelFactor E : ℤ_[2]) :=
      add_le_add hquot (length_shaOdd_four_torsion_le E ℤ_[2]
        (exists_primitive_four E h5040) e n Z hZ hkill)
    _ = _ := add_comm _ _

private theorem log_dyadicValue_le (e : ℕ) (a : ℤ) (ha : a ≠ 0)
    (hsize : (a.natAbs : ℝ) ≤ |(discr E : ℝ)| ^ (e + 1) *
      ((e + 2 : ℕ) : ℝ) ^ (Module.finrank ℚ E * (e + 1)) *
      (2 : ℝ) ^ (12 * (Module.finrank ℚ E * (e + 1)))) :
    Real.log (a.natAbs : ℝ) ≤ (e + 1 : ℝ) * Real.log |(discr E : ℝ)| +
      Module.finrank ℚ E * (e + 1) * Real.log ((e : ℝ) + 2) +
      12 * Module.finrank ℚ E * (e + 1) := by
  have ha0 : 0 < (a.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr ha
  have hd : 0 < |(discr E : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero E)
  have hh := Real.log_le_log ha0 hsize
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at hh
  simp only [Real.log_pow] at hh
  push_cast at hh
  have h2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hm := mul_le_mul_of_nonneg_left h2
    (show 0 ≤ 12 * ((Module.finrank ℚ E : ℝ) * ((e : ℝ) + 1)) by positivity)
  nlinarith only [hh, hm]

/-- Only one smoothing pair is needed at 2. The cost is at most
`25 d k + d k L₁ + 2 d k L₂`, where `k=e+1` and the two logarithms are
those in the weight budget. In particular it fits in half that budget. -/
theorem log_dyadicProduct_le (e : ℕ) (a : ℤ) (ha : a ≠ 0)
    (hsize : (a.natAbs : ℝ) ≤ |(discr E : ℝ)| ^ (e + 1) *
      ((e + 2 : ℕ) : ℝ) ^ (Module.finrank ℚ E * (e + 1)) *
      (2 : ℝ) ^ (12 * (Module.finrank ℚ E * (e + 1)))) :
    Real.log ((dyadicKernelFactor E * a.natAbs : ℕ) : ℝ) ≤ weightBudget E e / 2 := by
  let d : ℝ := Module.finrank ℚ E
  let k : ℝ := (e : ℝ) + 1
  let Δ := |(discr E : ℝ)|
  let L₁ := Real.log (4 * d * ((e : ℝ) + 2))
  let L₂ := Real.log (2 * Δ)
  have hd : 1 ≤ d := by
    dsimp [d]
    exact_mod_cast (show 1 ≤ Module.finrank ℚ E from Module.finrank_pos)
  have hk : 1 ≤ k := by dsimp [k]; linarith [Nat.cast_nonneg (α := ℝ) e]
  have hΔ : 1 ≤ Δ := by
    dsimp [Δ]
    rw [← Int.cast_abs]
    exact_mod_cast (show (1 : ℤ) ≤ |discr E| from by
      have := abs_pos.mpr (discr_ne_zero E)
      omega)
  have hd0 : 0 ≤ d := by linarith
  have hk0 : 0 ≤ k := by linarith
  have hdk0 : 0 ≤ d * k := mul_nonneg hd0 hk0
  have hdk : 1 ≤ d * k := one_le_mul_of_one_le_of_one_le hd hk
  have hL₁ : 0 ≤ L₁ := Real.log_nonneg (by
    have he2 : (1 : ℝ) ≤ (e : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) e]
    exact one_le_mul_of_one_le_of_one_le (by linarith) he2)
  have hL₂ : 0 ≤ L₂ := Real.log_nonneg (by linarith)
  have hΔlog : Real.log Δ ≤ L₂ := Real.log_le_log (by linarith) (by linarith)
  have helog : Real.log ((e : ℝ) + 2) ≤ L₁ := Real.log_le_log (by positivity) (by
    have hh := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 4 * d by linarith)
      (show 0 ≤ (e : ℝ) + 2 by positivity)
    simpa using hh)
  have hkdk : k ≤ d * k := by simpa using mul_le_mul_of_nonneg_right hd hk0
  have hddk : d ≤ d * k := by simpa using mul_le_mul_of_nonneg_left hk hd0
  have hvalue : Real.log (a.natAbs : ℝ) ≤ 12 * d * k + d * k * L₁ + d * k * L₂ := by
    have h := log_dyadicValue_le E e a ha hsize
    change Real.log (a.natAbs : ℝ) ≤
      k * Real.log Δ + d * k * Real.log ((e : ℝ) + 2) + 12 * d * k at h
    have h₁ := mul_le_mul_of_nonneg_left hΔlog hk0
    have h₂ := mul_le_mul_of_nonneg_right hkdk hL₂
    have h₃ := mul_le_mul_of_nonneg_left helog hdk0
    linarith only [h, h₁, h₂, h₃]
  have hkernel : Real.log (dyadicKernelFactor E : ℝ) ≤ 13 * d * k + d * k * L₂ := by
    have h := log_dyadicKernelFactor_le E
    change Real.log (dyadicKernelFactor E : ℝ) ≤ 13 * d + Real.log Δ at h
    have h' := mul_le_mul_of_nonneg_right hdk hL₂
    linarith only [h, hddk, hΔlog, h']
  rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast dyadicKernelFactor_ne_zero E)
    (by exact_mod_cast Int.natAbs_ne_zero.mpr ha)]
  change Real.log (dyadicKernelFactor E : ℝ) + Real.log (a.natAbs : ℝ) ≤
    100 * d * k * (1 + L₁ + L₂) / 2
  have h₁ := mul_nonneg hdk0 hL₁
  have h₂ := mul_nonneg hdk0 hL₂
  nlinarith only [hkernel, hvalue, hdk0, h₁, h₂]

/-- The original-field factor alone fits in the dyadic budget. Together
with `length_shaOdd_dyadic_le_of_depth_le_two` this gives the entire
desired estimate at coefficient depths at most two. -/
theorem log_dyadicKernelFactor_le_half_budget (e : ℕ) :
    Real.log (dyadicKernelFactor E : ℝ) ≤ weightBudget E e / 2 := by
  have hΔ : (1 : ℝ) ≤ |(discr E : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast (show (1 : ℤ) ≤ |discr E| from by
      have := abs_pos.mpr (discr_ne_zero E)
      omega)
  have hsize : ((1 : ℤ).natAbs : ℝ) ≤ |(discr E : ℝ)| ^ (e + 1) *
      ((e + 2 : ℕ) : ℝ) ^ (Module.finrank ℚ E * (e + 1)) *
      (2 : ℝ) ^ (12 * (Module.finrank ℚ E * (e + 1))) := by
    rw [show (((1 : ℤ).natAbs : ℕ) : ℝ) = 1 by norm_num]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hΔ)
        (one_le_pow₀ (by exact_mod_cast (show 1 ≤ e + 2 by omega))))
      (one_le_pow₀ (by norm_num))
  simpa using log_dyadicProduct_le E e 1 (by decide) hsize

/-- Conditional assembly from a single fixed nonzero value. The premise
`hcompare` is the unproved arithmetic comparison at 2, not an axiom. -/
theorem weightDyadicPiece_of_fixed_comparison
    (h5040 : ∃ ζ : E, IsPrimitiveRoot ζ 5040) (e : ℕ) (a : ℤ) (ha : a ≠ 0)
    (hsize : (a.natAbs : ℝ) ≤ |(discr E : ℝ)| ^ (e + 1) *
      ((e + 2 : ℕ) : ℝ) ^ (Module.finrank ℚ E * (e + 1)) *
      (2 : ℝ) ^ (12 * (Module.finrank ℚ E * (e + 1))))
    (hcompare : ∀ n : ℕ,
      ∃ Z : Submodule ℤ_[2] (Gal(Ω/E) → Unit → QuotSpan ((2 : ℤ_[2]) ^ n)),
        Z ≤ shaOdd 2 E ℤ_[2] e n ∧ (∀ z ∈ Z, (4 : ℕ) • z = 0) ∧
          relLength (shaOdd 2 E ℤ_[2] e n) Z ≤ addVal ℤ_[2] (a.natAbs : ℤ_[2])) :
    WeightDyadicPiece E e := by
  refine ⟨dyadicKernelFactor E * a.natAbs,
    mul_ne_zero (dyadicKernelFactor_ne_zero E) (Int.natAbs_ne_zero.mpr ha),
    log_dyadicProduct_le E e a ha hsize, ?_⟩
  intro n
  obtain ⟨Z, hZ, hkill, hquot⟩ := hcompare n
  exact length_shaOdd_dyadic_of_comparison E h5040 e n a Z hZ hkill hquot

/-- The exact comparison interface at 2, with the already available
quadratic values and congruence left unchanged. No assertion that this
premise is proved is made here. -/
theorem weightDyadicPiece_of_quadratic_comparison
    (h5040 : ∃ ζ : E, IsPrimitiveRoot ζ 5040) (e : ℕ)
    (hquad : WeightQuadraticPiece E e)
    (hcompare : ∀ (v w : FinPlace (Ep E)) (a : ℤ),
      v ∉ weightPlaces (Ep E) 2 → w ∉ weightPlaces (Ep E) 2 →
      Nat.Coprime v.q w.q → a ≠ 0 → QuadraticWeightValue E e v w a →
      ∀ n : ℕ,
        ∃ Z : Submodule ℤ_[2] (Gal(Ω/E) → Unit → QuotSpan ((2 : ℤ_[2]) ^ n)),
          Z ≤ shaOdd 2 E ℤ_[2] e n ∧ (∀ z ∈ Z, (4 : ℕ) • z = 0) ∧
            relLength (shaOdd 2 E ℤ_[2] e n) Z ≤ addVal ℤ_[2] (a.natAbs : ℤ_[2])) :
    WeightDyadicPiece E e := by
  obtain ⟨v, w, a, ha, _⟩ := hquad
  obtain ⟨hv, hw, hc, hne, hval, hsize⟩ := ha 0
  exact weightDyadicPiece_of_fixed_comparison E h5040 e (a 0) hne hsize
    (hcompare (v 0) (w 0) (a 0) hv hw hc hne hval)

end RealQuadraticHecke.RelSha

