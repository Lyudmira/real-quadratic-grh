import K.Selmer.RelShaWeightPieces
import K.Selmer.RelShaDyadicKernel
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Conditional assembly of the positive-weight bound. All arithmetic
obligations are in `RelShaWeightPieces`; the four-torsion loss, change of
coefficient ring, prime-independent product and logarithmic budget are
handled here. -/

noncomputable section
open NumberField IsDiscreteValuationRing Module Finset Function Ideal
open IsDedekindDomain.HeightOneSpectrum
open scoped BigOperators Matrix.Module

namespace RealQuadraticHecke.RelSha

-- The same elementary instances as in RelShaCyclicFitting, locally, so
-- this assembly does not depend on the unfinished cyclic comparison.
local instance weightPadicDVR (p : ℕ) [ThePrime p] : DVR ℤ_[p] where
  isUnit_or_isUnit_of_add_one := fun h ↦ IsLocalRing.isUnit_or_isUnit_of_add_one h
  not_a_field' := IsDiscreteValuationRing.not_a_field ℤ_[p]

local instance weightPadicIntegerRing (p : ℕ) [ThePrime p] : PadicIntegerRing ℤ_[p] p where
  finiteQuotient {I} hI := by
    obtain ⟨M, rfl⟩ := PadicInt.ideal_eq_span_pow_p hI
    letI : NeZero (p ^ M) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    let q : QuotSpan ((p : ℤ_[p]) ^ M) ≃+* ZMod (p ^ M) :=
      (Ideal.quotEquivOfEq (PadicInt.ker_toZModPow (p := p) M).symm).trans
        (RingHom.quotientKerEquivOfSurjective
          (ZMod.ringHom_surjective (PadicInt.toZModPow M)))
    exact Finite.of_equiv _ q.symm.toEquiv

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable (E : Type) [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]

/-- The four-torsion loss is supported on the original field, not on a
variable cyclotomic layer. This factor can be included at every prime. -/
def weightKernelFactor : ℕ :=
  classNumber E * (idelesPowAt (placesDividing E 2) 4).index

theorem weightKernelFactor_ne_zero : weightKernelFactor E ≠ 0 := by
  letI : NeZero (4 : ℕ) := ⟨by decide⟩
  exact mul_ne_zero (classNumber_ne_zero E)
    (index_pow_at_places_le (K := E) 4 (placesDividing E 2)).1

private theorem weightPlaces_two_ncard_le :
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

private theorem log_weightKernelFactor_le :
    Real.log (weightKernelFactor E : ℝ) ≤
      13 * Module.finrank ℚ E + Real.log |(discr E : ℝ)| := by
  letI : NeZero (4 : ℕ) := ⟨by decide⟩
  let d := Module.finrank ℚ E
  let I := (idelesPowAt (placesDividing E 2) 4).index
  obtain ⟨hI, hIb⟩ := index_pow_at_places_le (K := E) 4 (placesDividing E 2)
  have hI4 : I ≤ 4 ^ (3 * d) := hIb.trans (by
    apply Nat.pow_le_pow_right (by decide : 0 < 4)
    have := weightPlaces_two_ncard_le E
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

section Kernel
variable (h5040 : ∃ ζ : E, IsPrimitiveRoot ζ 5040)
variable (l : ℕ) [ThePrime l] (e n : ℕ)

include h5040

private theorem weightKernel_length_le
    (Z : Submodule ℤ_[l] (Gal(Ω/E) → Unit → QuotSpan ((l : ℤ_[l]) ^ n)))
    (hZ : Z ≤ shaOdd l E ℤ_[l] e n) (hkill : ∀ z ∈ Z, (4 : ℕ) • z = 0) :
    Module.length ℤ_[l] Z ≤ addVal ℤ_[l] (weightKernelFactor E : ℤ_[l]) := by
  by_cases hl : l = 2
  · subst l
    exact length_shaOdd_four_torsion_le E ℤ_[2] (exists_primitive_four E h5040) e n Z hZ hkill
  · have hc : Nat.Coprime 2 (l ^ n) :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (fun hd ↦ hl
        ((Fact.out : l.Prime).eq_one_or_self_of_dvd 2 hd |>.resolve_left (by decide)).symm)).pow_right n
    have hc4 : Nat.Coprime 4 (l ^ n) := by simpa using hc.pow_left 2
    have hbot : Z = ⊥ := by
      apply le_antisymm _ bot_le
      intro z hz
      apply (Submodule.mem_bot ℤ_[l]).2
      have hn : l ^ n • z = 0 := by
        funext g u
        simp [↓nsmul_quot_eq_zero]
      exact (nsmul_eq_zero_iff_of_coprime hc4).1 ⟨hkill z hz, hn⟩
    rw [hbot]
    simp

private theorem weightLength_of_comparison (a : ℤ)
    (Z : Submodule ℤ_[l] (Gal(Ω/E) → Unit → QuotSpan ((l : ℤ_[l]) ^ n)))
    (hZ : Z ≤ shaOdd l E ℤ_[l] e n) (hkill : ∀ z ∈ Z, (4 : ℕ) • z = 0)
    (hquot : relLength (shaOdd l E ℤ_[l] e n) Z ≤ addVal ℤ_[l] (a.natAbs : ℤ_[l])) :
    Module.length ℤ_[l] (shaOdd l E ℤ_[l] e n) ≤
      addVal ℤ_[l] ((weightKernelFactor E * a.natAbs : ℕ) : ℤ_[l]) := by
  have h := relLength_add_length_inf (shaOdd l E ℤ_[l] e n) Z
  rw [inf_eq_right.mpr hZ] at h
  rw [← h, Nat.cast_mul, addVal_mul]
  calc
    _ ≤ addVal ℤ_[l] (a.natAbs : ℤ_[l]) + addVal ℤ_[l] (weightKernelFactor E : ℤ_[l]) :=
      add_le_add hquot (weightKernel_length_le E h5040 l e n Z hZ hkill)
    _ = _ := add_comm _ _

end Kernel

section Coefficients
variable (l : ℕ) [ThePrime l] (O : Type) [CommRing O] [PadicIntegerRing O l]

/-- A finite free basis before quotienting is also a basis after quotienting
by a scalar from Z_l. In particular there is no factor depending on the
residue degree left over in the normalized bound. -/
private def weightQuotCoordinates (a : ℤ_[l]) (b : O)
    (hb : algebraMap ℤ_[l] O a = b) :
    QuotSpan b ≃ₗ[ℤ_[l]]
      (Fin (Module.finrank ℤ_[l] O) → QuotSpan a) := by
  let I : Ideal ℤ_[l] := span {a}
  have hI : I.map (algebraMap ℤ_[l] O) = span {b} := by
    simp [I, Ideal.map_span, hb]
  exact (Ideal.quotientEquivAlgOfEq ℤ_[l] hI.symm).toLinearEquiv.trans
    (((Algebra.TensorProduct.quotIdealMapEquivQuotTensor O I).toLinearEquiv.trans
      ((Module.finBasis ℤ_[l] O).baseChange (ℤ_[l] ⧸ I)).equivFun).restrictScalars ℤ_[l])

private theorem weightCoord_mem (e n : ℕ)
    (f : QuotSpan ((l : O) ^ n) →ₗ[ℤ_[l]] QuotSpan ((l : ℤ_[l]) ^ n))
    {z : Gal(Ω/E) → Unit → QuotSpan ((l : O) ^ n)}
    (hz : z ∈ shaOdd l E O e n) :
    (fun g u ↦ f (z g u)) ∈ shaOdd l E ℤ_[l] e n := by
  have hcyc (g : Gal(Ω/E)) : cycInv l E O g = algebraMap ℤ_[l] O (cycInv l E ℤ_[l] g) := by
    simp [cycInv, cycCharIn]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro g hg
    have h := (Submodule.mem_bot O).1 (hz.1.1 g hg)
    apply (Submodule.mem_bot ℤ_[l]).2
    funext u
    simp [h]
  · apply (Submodule.mem_iInf _).2
    intro he
    apply LinearMap.mem_ker.2
    funext g u
    change f (z g u) + f (z (conjGal g) u) = 0
    rw [← map_add]
    have h := congrFun (shaOdd_conj_add_eq_zero E l O hz he g) u
    rw [Pi.add_apply, Pi.zero_apply] at h
    rw [h, map_zero]
  · obtain ⟨hadd, hram, hloc, hcont⟩ := mem_selmerModule_iff.1 hz.2
    apply mem_selmerModule_iff.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro g h
      funext u
      cases u
      have hh : z (g * h) () = z g () + (cycInv l E ℤ_[l] g ^ e) • z h () := by
        simpa [tateTwist, hcyc, ← map_pow, IsScalarTower.algebraMap_smul] using congrFun (hadd g h) ()
      simpa [tateTwist] using congrArg f hh
    · intro g hg
      funext u
      simp [hram g hg]
    · simp [obeying]
    · exact hcont.comp (fun y u ↦ f (y u))

/-- Cardinalities compare lengths over the same DVR. The coordinate map
injects the entire raw O-valued module into r copies of the Z_l-valued
module, whereas O/A has exactly r copies of Z_l/A as coordinates. -/
theorem weightLength_changeCoefficients (e A : ℕ) (hA : A ≠ 0)
    (hbase : ∀ n, Module.length ℤ_[l] (shaOdd l E ℤ_[l] e n) ≤ addVal ℤ_[l] (A : ℤ_[l]))
    (n : ℕ) : Module.length O (shaOdd l E O e n) ≤ addVal O (A : O) := by
  classical
  let r := Module.finrank ℤ_[l] O
  let B := QuotSpan ((l : ℤ_[l]) ^ n)
  let C := QuotSpan ((l : O) ^ n)
  let X := shaOdd l E ℤ_[l] e n
  let Y := shaOdd l E O e n
  let Q := QuotSpan (A : ℤ_[l])
  let QO := QuotSpan (A : O)
  let en : C ≃ₗ[ℤ_[l]] (Fin r → B) := by
    exact weightQuotCoordinates l O ((l : ℤ_[l]) ^ n) ((l : O) ^ n) (by simp)
  let ea : QO ≃ₗ[ℤ_[l]] (Fin r → Q) := by
    exact weightQuotCoordinates l O (A : ℤ_[l]) (A : O) (by simp)
  let j : Y → Fin r → X := fun y i ↦
    ⟨fun g u ↦ en (y.1 g u) i,
      weightCoord_mem E l O e n ((LinearMap.proj i).comp en.toLinearMap) y.2⟩
  have hj : Injective j := by
    intro y z h
    apply Subtype.ext
    funext g u
    apply en.injective
    funext i
    exact congrFun (congrFun (congrArg Subtype.val (congrFun h i)) g) u
  have hXQ : Module.length ℤ_[l] X ≤ Module.length ℤ_[l] Q := by
    simpa [X, Q, length_quot_span_eq_addVal] using hbase n
  have hQlt : Module.length ℤ_[l] Q < ⊤ := by
    change Module.length ℤ_[l] (QuotSpan (A : ℤ_[l])) < ⊤
    rw [length_quot_span_eq_addVal, lt_top_iff_ne_top, ne_eq, addVal_eq_top_iff]
    exact Nat.cast_ne_zero.2 hA
  have hXlt := hXQ.trans_lt hQlt
  letI : Finite (IsLocalRing.ResidueField ℤ_[l]) :=
    (inferInstance : Ring.HasFiniteQuotients ℤ_[l]).1 (not_a_field ℤ_[l])
  have hpos : 0 < Nat.card (IsLocalRing.ResidueField ℤ_[l]) := Nat.card_pos
  letI : Finite X := Nat.finite_of_card_ne_zero (by
    rw [card_eq_pow_length l hXlt]
    exact pow_ne_zero _ hpos.ne')
  letI : Finite Y := Finite.of_injective j hj
  have hcard : Nat.card X ≤ Nat.card Q := by
    rw [card_eq_pow_length l hXlt, card_eq_pow_length l hQlt]
    apply Nat.pow_le_pow_right hpos
    rw [ENat.lift_eq_toNat_of_lt_top hXlt, ENat.lift_eq_toNat_of_lt_top hQlt]
    exact ENat.toNat_le_toNat hXQ hQlt.ne
  have hYcard : Nat.card Y ≤ Nat.card QO := calc
    _ ≤ Nat.card (Fin r → X) := Nat.card_le_card_of_injective j hj
    _ ≤ Nat.card (Fin r → Q) := by
      rw [Nat.card_fun, Nat.card_fun]
      exact Nat.pow_le_pow_left hcard _
    _ = _ := (Nat.card_congr ea.toEquiv).symm
  have hlen : Module.length O Y ≤ Module.length O QO :=
    length_le_of_card_dvd_or_le l (.inr ⟨hYcard, inferInstance⟩)
  simpa [Y, QO, length_quot_span_eq_addVal] using hlen

end Coefficients

section Budget

private theorem log_weightValue_le (e : ℕ) (a : ℤ) (ha : a ≠ 0)
    (h : (a.natAbs : ℝ) ≤ |(discr E : ℝ)| ^ (e + 1) *
      ((e + 2 : ℕ) : ℝ) ^ (Module.finrank ℚ E * (e + 1)) *
      (2 : ℝ) ^ (12 * (Module.finrank ℚ E * (e + 1)))) :
    Real.log (a.natAbs : ℝ) ≤ (e + 1 : ℝ) * Real.log |(discr E : ℝ)| +
      Module.finrank ℚ E * (e + 1) * Real.log ((e : ℝ) + 2) +
      12 * Module.finrank ℚ E * (e + 1) := by
  have ha0 : 0 < (a.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr ha
  have hd : 0 < |(discr E : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero E)
  have hh := Real.log_le_log ha0 h
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at hh
  simp only [Real.log_pow] at hh
  push_cast at hh
  have h2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hm := mul_le_mul_of_nonneg_left h2
    (show 0 ≤ 12 * ((Module.finrank ℚ E : ℝ) * ((e : ℝ) + 1)) by positivity)
  nlinarith only [hh, hm]

private theorem log_weightProduct_le (e : ℕ) (a : Fin 3 → ℤ)
    (ha : ∀ i, a i ≠ 0)
    (hsize : ∀ i, ((a i).natAbs : ℝ) ≤ |(discr E : ℝ)| ^ (e + 1) *
      ((e + 2 : ℕ) : ℝ) ^ (Module.finrank ℚ E * (e + 1)) *
      (2 : ℝ) ^ (12 * (Module.finrank ℚ E * (e + 1)))) :
    Real.log ((weightKernelFactor E * ∏ i, (a i).natAbs : ℕ) : ℝ) ≤ weightBudget E e / 2 := by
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
  have hb (i : Fin 3) : Real.log ((a i).natAbs : ℝ) ≤
      12 * d * k + d * k * L₁ + d * k * L₂ := by
    have h := log_weightValue_le E e (a i) (ha i) (hsize i)
    change Real.log ((a i).natAbs : ℝ) ≤
      k * Real.log Δ + d * k * Real.log ((e : ℝ) + 2) + 12 * d * k at h
    have h₁ := mul_le_mul_of_nonneg_left hΔlog hk0
    have h₂ := mul_le_mul_of_nonneg_right hkdk hL₂
    have h₃ := mul_le_mul_of_nonneg_left helog hdk0
    linarith only [h, h₁, h₂, h₃]
  have hD : Real.log (weightKernelFactor E : ℝ) ≤ 13 * d * k + d * k * L₂ := by
    have h := log_weightKernelFactor_le E
    change Real.log (weightKernelFactor E : ℝ) ≤ 13 * d + Real.log Δ at h
    have h' := mul_le_mul_of_nonneg_right hdk hL₂
    linarith only [h, hddk, hΔlog, h']
  have hs : (∑ i : Fin 3, Real.log ((a i).natAbs : ℝ)) ≤
      3 * (12 * d * k + d * k * L₁ + d * k * L₂) := calc
    _ ≤ ∑ _i : Fin 3, (12 * d * k + d * k * L₁ + d * k * L₂) :=
      Finset.sum_le_sum fun i _ ↦ hb i
    _ = _ := by simp [nsmul_eq_mul] <;> ring
  have ha0 (i : Fin 3) : (a i).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (ha i)
  push_cast
  rw [Real.log_mul (by exact_mod_cast weightKernelFactor_ne_zero E)
    (prod_ne_zero_iff.2 fun i _ ↦ by exact_mod_cast ha0 i),
    Real.log_prod (fun i _ ↦ by exact_mod_cast ha0 i)]
  change Real.log (weightKernelFactor E : ℝ) + (∑ i : Fin 3, Real.log ((a i).natAbs : ℝ)) ≤
    100 * d * k * (1 + L₁ + L₂) / 2
  have h₁ := mul_nonneg hdk0 hL₁
  have h₂ := mul_nonneg hdk0 hL₂
  nlinarith only [hD, hs, hdk0, h₁, h₂]

end Budget

set_option maxHeartbeats 2000000 in
/-- The four arithmetic pieces imply the desired simultaneous bound,
including the dyadic loss and every finite free coefficient DVR over Z_l.
The explicit integer is the product of three fixed quadratic values, one
class-number/local-unit factor of E (odd primes, through the comparison
piece) and the integer of the dyadic piece (the prime 2). -/
theorem exists_weightBound_of_pieces
    (h5040 : ∃ ζ : E, IsPrimitiveRoot ζ 5040) (e : ℕ) (he : 1 ≤ e)
    (hquad : WeightQuadraticPiece E e) (hcongr : WeightCongruencePiece E e)
    (hcompare : WeightComparisonPiece E e) (hdyad : WeightDyadicPiece E e) :
    ∃ A : ℕ, A ≠ 0 ∧ Real.log (A : ℝ) ≤ weightBudget E e ∧ WeightBound E e A := by
  classical
  obtain ⟨v, w, a, ha, hp⟩ := hquad
  obtain ⟨A₂, hA₂, hlog₂, hb₂⟩ := hdyad
  let A₀ := weightKernelFactor E * ∏ i : Fin 3, (a i).natAbs
  let A := A₀ * A₂
  have ha0 (i : Fin 3) : a i ≠ 0 := (ha i).2.2.2.1
  have hA₀ : A₀ ≠ 0 := mul_ne_zero (weightKernelFactor_ne_zero E)
    (prod_ne_zero_iff.2 fun i _ ↦ Int.natAbs_ne_zero.mpr (ha0 i))
  have hA : A ≠ 0 := mul_ne_zero hA₀ hA₂
  refine ⟨A, hA, ?_, ?_⟩
  · have h₀ := log_weightProduct_le E e a ha0 (fun i ↦ (ha i).2.2.2.2.2)
    change Real.log ((A₀ * A₂ : ℕ) : ℝ) ≤ weightBudget E e
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hA₀) (by exact_mod_cast hA₂)]
    change Real.log ((A₀ : ℕ) : ℝ) ≤ weightBudget E e / 2 at h₀
    linarith only [h₀, hlog₂]
  intro l _ O _ _ n
  apply weightLength_changeCoefficients E l O e A hA _ n
  intro m
  by_cases hl : l = 2
  · subst hl
    exact (hb₂ m).trans (addVal_le_iff_dvd.2 (dvd_mul_left A₂ A₀).natCast)
  obtain ⟨i, hi₁, hi₂⟩ := hp l
  obtain ⟨hv, hw, hq, hne, hval, hsize⟩ := ha i
  obtain ⟨Z, hZ, hkill, hquot⟩ := hcompare hcongr (v i) (w i) (a i)
    hv hw hq hne hval l hl hi₁ hi₂ m
  have hdiv : weightKernelFactor E * (a i).natAbs ∣ A :=
    (mul_dvd_mul_left _ (dvd_prod_of_mem (fun i : Fin 3 ↦ (a i).natAbs) (mem_univ i))).trans
      (dvd_mul_right A₀ A₂)
  exact (weightLength_of_comparison E h5040 l e m (a i) Z hZ hkill hquot).trans
    (addVal_le_iff_dvd.2 hdiv.natCast)

end RealQuadraticHecke.RelSha