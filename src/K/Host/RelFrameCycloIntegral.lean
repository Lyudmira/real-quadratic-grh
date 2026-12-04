import K.Host.RelFrameCycloVectors

/-! Integrality of the cyclotomic vectors after multiplying by the different or
by a power of the selector. These are the two factors needed in the product lattice. -/

noncomputable section

open Finset NumberField IntermediateField

namespace RealQuadraticHecke.KFixedField

variable {P : KParams} (X : KFixedField P)
variable {S c : ℕ} {aux : Finset ℕ} [NeZero (∏ q ∈ aux, q)]
variable (hA : P.AuxAdmissible aux)

local notation "AA" => ∏ q ∈ aux, q
local notation "nA" => P.nNew S c AA
local notation "H" => X.host (S := S) (c := c) hA

def newRootInt : 𝓞 (H).E := ⟨X.newRoot hA, by
  change IsIntegral ℤ (X.newRoot (S := S) (c := c) hA)
  simpa using X.newRoot_pow_isIntegral (S := S) (c := c) hA 1⟩

@[simp] lemma newRootInt_coe : ((X.newRootInt (S := S) (c := c) hA : 𝓞 (H).E) : (H).E) =
    X.newRoot hA := rfl

lemma newRootInt_primitive : IsPrimitiveRoot (X.newRootInt (S := S) (c := c) hA) nA :=
  IsPrimitiveRoot.coe_submonoidClass_iff.1 (X.isPrimitiveRoot_newRoot hA)

def cycloDelta : 𝓞 (H).E := Host.intIncl (X.cyclo_le nA) (δB nA)

lemma cycloDelta_mul_prod : X.cycloDelta (S := S) (c := c) hA *
    ∏ p ∈ (nA).primeFactors, (1 - X.newRootInt hA ^ (nA / p)) = (nA : 𝓞 (H).E) := by
  apply RingOfIntegers.ext
  have hh := congrArg (inclusion (X.cyclo_le nA)) (δB_mul_prod (n := nA))
  simp only [map_mul, map_prod, map_sub, map_one, map_pow, map_natCast] at hh
  push_cast
  exact hh

def cycloBetaInt (a z : ℕ) : 𝓞 (H).E := 1 - (H).cNInE + (a : 𝓞 (H).E) * z

lemma cycloBetaInt_coe (a z : ℕ) : ((X.cycloBetaInt (S := S) (c := c) hA a z : 𝓞 (H).E) : (H).E) = X.cycloBeta hA a z := by
  simp [cycloBetaInt, cycloBeta]

/-- A general integral numerator for a vector whose scaled denominator has cancelled. -/
lemma cycloVector_integral_of_dvd (a z : ℕ) (v : cycloIndex nA) (d : 𝓞 (H).E)
    (hd : (nA : 𝓞 (H).E) ∣ d * (X.cycloBetaInt hA a z *
      (Host.framePrimeM nA v.1 : 𝓞 (H).E) *
      ((X.newRootInt hA ^ (nA / v.1.val)) ^ v.2.2.2.val -
        (X.newRootInt hA ^ (nA / v.1.val)) ^ v.2.2.1.val))) :
    IsIntegral ℤ ((d : (H).E) * X.cycloVector hA a z v) := by
  obtain ⟨b, hb⟩ := hd
  let ω := X.newRootInt (S := S) (c := c) hA ^ (nA / v.1.val)
  let w : 𝓞 (H).E := X.newRootInt hA ^ v.2.1.val *
    (d * (if v.2.2.1.val = 0 then ω ^ v.2.2.2.val else 0) + b)
  have hn : (nA : (H).E) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne nA)
  have hb' := congrArg (fun x : 𝓞 (H).E ↦ (x : (H).E)) hb
  push_cast at hb'
  have hb'' : (d : (H).E) * (X.cycloBeta hA a z * (Host.framePrimeM nA v.1 : (H).E) *
      ((X.newRoot hA ^ (nA / v.1.val)) ^ v.2.2.2.val -
        (X.newRoot hA ^ (nA / v.1.val)) ^ v.2.2.1.val)) = (nA : (H).E) * (b : (H).E) := by
    simpa only [newRootInt_coe, cycloBetaInt_coe] using hb'
  have hw : (w : (H).E) = (d : (H).E) * X.cycloVector hA a z v := by
    dsimp [w, ω, cycloVector]
    push_cast
    change _ = _
    split_ifs <;> push_cast <;> simp only [newRootInt_coe] <;>
      field_simp [hn] <;> linear_combination - (X.newRoot hA ^ v.2.1.val) * hb''
  rw [← hw]
  exact RingOfIntegers.isIntegral_coe w

lemma cycloVector_delta_integral (a z : ℕ) (v : cycloIndex nA) :
    IsIntegral ℤ ((X.cycloDelta (S := S) (c := c) hA : (H).E) * X.cycloVector hA a z v) := by
  apply X.cycloVector_integral_of_dvd hA
  obtain ⟨V, _, hV⟩ := Host.exists_framePrimeV (NeZero.ne nA)
    (X.newRootInt hA) (X.cycloDelta hA) (X.newRootInt_primitive hA) (X.cycloDelta_mul_prod hA) v.1
  have hd := Host.dvd_cyclo_difference hV v.2.2.2.val v.2.2.1.val
  convert dvd_mul_of_dvd_right hd (X.cycloBetaInt hA a z) using 1 <;> ring

lemma cycloVector_selector_integral (a z e : ℕ) (ha : (H).cN * star (H).cN = a)
    (he : a * z ^ 2 + z + 1 = nA * e) (hpow : nA ∣ a ^ nA) (v : cycloIndex nA) :
    IsIntegral ℤ (((H).cNInE : (H).E) ^ nA * X.cycloVector hA a z v) := by
  have hprod : (H).cNInE * (1 - (H).cNInE) = (a : 𝓞 (H).E) := by
    rw [← (H).star_cNInE, KHost.cNInE, (H).star_algebraMap, ← map_mul, ha, map_natCast]
  have hd := Host.dvd_cyclo_beta (c := (H).cNInE) (c' := 1 - (H).cNInE) (by ring) hprod he hpow
  have hi := X.cycloVector_integral_of_dvd hA a z v ((H).cNInE ^ nA) (by
    have hh := dvd_mul_of_dvd_left hd ((Host.framePrimeM nA v.1 : 𝓞 (H).E) *
      ((X.newRootInt hA ^ (nA / v.1.val)) ^ v.2.2.2.val -
        (X.newRootInt hA ^ (nA / v.1.val)) ^ v.2.2.1.val))
    convert hh using 1 <;> simp only [cycloBetaInt] <;> ring)
  simpa using hi

end RealQuadraticHecke.KFixedField
