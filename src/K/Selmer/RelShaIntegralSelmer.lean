import K.Selmer.RelShaRayClassGroup

/-! The integral Selmer module of Burns–Kurihara–Sano, Definition 2.1,
in the convention of Kurihara (2025), §2.6. The divisor pairing is a
finite sum on each field element although the divisor coefficients
range over the full product of copies of ℤ. -/

noncomputable section
open NumberField WithZero

namespace RealQuadraticHecke.RelSha

variable (L : Type) [Field L] [NumberField L]
variable (S T : Set (FinPlace L))

abbrev OutsideST := {v : FinPlace L // v ∉ S ∪ T}

/-- Additive normalized orders on the group of elements congruent to one at T. -/
def fieldDivisor : Additive (fieldOneAt L T) →+ (OutsideST L S T → ℤ) where
  toFun x v := -(Valued.v ((principalIdele x.toMul.1).1 v.1)).log
  map_zero' := by ext v; simp
  map_add' x y := by
    ext v
    change -(Valued.v ((principalIdele (x.toMul.1 * y.toMul.1)).1 v.1)).log = _
    simp [map_mul, add_comm]

theorem fieldDivisor_finite (x : Additive (fieldOneAt L T)) :
    (fieldDivisor L S T x).HasFiniteSupport := by
  apply (finite_idele_val_ne_one (principalIdele x.toMul.1)).preimage
    Subtype.val_injective.injOn |>.subset
  intro v hv
  change Valued.v ((principalIdele x.toMul.1).1 v.1) ≠ 1
  intro h
  apply hv
  change -(Valued.v ((principalIdele x.toMul.1).1 v.1)).log = 0
  rw [h]
  simp

def integralDivisor : Additive (fieldOneAt L T) →+ (OutsideST L S T →₀ ℤ) where
  toFun x := Finsupp.ofSupportFinite (fieldDivisor L S T x) (fieldDivisor_finite L S T x)
  map_zero' := by ext v; simp
  map_add' x y := by
    ext v
    change fieldDivisor L S T (x + y) v =
      fieldDivisor L S T x v + fieldDivisor L S T y v
    rw [map_add]
    rfl

/-- The map from the full product of divisor coefficients to the
integer-valued dual of the T-congruent field elements. -/
def divisorDual : (OutsideST L S T → ℤ) →+
    (Additive (fieldOneAt L T) →+ ℤ) where
  toFun a := ((Finsupp.liftAddHom (fun v ↦ zmultiplesHom ℤ (a v))).comp
    (integralDivisor L S T))
  map_zero' := by ext x; simp [Finsupp.liftAddHom_apply, Finsupp.sum]
  map_add' a b := by
    ext x
    simp [Finsupp.liftAddHom_apply, Finsupp.sum, add_mul, mul_add, Finset.sum_add_distrib]

/-- The integral Selmer module, with no tensor or minus quotient yet taken. -/
abbrev IntegralSelmer :=
  (Additive (fieldOneAt L T) →+ ℤ) ⧸ (divisorDual L S T).range

end RealQuadraticHecke.RelSha
