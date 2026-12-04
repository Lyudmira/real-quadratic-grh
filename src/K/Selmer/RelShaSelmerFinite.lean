import K.Selmer.RelShaSelmerExact

/-! Finite generation of the integral Selmer module from the divisor-dual
exact sequence and the already formalized S-unit theorem. -/

noncomputable section
open NumberField Module LinearMap WithZero

namespace RealQuadraticHecke.RelSha

variable (L : Type) [Field L] [NumberField L] (S T : Set (FinPlace L))

theorem finite_integralDivisor_ker (hS : S.Finite) (hT : T.Finite) :
    Module.Finite ℤ (integralDivisor L S T).ker := by
  let d := integralDivisor L S T
  have h (x : d.ker) : x.1.toMul.1 ∈ (S ∪ T).unit L := by
    apply principalIdele_mem_idelesUnitOff.1
    apply mem_idelesUnitOff.2
    intro v hv
    have hx : d x.1 = 0 := x.2
    have hz := DFunLike.congr_fun hx ⟨v, hv⟩
    change -(Valued.v ((principalIdele x.1.toMul.1).1 v)).log = 0 at hz
    have hn : Valued.v ((principalIdele x.1.toMul.1).1 v) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact (ideleAt v (principalIdele x.1.toMul.1)).ne_zero
    have hz' : (Valued.v ((principalIdele x.1.toMul.1).1 v)).log = 0 := neg_eq_zero.mp hz
    rw [← WithZero.exp_log hn, hz', WithZero.exp_zero]
  let f : d.ker →+ Additive ((S ∪ T).unit L) :=
    { toFun := fun x ↦ Additive.ofMul ⟨x.1.toMul.1, h x⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : Additive ((S ∪ T).unit L) ↦ z.toMul.1) hxy
  letI := (SUnit.dirichlet_unit_theorem (hS.union hT)).1
  exact (isNoetherian_of_injective f.toIntLinearMap hf).finite

theorem finite_integralSelmer (hS : S.Finite) (hT : T.Finite) :
    Module.Finite ℤ (IntegralSelmer L S T) := by
  let d := integralDivisor L S T
  letI : Module.Finite ℤ d.ker := finite_integralDivisor_ker L S T hS hT
  letI : Finite (DivisorCoker d) := finite_divisorCoker L S T hT
  letI : Module.Finite ℤ (DivisorCoker d →+ QZ) := Module.Finite.of_finite
  letI : Module.Finite ℤ (d.ker →+ ℤ) :=
    Module.Finite.equiv (addMonoidHomLequivInt (A := d.ker) (B := ℤ) ℤ).symm
  have h : IsNoetherian ℤ (DualCoker d) := by
    apply isNoetherian_of_range_eq_ker (connecting d).toIntLinearMap (restrictUnits d).toIntLinearMap
    ext x
    exact SetLike.ext_iff.mp (connecting_range_eq_ker d) x
  letI := h
  exact Module.Finite.equiv (dualCokerSelmerEquiv S T).toIntLinearEquiv

end RealQuadraticHecke.RelSha
