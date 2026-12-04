import K.Selmer.RelShaLayerClassGroup

/-!
# Equivariance of finite-idelic reciprocity

For a finite normal layer of an absolute Galois group, conjugation on
the subgroup is compatible with the action on the finite ideles of its
fixed field. This follows from the norm compatibility of Artin maps
applied to a degree-one extension with a twisted algebra structure.
-/

noncomputable section

open NumberField Function Subgroup

namespace RealQuadraticHecke.RelSha

variable {F : Type} [Field F] [NumberField F] [Algebra F Ω]
variable (U : Subgroup Gal(Ω/F)) [U.Normal] [Fact U.IsOpen]

theorem artinMap_fixedFieldOf_conj
    (g : Gal(Ω/F)) (a : (𝔸f (fixedFieldOf U))ˣ) (h : U)
    (ha : artinMap U a = h) :
    artinMap U (a.map (adeleMap (g.restrictNormal (fixedFieldOf U)).toRingHom)) =
      MulAut.conjNormal g h := by
  let L := fixedFieldOf U
  let σ : Gal(L/F) := g.restrictNormal L
  let τ : Gal(L/F) := g⁻¹.restrictNormal L
  have hτσ : τ.toRingHom.comp σ.toRingHom = RingHom.id L := by
    ext x
    change algebraMap L Ω (τ (σ x)) = algebraMap L Ω x
    rw [AlgEquiv.restrictNormal_commutes, AlgEquiv.restrictNormal_commutes]
    simp
  letI : Algebra L L := τ.toRingHom.toAlgebra
  have hArt := artinMap_adeleNorm (Γ := U) (Γ' := U)
    (g := MulAut.conjNormal g h) ha (g⁻¹).toRingHom
      (fun x ↦ (AlgEquiv.restrictNormal_commutes g⁻¹ L x).symm)
      (by intro x; simp [U.smul_def, mul_smul])
  have hn' : a.map (adeleNorm L L) = a.map (adeleMap σ.toRingHom) := by
    ext1
    change adeleNorm L L a.1 = adeleMap σ.toRingHom a.1
    have h := adeleNorm_finAdeleIncl L L (adeleMap σ.toRingHom a.1)
    have hr := Module.finrank_of_bijective_algebraMap
      (show Function.Bijective (algebraMap L L) from τ.bijective)
    rw [hr, pow_one] at h
    change adeleNorm L L (adeleMap τ.toRingHom (adeleMap σ.toRingHom a.1)) =
      adeleMap σ.toRingHom a.1 at h
    rw [adeleMap_adeleMap, hτσ, adeleMap_id] at h
    exact h
  rw [hn'] at hArt
  exact hArt

end RealQuadraticHecke.RelSha
