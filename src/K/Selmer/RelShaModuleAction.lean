import K.Selmer.RelShaDivisorAction
import Mathlib.RepresentationTheory.Basic

/-! The genuine contragredient Galois representation on the BKS Selmer
module and the ray class dual. The action is induced by inverse field
automorphisms, not by a separately specified module structure. -/

noncomputable section
open NumberField

namespace RealQuadraticHecke.RelSha

variable {L : Type} [Field L] [NumberField L]
variable (S T : Set (FinPlace L))
variable {G : Type} [Group G] (φ : G →* RingAut L)
variable (hS : ∀ g w, w.comap (φ g).toRingHom ∈ S ↔ w ∈ S)
variable (hT : ∀ g w, w.comap (φ g).toRingHom ∈ T ↔ w ∈ T)

def selmerRepresentation : Representation ℤ G (IntegralSelmer L S T) where
  toFun g := (selmerPullback S T (φ g⁻¹) (hS g⁻¹) (hT g⁻¹)).toIntLinearMap
  map_one' := by
    apply LinearMap.ext
    intro m
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective m
    change (QuotientAddGroup.mk (u.comp (fieldAutomorphism T (φ (1 : G)⁻¹) (hT _))) :
      IntegralSelmer L S T) = QuotientAddGroup.mk u
    congr 1
    apply AddMonoidHom.ext
    intro x
    change u (fieldAutomorphism T (φ (1 : G)⁻¹) (hT _) x) = u x
    congr 1
    apply Subtype.ext
    apply Units.ext
    change φ (1 : G)⁻¹ x.toMul.1.1 = x.toMul.1.1
    simp
  map_mul' g h := by
    apply LinearMap.ext
    intro m
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective m
    change (QuotientAddGroup.mk (u.comp (fieldAutomorphism T (φ (g * h)⁻¹) (hT _))) :
      IntegralSelmer L S T) = QuotientAddGroup.mk
        ((u.comp (fieldAutomorphism T (φ h⁻¹) (hT _))).comp
          (fieldAutomorphism T (φ g⁻¹) (hT _)))
    congr 1
    apply AddMonoidHom.ext
    intro x
    change u (fieldAutomorphism T (φ (g * h)⁻¹) (hT _) x) =
      u (fieldAutomorphism T (φ h⁻¹) (hT _) (fieldAutomorphism T (φ g⁻¹) (hT _) x))
    congr 1
    apply Subtype.ext
    apply Units.ext
    change φ (g * h)⁻¹ x.toMul.1.1 = φ h⁻¹ (φ g⁻¹ x.toMul.1.1)
    rw [mul_inv_rev, map_mul, RingAut.mul_apply]

def rayClassRepresentation : Representation ℤ G (Additive (STClassGroup L S T)) where
  toFun g := (rayClassAutMap S T (φ g) (hS g) (hT g)).toIntLinearMap
  map_one' := by
    apply LinearMap.ext
    intro m
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective m.toMul
    have he : m = Additive.ofMul (QuotientGroup.mk a : STClassGroup L S T) := ha.symm
    rw [he]
    change (QuotientGroup.mk (a.map (adeleMap (φ (1 : G)).toRingHom).toMonoidHom) : STClassGroup L S T) = QuotientGroup.mk a
    rw [map_one]
    congr 1
    ext1
    exact adeleMap_id a.1
  map_mul' g h := by
    apply LinearMap.ext
    intro m
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective m.toMul
    have he : m = Additive.ofMul (QuotientGroup.mk a : STClassGroup L S T) := ha.symm
    rw [he]
    change (QuotientGroup.mk (a.map (adeleMap (φ (g * h)).toRingHom).toMonoidHom) : STClassGroup L S T) =
      QuotientGroup.mk ((a.map (adeleMap (φ h).toRingHom).toMonoidHom).map (adeleMap (φ g).toRingHom).toMonoidHom)
    congr 1
    ext1
    change adeleMap (φ (g * h)).toRingHom a.1 = adeleMap (φ g).toRingHom (adeleMap (φ h).toRingHom a.1)
    rw [adeleMap_adeleMap, map_mul]
    rfl

/-- The class group dual has the contragredient action. -/
def rayDualRepresentation : Representation ℤ G (Additive (STClassGroup L S T) →+ QZ) where
  toFun g := (AddMonoidHom.mk' (fun f : Additive (STClassGroup L S T) →+ QZ ↦
    f.comp (rayClassAutMap S T (φ g⁻¹) (hS g⁻¹) (hT g⁻¹))) (by intros; rfl)).toIntLinearMap
  map_one' := by
    apply LinearMap.ext
    intro f
    apply AddMonoidHom.ext
    intro x
    change f (rayClassRepresentation S T φ hS hT (1 : G)⁻¹ x) = f x
    rw [inv_one, map_one]
    rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    apply AddMonoidHom.ext
    intro x
    change f (rayClassRepresentation S T φ hS hT (g * h)⁻¹ x) =
      f (rayClassRepresentation S T φ hS hT h⁻¹ (rayClassRepresentation S T φ hS hT g⁻¹ x))
    rw [mul_inv_rev, map_mul]
    rfl

/-- The actual ray class dual injection into the BKS Selmer group. -/
def rayDualToSelmer : (Additive (STClassGroup L S T) →+ QZ) →+ IntegralSelmer L S T :=
  (connectingSelmer L S T).comp (AddMonoidHom.mk'
    (fun f : Additive (STClassGroup L S T) →+ QZ ↦ f.comp (divisorRayEmbedding L S T))
    (by intros; rfl))

theorem rayDualToSelmer_injective (hTf : T.Finite) :
    Function.Injective (rayDualToSelmer S T) := by
  letI : Finite (DivisorCoker (integralDivisor L S T)) := finite_divisorCoker L S T hTf
  apply (connectingSelmer_injective L S T isAddTorsion_of_finite).comp
  intro f g h
  apply AddMonoidHom.ext
  intro x
  obtain ⟨d, rfl⟩ := divisorRayEmbedding_surjective L S T hTf x
  exact DFunLike.congr_fun h d

theorem rayDualToSelmer_equivariant (g : G) (f : Additive (STClassGroup L S T) →+ QZ) :
    selmerRepresentation S T φ hS hT g (rayDualToSelmer S T f) =
      rayDualToSelmer S T (rayDualRepresentation S T φ hS hT g f) := by
  change selmerPullback S T (φ g⁻¹) (hS g⁻¹) (hT g⁻¹)
    (connectingSelmer L S T (f.comp (divisorRayEmbedding L S T))) = _
  rw [connectingSelmer_natural]
  apply congrArg (connectingSelmer L S T)
  apply AddMonoidHom.ext
  intro x
  change f (divisorRayEmbedding L S T (divisorCokerAutMap S T (φ g⁻¹) (hS g⁻¹) (hT g⁻¹) x)) =
    f (rayClassAutMap S T (φ g⁻¹) (hS g⁻¹) (hT g⁻¹) (divisorRayEmbedding L S T x))
  rw [divisorRayEmbedding_natural]

end RealQuadraticHecke.RelSha
