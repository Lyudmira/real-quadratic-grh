import K.Selmer.RelShaModuleAction

/-! Exactness of the divisor-dual comparison at the integral Selmer module.
The kernel of restriction to the units is exactly the image of the ray
class dual. In particular that image is saturated at every integer. -/

noncomputable section

namespace RealQuadraticHecke.RelSha

variable {A ι : Type} [AddCommGroup A] (d : A →+ (ι →₀ ℤ))

def restrictUnits : DualCoker d →+ (d.ker →+ ℤ) :=
  QuotientAddGroup.lift _ (AddMonoidHom.mk'
    (fun u : A →+ ℤ ↦ u.comp d.ker.subtype) (by intros; rfl)) (by
      rintro u ⟨v, rfl⟩
      apply AddMonoidHom.ext
      intro x
      change v (d x.1) = 0
      rw [x.2, map_zero])

theorem connecting_range_eq_ker : (connecting d).range = (restrictUnits d).ker := by
  apply le_antisymm
  · rintro m ⟨f, rfl⟩
    apply AddMonoidHom.ext
    intro x
    change connectingRep d f x.1 = 0
    apply Int.cast_injective (α := ℚ)
    rw [show (connectingRep d f x.1 : ℚ) = liftDivChar (divCharPull d f) (d x.1) from
      cast_integralize .., x.2, map_zero, Int.cast_zero]
  · intro m hm
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective m
    have hu : d.ker ≤ ((Int.castAddHom ℚ).comp u).ker := by
      intro x hx
      have h := DFunLike.congr_fun hm ⟨x, hx⟩
      change u x = 0 at h
      change (u x : ℚ) = 0
      rw [h, Int.cast_zero]
    obtain ⟨v, hv⟩ := QZ.exists_extend d ((Int.castAddHom ℚ).comp u) hu
    have hzero : d.range ≤ (QZ.mk.comp v).ker := by
      rintro y ⟨x, rfl⟩
      change QZ.mk (v (d x)) = 0
      rw [hv]
      change ((u x : ℚ) : AddCircle (1 : ℚ)) = 0
      exact (AddCircle.coe_eq_zero_iff (p := (1 : ℚ))).2 ⟨u x, by simp⟩
    let f : DivisorCoker d →+ QZ := QuotientAddGroup.lift _ (QZ.mk.comp v) hzero
    have hcomp : QZ.mk.comp v = divCharPull d f := by rfl
    exact ⟨f, (connectingRep_eq_of_lift d f v hcomp u (fun x ↦ (hv x).symm)).symm⟩

/-- The torsion class group dual is a saturated subgroup of the dual
cokernel. This statement does not require a choice of a splitting. -/
theorem mem_connecting_range_of_nsmul_mem {m : DualCoker d} {n : ℕ} (hn : n ≠ 0)
    (hm : n • m ∈ (connecting d).range) : m ∈ (connecting d).range := by
  rw [connecting_range_eq_ker] at hm ⊢
  change restrictUnits d (n • m) = 0 at hm
  rw [map_nsmul] at hm
  apply AddMonoidHom.ext
  intro x
  have h := DFunLike.congr_fun hm x
  change n • restrictUnits d m x = 0 at h
  change restrictUnits d m x = 0
  rw [nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hn)

open NumberField

variable {L : Type} [Field L] [NumberField L] (S T : Set (FinPlace L))

/-- The comparison map from the abstract dual cokernel is an equivalence. -/
def dualCokerSelmerEquiv : DualCoker (integralDivisor L S T) ≃+ IntegralSelmer L S T :=
  AddEquiv.ofBijective (QuotientAddGroup.map _ _ (AddMonoidHom.id _)
    (by rw [dualRestrict_range_eq]; exact le_rfl)) (by
      constructor
      · apply (injective_iff_map_eq_zero _).2
        intro m hm
        obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective m
        apply (QuotientAddGroup.eq_zero_iff u).2
        rw [dualRestrict_range_eq]
        exact (QuotientAddGroup.eq_zero_iff u).1 hm
      · intro m
        obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective m
        exact ⟨QuotientAddGroup.mk u, rfl⟩)

theorem mem_rayDualToSelmer_range_of_nsmul_mem (hT : T.Finite)
    {m : IntegralSelmer L S T} {n : ℕ} (hn : n ≠ 0)
    (hm : n • m ∈ (rayDualToSelmer S T).range) : m ∈ (rayDualToSelmer S T).range := by
  let d := integralDivisor L S T
  let q := dualCokerSelmerEquiv S T
  obtain ⟨x, rfl⟩ := q.surjective m
  obtain ⟨f, hf⟩ := hm
  have h : n • x ∈ (connecting d).range := by
    refine ⟨f.comp (divisorRayEmbedding L S T), q.injective ?_⟩
    rw [map_nsmul]
    exact hf
  obtain ⟨g, hg⟩ := mem_connecting_range_of_nsmul_mem d hn h
  let e := divisorRayEquiv L S T hT
  refine ⟨g.comp e.symm.toAddMonoidHom, ?_⟩
  change q (connecting d ((g.comp e.symm.toAddMonoidHom).comp (divisorRayEmbedding L S T))) = q x
  rw [← hg]
  congr 2
  apply AddMonoidHom.ext
  intro y
  change g (e.symm (e y)) = g y
  rw [e.symm_apply_apply]

end RealQuadraticHecke.RelSha
