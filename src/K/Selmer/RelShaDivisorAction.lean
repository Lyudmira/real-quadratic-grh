import K.Selmer.RelShaRayComparison

noncomputable section
open NumberField Valued

namespace RealQuadraticHecke.RelSha

variable {L : Type} [Field L] [NumberField L]

lemma placeComap_comp (f g : L →+* L) (w : FinPlace L) :
    (w.comap g).comap f = w.comap (g.comp f) := by
  ext x
  simp only [FinPlace.mem_comap]
  rfl

lemma placeComap_id (w : FinPlace L) : w.comap (RingHom.id L) = w := by
  ext x
  simp only [FinPlace.mem_comap]
  rfl

lemma placeComap_injective (g : L ≃+* L) : Function.Injective (FinPlace.comap g.toRingHom) := by
  intro v w h
  have hh := congrArg (FinPlace.comap g.symm.toRingHom) h
  rw [placeComap_comp, placeComap_comp] at hh
  have he : g.toRingHom.comp g.symm.toRingHom = RingHom.id L := by ext x; simp
  simpa only [he, placeComap_id] using hh

lemma valuation_adeleMap_equiv (g : L ≃+* L) (x : 𝔸f L) (w : FinPlace L) :
    Valued.v (adeleMap g.toRingHom x w) = Valued.v (x (w.comap g.toRingHom)) := by
  rw [adeleMap_apply g.toRingHom (h := rfl)]
  exact v_locMap_eq_of_surjective _ _ g.surjective _

variable (S T : Set (FinPlace L)) (g : L ≃+* L)
variable (hS : ∀ w, w.comap g.toRingHom ∈ S ↔ w ∈ S)
variable (hT : ∀ w, w.comap g.toRingHom ∈ T ↔ w ∈ T)

def outsideComap : OutsideST L S T → OutsideST L S T := fun w ↦
  ⟨w.1.comap g.toRingHom, fun h ↦ w.2 (h.elim (fun h' ↦ Or.inl ((hS _).1 h'))
    (fun h' ↦ Or.inr ((hT _).1 h')))⟩

def divisorAutomorphism : (OutsideST L S T →₀ ℤ) →+ (OutsideST L S T →₀ ℤ) :=
  Finsupp.comapDomain.addMonoidHom (f := outsideComap S T g hS hT)
    (fun _ _ h ↦ Subtype.ext (placeComap_injective g (congrArg Subtype.val h)))

include hT in
lemma map_idelesOneAt {a : (𝔸f L)ˣ} (ha : a ∈ idelesOneAt L T) :
    a.map (adeleMap g.toRingHom) ∈ idelesOneAt L T := by
  apply (mem_idelesOneAt L).2
  intro w hw
  change Valued.v (adeleMap g.toRingHom a.1 w - 1) < 1
  have he : adeleMap g.toRingHom a.1 w - 1 = adeleMap g.toRingHom (a.1 - 1) w := by simp
  rw [he, valuation_adeleMap_equiv]
  exact (mem_idelesOneAt L).1 ha _ ((hT _).2 hw)

lemma map_principalIdele (x : Lˣ) :
    (principalIdele x).map (adeleMap g.toRingHom) = principalIdele (x.map g.toRingHom.toMonoidHom) := by
  ext1
  exact adeleMap_algebraMap g.toRingHom x.1

def fieldAutomorphism : Additive (fieldOneAt L T) →+ Additive (fieldOneAt L T) :=
  (MonoidHom.codRestrict ((Units.map g.toRingHom).comp (fieldOneAt L T).subtype)
    (fieldOneAt L T) (fun x ↦ by
      change principalIdele (x.1.map g.toRingHom.toMonoidHom) ∈ idelesOneAt L T
      rw [← map_principalIdele]
      exact map_idelesOneAt T g hT x.2)).toAdditive

lemma ideleDivisor_natural (a : (𝔸f L)ˣ) :
    ideleDivisor L S T (Additive.ofMul (a.map (adeleMap g.toRingHom))) =
      divisorAutomorphism S T g hS hT (ideleDivisor L S T (Additive.ofMul a)) := by
  ext w
  change -(Valued.v (adeleMap g.toRingHom a.1 w.1)).log =
    -(Valued.v (a.1 (w.1.comap g.toRingHom))).log
  rw [valuation_adeleMap_equiv]

theorem integralDivisor_natural (x : Additive (fieldOneAt L T)) :
    integralDivisor L S T (fieldAutomorphism T g hT x) =
      divisorAutomorphism S T g hS hT (integralDivisor L S T x) := by
  rw [← ideleDivisor_principal, ← ideleDivisor_principal]
  change ideleDivisor L S T (Additive.ofMul (principalIdele (x.toMul.1.map g.toRingHom.toMonoidHom))) = _
  rw [← map_principalIdele]
  exact ideleDivisor_natural S T g hS hT _

/-- The arithmetic divisor cokernel map induced by a field automorphism. -/
def divisorCokerAutMap : DivisorCoker (integralDivisor L S T) →+
    DivisorCoker (integralDivisor L S T) :=
  divisorCokerMap _ _ (fieldAutomorphism T g hT) (divisorAutomorphism S T g hS hT)
    (integralDivisor_natural S T g hS hT)

/-- Pullback on the BKS integral Selmer group along the field automorphism.
The left Galois action uses the pullback along the inverse automorphism. -/
def selmerPullback : IntegralSelmer L S T →+ IntegralSelmer L S T :=
  QuotientAddGroup.map _ _
    (AddMonoidHom.mk' (fun u : Additive (fieldOneAt L T) →+ ℤ ↦
      u.comp (fieldAutomorphism T g hT)) (by intros; rfl)) (by
      rw [← dualRestrict_range_eq]
      rintro y ⟨v, rfl⟩
      refine ⟨v.comp (divisorAutomorphism S T g hS hT), ?_⟩
      apply AddMonoidHom.ext
      intro x
      change v (divisorAutomorphism S T g hS hT (integralDivisor L S T x)) =
        v (integralDivisor L S T (fieldAutomorphism T g hT x))
      rw [integralDivisor_natural])

theorem connectingSelmer_natural (f : DivisorCoker (integralDivisor L S T) →+ QZ) :
    selmerPullback S T g hS hT (connectingSelmer L S T f) =
      connectingSelmer L S T (f.comp (divisorCokerAutMap S T g hS hT)) := by
  let q : DualCoker (integralDivisor L S T) →+ IntegralSelmer L S T :=
    QuotientAddGroup.map _ _ (AddMonoidHom.id _) (by rw [dualRestrict_range_eq]; exact le_rfl)
  exact congrArg q (connecting_natural _ _ (fieldAutomorphism T g hT)
    (divisorAutomorphism S T g hS hT) (integralDivisor_natural S T g hS hT) f)

def rayIdeleAutMap : Additive (idelesOneAt L T) →+ Additive (idelesOneAt L T) :=
  (MonoidHom.codRestrict ((Units.map (adeleMap g.toRingHom)).comp (idelesOneAt L T).subtype)
    (idelesOneAt L T) (fun a ↦ map_idelesOneAt T g hT a.2)).toAdditive

include hS hT in
lemma map_rayUnits {a : (𝔸f L)ˣ} (ha : a ∈ rayUnits L S T) :
    a.map (adeleMap g.toRingHom) ∈ rayUnits L S T := by
  refine ⟨mem_idelesUnitOff.2 (fun w hw ↦ ?_), map_idelesOneAt T g hT ha.2⟩
  change Valued.v (adeleMap g.toRingHom a.1 w) = 1
  rw [valuation_adeleMap_equiv]
  exact mem_idelesUnitOff.1 ha.1 _ (fun h ↦ hw ((hS _).1 h))

/-- The action on the idelic ray class quotient, using the same field map
as on the divisor group. -/
def rayClassAutMap : Additive (STClassGroup L S T) →+ Additive (STClassGroup L S T) :=
  (QuotientGroup.map _ _ (Units.map (adeleMap g.toRingHom)) (by
    intro a ha
    obtain ⟨x, hx, y, hy, rfl⟩ := Subgroup.mem_sup.1 ha
    obtain ⟨u, rfl⟩ := hx
    apply Subgroup.mem_sup.2
    refine ⟨_, ⟨u.map g.toRingHom.toMonoidHom, (map_principalIdele g u).symm⟩,
      _, map_rayUnits S T g hS hT hy, ?_⟩
    exact (map_mul _ _ _).symm)).toAdditive

theorem divisorRayEmbedding_natural (d : DivisorCoker (integralDivisor L S T)) :
    divisorRayEmbedding L S T (divisorCokerAutMap S T g hS hT d) =
      rayClassAutMap S T g hS hT (divisorRayEmbedding L S T d) := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective d
  obtain ⟨a, rfl⟩ := rayDivisor_surjective L S T y
  change divisorRay L S T (divisorAutomorphism S T g hS hT (rayDivisor L S T a)) =
    rayClassAutMap S T g hS hT (divisorRay L S T (rayDivisor L S T a))
  rw [← show rayDivisor L S T (rayIdeleAutMap T g hT a) =
    divisorAutomorphism S T g hS hT (rayDivisor L S T a) from
      ideleDivisor_natural S T g hS hT a.toMul.1]
  rw [divisorRay_rayDivisor, divisorRay_rayDivisor]
  rfl

end RealQuadraticHecke.RelSha
