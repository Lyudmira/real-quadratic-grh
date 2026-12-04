import K.Selmer.RelShaClassGroup

/-!
# T-smoothed S-class groups

The squarefree modulus at T replaces the unit groups at these places
by the principal unit groups. This is the idelic presentation of the
ray class group of the S-integers with modulus the product of T.
The ordinary S-class group is its canonical quotient.
-/

noncomputable section

open NumberField Subgroup Valued

namespace RealQuadraticHecke.RelSha

variable (L : Type) [Field L] [NumberField L]

/-- Ideles congruent to 1 modulo the maximal ideal at every place of T. -/
def idelesOneAt (T : Set (FinPlace L)) : Subgroup (𝔸f L)ˣ :=
  ⨅ v : T, (Valued.v (R := LocField v.1)).valuationSubring.principalUnitGroup.comap (ideleAt v.1)

lemma mem_idelesOneAt {T : Set (FinPlace L)} {a : (𝔸f L)ˣ} :
    a ∈ idelesOneAt L T ↔ ∀ v ∈ T, Valued.v (a.1 v - 1) < 1 := by
  change a ∈ idelesOneAt L T ↔ _
  rw [idelesOneAt, Subgroup.mem_iInf]
  constructor
  · intro h v hv
    have hh := h ⟨v, hv⟩
    change (Valued.v (R := LocField v)).valuationSubring.valuation
      ((ideleAt v a).1 - 1) < 1 at hh
    change Valued.v ((ideleAt v a).1 - 1) < 1
    rw [← map_one (Valued.v (R := LocField v))]
    apply (Valuation.isEquiv_valuation_valuationSubring _).lt_iff_lt.2
    rwa [map_one]
  · intro h v
    change (Valued.v (R := LocField v.1)).valuationSubring.valuation
      ((ideleAt v.1 a).1 - 1) < 1
    rw [← map_one (Valued.v (R := LocField v.1)).valuationSubring.valuation]
    apply (Valuation.isEquiv_valuation_valuationSubring _).lt_iff_lt.1
    rw [map_one]
    exact h v.1 v.2

/-- The T-modified unit subgroup, with unrestricted components in S and
principal units at T (the intended case has disjoint S and T). -/
def rayUnits (S T : Set (FinPlace L)) : Subgroup (𝔸f L)ˣ :=
  idelesUnitOff S ⊓ idelesOneAt L T

/-- The squarefree (S,T) ray class group in the finite-idelic model. -/
abbrev STClassGroup (S T : Set (FinPlace L)) :=
  (𝔸f L)ˣ ⧸ (principalIdele.range ⊔ rayUnits L S T)

/-- Forget the congruence conditions at T. -/
def forgetRay (S T : Set (FinPlace L)) : STClassGroup L S T →* SClassGroup L S :=
  QuotientGroup.map _ _ (MonoidHom.id _) (by
    change principalIdele.range ⊔ rayUnits L S T ≤ principalIdele.range ⊔ idelesUnitOff S
    exact sup_le_sup_left inf_le_left _)

@[simp] theorem forgetRay_mk (S T : Set (FinPlace L)) (a : (𝔸f L)ˣ) :
    forgetRay L S T (QuotientGroup.mk a) = QuotientGroup.mk a := rfl

theorem forgetRay_surjective (S T : Set (FinPlace L)) :
    Function.Surjective (forgetRay L S T) := by
  intro x
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  exact ⟨QuotientGroup.mk a, rfl⟩

/-- The multiplicative group of field elements congruent to one at T.
This is the group denoted (L^T)^× in Kurihara §2.6. -/
def fieldOneAt (T : Set (FinPlace L)) : Subgroup Lˣ :=
  (idelesOneAt L T).comap principalIdele

/-- The (S,T)-unit group, whose torsion-freeness is the smoothing
hypothesis of the published Fitting formula. -/
def fieldSTUnits (S T : Set (FinPlace L)) : Subgroup Lˣ :=
  (rayUnits L S T).comap principalIdele

end RealQuadraticHecke.RelSha
