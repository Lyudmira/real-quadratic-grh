import K.Selmer.RelShaUniformLayer
import K.Selmer.RelShaCyclicFitting
import K.Selmer.RelShaSelmerFinite

/-! From a raw odd cocycle to an integral Selmer eigenvector. We use
the dual of the ordinary class-group quotient of the ray class group;
the resulting map is additive, and its equivariance is contragredient.
No extension of characters from a subgroup is needed. -/

noncomputable section
open NumberField Function Subgroup

namespace RealQuadraticHecke.RelSha

variable (E : Type) [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]
variable (l : ℕ) [ThePrime l] (e n M : ℕ)

abbrev BaseRaw := shaOdd l E ℤ_[l] e n

abbrev LayerSplitPlaces (S : Finset (FinPlace E)) :=
  {v : FinPlace (LM E l M) | v.below E ∈ S}

variable (S : Finset (FinPlace E))
variable (T : Set (FinPlace (LM E l M)))

abbrev LayerRayDual := Additive (STClassGroup (LM E l M)
  (LayerSplitPlaces E l M S) T) →+ QZ

/-- Realize the finite cyclic coefficients inside the integral rational
character group. -/
def padicQuotToQZ [NeZero (l ^ n)] : QuotSpan ((l : ℤ_[l]) ^ n) →+ QZ :=
  (QZ.ofZMod (l ^ n)).comp (padicQuotEquiv l n).toAddMonoidHom

theorem padicQuotToQZ_injective [NeZero (l ^ n)] :
    Injective (padicQuotToQZ l n) := QZ.ofZMod_injective.comp (padicQuotEquiv l n).injective

theorem exists_layer_ray_dual_map
    (he : e ≠ 0) (hM : n ≤ M)
    (hS : ∀ v ∈ placesDividing E l, v ∈ S)
    (hloc : ∀ z ∈ BaseRaw E l e n, ∀ v ∈ S, ∀ (A : ClosurePlace), IsPlaceOver A v →
      ∀ g ∈ decompGroup Gal(Ω/E) A, cycCharMod Ω (l ^ M) g = 1 → z g = 0)
    [NeZero (l ^ n)] :
    ∃ j : BaseRaw E l e n →+ LayerRayDual E l M S T,
      (∀ z (a : (𝔸f (LM E l M))ˣ) (h : UM E l M),
        artinMap (UM E l M) a = h →
        j z (Additive.ofMul (QuotientGroup.mk a)) =
          padicQuotToQZ l n (z.1 (toEUM E l M h) ())) ∧
      (∀ z (g : Gal(Ω/Ep E)) (a : (𝔸f (LM E l M))ˣ) (t : ℕ),
        (shaOddChar E l ℤ_[l] e n g : QuotSpan ((l : ℤ_[l]) ^ n)) = t →
        j z (Additive.ofMul (QuotientGroup.mk (a.map (adeleMap
          (g.restrictNormal (LM E l M)).toRingHom)))) =
          t • j z (Additive.ofMul (QuotientGroup.mk a))) := by
  classical
  let L := LM E l M
  let U := UM E l M
  let S' := LayerSplitPlaces E l M S
  choose f hf hEq using fun z : BaseRaw E l e n ↦
    exists_equivariant_layer_character_finset_at E l ℤ_[l] S hS z.2 he M hM
      (hloc z.1 z.2)
  let k (z : BaseRaw E l e n) : LayerRayDual E l M S T :=
    (padicQuotToQZ l n).comp ((f z).comp (forgetRay L S' T)).toAdditive
  have hk (z : BaseRaw E l e n) (a : (𝔸f L)ˣ) (h : U)
      (ha : artinMap U a = h) :
      k z (Additive.ofMul (QuotientGroup.mk a)) =
        padicQuotToQZ l n (z.1 (toEUM E l M h) ()) := by
    change padicQuotToQZ l n (Multiplicative.toAdd (f z (QuotientGroup.mk a))) = _
    rw [hf z a h ha]
    rfl
  let j : BaseRaw E l e n →+ LayerRayDual E l M S T :=
    AddMonoidHom.mk' k (by
      intro z w
      ext a
      obtain ⟨h, hh⟩ := QuotientGroup.mk_surjective (artinMap U a)
      change k (z + w) (Additive.ofMul (QuotientGroup.mk a : STClassGroup L S' T)) =
        k z (Additive.ofMul (QuotientGroup.mk a : STClassGroup L S' T)) +
          k w (Additive.ofMul (QuotientGroup.mk a : STClassGroup L S' T))
      rw [hk (z + w) a h hh.symm, hk z a h hh.symm, hk w a h hh.symm]
      exact map_add (padicQuotToQZ l n) _ _)
  refine ⟨j, hk, ?_⟩
  intro z g a t ht
  change padicQuotToQZ l n (Multiplicative.toAdd (f z (QuotientGroup.mk
    (a.map (adeleMap (g.restrictNormal L).toRingHom))))) =
      t • padicQuotToQZ l n (Multiplicative.toAdd (f z (QuotientGroup.mk a)))
  rw [hEq z g a, ht, ← nsmul_eq_mul, map_nsmul]

variable {S T}

/-- Identify the splitting set with the pullback from the real base. -/
theorem exists_layer_ray_dual_map_of_eq
    (S' : Set (FinPlace (LM E l M)))
    (hS' : LayerSplitPlaces E l M S = S')
    (he : e ≠ 0) (hM : n ≤ M)
    (hS : ∀ v ∈ placesDividing E l, v ∈ S)
    (hloc : ∀ z ∈ BaseRaw E l e n, ∀ v ∈ S, ∀ (A : ClosurePlace), IsPlaceOver A v →
      ∀ g ∈ decompGroup Gal(Ω/E) A, cycCharMod Ω (l ^ M) g = 1 → z g = 0)
    [NeZero (l ^ n)] :
    ∃ j : BaseRaw E l e n →+ (Additive (STClassGroup (LM E l M) S' T) →+ QZ),
      (∀ z (a : (𝔸f (LM E l M))ˣ) (h : UM E l M),
        artinMap (UM E l M) a = h →
        j z (Additive.ofMul (QuotientGroup.mk a)) =
          padicQuotToQZ l n (z.1 (toEUM E l M h) ())) ∧
      (∀ z (g : Gal(Ω/Ep E)) (a : (𝔸f (LM E l M))ˣ) (t : ℕ),
        (shaOddChar E l ℤ_[l] e n g : QuotSpan ((l : ℤ_[l]) ^ n)) = t →
        j z (Additive.ofMul (QuotientGroup.mk (a.map (adeleMap
          (g.restrictNormal (LM E l M)).toRingHom)))) =
          t • j z (Additive.ofMul (QuotientGroup.mk a))) := by
  subst S'
  exact exists_layer_ray_dual_map E l e n M S T he hM hS hloc

theorem two_nsmul_eq_zero_of_layer_ray_dual_ker (he : e ≠ 0)
    [NeZero (l ^ n)]
    {S' : Set (FinPlace (LM E l M))}
    (j : BaseRaw E l e n →+ (Additive (STClassGroup (LM E l M) S' T) →+ QZ))
    (hj : ∀ z (a : (𝔸f (LM E l M))ˣ) (h : UM E l M),
      artinMap (UM E l M) a = h →
      j z (Additive.ofMul (QuotientGroup.mk a)) =
        padicQuotToQZ l n (z.1 (toEUM E l M h) ()))
    (z : BaseRaw E l e n) (hz : j z = 0) : (2 : ℕ) • z = 0 := by
  apply Subtype.ext
  have hker (g : Gal(Ω/E)) (hg : cycCharMod Ω (l ^ M) g = 1) : z.1 g = 0 := by
    let h : UM E l M := ⟨ofE E g, ofE_mem_GE E g, by
      simp only [SetLike.mem_coe, Subgroup.mem_toSubmonoid, MonoidHom.mem_ker, cycCharMod_ofE]
      exact hg⟩
    obtain ⟨a, ha⟩ := artinMap_surjective (UM E l M) (QuotientGroup.mk h)
    have hh := hj z a h ha
    rw [hz, AddMonoidHom.zero_apply] at hh
    have hh' := (padicQuotToQZ_injective l n) (hh.symm.trans (map_zero (padicQuotToQZ l n)).symm)
    ext u
    cases u
    simpa [h, toEUM, toE_ofE] using hh'
  letI : NeZero (l ^ M) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  simpa using two_mul_nsmul_shaOdd_eq_zero_of_cycloKer E l ℤ_[l] z.2 he 1
    (fun g hg ↦ by simpa using hker g hg)

end RealQuadraticHecke.RelSha
