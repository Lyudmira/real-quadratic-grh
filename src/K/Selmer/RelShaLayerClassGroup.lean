import K.Selmer.RelShaLayer

/-!
# Class-group factorization of a finite cyclotomic restriction

The subgroup of the absolute Galois group cut out by the cyclotomic
character is the absolute Galois group of its fixed field. At a deep
enough layer the local conditions on the raw cocycle become the
unramified, split-at-l conditions for the ordinary S-class group.
-/

noncomputable section

open NumberField

namespace RealQuadraticHecke.RelSha

variable (E : Type) [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]
variable (l : ℕ) [ThePrime l] (O : Type) [CommRing O] [PadicIntegerRing O l]
variable {e n : ℕ}

/-- The cyclotomic kernel in the absolute Galois group of E. -/
abbrev layerKer (M : ℕ) : Subgroup Gal(Ω/E) :=
  (cycCharMod (Γ := Gal(Ω/E)) Ω (l ^ M)).ker

/-- The same cyclotomic layer, viewed as an extension of E. -/
abbrev layerField (M : ℕ) : IntermediateField E Ω :=
  fixedFieldOf (layerKer E l M)

/-- A positive-weight raw odd cocycle restricts to an additive character
of a finite-layer S-class group. The layer may depend on the cocycle and
coefficient depth. This statement is valid even at the coefficient prime 2. -/
theorem exists_layer_SClassGroup_hom
    {z : Gal(Ω/E) → Unit → QuotSpan (l ^ n : O)}
    (hz : z ∈ shaOdd l E O e n) (he : e ≠ 0) :
    ∃ M : ℕ, n ≤ M ∧
      ∃ f : SClassGroup (layerField E l M) (placesDividing (layerField E l M) l)
          →* Multiplicative (QuotSpan (l ^ n : O)),
        ∀ a : (𝔸f (layerField E l M))ˣ, ∀ g : layerKer E l M,
          artinMap (layerKer E l M) a = g →
            f (QuotientGroup.mk a) = Multiplicative.ofAdd (z g.1 ()) := by
  obtain ⟨M, hM, hloc⟩ := exists_pow_cycloKer_vanish_on_all_decomp E l O hz he
  let H := layerKer E l M
  let L := layerField E l M
  letI : IsTotallyComplex L := isTotallyComplex_of_algebra E L
  refine ⟨M, hM, ?_⟩
  let κ : H → QuotSpan (l ^ n : O) := fun g ↦ z g.1 ()
  have hκ : IsLocallyConstant κ :=
    (((mem_selmerModule_iff.1 hz.2).2.2.2).comp_continuous continuous_subtype_val).comp
      (fun w ↦ w ())
  have hψ (g : H) : shaOddChar E l O e n (ofE E g.1) = 1 := by
    apply shaOddChar_eq_one_of_mem_UM E l O hM
    exact (mem_UM_iff E l M _).2 ⟨ofE_mem_GE E _, by rw [cycCharMod_ofE]; exact g.2⟩
  have hadd (g h : H) : κ (g * h) = κ g + κ h := by
    have hh := (extendOdd_shaOdd E l O hz he).2 (ofE E g.1) (ofE E h.1)
    rw [← map_mul, extendOdd_ofE, extendOdd_ofE, extendOdd_ofE, hψ g,
      Units.val_one, one_mul] at hh
    exact hh
  apply exists_SClassGroup_hom L (placesDividing L l) κ hκ hadd
  · intro v hv g hg
    have hv' := v.isPlaceOver_placeOver.valuation_natCast_lt_one_iff.2 hv
    exact congrFun (hloc _ hv' g.1 hg g.2) ()
  · intro v hv g hg
    have hv' := v.isPlaceOver_placeOver.isPlaceOver_below (K := E)
    have hbelow : v.below E ∉ placesDividing E l := fun hw ↦
      hv (v.isPlaceOver_placeOver.valuation_natCast_lt_one_iff.1
        (hv'.valuation_natCast_lt_one_iff.2 hw))
    exact congrFun ((mem_selmerModule_iff.1 hz.2).2.1 g.1
      ⟨v.below E, hbelow, placeOver v, hv', hg⟩) ()

end RealQuadraticHecke.RelSha
