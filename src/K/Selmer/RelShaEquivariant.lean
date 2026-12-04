import K.Selmer.RelShaArtinAction

/-!
# Equivariant class-group restrictions of odd Tate cocycles

Use the normal cyclotomic kernel over the maximal real subfield so that
the class-group character is equivariant for the entire finite quotient,
not only for the group over E.
-/

noncomputable section

open NumberField Subgroup Function

namespace RealQuadraticHecke.RelSha

variable (E : Type) [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]
variable (l : ℕ) [ThePrime l]

instance UM_normal (M : ℕ) : (UM E l M).Normal := by
  have h : GE E = (resE E).ker := Subgroup.ext (mem_GE_iff_resE E)
  unfold UM
  rw [h]
  infer_instance

/-- E embeds into the cyclotomic layer fixed by the subgroup UM. -/
def embELM (M : ℕ) : E →+* LM E l M :=
  (algebraMap E Ω).codRestrict (LM E l M).toSubring (fun x ↦ by
    change algebraMap E Ω x ∈ LM E l M
    rw [FixedPoints.mem_intermediateField_iff]
    intro g
    exact (mem_GE_iff E g.1).1 g.2.1 x)

instance algebraELM (M : ℕ) : Algebra E (LM E l M) :=
  (embELM E l M).toAlgebra

instance towerELM (M : ℕ) : IsScalarTower E (LM E l M) Ω :=
  IsScalarTower.of_algebraMap_eq' rfl

lemma cycCharMod_toE {M : ℕ} [NeZero M] (g : Gal(Ω/Ep E)) (hg : g ∈ GE E) :
    cycCharMod Ω M (toE E g hg) = cycCharMod Ω M g :=
  cycCharMod_eq_of_equivariant (j := RingHom.id Ω) (fun _ ↦ rfl)

def toEUM (M : ℕ) : UM E l M →* Gal(Ω/E) where
  toFun g := toE E g.1 g.2.1
  map_one' := by ext; rfl
  map_mul' g h := by ext; rfl

lemma continuous_toEUM (M : ℕ) : Continuous (toEUM E l M) :=
  continuous_of_equivariant_emb (RingHom.id Ω) (fun _ _ ↦ rfl)

variable (O : Type) [CommRing O] [PadicIntegerRing O l]
variable {e n : ℕ}

/-- At a sufficiently deep finite layer the restricted raw odd cocycle
factors through the S-class group with equivariance for the action of
the maximal real subfield's absolute Galois group. -/
theorem exists_equivariant_layer_character
    {z : Gal(Ω/E) → Unit → QuotSpan (l ^ n : O)}
    (hz : z ∈ shaOdd l E O e n) (he : e ≠ 0) :
    ∃ M : ℕ, n ≤ M ∧
      ∃ f : SClassGroup (LM E l M) (placesDividing (LM E l M) l)
          →* Multiplicative (QuotSpan (l ^ n : O)),
        (∀ a : (𝔸f (LM E l M))ˣ, ∀ h : UM E l M,
          artinMap (UM E l M) a = h →
            f (QuotientGroup.mk a) = Multiplicative.ofAdd (z (toEUM E l M h) ())) ∧
        (∀ (g : Gal(Ω/Ep E)) (a : (𝔸f (LM E l M))ˣ),
          Multiplicative.toAdd
            (f (QuotientGroup.mk (a.map (adeleMap
              (g.restrictNormal (LM E l M)).toRingHom)))) =
            (shaOddChar E l O e n g : QuotSpan (l ^ n : O)) *
              Multiplicative.toAdd (f (QuotientGroup.mk a))) := by
  obtain ⟨M, hM, hloc⟩ := exists_pow_cycloKer_vanish_on_all_decomp E l O hz he
  let U := UM E l M
  let L := LM E l M
  letI : IsTotallyComplex L := isTotallyComplex_of_algebra E L
  let κ := extendOdd E (fun g ↦ z g ())
  have hκ := (extendOdd_shaOdd E l O hz he).2
  let zU : U → QuotSpan (l ^ n : O) := fun h ↦ z (toEUM E l M h) ()
  have hzU (h : U) : κ h.1 = zU h := by
    change extendOdd E (fun g ↦ z g ()) h.1 = _
    rw [← ofE_toE E h.1 h.2.1, extendOdd_ofE]
    rfl
  have hlocU : IsLocallyConstant zU :=
    (((mem_selmerModule_iff.1 hz.2).2.2.2).comp_continuous
      (continuous_toEUM E l M)).comp (fun w ↦ w ())
  have hadd (g h : U) : zU (g * h) = zU g + zU h := by
    have hh := hκ g.1 h.1
    rw [shaOddChar_eq_one_of_mem_UM E l O hM g.2, Units.val_one, one_mul] at hh
    exact (hzU (g * h)).symm.trans (hh.trans (congrArg₂ (· + ·) (hzU g) (hzU h)))
  obtain ⟨f, hf⟩ := exists_SClassGroup_hom L (placesDividing L l) zU hlocU hadd
    (fun v hv g hg ↦ by
      have hv' := v.isPlaceOver_placeOver.valuation_natCast_lt_one_iff.2 hv
      exact congrFun (hloc _ hv' (toEUM E l M g) hg
        ((cycCharMod_toE E g.1 g.2.1).trans g.2.2)) ())
    (fun v hv g hg ↦ by
      have hv' := v.isPlaceOver_placeOver.isPlaceOver_below (K := E)
      have hbelow : v.below E ∉ placesDividing E l := fun hw ↦
        hv (v.isPlaceOver_placeOver.valuation_natCast_lt_one_iff.1
          (hv'.valuation_natCast_lt_one_iff.2 hw))
      exact congrFun ((mem_selmerModule_iff.1 hz.2).2.1 (toEUM E l M g)
        ⟨v.below E, hbelow, placeOver v, hv', hg⟩) ())
  refine ⟨M, hM, f, hf, fun g a ↦ ?_⟩
  obtain ⟨h, hh⟩ := QuotientGroup.mk_surjective (artinMap U a)
  have ha : artinMap U a = h := hh.symm
  have ha' := artinMap_fixedFieldOf_conj U g a h ha
  rw [hf _ _ ha', hf _ _ ha]
  change zU (MulAut.conjNormal g h) = _ * zU h
  rw [← hzU, ← hzU]
  exact cocycle_restrict_equivariant (shaOddChar E l O e n) κ hκ
    (shaOddChar_eq_one_of_mem_UM E l O hM h.2)

end RealQuadraticHecke.RelSha
