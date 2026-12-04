import K.Selmer.RelShaLocalSplit

/-! A finite set of additional primes may be imposed as split primes
on the cyclotomic restriction. We choose the finite layer after fixing
the set of primes and the cocycle, not the other way around. -/

noncomputable section

open NumberField Subgroup Function Pointwise

namespace RealQuadraticHecke.RelSha

variable (E : Type) [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]
variable (l : ℕ) [ThePrime l] (O : Type) [CommRing O] [PadicIntegerRing O l]
variable {e n : ℕ}

/-- For any finite set of finite places of E, the positive-weight raw
cocycle is split at all the places above that set in a sufficiently
deep finite cyclotomic layer. -/
theorem exists_pow_cycloKer_vanish_on_finset
    (S : Finset (FinPlace E))
    {z : Gal(Ω/E) → Unit → QuotSpan (l ^ n : O)}
    (hz : z ∈ shaOdd l E O e n) (he : e ≠ 0) :
    ∃ M : ℕ, n ≤ M ∧ ∀ v ∈ S, ∀ (A : ClosurePlace), IsPlaceOver A v →
      ∀ g ∈ decompGroup Gal(Ω/E) A,
        cycCharMod Ω (l ^ M) g = 1 → z g = 0 := by
  classical
  have hloc (v : FinPlace E) :
      ∃ m : ℕ, ∀ g ∈ decompGroup Gal(Ω/E) (placeOver v),
        cycCharMod Ω (l ^ m) g = 1 → z g = 0 := by
    by_cases hv : v ∈ placesDividing E l
    · exact exists_pow_cycloKer_vanish_on_decomp E l O hz he _
        (v.isPlaceOver_placeOver.valuation_natCast_lt_one_iff.2 hv)
    · obtain ⟨m, hm⟩ := exists_pow_cycloKer_vanish_on_decomp_away E l O
        (n := n) v (placeOver v) v.isPlaceOver_placeOver hv he
      exact ⟨m, hm hz⟩
  choose m hm using hloc
  let M := max n (S.sup m)
  refine ⟨M, le_max_left _ _, fun v hv A hA g hg hmg ↦ ?_⟩
  obtain ⟨u, hu⟩ := v.isPlaceOver_placeOver.exists_smul Gal(Ω/E) hA
  let g' := u⁻¹ * g * u
  have hg' : g' ∈ decompGroup Gal(Ω/E) (placeOver v) := by
    have h := conj_mem_decompGroup_smul (g := u⁻¹) hg
    have hplace : u⁻¹ • A = placeOver v := by rw [← hu, inv_smul_smul]
    rw [hplace] at h
    simpa [g'] using h
  have hm' : cycCharMod Ω (l ^ M) g' = 1 := by simp [g', hmg]
  have hmv : m v ≤ M := le_trans (Finset.le_sup hv) (le_max_right _ _)
  have hz' : z g' = 0 := hm v g' hg'
    (cycCharMod_eq_one_of_dvd (pow_dvd_pow l hmv) hm')
  let κ := extendOdd E (fun a ↦ z a ())
  have hκ := (extendOdd_shaOdd E l O hz he).2
  have hψ : shaOddChar E l O e n (ofE E g') = 1 := by
    apply shaOddChar_eq_one_of_mem_UM E l O (le_max_left n (S.sup m))
    exact (mem_UM_iff E l M _).2 ⟨ofE_mem_GE E _, by rwa [cycCharMod_ofE]⟩
  have h := cocycle_restrict_equivariant (shaOddChar E l O e n) κ hκ
    (g := ofE E u) hψ
  have hg'' : ofE E u * ofE E g' * (ofE E u)⁻¹ = ofE E g := by
    rw [← map_inv, ← map_mul, ← map_mul]
    congr 1
    dsimp [g']
    group
  rw [hg''] at h
  simp only [κ, extendOdd_ofE, hz', Pi.zero_apply, mul_zero] at h
  ext a
  cases a
  exact h

/-- Restrict to a layer whose S-class group has the required extra
splitting at the places over a prescribed finite set of primes of E.
The equivariance identity holds for all of Gal(Ω/E⁺). -/
theorem exists_equivariant_layer_character_finset_at
    (S : Finset (FinPlace E))
    (hS : ∀ v ∈ placesDividing E l, v ∈ S)
    {z : Gal(Ω/E) → Unit → QuotSpan (l ^ n : O)}
    (hz : z ∈ shaOdd l E O e n) (he : e ≠ 0)
    (M : ℕ) (hM : n ≤ M)
    (hloc : ∀ v ∈ S, ∀ (A : ClosurePlace), IsPlaceOver A v →
      ∀ g ∈ decompGroup Gal(Ω/E) A,
        cycCharMod Ω (l ^ M) g = 1 → z g = 0) :
      ∃ f : SClassGroup (LM E l M) {v | v.below E ∈ S}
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
  obtain ⟨f, hf⟩ := exists_SClassGroup_hom L {v | v.below E ∈ S} zU hlocU hadd
    (fun v hv g hg ↦ by
      have hv' := v.isPlaceOver_placeOver.isPlaceOver_below (K := E)
      exact congrFun (hloc (v.below E) hv (placeOver v) hv' (toEUM E l M g) hg
        ((cycCharMod_toE E g.1 g.2.1).trans g.2.2)) ())
    (fun v hv g hg ↦ by
      have hv' := v.isPlaceOver_placeOver.isPlaceOver_below (K := E)
      have hbelow : v.below E ∉ placesDividing E l := fun hw ↦ hv (hS _ hw)
      exact congrFun ((mem_selmerModule_iff.1 hz.2).2.1 (toEUM E l M g)
        ⟨v.below E, hbelow, placeOver v, hv', hg⟩) ())
  refine ⟨f, hf, fun g a ↦ ?_⟩
  obtain ⟨h, hh⟩ := QuotientGroup.mk_surjective (artinMap U a)
  have ha : artinMap U a = h := hh.symm
  have ha' := artinMap_fixedFieldOf_conj U g a h ha
  rw [hf _ _ ha', hf _ _ ha]
  change zU (MulAut.conjNormal g h) = _ * zU h
  rw [← hzU, ← hzU]
  exact cocycle_restrict_equivariant (shaOddChar E l O e n) κ hκ
    (shaOddChar_eq_one_of_mem_UM E l O hM h.2)

theorem exists_equivariant_layer_character_finset
    (S : Finset (FinPlace E))
    (hS : ∀ v ∈ placesDividing E l, v ∈ S)
    {z : Gal(Ω/E) → Unit → QuotSpan (l ^ n : O)}
    (hz : z ∈ shaOdd l E O e n) (he : e ≠ 0) :
    ∃ M : ℕ, n ≤ M ∧
      ∃ f : SClassGroup (LM E l M) {v | v.below E ∈ S}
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
  obtain ⟨M, hM, hloc⟩ := exists_pow_cycloKer_vanish_on_finset E l O S hz he
  exact ⟨M, hM, exists_equivariant_layer_character_finset_at E l O S hS hz he M hM hloc⟩

end RealQuadraticHecke.RelSha
