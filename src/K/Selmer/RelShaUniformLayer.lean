import K.Selmer.RelShaLayerSplit
import K.Selmer.RelShaLayerGalois

/-! Finiteness at a fixed coefficient depth, followed by simultaneous
splitting in a single sufficiently deep layer. This order is important:
the arithmetic comparison must be applied to the whole raw module, not
to individual elements in unrelated layers. -/

noncomputable section
open NumberField Function Subgroup

namespace RealQuadraticHecke.RelSha

variable (E : Type) [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]
variable (l : ℕ) [ThePrime l] (O : Type) [CommRing O] [PadicIntegerRing O l]

theorem finite_shaOdd_positive (e n : ℕ) (he : e ≠ 0) : Finite (shaOdd l E O e n) := by
  classical
  let U := UM E l n
  let L := LM E l n
  let S := placesDividing L l
  letI : IsTotallyComplex L := isTotallyComplex_of_algebra E L
  letI : NeZero (l ^ n) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  letI : NeZero ((l : O) ^ n) := ⟨pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)⟩
  let B := QuotSpan ((l : O) ^ n)
  letI : Finite B := inferInstance
  have hi := index_pow_at_places_le (K := L) (l ^ n) S
  obtain ⟨ι, hι, p, m, _, _, H⟩ := exists_detecting_points_hom U S (l ^ n) hi.1
  letI := hι
  let χ := cycCharMod (Γ := Gal(Ω/E)) Ω (l ^ n)
  let R := Set.range χ
  letI : Finite R := Finite.of_injective Subtype.val Subtype.val_injective
  let rep (a : R) : Gal(Ω/E) := a.2.choose
  have hrep (a : R) : χ (rep a) = a.1 := a.2.choose_spec
  let f (z : shaOdd l E O e n) : (ι → B) × (R → B) :=
    (fun i ↦ z.1 (toEUM E l n (p i)) (), fun a ↦ z.1 (rep a) ())
  refine Finite.of_injective f ?_
  intro x y hxy
  let z := x - y
  have hz := z.2
  have hzdet (i : ι) : z.1 (toEUM E l n (p i)) () = 0 := by
    change x.1 (toEUM E l n (p i)) () - y.1 (toEUM E l n (p i)) () = 0
    exact sub_eq_zero.mpr (congrFun (congrArg Prod.fst hxy) i)
  have hzrep (a : R) : z.1 (rep a) () = 0 := by
    change x.1 (rep a) () - y.1 (rep a) () = 0
    exact sub_eq_zero.mpr (congrFun (congrArg Prod.snd hxy) a)
  let w : U → B := fun g ↦ z.1 (toEUM E l n g) ()
  let κ := extendOdd E (fun g ↦ z.1 g ())
  have hκ := (extendOdd_shaOdd E l O hz he).2
  have hw (g : U) : κ g.1 = w g := by
    change extendOdd E (fun g ↦ z.1 g ()) g.1 = _
    rw [← ofE_toE E g.1 g.2.1, extendOdd_ofE]
    rfl
  have hwlc : IsLocallyConstant w :=
    (((mem_selmerModule_iff.1 hz.2).2.2.2).comp_continuous
      (continuous_toEUM E l n)).comp (fun v ↦ v ())
  have hwadd (g h : U) : w (g * h) = w g + w h := by
    rw [← hw, ← hw, ← hw]
    have hh := hκ g.1 h.1
    rw [shaOddChar_eq_one_of_mem_UM E l O (le_refl n) g.2, Units.val_one, one_mul] at hh
    exact hh
  have hwkill : (l ^ n : ℕ) • w = 0 := by
    ext g
    exact nsmul_quot_eq_zero (ℓ := l) (M := n) (dvd_refl _) (w g)
  have hwu : ∀ v ∉ S, ∀ g ∈ inertiaGroup U (placeOver v), w g = 0 := by
    intro v hv g hg
    have hv' := v.isPlaceOver_placeOver.isPlaceOver_below (K := E)
    have hbelow : v.below E ∉ placesDividing E l := by
      intro h
      apply hv
      exact v.isPlaceOver_placeOver.valuation_natCast_lt_one_iff.1
        (hv'.valuation_natCast_lt_one_iff.2 h)
    exact congrFun ((mem_selmerModule_iff.1 hz.2).2.1 (toEUM E l n g)
      ⟨v.below E, hbelow, placeOver v, hv', hg⟩) ()
  have hwzero := (H hwlc hwadd hwkill hwu).2 hzdet
  have hker (g : Gal(Ω/E)) (hg : χ g = 1) : z.1 g () = 0 := by
    let u : U := ⟨ofE E g, ofE_mem_GE E g, by
      simp only [SetLike.mem_coe, Subgroup.mem_toSubmonoid, MonoidHom.mem_ker, cycCharMod_ofE]
      exact hg⟩
    have hu : w u = 0 := congrFun hwzero u
    simpa [w, u, toEUM, toE_ofE] using hu
  have hz0 : z = 0 := by
    apply Subtype.ext
    ext g a
    cases a
    let r : R := ⟨χ g, g, rfl⟩
    have hh : χ ((rep r)⁻¹ * g) = 1 := by
      rw [map_mul, map_inv, hrep]
      exact inv_mul_cancel (χ g)
    have h := congrFun ((mem_selmerModule_iff.1 hz.2).1 (rep r) ((rep r)⁻¹ * g)) ()
    rw [mul_inv_cancel_left] at h
    simpa [hzrep r, hker _ hh, tateTwist] using h
  exact sub_eq_zero.mp hz0

/-- Any prescribed minimum depth can be increased so that the local
splitting condition holds for every cocycle simultaneously. -/
theorem exists_uniform_layer_depth (e n b : ℕ) (he : e ≠ 0)
    (S : Finset (FinPlace E)) :
    ∃ M : ℕ, n ≤ M ∧ b ≤ M ∧
      ∀ z ∈ shaOdd l E O e n, ∀ v ∈ S, ∀ (A : ClosurePlace), IsPlaceOver A v →
        ∀ g ∈ decompGroup Gal(Ω/E) A,
          cycCharMod Ω (l ^ M) g = 1 → z g = 0 := by
  classical
  letI : Finite (shaOdd l E O e n) := finite_shaOdd_positive E l O e n he
  letI := Fintype.ofFinite (shaOdd l E O e n)
  choose m hm using fun z : shaOdd l E O e n ↦
    exists_pow_cycloKer_vanish_on_finset E l O S z.2 he
  let M := max (max n b) (Finset.univ.sup m)
  refine ⟨M, (le_max_left n b).trans (le_max_left _ _),
    (le_max_right n b).trans (le_max_left _ _), ?_⟩
  intro z hz v hv A hA g hg hchar
  have hle : m ⟨z, hz⟩ ≤ M :=
    (Finset.le_sup (f := m) (Finset.mem_univ ⟨z, hz⟩)).trans (le_max_right _ _)
  exact (hm ⟨z, hz⟩).2 v hv A hA g hg
    (cycCharMod_eq_one_of_dvd (pow_dvd_pow l hle) hchar)

end RealQuadraticHecke.RelSha
