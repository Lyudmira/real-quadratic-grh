import K.Selmer.RelShaCocycle
import K.Selmer.RelShaClassGroup
import K.Selmer.RelShaClassNumber

/-! The dyadic losses from the restriction of an odd cocycle and the
integral minus quotient must be bounded on the original field, not by the
class number of the varying cyclotomic layer. The primitive fourth root
makes every four-torsion twisted cocycle an ordinary additive character. -/

noncomputable section
open NumberField IsDiscreteValuationRing
open scoped Matrix.Module

namespace RealQuadraticHecke.RelSha

variable (E : Type) [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]

theorem exists_primitive_four (h5040 : ∃ ζ : E, IsPrimitiveRoot ζ 5040) :
    ∃ i : E, IsPrimitiveRoot i 4 := by
  obtain ⟨ζ, hζ⟩ := h5040
  refine ⟨ζ ^ 1260, ?_⟩
  simpa using (hζ.pow_of_dvd (p := 1260)
    (by decide) (by decide))

theorem cycCharMod_four_eq_one (h4 : ∃ i : E, IsPrimitiveRoot i 4)
    (g : Gal(Ω/E)) : cycCharMod Ω 4 g = 1 := by
  obtain ⟨i, hi⟩ := h4
  apply Units.ext
  have h := cycCharMod_eq_of_isPrimitiveRoot (g := g) (a := 1)
    (hi.map_of_injective (algebraMap E Ω).injective)
    (show g • algebraMap E Ω i = (algebraMap E Ω i) ^ 1 by
      rw [pow_one]
      exact g.commutes i)
  simpa using h

variable (O : Type) [CommRing O] [PadicIntegerRing O 2]

theorem cycInv_four_dvd_sub_one (h4 : ∃ i : E, IsPrimitiveRoot i 4)
    (g : Gal(Ω/E)) : (4 : O) ∣ cycInv 2 E O g - 1 := by
  have h : (2 : ℤ_[2]) ^ 2 ∣ (cycChar Ω 2 g).1 - 1 :=
    (pow_dvd_cycChar_sub_iff (q := 1) 2).2 (by
      simpa using congrArg Units.val (cycCharMod_four_eq_one E h4 g))
  let u : Oˣ := cycCharIn (Γ := Gal(Ω/E)) O Ω 2 g
  have hu : (4 : O) ∣ (u : O) - 1 := by
    simpa [u, cycCharIn, map_pow, map_ofNat, map_sub, map_one, show (2 : O) ^ 2 = 4 by ring] using
      (map_dvd (algebraMap ℤ_[2] O) h)
  have hi : cycInv 2 E O g = (↑(u⁻¹) : O) := rfl
  rw [hi, show (↑(u⁻¹) : O) - 1 = -((u : O) - 1) * (↑(u⁻¹) : O) by
    have hm : (u : O) * (↑(u⁻¹) : O) = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    linear_combination hm]
  exact dvd_mul_of_dvd_left (dvd_neg.mpr hu) _

theorem four_dvd_cycInv_pow_sub_one (h4 : ∃ i : E, IsPrimitiveRoot i 4)
    (g : Gal(Ω/E)) (e : ℕ) : (4 : O) ∣ cycInv 2 E O g ^ e - 1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, show cycInv 2 E O g ^ e * cycInv 2 E O g - 1 =
      (cycInv 2 E O g ^ e - 1) * cycInv 2 E O g + (cycInv 2 E O g - 1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left ih _) (cycInv_four_dvd_sub_one E O h4 g)

/-- The coefficient twist is trivial on the four-torsion in the raw
positive-weight module. -/
theorem shaOdd_four_torsion_additive (h4 : ∃ i : E, IsPrimitiveRoot i 4)
    {e n : ℕ} {z : Gal(Ω/E) → Unit → QuotSpan (2 ^ n : O)}
    (hz : z ∈ shaOdd 2 E O e n) (hk : (4 : ℕ) • z = 0) :
    ∀ g h, z (g * h) = z g + z h := by
  intro g h
  have hkill : (4 : O) • z h () = 0 := by
    rw [show (4 : O) = ((4 : ℕ) : O) by norm_num, Nat.cast_smul_eq_nsmul]
    exact congrFun (congrFun hk h) ()
  obtain ⟨b, hb⟩ := four_dvd_cycInv_pow_sub_one E O h4 g e
  have hs : (cycInv 2 E O g ^ e - 1) • z h () = 0 := by
    rw [hb, mul_comm, mul_smul, hkill, smul_zero]
  have hact : cycInv 2 E O g ^ e • z h () = z h () := by
    rw [sub_smul, one_smul, sub_eq_zero] at hs
    exact hs
  have hc := congrFun ((mem_selmerModule_iff.1 hz.2).1 g h) ()
  ext i
  cases i
  simpa [tateTwist, hact] using hc

/-- The bound for any four-torsion submodule of the original dyadic raw
Selmer module. This applies to the kernel of the composite restriction
and minus-quotient map, even when the layer depends on the weight and depth. -/
theorem length_shaOdd_four_torsion_le (h4 : ∃ i : E, IsPrimitiveRoot i 4)
    (e n : ℕ) (Z : Submodule O (Gal(Ω/E) → Unit → QuotSpan (2 ^ n : O)))
    (hZ : Z ≤ shaOdd 2 E O e n) (hkill : ∀ z ∈ Z, (4 : ℕ) • z = 0) :
    Module.length O Z ≤ addVal O ((classNumber E *
      (idelesPowAt (placesDividing E 2) 4).index : ℕ) : O) := by
  classical
  letI : NeZero (4 : ℕ) := ⟨by decide⟩
  have hi := index_pow_at_places_le (K := E) 4 (placesDividing E 2)
  obtain ⟨ι, hι, p, m, _, hd, H⟩ := exists_detecting_points_hom Gal(Ω/E)
    (placesDividing E 2) 4 hi.1
  letI := hι
  have hdet (z) (hz : z ∈ Z) := H
    (B := Unit → QuotSpan (2 ^ n : O))
    ((mem_selmerModule_iff.1 (hZ hz).2).2.2.2)
    (shaOdd_four_torsion_additive E O h4 (hZ hz) (hkill z hz))
    (hkill z hz)
    (fun v hv g hg ↦ (mem_selmerModule_iff.1 (hZ hz).2).2.1 g
      ⟨v, hv, placeOver v, v.isPlaceOver_placeOver, hg⟩)
  exact (length_le_of_detecting_points (.funUnique ..)
    (fun z hz ↦ (hdet z hz).1) (fun z hz ↦ (hdet z hz).2)).trans
    (addVal_le_iff_dvd.2 hd.natCast)

end RealQuadraticHecke.RelSha
