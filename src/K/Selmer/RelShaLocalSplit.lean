import K.Selmer.RelShaEquivariant

/-! A local algebraic observation used when enlarging the set of split
places. An unramified twisted cocycle is killed on the cyclotomic kernel
provided the Frobenius multiplier is not a root of unity in the base DVR.
The finite precision estimate below avoids division in the residue ring. -/

noncomputable section
open IsDiscreteValuationRing

namespace RealQuadraticHecke.RelSha

section Algebra

variable {G O : Type} [Group G] [CommRing O] [DVR O]
  {a : O} (χ : G →* Oˣ) (z : G → QuotSpan a)
  (hz : ∀ g h, z (g * h) = z g + Ideal.Quotient.mk _ (χ g : O) * z h)

include hz

lemma cocycle_pow_mul_sub_one (g : G) (m : ℕ) :
    (Ideal.Quotient.mk (Ideal.span {a}) (χ g : O) - 1) * z (g ^ m) =
      (Ideal.Quotient.mk (Ideal.span {a}) ((χ g : O) ^ m) - 1) * z g := by
  have hzero : z 1 = 0 := by
    have h := hz 1 1
    simp only [one_mul, map_one, Units.val_one, one_mul] at h
    exact add_left_cancel (show z 1 + z 1 = z 1 + 0 by simpa using h.symm)
  induction m with
  | zero => simp [hzero]
  | succ m ih =>
    rw [pow_succ g m, hz]
    simp only [map_pow, Units.val_pow_eq_pow_val] at ih ⊢
    simp only [pow_succ, map_mul]
    linear_combination ih

/-- If the coefficient of the cocycle at a Frobenius power is congruent
to 1 modulo `a*(χ(g)-1)`, its cocycle value vanishes modulo `a`. -/
lemma cocycle_pow_eq_zero_of_dvd (g : G) (m : ℕ) (hχ : (χ g : O) ≠ 1)
    (h : a * ((χ g : O) - 1) ∣ (χ g : O) ^ m - 1) : z (g ^ m) = 0 := by
  -- The previous identity alone does not allow cancellation modulo a.
  -- Use the geometric sum identity in O before reducing.
  let u : O := χ g
  let s : ℕ → O := fun k ↦ ∑ i ∈ Finset.range k, u ^ i
  have hgeom : ∀ k, s k * (u - 1) = u ^ k - 1 := by
    intro k
    exact geom_sum_mul u k
  have hzero : z 1 = 0 := by
    have h' := hz 1 1
    simp only [one_mul, map_one, Units.val_one, one_mul] at h'
    exact add_left_cancel (show z 1 + z 1 = z 1 + 0 by simpa using h'.symm)
  have hp : ∀ k, z (g ^ k) = Ideal.Quotient.mk (Ideal.span {a}) (s k) * z g := by
    intro k
    induction k with
    | zero => simp [s, hzero]
    | succ k ih =>
      rw [pow_succ g k, hz, ih, map_pow, Units.val_pow_eq_pow_val]
      simp only [s, Finset.sum_range_succ, map_add, u]
      ring
  obtain ⟨b, hb⟩ := h
  have hcancel : s m = a * b := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hχ)
    calc
      s m * (u - 1) = u ^ m - 1 := hgeom m
      _ = a * (u - 1) * b := hb
      _ = (a * b) * (u - 1) := by ring
  rw [hp, hcancel, map_mul]
  have ha : Ideal.Quotient.mk (Ideal.span {a}) a = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self a)
  rw [ha, zero_mul, zero_mul]

end Algebra

section Arithmetic

open NumberField Subgroup

variable (E : Type) [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]
  (l : ℕ) [ThePrime l] (O : Type) [CommRing O] [PadicIntegerRing O l]
  {e n : ℕ}

/-- At a finite place away from `l`, a positive-weight unramified raw
cocycle vanishes on a sufficiently deep finite cyclotomic kernel inside
the decomposition group. The depth is allowed to depend on the place
and the coefficient depth, but not on the cocycle. -/
theorem exists_pow_cycloKer_vanish_on_decomp_away
    (v : FinPlace E) (A : ClosurePlace) (hv : IsPlaceOver A v)
    (hl : v ∉ placesDividing E l) (he : e ≠ 0) :
    ∃ M : ℕ, ∀ {z : Gal(Ω/E) → Unit → QuotSpan (l ^ n : O)},
      z ∈ shaOdd l E O e n → ∀ g ∈ decompGroup Gal(Ω/E) A,
      cycCharMod Ω (l ^ M) g = 1 → z g = 0 := by
  classical
  have hA : A l = 1 := hv.valuation_natCast_eq_one_iff.2 hl
  obtain ⟨φ, hφ⟩ := hv.exists_isFrob Gal(Ω/E)
  let ψ : Gal(Ω/E) →* ℤ_[l]ˣ := (cycChar Ω l)⁻¹ ^ e
  let χ : Gal(Ω/E) →* Oˣ := (Units.map (algebraMap ℤ_[l] O).toMonoidHom).comp ψ
  have hχ (g : Gal(Ω/E)) : (χ g : O) = cycInv l E O g ^ e := by
    simp [χ, ψ, cycInv, cycCharIn, Units.val_pow_eq_pow_val]
  have hψφ : (ψ φ : ℤ_[l]) ≠ 1 := by
    intro h
    have h' : (cycChar Ω l φ) ^ e = 1 := by
      simpa [ψ, inv_pow] using (Units.ext h : ψ φ = 1)
    have hq : (v.q : ℤ_[l]) ^ e = 1 := by
      simpa [Units.val_pow_eq_pow_val, hφ.cycChar_eq l hA] using
        congrArg Units.val h'
    have hq' : v.q ^ e = 1 := by exact_mod_cast hq
    exact (Nat.one_lt_pow he v.one_lt_q).ne' hq'
  obtain ⟨d, hd⟩ := associated_pow_irreducible (sub_ne_zero.mpr hψφ)
    (PadicInt.irreducible_p (p := l))
  let M := n + d
  refine ⟨M, fun {z} hz g hg hmg ↦ ?_⟩
  let w : Gal(Ω/E) → QuotSpan (l ^ n : O) := fun g ↦ z g ()
  have hw : IsLocallyConstant w := ((mem_selmerModule_iff.1 hz.2).2.2.2).comp (fun x ↦ x ())
  have hwc : ∀ g h, w (g * h) = w g + Ideal.Quotient.mk _ (χ g : O) * w h := by
    intro g h
    rw [hχ]
    simpa [w, tateTwist, Algebra.smul_def] using
      congrFun ((mem_selmerModule_iff.1 hz.2).1 g h) ()
  have hwi (i : Gal(Ω/E)) (hi : i ∈ inertiaGroup Gal(Ω/E) A) : w i = 0 :=
    congrFun ((mem_selmerModule_iff.1 hz.2).2.1 i ⟨v, hl, A, hv, hi⟩) ()
  have hχφ : (χ φ : O) ≠ 1 := by
    change algebraMap ℤ_[l] O (ψ φ : ℤ_[l]) ≠ 1
    rw [← map_one (algebraMap ℤ_[l] O)]
    exact fun h ↦ hψφ (FaithfulSMul.algebraMap_injective _ _ h)
  have hpow (m : ℕ) (hm : cycCharMod Ω (l ^ M) (φ ^ m) = 1) : w (φ ^ m) = 0 := by
    have hr : Units.map (PadicInt.toZModPow M).toMonoidHom (cycChar Ω l (φ ^ m)) = 1 := by
      simpa only [cycCharMod_prime_pow_eq, MonoidHom.comp_apply] using hm
    have hr' : Units.map (PadicInt.toZModPow M).toMonoidHom (ψ (φ ^ m)) = 1 := by
      change Units.map (PadicInt.toZModPow M).toMonoidHom
        ((cycChar Ω l (φ ^ m))⁻¹ ^ e) = 1
      rw [map_pow, map_inv, hr, inv_one, one_pow]
    have hdiv : (l : ℤ_[l]) ^ M ∣ (ψ φ : ℤ_[l]) ^ m - 1 := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
        ← Units.val_pow_eq_pow_val, ← map_pow ψ, map_sub, map_one]
      exact sub_eq_zero.mpr (congrArg Units.val hr')
    have hdiv' : (l : ℤ_[l]) ^ n * ((ψ φ : ℤ_[l]) - 1) ∣ (ψ φ : ℤ_[l]) ^ m - 1 :=
      (show (l : ℤ_[l]) ^ n * ((ψ φ : ℤ_[l]) - 1) ∣ (l : ℤ_[l]) ^ M by
        dsimp only [M]
        rw [pow_add]
        exact mul_dvd_mul_left _ hd.dvd).trans hdiv
    apply cocycle_pow_eq_zero_of_dvd χ w hwc φ m hχφ
    simpa [χ] using map_dvd (algebraMap ℤ_[l] O) hdiv'
  let D := decompGroup Gal(Ω/E) A
  have hclosed : IsClosed {u : D | cycCharMod Ω (l ^ M) u.1 = 1 → w u.1 = 0} := by
    apply isClosed_imp
    · exact (isOpen_ker_cycCharMod (Γ := Gal(Ω/E)) (K := E) (N := l ^ M)).out.preimage continuous_subtype_val
    · exact (hw.isClosed_fiber 0).preimage continuous_subtype_val
  have hvan : ∀ u : D, cycCharMod Ω (l ^ M) u.1 = 1 → w u.1 = 0 := by
    apply isClosed_property (@(hv.decompGroup_spec Gal(Ω/E)).1.frobenius_spec.2.1 ⟨φ, hφ.1⟩
      (by simpa [hv.decompGroup_spec Gal(Ω/E)])) hclosed
    rintro ⟨m, i⟩ hm
    have hi : i.1.1 ∈ inertiaGroup Gal(Ω/E) A := i.2
    have hmi : cycCharMod Ω (l ^ M) i.1.1 = 1 :=
      cycCharMod_of_mem_inertiaGroup hi (by simpa [map_pow, hA])
    change cycCharMod Ω (l ^ M) (φ ^ m * i.1.1) = 1 at hm
    rw [map_mul, hmi, mul_one] at hm
    change w (φ ^ m * i.1.1) = 0
    rw [hwc, hwi _ hi, mul_zero, add_zero, hpow _ hm]
  ext u
  cases u
  exact hvan ⟨g, hg⟩ hmg

end Arithmetic

end RealQuadraticHecke.RelSha
