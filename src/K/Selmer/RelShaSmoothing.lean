import K.Selmer.RelShaRayClassGroup
import K.Selmer.RelShaAlg

/-! Two smoothing places of distinct residue characteristic kill all
torsion in the group of field elements congruent to one at both. -/

noncomputable section
open NumberField

namespace RealQuadraticHecke.RelSha

variable (L : Type) [Field L] [NumberField L]

theorem fieldOneAt_torsion_eq_one (T : Set (FinPlace L))
    (v₁ v₂ : FinPlace L) (hv₁ : v₁ ∈ T) (hv₂ : v₂ ∈ T)
    {r₁ r₂ : ℕ} (hr : r₁ ≠ r₂) (hp₁ : r₁.Prime) (hp₂ : r₂.Prime)
    (h₁ : (r₁ : 𝓞 L) ∈ v₁.asIdeal) (h₂ : (r₂ : 𝓞 L) ∈ v₂.asIdeal)
    (x : fieldOneAt L T) (hx : IsOfFinOrder x) : x = 1 := by
  let u : Lˣ := x.1
  have hu : IsOfFinOrder u := by
    obtain ⟨m, hm, he⟩ := isOfFinOrder_iff_pow_eq_one.1 hx
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm,
      congrArg Subtype.val he⟩
  have hpow : u ^ orderOf u = 1 := pow_orderOf_eq_one u
  have hint : IsIntegral ℤ (u : L) := IsIntegral.of_pow hu.orderOf_pos
    (by rw [← Units.val_pow_eq_pow_val, hpow, Units.val_one]; exact isIntegral_one)
  have hinv : IsIntegral ℤ ((u⁻¹ : Lˣ) : L) := IsIntegral.of_pow hu.orderOf_pos
    (by rw [← Units.val_pow_eq_pow_val, inv_pow, hpow, inv_one, Units.val_one]
        exact isIntegral_one)
  let y : (𝓞 L)ˣ :=
    ⟨⟨u, hint⟩, ⟨↑u⁻¹, hinv⟩, by ext; exact u.val_inv,
      by ext; exact u.inv_val⟩
  have hy : Units.map (algebraMap (𝓞 L) L).toMonoidHom y = u := rfl
  have hyfin : IsOfFinOrder y := by
    apply isOfFinOrder_iff_pow_eq_one.2
    refine ⟨orderOf u, hu.orderOf_pos, ?_⟩
    apply Units.map_injective (IsFractionRing.injective (𝓞 L) L)
    rw [map_pow, hy, hpow, map_one]
  have hc : ∀ v ∈ T, (y : 𝓞 L) - 1 ∈ v.asIdeal := by
    intro v hv
    have h := (mem_idelesOneAt L).1 x.2 v hv
    rw [← v.intValuation_lt_one_iff_mem, ← v_algebraMap_eq_intValuation]
    change Valued.v (algebraMap L (LocField v) ((u : L) - 1)) < 1
    rw [map_sub, map_one]
    exact h
  have hyone := torsion_unit_eq_one y hyfin v₁.asIdeal v₂.asIdeal
    hr hp₁ hp₂ h₁ h₂ (hc v₁ hv₁) (hc v₂ hv₂)
  apply Subtype.ext
  change u = 1
  rw [← hy, hyone, map_one]

end RealQuadraticHecke.RelSha
