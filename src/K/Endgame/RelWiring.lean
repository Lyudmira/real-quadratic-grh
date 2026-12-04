import K.Endgame.RelOneSided
import K.Packet.CliffordTheory
import Mathlib.GroupTheory.FiniteAbelian.Duality

/-!
# Wiring helper: `G_eff = #G₀`

`Endgame.contradiction_of_noninvariant_zero` normalises the `G₀`-remainder by
`G_eff = 2 · #(A₀ →* ℂˣ)`, while the relative datum (`KParams.RG`, Fact F4) normalises by `#G₀`
(the number of places over a top is `#G₀`). For the abelian index-two subgroup `A₀` they agree:
`#(A₀ →* ℂˣ) = #A₀` (`CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity`) and `#G₀ = 2 #A₀`.
-/

noncomputable section

namespace RealQuadraticHecke

theorem two_mul_card_dual_eq_card {G₀ : Type} [Group G₀] [Fintype G₀] (A₀ : Subgroup G₀)
    (habel : ∀ x y : A₀, x * y = y * x) (s₀ : G₀) (hs₀ : s₀ ∉ A₀)
    (hidx : ∀ g : G₀, g ∈ A₀ ∨ s₀⁻¹ * g ∈ A₀) :
    2 * Fintype.card (A₀ →* ℂˣ) = Fintype.card G₀ := by
  classical
  letI : CommGroup A₀ := { (inferInstance : Group A₀) with mul_comm := habel }
  have hdual : Nat.card (A₀ →* ℂˣ) = Nat.card A₀ := by
    haveI : NeZero ((Monoid.exponent A₀ : ℕ) : ℂ) :=
      ⟨Nat.cast_ne_zero.2 (Monoid.exponent_ne_zero_of_finite)⟩
    exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity A₀ ℂ
  have hindex : A₀.index = 2 := by
    rw [Subgroup.index_eq_two_iff]
    refine ⟨s₀⁻¹, fun b ↦ ?_⟩
    rcases hidx b with h | h
    · refine Or.inr ⟨h, fun h' ↦ hs₀ ?_⟩
      have : (b * s₀⁻¹)⁻¹ * b ∈ A₀ := A₀.mul_mem (A₀.inv_mem h') h
      simpa [mul_assoc] using this
    · by_cases hb : b ∈ A₀
      · exfalso; apply hs₀
        have : b * (s₀⁻¹ * b)⁻¹ ∈ A₀ := A₀.mul_mem hb (A₀.inv_mem h)
        simpa [mul_assoc] using this
      · refine Or.inl ⟨?_, hb⟩
        -- either `b s₀⁻¹ ∈ A₀`, or `s₀⁻¹ b s₀⁻¹ ∈ A₀`, and then `s₀⁻¹ ∈ A₀`
        rcases hidx (b * s₀⁻¹) with h3 | h3
        · exact h3
        · exfalso
          have h5 : (s₀⁻¹ * b)⁻¹ * (s₀⁻¹ * (b * s₀⁻¹)) = s₀⁻¹ := by group
          have h6 : s₀⁻¹ ∈ A₀ := h5 ▸ A₀.mul_mem (A₀.inv_mem h) h3
          exact hs₀ (inv_mem_iff.1 h6)
  have hcard := A₀.card_mul_index
  rw [hindex] at hcard
  rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, hdual, ← hcard]
  ring

end RealQuadraticHecke
