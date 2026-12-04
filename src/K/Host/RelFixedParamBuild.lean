import K.Host.RelFixedParams
import K.Endgame.RelOneSided

/-! Assembly of the parameters once the principalized fixed quotient is available. -/

noncomputable section

open NumberField

namespace RealQuadraticHecke.Host

/-- Build the parameters with the actual Galois group and arithmetic Frobenius of a
fixed totally complex field, from its primitive root and central conjugation. -/
def fixedParamsOfField (M : Type) [Field M] [NumberField M] [IsGalois ℚ M]
    [IsTotallyComplex M] (S₀ : Finset ℕ) (κ : ℝ) {N₀ q r d Npr : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hqodd : Odd q) (hrodd : Odd r) (hqr : q ≠ r)
    (hN₀ : 18480 ∣ N₀) (hqN : q ∣ N₀) (hrN : r ∣ N₀)
    (hNd : N₀ ∣ 2 * (d + 1) ∧ ¬N₀ ∣ d + 1) (hcop : N₀.Coprime d)
    (hd : d.Prime) (hd8 : d % 8 = 7) (hd64 : 64 < d)
    (hS₀ : ∀ p ∈ S₀, p ≠ d ∧ @legendreSym d ⟨hd⟩ (p : ℤ) = 1)
    (Crd : ℝ) (hCrd : 1 ≤ Crd) (Cfr Qfr : ℕ)
    (hNpr : N₀ = Npr * q * r) (hNq : Npr.Coprime q) (hNr : Npr.Coprime r)
    (h5040 : 5040 ∣ Npr) (ζ : 𝓞 M) (hζ : IsPrimitiveRoot ζ Npr)
    (c : M ≃ₐ[ℚ] M) (hc : c * c = 1 ∧ c ≠ 1 ∧ ∀ g : M ≃ₐ[ℚ] M, c * g = g * c)
    (hcζ : (c • ζ) * ζ = 1) : KParams := by
  classical
  have hn : Npr ∣ N₀ := ⟨q * r, by rw [hNpr]; ring⟩
  have hdn : ¬d ∣ Npr := fun h ↦ hd.not_dvd_one (hcop.gcd_eq_one ▸
    Nat.dvd_gcd (h.trans hn) dvd_rfl)
  have h16 : 16 ∣ Npr := (by decide : 16 ∣ 5040).trans h5040
  have hdodd : Odd d := ⟨d / 2, by omega⟩
  have hcongr : Npr ∣ 2 * (d + 1) ∧ ¬Npr ∣ d + 1 :=
    fixed_congr hqodd hrodd hNq hNr (hNpr ▸ hNd)
  exact KData.KParams.ofData S₀ (ClassField.frobRat M) κ hq hr hqodd hrodd hqr hN₀
    hqN hrN hNd hcop hd hd8 hd64 hS₀ Crd hCrd Cfr Qfr hNpr hNq hNr h5040 c hc
    (fixed_frob_pow_ne M hd hdn h16 hdodd hcongr ζ hζ c hcζ) (fixed_frob_supply M)

end RealQuadraticHecke.Host
