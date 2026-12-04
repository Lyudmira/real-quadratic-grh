import K.AuxPrimes.AuxSupplyCore
import K.Data.RelDataExist

/-!
# The auxiliary primes of the relative datum (readable §6.3–6.4)

`KParams.auxSupply`: `KParams.AuxSupply` (`K/Data/RelDataExist.lean`) holds for every `P : KParams`.
It is `AuxPrimes.auxSupply_core` for `N₀ = P.N₀`, `d = P.d` (`18480 ∣ N₀ ∣ d + 1`); the proof uses
the Dirichlet explicit formula (1.4) only (`unconditional_dirichlet_explicit_formula`).
-/

namespace RealQuadraticHecke

/-- **The auxiliary primes** (readable §6.3–6.4, (6.1)–(6.10)): every `P : KParams` satisfies
`KParams.AuxSupply`. -/
theorem KParams.auxSupply (P : KParams) : P.AuxSupply := by
  filter_upwards [AuxPrimes.auxSupply_core P.N₀ P.d P.dvd_N₀ P.d_congr.1] with v hv
  intro m hm hmI
  obtain ⟨aux, h1, h2, h3, h4⟩ := hv m hm hmI
  exact ⟨aux, h1, h2, h3, h4⟩

end RealQuadraticHecke