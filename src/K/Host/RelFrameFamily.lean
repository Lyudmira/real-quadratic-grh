import K.Host.RelFrameScalarAssembly

noncomputable section
open NumberField Finset ComplexConjugate

namespace RealQuadraticHecke.KFixedField

variable {P : KParams} (X : KFixedField P)

section Reserve

variable {S c : ℕ} {aux : Finset ℕ} [NeZero (∏ q ∈ aux, q)]
variable (hA : P.AuxAdmissible aux)

local notation "AA" => ∏ q ∈ aux, q
local notation "nA" => P.nNew S c AA
local notation "H" => X.host (S := S) (c := c) hA

def ReserveProperty (F : Host.FixedRelativeFrames P.d X.L X.K_le X.γ₀ X.M₀)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] (a z : ℕ) : Prop :=
  (∃ (i : F.I) (j : Fin nA), ∀ τ : (H).Φ,
    ‖ιₚ ((H).periodFactor * conj (Φ τ (X.fixedVector hA (F.u i) * X.newRoot hA ^ j.val)))‖ = 1) ∨
  (∃ (i : F.I) (j : cycloIndex nA), ∀ τ : (H).Φ,
    ‖ιₚ ((H).periodFactor * conj (Φ τ (X.fixedVector hA (F.u i) * X.cycloVector hA a z j)))‖ = 1)

end Reserve

/-- Assembly from fixed relative frames and the simultaneous unit reserve property.
The reserve property is an explicit outstanding hypothesis, not an imported axiom. -/
theorem hostFamily_of_fixed (F : Host.FixedRelativeFrames P.d X.L X.K_le X.γ₀ X.M₀)
    (hQ : F.Q = P.Qfr) (hC : F.constant P.N₀ ≤ P.Cfr)
    (hreserve : ∀ (S c : ℕ) (aux : Finset ℕ) (hA : P.AuxAdmissible aux),
      letI : NeZero (∏ q ∈ aux, q) := ⟨(hA.prod_pos P).ne'⟩
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (a z e : ℕ),
        (X.host (S := S) (c := c) hA).cN * star (X.host (S := S) (c := c) hA).cN = a →
        a * z ^ 2 + z + 1 = P.nNew S c (∏ q ∈ aux, q) * e →
        X.ReserveProperty (S := S) (c := c) hA F p a z) :
    P.HostFamily := by
  intro S c aux hA
  letI : NeZero (∏ q ∈ aux, q) := ⟨(hA.prod_pos P).ne'⟩
  refine ⟨X.host hA, X.host_splitCompatible hA, ?_⟩
  constructor
  · intro m R hm p _ _
    obtain ⟨a,z,e,I,hI,v,μ,ha,he,hframe,hμ,hroot,hcyclo⟩ := X.exists_frame_of_fixed hA F hC hm
    refine ⟨I,hI,v,μ,hframe,hμ,?_⟩
    rcases hreserve S c aux hA p a z e ha he with ⟨i,j,h⟩ | ⟨i,j,h⟩
    · obtain ⟨t,ht⟩ := hroot i j
      exact ⟨t,fun τ ↦ by rw [ht]; exact h τ⟩
    · obtain ⟨t,ht⟩ := hcyclo i j
      exact ⟨t,fun τ ↦ by rw [ht]; exact h τ⟩
  · apply X.vacuum_of_fixed hA F hQ
    exact le_trans (by unfold Host.FixedRelativeFrames.constant; omega) hC
  · exact hQ ▸ F.one_lt_Q

end RealQuadraticHecke.KFixedField
