import K.Host.RelFrameTensor

noncomputable section
open NumberField Finset ComplexConjugate

namespace RealQuadraticHecke.KFixedField

variable {P : KParams} (X : KFixedField P)
variable {S c : ℕ} {aux : Finset ℕ} [NeZero (∏ q ∈ aux, q)]
variable (hA : P.AuxAdmissible aux)

local notation "AA" => ∏ q ∈ aux, q
local notation "nA" => P.nNew S c AA
local notation "H" => X.host (S := S) (c := c) hA

/-- The fixed frame tensored with the root powers, with each vector repeated
`Q Npr² n` times, supplies the vacuum. -/
lemma vacuum_of_fixed (F : Host.FixedRelativeFrames P.d X.L X.K_le X.γ₀ X.M₀)
    (hQ : F.Q = P.Qfr) (hC : F.sizeBound ≤ P.Cfr) :
    ∃ (I : Type) (_ : Fintype I) (w : I → (H).E),
      IsTightFrame w 1 ((P.Qfr * P.Ns S c AA) ^ 2) ∧
      Fintype.card I ≤ P.Cfr * P.Ns S c AA ^ 2 ∧
      ∀ i (τ : (H).Φ), ‖Φ τ (w i)‖ ≤ P.Cfr := by
  classical
  let w : F.I × Fin nA → (H).E := fun ij ↦ X.fixedVector hA (F.u ij.1) * X.newRoot hA ^ ij.2.val
  let k := F.Q * P.Npr ^ 2 * nA
  have hw : IsTightFrame w 1 (F.Q * nA) :=
    X.tensor_root_frame hA F.u F.Q F.clearPower F.integral_u F.clear_u F.gram_u
  have hscale : IsTightFrame w (fun _ ↦ k) (k * (F.Q * nA)) := by
    simpa only [Pi.one_apply, mul_one] using isTightFrame_scale hw k
  have hrep := hscale.repeat_vectors
  refine ⟨Σ _i : F.I × Fin nA, Fin k, inferInstance, fun i ↦ w i.1, ?_, ?_, ?_⟩
  · have he : k * (F.Q * nA) = (P.Qfr * P.Ns S c AA) ^ 2 := by
      rw [P.Ns_eq, ← hQ]; dsimp [k]; ring
    rw [← he]
    exact hrep
  · simp only [Fintype.card_sigma, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, nsmul_eq_mul]
    rw [P.Ns_eq]
    calc
      _ = (F.Q * Fintype.card F.I) * (P.Npr * nA) ^ 2 := by dsimp [k]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (F.card_le.trans hC)
  · intro i τ
    change ‖Φ τ (X.fixedVector hA (F.u i.1.1) * X.newRoot hA ^ i.1.2.val)‖ ≤ _
    rw [map_mul, norm_mul, X.norm_newRoot_pow hA, mul_one]
    exact (F.norm_le i.1.1 (X.fixedKey hA τ)).trans (by exact_mod_cast hC)

end RealQuadraticHecke.KFixedField
