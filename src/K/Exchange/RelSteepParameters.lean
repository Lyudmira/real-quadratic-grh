import New.Exchange.SteepParameters
import K.Trace.RelGoodIdempotent

/-!
# The chosen parameters are steep (port of compact `New/Exchange/SteepParameters.lean`)

For the relative datum `KData`: one ordering of the indices of the node `(0, 0)` makes the signs
and parameter of either grid steep (`IsSteep`) with bound `w₀(τ)` at every place.
-/

namespace RealQuadraticHecke

open Data (entrySign entrySign_eq)

local grind_pattern KData.w_add_gap_le => D.w a σ, D.w b σ

/-- (compact `Data.exists_isSteep`) -/
lemma KData.exists_isSteep {P : KParams} (D : KData P) (z : Bool) :
    ∃ e : D.InitIndex 0 ⊕ Fin (2 * D.ϱ + 2 + z.toNat) ≃ _,
      ∀ τ : D.Φ, IsSteep (D.gridParam z 0 0 0 τ) (D.w 0 τ) e := by
  let ν : D.GridIndex z 0 0 ≃ _ := D.gridNumber z
  use finSumFinEquiv.trans ((finCongr (by grind [n])).trans ν.symm), fun τ ↦ ?_
  have p x : D.gridSigns z 0 0 0 x = entrySign 0 0 (ν x + 1 - D.k) ∧ D.gridParam z 0 0 0 τ x =
    2 * D.rowParameter τ (ν x) + z.toNat := by cases z <;> aesop
  have : D.w D.h τ ≤ 2 * D.w 0 τ := by
    have h2 : D.h ^ 2 ≤ D.w 0 τ := D.nat_le_of_hasLogBound
    simp only [w] at h2 ⊢
    nlinarith
  have g
    y : let L := 2 * D.rowParameter τ (ν y) + z.toNat - 2 * (D.gridParam z 0 0 0 τ).lowestKType y
    let N := D.r + z.toNat; |L| ≤ N ∧
    (ν y + 1 < D.k → L + N = ↑(N + N ⊓ D.k - 1 - 2 * ν y - (N - D.k) % 2)) := by
    simp_rw [two_mul_lowestKType (hasGap_gridParam ..), twoRho, Finset.card_filter,
      reindex_equiv ν.symm, p, ν.apply_symm_apply, entrySign_eq]; generalize (ν y).1 = a
    induction D.r + _ <;> simp [Finset.univ_eq_empty, ↓Fin.sum_univ_castSucc,
      eq_ite_iff] at *; grind (splits:=20) [rowParameter]
  constructor <;> simp [StrictAnti, neg_one_pow_eq_ite] <;> norm_cast <;> grind [rowParameter, Bool,
    entrySign_eq]

end RealQuadraticHecke
