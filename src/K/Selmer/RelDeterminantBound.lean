import New.Selmer.DeterminantBound
import K.Seesaw.RelChars

/-!
# Row types and the local loss (port of the host-dependent part of compact
`New/Selmer/DeterminantBound.lean`)

The host-independent declarations of the compact file (`localChart`, `coeffEmb`, `ZfAt`,
`crysRels`, `blockLoss`, `cmSign`, `complexEmbOf`, `lambdaLoss`, `coeffEmb_surjective`,
`tateTwist_smul`, `IsCompletionGroup.complexEmbOf_eq_iff`, `IsCompletionGroup.index_eq_card_range`,
`sum_complexEmbOf_le`, `norm_gram_det_le_of_operators`) are used by import. This file ports the two
declarations that read the datum:
* `IsRowType` (compact `IsRowType`, `New/Selmer/DeterminantBound.lean:64`): the jumps of a row. The
  weight `w_j` at the place of the embedding `σ` is `D.wΦ j (.mk σ) = D.w j (placeEquiv (.mk σ))`
  (the weights of `KData` are indexed by the place group `Γ = C × G₀`, `K/Seesaw/RelChars.lean`);
* `loss` (compact `loss`, `:78`): the local loss `10⁶ (m/k)(b₁ v_l(g) + λ)` (readable (11.20),
  Fact B.60), with the half-gap `h₂ = ⌈Q¹⁰⁰⌉` of the relative datum.
-/

noncomputable section

namespace RealQuadraticHecke

variable {P : KParams} (D : KData P)

/-- Jumps of a row, `1 ≤ r ≤ D.r`, `t ≤ D.t`: each low (`h₂/2 ≤ |u| ≤ h₂²`) or within `D.t` of
`∓w_j`, one `j ≤ m`; at most `rm/k` per embedding with `|u| ≤ 2h₂²`; at most `r` negative at `σ, σ̄`
together (compact `IsRowType`; the weight at `σ` is that of its place, `D.wΦ j (.mk σ)`). -/
structure IsRowType (r t : ℕ) (J : (D.E →+* ℂ) → Multiset ℤ) where
  rank_mem : r ∈ Set.Icc 1 D.r
  t_le : t ≤ D.t
  low_or_high : ∃ j ≤ D.m, ∀ σ, ∀ u ∈ J σ,
    D.h₂ ≤ 2 * u.natAbs ∧ u.natAbs ≤ D.h₂ ^ 2 ∨ |cmSign σ * u + D.wΦ j (.mk σ)| ≤ D.t
  card_low_le σ : (J σ).countP (·.natAbs ≤ 2 * D.h₂ ^ 2) * D.k ≤ r * D.m
  card_neg_le σ : (J σ).countP (· < 0) + (J (star σ)).countP (· < 0) ≤ r

/-- The local loss at `l`: `10⁶ (m/k)(b₁·v_l(g) + λ)`, `λ = lambdaLoss h₂ b₁ l` (compact `loss`;
readable (11.20)). -/
def loss (l : ℕ) : NNReal :=
  10 ^ 6 * (D.m / D.k * (D.b₁ * padicValNat l D.gProd + lambdaLoss D.h₂ D.b₁ l))

end RealQuadraticHecke
