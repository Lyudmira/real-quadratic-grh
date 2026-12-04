import New.Exchange.AlgebraicPartDefs
import K.Trace.RelGoodIdempotent

/-!
# Weights and parameters fit the lift hypotheses; the lift of a pair's character (port of compact
`New/Exchange/AlgebraicPartDefs.lean`)

For the relative datum `KData`: the size of `Y_j`, the Harish-Chandra parameter on `Y_m`
(`isHCParam_Y`, weight `(columnsY, lastEntry m)` read on the places), the signs of `W_j`, the real
types of the auxiliary pairs (`fitsParams_auxPair`), and for a pair `p` the lift ranks, the
denominator bound, the data `lValueData`, the lift `trivialLift` (scale `κ₀^{|n|} (π̄_G per)^{deg}`,
`κ₀ = KHost.vacuumScale` for the frame constants of the parameters) and its normalised value
`intAlgPart`. The host-generic `LValueData` and its lemmas are used as they are.
-/

noncomputable section

seal Finset.univ Finset.sum Finset.prod

open Finset PolyRep Matrix MvPolynomial Space

namespace RealQuadraticHecke

namespace KData

attribute [-grind] KData.m_even

attribute [local grind] KData.auxPair KData.signsW mem_attachFin Fintype.card_subtype
  units_ne_neg_self

variable {P : KParams} (D : KData P)

lemma card_Y_le {j : ℕ} (hj : j ≤ D.m) : Fintype.card (D.Y j) ≤ D.n D.m := by
  simp [n]; grw [hj]; grind

/-- At each place the doubled parameter on `Y_m` has distinct entries, twice the Harish-Chandra
parameter of the weight (compact `Data.isHCParam_Y`). -/
lemma isHCParam_Y : IsHCParam D.columnsYΦ (D.lastEntryΦ D.m) (D.paramY D.m) :=
  have ⟨k, _⟩ := Nat.exists_eq_add_one.2 D.k_pos
  have hL {T} x := ((@finProdFinEquiv D.m T x).natAdd k).2
  by refine fun τ ↦ ⟨(hasGap_gridParam ..).1,
    (?_ : _ = Fintype.card (D.Y _)) ▸ ((@gridBlockEquiv _ _ D false 0).forall_congr' fun _ ↦
    exists_congr fun _ ↦ and_congr_right (hcParameter_eq_of_steps τ (fun p ↦ 2 * (D.rowParameter
    τ (p ⊓ k) - p.sub k) - (D.h - D.t.succ) * (2 * ((p - k) / D.t.succ) + (p - k) % D.t.succ ⊓ 1 :))
    (fun p ↦ dite (p < k) ?_ ?_) (hL (⟨_, D.m_eq_two_mul_varrho_add_two.ge⟩, ⊤)) ?_
    _ · |>.congr_right)).mpr fun | .inl (.inl ⟨y, _⟩) => if _ : y ≤
    k then ⟨y, ?_⟩ else ⟨_, hL (⟨y - k, ?_⟩, 0), ?_⟩ | .inr (a, b) => ⟨_, hL (a,
    b.succ), ?_⟩⟩ <;> simp_intro .. [*, tsub_eq_zero_of_le, le_of_lt, columnsY, columnsYΦ, κ, κΦ,
    keptColumns, Nat.succ_div, Nat.succ_sub, rowParameter, reducedHalfGap, w, hcParameter,
    lastEntry, lastEntryΦ, n, Nat.add_mul_div_left, paramY, m_eq_two_mul_varrho_add_two,
    gridParam, Nat.dvd_iff_mod_eq_zero, Nat.mod_eq_of_lt, Nat.div_eq_of_lt] <;>
    grind [sum_eq_zero, diagramWeight_apply]

lemma card_V : Fintype.card (D.RowIndex ⊕ Fin D.t) = D.r + D.t := by simp [↓card_rowIndex]

lemma card_filter_basisNumber {q : D.RowIndex → Prop} [DecidablePred q] (a b : ℕ)
    (hq : ∀ x, q x ↔ ↑(D.basisNumber x) ∈ Ico a b) (h : b ≤ D.r) :
    #{x | q x} = b - a := by
  rw [← Nat.card_Ico a b, card_equiv D.basisNumber _, card_attachFin] <;> grind

lemma varsigma_strictAnti (τ : D.Φ) :
    StrictAnti (D.rowParameter τ) := by grind [strictAnti_nat_of_succ_lt, rowParameter]

lemma paramW_lt_iff (τ : D.Φ) {a b} : D.paramW τ a < D.paramW τ b ↔
    D.basisNumber b < D.basisNumber a := by simp [paramW, (varsigma_strictAnti ..).lt_iff_gt]

/-- For `1 ≤ j ≤ m`, exactly `m − j` basis indices of `W_j` have sign `−1` (compact
`Data.card_neg_signsW`). -/
lemma card_neg_signsW (j : D.LiftIndex) : negCount (D.signsW j) =
    D.m - j := by grind [negCount, D.card_filter_basisNumber (D.posRank j) D.r]

/-- The real types of the auxiliary pairs match (compact `Data.fitsParams_auxPair`). -/
lemma fitsParams_auxPair (ϑ : D.TameChar) (j : D.LiftIndex) :
    (D.auxPair ϑ j).FitsParams D.paramW := by
  have := D.card_V; let a := D.posRank j; let u p := ite (p < a) 0 D.t
  have L τ x : (D.auxPair ϑ j).paramV τ x = _ := hcParameter_eq_of_steps τ (fun p ↦
    D.r + 2 * ite (u p ≤ p - a) (D.rowParameter τ (p - u p) + D.w j τ - a) (D.t / 2 - p))
    (fun p ↦ by clear x; grind [D.varsigma_strictAnti τ (p - u p).lt_add_one]) (q :=
    a) (by grind) (by rw [hcParameter, diagramWeight_apply, sum_subset_zero_on_sdiff,
    sum_Ico_reflect ((D.auxPair ϑ j).colsMinus τ) 1 this.le.step] <;> grind) _ (by lia)
  have hrt : 500 * ((Fintype.card D.RowIndex : ℝ) + (Fintype.card (D.RowIndex ⊕ Fin D.t) : ℝ)) ^ 3
      ≤ D.h := by
    rw [this, card_rowIndex]; push_cast; exact D.le_of_hasLogBound
  refine ⟨fun τ ↦ ⟨(AuxPair.isHCParam_paramV _).hasGap .., (hasGap_paramW ..).neg.mono
    (by exact_mod_cast hrt), ?_, fun c ↦ .inl ⟨(Fintype.equivFin _).symm ⟨D.basisNumber c + u
    (D.basisNumber c), ?_⟩, ?_⟩⟩, by intros; dsimp [auxPair, signsW]; split <;> simp [paramW_lt_iff,
    tsub_tsub] <;> rw [card_filter_basisNumber] <;>
    first | rw [tsub_zero] | grind, ?_, ?_⟩ <;> simp [↓L, auxPair, ↓card_rowIndex, pairSign,
    IsMatchedPair, reindex_equiv D.basisNumber.symm, Fin.exists_iff, paramW, signsW, wΦ,
    apply_ite] <;> grind [D.card_filter_basisNumber 0 a, card_neg_signsW]

namespace Pair

variable {D} (p : D.Pair)

/-- The index set `n` has `2z` elements and `z ≥ 2` (compact `Data.Pair.HasLiftRank`). -/
abbrev HasLiftRank (n : Type) [Fintype.{0} n] := Fintype.card n = 2 * p.z ∧ 2 ≤ p.z

/-- `c(τ) = z` everywhere (compact `Data.Pair.IsFlat`). -/
abbrev IsFlat (n : Type) [Fintype n] := (∀ τ, p.c τ = p.z) ∧ p.HasLiftRank n

/-- `g^{4fz} (gd)^{deg}`, `deg = ∑_τ (c_τ − z)` (compact `Data.Pair.denomBound`). -/
def denomBound := D.gProd ^ (2 * D.f * (2 * p.z)) * (D.gProd * P.d) ^ ∑ τ, (p.c τ - p.z)

variable {p} {n : Type} [Fintype n] (H : p.HasLiftRank n) (ϑ : D.TameChar)

/-- The data `LValueData` of the pair twisted by `ϑ` (compact `Data.Pair.lValueData`). -/
abbrev lValueData := (⟨D.levelPlaces ϑ, (p.c · - p.z), _,
  _, by simpa [H, le_c] using p.hasWeight.mul ϑ.hasWeight, by lia, by
    simp_all [levelPlaces, ϑ.5, ψ_eq_one, range_chosen]⟩ : LValueData _ n)

/-- The lift `Ξ_ϑ` of the trivial character at scale `κ₀^{|n|} (π̄_G per)^{deg}` (compact
`Data.Pair.trivialLift`). -/
def trivialLift := (D.host.vacuumScale P.Cfr P.Qfr ^ Fintype.card n *
  (star ↑D.piG * D.host.jetScale) ^ ∑ τ, (p.c τ - p.z)) • (lValueData H ϑ).trivialLift

/-- The normalised value `Mk den² ‖Ξ_ϑ‖² / Nm(Q)^{|n|−1}` (compact `Data.Pair.intAlgPart`). -/
def intAlgPart : ℂ := ↑(D.chosenGroupOrder * p.denomBound ^ 2) * ‖trivialLift H
  ϑ‖ ^ 2 / ϑ.levelNorm ^ (Fintype.card n - 1)

end Pair

end KData

end RealQuadraticHecke
