import New.Columns.ColumnDefs
import K.Curve.RelLiveSum

/-!
# Primes above the level, column levels, columns and branching (port of compact
`New/Columns/ColumnDefs.lean`)

For the relative datum `KData`: the primes `w ∣ π_N` (`piPlaces`, `π_N π̄_N = N`), a split level
since `N` splits completely in the host (`KData.N_split`; compact: `N ≡ 1 mod N₁ d`); the levels on
the spaces `X_j`; the columns; branching and restriction from `X_m` to `Y_m`.

Weights on the infinite places. The column counts `κ`, the determinant exponents `lastEntry` and
the weights `columnsY` of the relative datum are functions on the place group `Γ = C × G₀`
(`K/Curve/RelLiveSum.lean`); the algebraic forms need them on the infinite places of the host,
through `placeEquiv : InfinitePlace E ≃* Γ`: `κΦ`, `lastEntryΦ`, `columnsYΦ`.
-/

noncomputable section

open Matrix Finset Subgroup Ideal Fintype NumberField

namespace RealQuadraticHecke

namespace KData

variable {P : KParams} (D : KData P) (j : ℕ) {w : FinPlace D.E}

/-- The infinite places of the host are read in the place group `Γ` through `placeEquiv`: a place
`τ` used where an element of `Γ` is expected stands for `placeEquiv τ` (so `D.w j τ` is
`D.w j (placeEquiv τ)`, as in compact, where the places themselves form the group). -/
noncomputable instance instCoeΦΓ : CoeOut D.Φ D.Γ := ⟨D.placeEquiv⟩

/-- The column counts read on the infinite places: `κΦ τ h = κ (placeEquiv τ) h`. -/
def κΦ (τ : D.Φ) (h : ℕ) : ℕ := D.κ (D.placeEquiv τ) h

/-- The determinant exponents read on the infinite places. -/
def lastEntryΦ (j : ℕ) (τ : D.Φ) : ℤ := D.lastEntry j (D.placeEquiv τ)

/-- The weight on `Y_m` read on the infinite places. -/
def columnsYΦ (τ : D.Φ) (h : ℕ) : ℕ := D.columnsY (D.placeEquiv τ) h

attribute [local grind] κ keptColumns lastEntry n reducedHalfGap κΦ lastEntryΦ columnsYΦ columnsY

@[simp] lemma piN_ne_zero : D.piN ≠ 0 := fun h ↦ by
  have h1 := D.piN_mul_star
  rw [h, zero_mul] at h1
  exact (Nat.cast_ne_zero.2 D.N_prime.ne_zero) h1.symm

/-- The finite set of primes `w` of the host dividing `π_N`, `π_N π̄_N = N` (compact
`Data.piPlaces`). -/
def piPlaces : Finset (FinPlace D.E) :=
  (finite_factors (span_singleton_eq_bot.ne.2 D.piN_ne_zero)).toFinset

lemma mem_piPlaces : w ∈ D.piPlaces ↔ D.piN ∈ w.1 := by simp [piPlaces]

lemma natCast_N_mem_of_piN_mem (h : D.piN ∈ w.1) : (D.N : 𝓞 D.E) ∈ w.1 := by
  rw [← D.piN_mul_star]; exact w.1.mul_mem_right _ h

lemma star_piN_notMem (h : (D.N : 𝓞 D.E) ∈ w.1) : star D.piN ∈ w.1 ↔ D.piN ∉ w.1 :=
  D.host.star_mem_iff_of_mul_star h (D.host.natCast_notMem_sq D.N_not_dvd h)
    (a := D.piN) (c := 1) (by rw [D.piN_mul_star, Nat.cast_one, mul_one]) (Nat.coprime_one_right _)

/-- The primes above `π_N` form a split level for `N` (compact `Data.isSplitLevel_piPlaces`, there
from `N ≡ 1 mod N₁ d`; here `N` splits completely in the host, `KData.N_split`). -/
protected lemma isSplitLevel_piPlaces : IsSplitLevel D.piPlaces D.N where
  star_notMem w hw h := by
    rw [mem_piPlaces] at hw h
    rw [mem_star_place] at h
    exact (D.star_piN_notMem (D.natCast_N_mem_of_piN_mem hw)).1 h hw
  q_eq w hw := D.N_split.q_eq w (D.natCast_N_mem_of_piN_mem ((D.mem_piPlaces).1 hw))
  v_natCast w hw := D.v_N_eq_exp_neg_one (D.natCast_N_mem_of_piN_mem ((D.mem_piPlaces).1 hw))
  natCast_mem_iff w := by
    rw [mem_piPlaces, mem_piPlaces, mem_star_place]
    constructor
    · intro h
      rw [← D.piN_mul_star] at h
      rcases w.isPrime.mem_or_mem h with h | h
      · exact .inl h
      · exact .inr h
    · rintro (h | h)
      · exact D.natCast_N_mem_of_piN_mem h
      · rw [← D.piN_mul_star, mul_comm]; exact w.1.mul_mem_right _ h

/-- The number of primes above `π_N` is `f`, the number of infinite places (compact
`Data.card_piPlaces`). -/
lemma card_piPlaces : #D.piPlaces = D.f := by
  classical
  obtain ⟨e⟩ := D.host.nonempty_equiv_finPlace (p := D.N) (a := D.piN) (c := 1)
    (by rw [D.piN_mul_star, Nat.cast_one, mul_one]) (Nat.coprime_one_right _)
    (fun w hw ↦ D.host.natCast_notMem_sq D.N_not_dvd hw) D.N_split.eq_one_of_smul_eq
    D.N_split.smul_ne_star
  rw [← D.card_places, ← Fintype.card_coe]
  refine (Fintype.card_congr (e.trans (Equiv.subtypeEquivRight fun w ↦ ?_))).symm
  rw [mem_piPlaces]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, D.natCast_N_mem_of_piN_mem h⟩⟩

/-- The level of stage `j`: elements of the principal level `π̄₀π̄₁` on `X_j` whose last row is
congruent to `(0, …, 0, 1)` modulo `π_N` (compact `Data.columnLevel`). -/
def columnLevel :=
  D.chosenLevel (n := D.X j) ⊓ (congruenceGL (Ô _ ∙ algebraMap _ _ D.piN) Sum.inr).subgroupOf _

lemma principalLevel_le_columnLevel : principalLevel _ (D.piGBar * D.piN) ≤ D.columnLevel j :=
  fun _ h ↦ ⟨D.principalLevel_le_chosenLevel (by simp) h,
  (principalLevel_le_of_dvd (dvd_mul_left ..) h).imp id (by simp)⟩

instance isLevel_columnLevel {j} : IsLevel (D.columnLevel j) := ⟨inf_le_of_left_le levelOf_le_Kf,
  isOpen_mono (principalLevel_le_columnLevel ..) (isOpen_principalLevel (by
    simp [D.piG_ne_zero]))⟩

/-- A chosen bijection between `Y_m` and the indices of `X_m` other than the last (compact
`Data.lastIndexEquiv`). -/
def lastIndexEquiv : D.Y D.m ≃ D.InitIndex D.m := equivOfCardEq (by simp; grind [ϱ])

/-- An integer matrix from weight `κ` on `X_m` to weight `columnsY` on `Y_m`, chosen with the
branching properties of `exists_branching_matrix` (compact `Data.branching`). -/
def branching := Classical.indefiniteDescription _ (exists_branching_matrix (fun _ ↦
  D.lastIndexEquiv.sumCongr (.refl _)) D.columnsYΦ D.k (D.lastEntryΦ D.m) (D.lastEntryΦ D.m)
  (tsub_add_cancel_of_le (by grind [Pi.le_def] : (fun _ ↦ D.keptColumns) ≤ D.κΦ))
  (by bound) (by grind) (by simp (disch := grind [dvd_mul_left]) [ite_eq_right, card_congr
  D.lastIndexEquiv, keptColumns, reducedHalfGap, n, Nat.sub_right_comm _ 1, Nat.dvd_sub_iff_right,
  κΦ, κ]))

lemma card_X : card (D.X j) = D.n j := by simp; grind

lemma classAut_columnLevel_eq_bot : ∀ g, classAut stdRatPoints (D.columnLevel 0) g = ⊥ :=
  D.classAut_eq_bot_of_le_chosenLevel inf_le_left (by grind [card_X])

/-- The space of columns: algebraic forms on `X_0` of weight `(κ, 0)` fixed by the level
`columnLevel 0` (compact `Data.Column`). -/
abbrev Column := levelSpace (algFormRep D.κΦ (D.lastEntryΦ 0)) (D.columnLevel 0)

/-- The space of smooth algebraic forms on `X_j` of weight `(κ, e_j)` (compact `Data.Stage`). -/
abbrev Stage := AlgForm (D.X j) D.κΦ (D.lastEntryΦ j)

/-- The branching exponent `n_τ` (compact `Data.branchExp`). -/
def branchExp (τ : D.Φ) :=
  diagramWeight (rankAt (D.X D.m)) (D.κΦ - fun _ ↦ D.keptColumns) (τ, 0) + D.lastEntryΦ D.m τ

/-- `n_τ ≥ κ_τ(1) − 2b` (compact `Data.le_branchExp`). -/
lemma le_branchExp (τ : D.Φ) : D.κΦ τ 1 - 2 * D.b ≤ D.branchExp τ := by
  grw [branchExp, PolyRep.diagramWeight_eq_succ_add,
    ← D.w_le_two_mul_b .refl (D.placeEquiv τ)]; simp; norm_cast; grind

/-- The homomorphism `g ↦ diag(g, 1)` from the finite adelic unitary group of `Y_m` to that of
`X_m` (compact `Data.borderU`). -/
def borderU := (U.block (R := 𝔸f D.E) (D.lastIndexEquiv.sumCongr (.refl Unit))).comp (.inl ..)

seal Finset.univ Finset.sum Finset.prod in
/-- The restriction of algebraic forms from `X_m` to `Y_m`: restrict to points `diag(h,1)`, apply
the branching matrix, and multiply by `∏_τ τ(π̄_N)^{−n_τ}` (compact `Data.restrictToY`). -/
def restrictToY := (∏ τ, Φ τ (star ↑D.piN) ^ (-D.branchExp τ)) •
  ((D.branching.1.map (↑)).mulVecLin.compLeft _ ∘ₗ .funLeft ℂ _ D.borderU).restrict (p :=
  AlgForm ..) (q := AlgForm ..) (id fun ψ ↦ .imp (((rightStab ψ).comap
  D.borderU).isOpen_mono (fun _ ↦ (by simp [· _])) <| ·.preimage ((U.isClosedEmbedding_mat
  isUnit_one).continuous_iff.2 (.matrix_reindex (by simp [U.sum]; fun_prop) ..))) fun k _ _ ↦ by
  simp [stdSpace_weightRep_apply]
  erw [block_embFin, k, stdSpace_weightRep_apply, mulVec_mulVec, D.branching.2.1 _ _ 1,
    Finset.prod_eq_one (s := (univ : Finset D.Φ)), one_smul] <;>
    simp [← ext_iff, PolyRep.blockScalar])

end KData

end RealQuadraticHecke
