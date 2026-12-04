import K.Seesaw.RelLevel
import K.Data.RelSplit
import New.Seesaw.IndexTypes

/-!
# Sizes of the different generator and of the root discriminant of the host (port of compact
`New/Seesaw/IndexTypes.lean:19–33`)

Compact: `Data.hasLogBound_varpi` (`x¹⁰ ≤ |ϖ|_v ≤ x¹²`, from the explicit cyclotomic generator
`c P'(ζ) √-d`) and `Data.hasLogBound_rootDisc` (the root discriminant is the geometric mean of the
`|ϖ|_v`). Here the bounds come from `q^S / C_rd ≤ |ϖ|_v ≤ C_rd N²` (fields `KHost.le_varpi`,
`KHost.varpi_le`, readable (5.18)), `x^{11(q−1)} ≤ q^S` and `N ≤ Q`.
-/

noncomputable section

open Real Set Finset NumberField

namespace RealQuadraticHecke

namespace KData

variable {P : KParams} (D : KData P)

/-- The different generator `ϖ` of the host (compact `P.ϖ D.s`). -/
abbrev ϖ : 𝓞 D.E := D.host.ϖ

/-- `#C ≤ N`. -/
lemma card_C_le_N₁ : (Fintype.card D.C : ℝ) ≤ D.N₁ := by
  have hC : Fintype.card D.C =
      Nat.totient (P.q ^ D.S) * Nat.totient (P.rt ^ D.cr) * Nat.totient D.A := by
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card_units_eq_totient,
      ZMod.card_units_eq_totient, ZMod.card_units_eq_totient]
  have h : Fintype.card D.C ≤ D.N₁ := by
    rw [hC]
    show _ ≤ P.Npr * P.q ^ D.S * P.rt ^ D.cr * D.A
    calc Nat.totient (P.q ^ D.S) * Nat.totient (P.rt ^ D.cr) * Nat.totient D.A ≤
          P.q ^ D.S * P.rt ^ D.cr * D.A :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.totient_le _) (Nat.totient_le _)) (Nat.totient_le _)
      _ ≤ P.Npr * (P.q ^ D.S * P.rt ^ D.cr * D.A) := Nat.le_mul_of_pos_left _ P.Npr_pos
      _ = _ := by ring
  exact_mod_cast h

/-- `x¹⁰ ≤ |ϖ|_v ≤ e^c Q²` at every infinite place of the host (compact `Data.hasLogBound_varpi`,
`x¹⁰ ≤ |ϖ|_v ≤ x¹²`; readable (5.18)). -/
lemma varpi_mem (v : InfinitePlace D.E) :
    v (D.ϖ : D.E) ∈ Icc (exp (10 * D.logX)) (exp (P.c + 2 * D.logQ)) := by
  obtain ⟨s1, s2, -, -, -⟩ := D.scale
  have hc := P.c_ge
  have hCrd := P.Crd_le_c
  have hCrd1 := P.one_le_Crd
  have hX := D.scale_pos.2.1
  have hexpc : P.Crd ≤ exp P.c := hCrd.trans (by linarith [add_one_le_exp P.c])
  have hlogB : Real.log D.logB ≤ D.logX / 100 := by linarith
  have hcX : P.c ≤ D.logX / 1e14 := by
    have := D.scale_pos.1
    nlinarith
  constructor
  · -- `|ϖ|_v ≥ q^S / C_rd ≥ x^{11(q−1)} / e^c ≥ x¹¹ e^{-c} ≥ x¹⁰`
    have hle := D.host.le_varpi v
    have hpos : 0 < exp P.c := exp_pos _
    have hq1 : (1 : ℝ) ≤ (P.q : ℝ) - 1 := by
      have : (2 : ℝ) ≤ P.q := by exact_mod_cast P.q_prime.two_le
      linarith
    have h1 : exp (11 * D.logX) ≤ exp P.c * v (D.ϖ : D.E) := by
      calc exp (11 * D.logX) ≤ exp (11 * (P.q - 1) * D.logX) := exp_le_exp.2 (by nlinarith)
        _ ≤ (P.q : ℝ) ^ D.S := D.q_pow_ge
        _ ≤ P.Crd * v (D.ϖ : D.E) := hle
        _ ≤ exp P.c * v (D.ϖ : D.E) := mul_le_mul_of_nonneg_right hexpc (apply_nonneg _ _)
    have h2 : exp (10 * D.logX) * exp P.c ≤ exp (11 * D.logX) := by
      rw [← exp_add]; exact exp_le_exp.2 (by linarith)
    nlinarith
  · -- `|ϖ|_v ≤ C_rd N² ≤ e^c Q²`
    have hle := D.host.varpi_le v
    calc v (D.ϖ : D.E) ≤ P.Crd * (D.N₁ : ℝ) ^ 2 := hle
      _ ≤ exp P.c * exp D.logQ ^ 2 :=
          mul_le_mul hexpc (pow_le_pow_left₀ (Nat.cast_nonneg _) D.Ns_le_Q 2) (by positivity)
            (exp_pos _).le
      _ = exp (P.c + 2 * D.logQ) := by rw [← exp_nat_mul, ← exp_add]; norm_num

instance hasLogBound_varpi (v : InfinitePlace D.E) (u : Bool) :
    D.HasLogBound u (v (D.ϖ : D.E)) (ite u (P.c + 2 * D.logQ) (10 * D.logX)) := by
  obtain ⟨h1, h2⟩ := D.varpi_mem v
  cases u
  · exact ⟨by simpa using h1⟩
  · exact ⟨by simpa [abs_of_nonneg (apply_nonneg v _)] using h2⟩

/-- The root discriminant is the geometric mean of the `|ϖ|_v`, so lies in `[x¹⁰, e^c Q]` (compact
`Data.hasLogBound_rootDisc`, `[x¹⁰, x¹²]`). -/
lemma rootDisc_mem : D.rootDisc ∈ Icc (exp (10 * D.logX)) (exp (P.c + D.logQ)) := by
  have hprod := prod_apply_eq_rootDiscr_pow D.host.ϖ D.host.different_eq
  have hf : numInfPlaces D.E ≠ 0 := Fintype.card_ne_zero
  have hrd := D.rootDisc_pos
  constructor
  · have hle : exp (10 * D.logX) ^ numInfPlaces D.E ≤ ∏ v : InfinitePlace D.E, v (D.ϖ : D.E) := by
      calc exp (10 * D.logX) ^ numInfPlaces D.E = ∏ _v : InfinitePlace D.E, exp (10 * D.logX) := by
            rw [Finset.prod_const, Finset.card_univ]
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ (exp_pos _).le) (fun v _ ↦ (D.varpi_mem v).1)
    rw [hprod] at hle
    exact (pow_le_pow_iff_left₀ (exp_pos _).le hrd.le hf).1 hle
  · exact D.rootDisc_le_exp

/-- `log rd(E) ∈ [10 log x, c + log Q]`. -/
lemma logRootDisc_mem_Icc : D.logRootDisc ∈ Icc (10 * D.logX) (P.c + D.logQ) := by
  obtain ⟨h1, h2⟩ := D.rootDisc_mem
  have h1' := Real.log_le_log (exp_pos _) h1
  have h2' := Real.log_le_log D.rootDisc_pos h2
  rw [Real.log_exp] at h1' h2'
  exact ⟨h1', h2'⟩

/-! ### Index types (port of compact `New/Seesaw/IndexTypes.lean:124–126, 227–295`)

Host-independent: the block index `BlockIndex` (root namespace, compact), `Shape`,
`Shape.BesselIndex` (Lib) and `Data.entrySign` are reused as they are. -/

/-- The entry i (from 0) of the row parameter at σ: k/2 − 1 − i for i < k − 1, and
−w⁻_{i+2−k}(σ) otherwise, where w⁻_j = `KData.w` j − h₂ (compact `Data.rowParameter`). The
argument is an infinite place of the host, read in the place group through `placeEquiv`. -/
def rowParameter (σ : InfinitePlace D.E) (i : ℕ) : ℤ :=
  ite (i + 1 < D.k) (D.k / 2 - 1 - i : ℤ) (D.h₂ - D.w (i + 2 - D.k) (D.placeEquiv σ))

/-- The natural numbers 1 ≤ j ≤ m; they index the lifts (compact `Data.LiftIndex`). -/
abbrev LiftIndex := Set.Icc 1 D.m

/-- The natural number ⌊m/2⌋ − 1 (compact `Data.ϱ`). -/
def ϱ := D.m / 2 - 1

/-- The basis indices of X_j other than the last (compact `Data.InitIndex`). -/
abbrev InitIndex (j : ℕ) := Fin (D.n j - 1)

/-- The basis index set of X_j (compact `Data.X`). -/
abbrev X (j : ℕ) := D.InitIndex j ⊕ Unit

/-- The shape of Y₀ (compact `Data.shape`). -/
abbrev shape : Shape := ⟨D.ϱ, D.X 0, .inr ()⟩

/-- The basis index set of Y₀ (compact `Data.RowIndex`). -/
abbrev RowIndex := D.shape.BesselIndex

/-- The basis index set of Y_j: block R followed by j blocks of t indices each (compact `Data.Y`). -/
abbrev Y (j : ℕ) := BlockIndex D.RowIndex (Fin D.t) j

/-- `#RowIndex = r` (compact `Data.card_rowIndex`). -/
lemma card_rowIndex : Fintype.card D.RowIndex = D.r := by
  have hm := D.m_even
  have hle := D.le_m
  have hr := D.r_add
  simp
  grind [ϱ, n]

/-- A chosen numbering of the basis indices of Y₀ (compact `Data.basisNumber`). -/
def basisNumber := Fintype.equivFinOfCardEq D.card_rowIndex

/-- Twice the entry of the row parameter at τ numbered by i (compact `Data.paramW`). -/
def paramW (τ : InfinitePlace D.E) (i : D.RowIndex) := 2 * D.rowParameter τ (D.basisNumber i)

/-- Signs for W_j: −1 when `basisNumber i + 1 ≥ k + j`, +1 otherwise (compact `Data.signsW`). -/
def signsW (j : ℕ) (i : D.RowIndex) := ite (D.posRank j ≤ D.basisNumber i) (-1 : ℤˣ) 1
/-! ### The level as a norm (port of compact `New/Seesaw/IndexTypes.lean:151–182`) -/

lemma four_dvd_Mω : 4 ∣ P.Mω D.S D.cr D.A := by
  unfold KParams.Mω
  exact ((((by norm_num : 4 ∣ 18480).trans P.dvd_N₀).mul_right P.d).trans
    (dvd_pow_self _ (by omega))).mul_right _

/-- `N ≡ 1 mod 4` (compact: `N ≡ 1 mod N₁ d`, `4 ∣ N₁`). -/
lemma N_mod_four : D.N % 4 = 1 := by
  have h := D.N_modEq_one.of_dvd ((D.four_dvd_Mω).trans (dvd_pow_self _ two_ne_zero))
  exact h

/-- There is an integer π of the host with ππ̄ = N, the level (compact `Data.exists_pi_mul_star`:
`N = a² + b²` and `i ∈ 𝓞_E`, `StablyUnram`). -/
lemma exists_pi_mul_star : ∃ x : 𝓞 D.E, x * star x = D.N := by
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := D.N) (by have := D.N_mod_four; omega)
  obtain ⟨i, -, hi, hsi, -, -⟩ := StablyUnram.exists_i_c₀ (E := D.E)
  refine ⟨a + b * i, ?_⟩
  have hN : ((a : 𝓞 D.E)) ^ 2 + (b : 𝓞 D.E) ^ 2 = D.N := by exact_mod_cast hab
  rw [star_add, star_mul, star_natCast, star_natCast, hsi]
  linear_combination (-(b : 𝓞 D.E) ^ 2) * hi + hN

/-- A chosen integer π of the host with ππ̄ = N (compact `Data.π`; renamed, `π` is `Real.pi` here). -/
def piN : 𝓞 D.E := D.exists_pi_mul_star.choose

lemma piN_mul_star : D.piN * star D.piN = D.N := D.exists_pi_mul_star.choose_spec
end KData

end RealQuadraticHecke
