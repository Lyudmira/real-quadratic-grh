import New.Exchange.CrudeModularData
import K.Columns.RelColumnDefs
import K.Curve.RelIntegralVacuum
import K.Exchange.RelLValueRatio

/-!
# Kernels, chains, marked primes and crude modular data (port of compact
`New/Exchange/CrudeModularData.lean`)

For the relative datum `KData`: the lift weights, the theta kernels `liftKernel` of the chain (scale
`π̄_G · per`, `per = KHost.jetScale`), the translations and their data (the vacuum `θ°` of the frame
constants `P.Cfr, P.Qfr`, `KHost.intVacuum`), the chain combinations and `Bμ`; the chosen ideal
`(π̄_G) = ∏ w_x` (compact `span_piGBar`; here the valuation `v_w(π̄_G) = 1` at the chosen places
comes from the complete splitting of `g_i`, `KData.intValuation_piGBar`); induced places, marked
sets, integral columns, even places, mark exponents, low columns; crude modular data
(`KHost.smul_vacuumDatum_mem_standardData`, `KHost.isAdmissibleComb_vacuumDatum`).

Places. The tops and the thick places of the relative datum live in the place group `Γ`; read on the
infinite places of the host they are `topsΦ` and `thickΦ` (through `placeEquiv`).
-/

noncomputable section

open Finset Fintype Function Ideal NumberField

namespace RealQuadraticHecke

namespace KData

variable {P : KParams} (D : KData P)

/-- The tops read on the infinite places. -/
def topsΦ : Finset D.Φ := Finset.univ.filter fun τ ↦ D.placeEquiv τ ∈ D.tops

@[simp] lemma mem_topsΦ {τ : D.Φ} : τ ∈ D.topsΦ ↔ D.placeEquiv τ ∈ D.tops := by simp [topsΦ]

/-- The thick places read on the infinite places. -/
def thickΦ : Finset D.Φ := Finset.univ.filter fun τ ↦ D.placeEquiv τ ∈ D.thickΓ

@[simp] lemma mem_thickΦ {τ : D.Φ} : τ ∈ D.thickΦ ↔ D.placeEquiv τ ∈ D.thickΓ := by simp [thickΦ]

lemma card_topsΦ : #D.topsΦ = #D.tops := by
  rw [topsΦ, ← Finset.card_map D.placeEquiv.toEquiv.toEmbedding]
  congr 1; ext σ; simp

attribute [local grind] card_X n

/-- The weight goes up from `X_j` to `X_{j+1}` (compact `Data.isLiftWeight_kappa`). -/
lemma isLiftWeight_kappa (j : ℕ) : IsLiftWeight (D.X j) (D.X (j + 1)) D.κΦ
    ((Fintype.card (D.X (j + 1)) / 2 : ℕ) - D.wΦ (j + 1) ·) (D.lastEntryΦ j) :=
  ⟨fun _ ↦ ⟨by grind, fun h ↦ by
    have := @Nat.not_dvd_of_lt_of_lt_mul_succ (D.t + 1) j (h - D.k)
    grind [κ, κΦ]⟩, by grind, by
    cases j <;> simp [funext_iff, ↓card_X, n, κ, κΦ, lastEntry, lastEntryΦ, wΦ] <;> grind⟩

/-- The hermitian space `Hom(X_j, X_{j+1})` (compact `Data.homX`). -/
abbrev homX (j : ℕ) := (stdSpace D.E (D.X j)).hom (stdSpace _ (D.X (j + 1)))

variable (ϑ : D.TameChar)

/-- The theta kernel of lift `j + 1` (compact `Data.liftKernel`), scale `π̄_G · per`. -/
@[simps! -isSimp ω] def liftKernel (j : ℕ) : Kernel _ (D.X (j + 1)) D.κΦ (D.lastEntryΦ j)
    (D.lastEntryΦ (j + 1)) (D.columnLevel j) (D.homX j).finitePart := by
  obtain h : (D.chainChar ϑ j.succ).HasWeight .. := D.hasWeight_liftChar
  apply thetaKernel (D.isLiftWeight_kappa j) (star ↑D.piG * D.host.jetScale)
    (by convert h.hasWeight_rankTwist (n := D.X j); grind [lastEntry, lastEntryΦ, wΦ])
    h.hasWeight_rankTwist

/-- Tuples of finite adelic matrices (compact `Data.Translations`). -/
abbrev Translations := ∀ j, D.X (j + 1) × D.X j → 𝔸f D.E

/-- The `j`-th datum of the tuple `x`: the vacuum `θ°` of `Hom(X_j, X_{j+1})` translated by `x_j`
(compact `Data.translateDatum`). -/
def translateDatum (x : D.Translations) (j : ℕ) :=
  (D.homX j).heisFinPart (x j) ⟨D.host.intVacuum P.Cfr P.Qfr _, SMulMemClass.smul_mem _ (by simp)⟩

/-- `∑_x Ψ(x) C_x` (compact `Data.chainComb`). -/
abbrev chainComb (Ψ : D.Translations →₀ ℂ) (Φ : D.Translations → ∀ j, (D.homX j).finitePart)
    (j : ℕ) := Ψ.sum fun x ↦ (· • chain (D.liftKernel ϑ) (Φ x) j)

/-- The map `B_μ` from columns to algebraic forms on `Y_m` (compact `Data.Bμ`). -/
def Bμ (Ψ : D.Translations →₀ ℂ) :=
  D.restrictToY ∘ₗ D.chainComb ϑ Ψ D.translateDatum _ ∘ₗ D.Column.subtype

/-- At a chosen place, `v_w(π̄_G) = 1`: `π̄_G π_G = g_i c`, `g_i ∤ c`, `g_i` unramified. -/
lemma intValuation_piGBar {w : FinPlace D.E} (h : D.IsChosen w) :
    w.intValuation D.piGBar = WithZero.exp (-1) := by
  obtain ⟨i, -, hi⟩ := D.isChosen_iff.1 h
  obtain ⟨c, hc, hcop⟩ := D.exists_cofactor i
  refine intValuation_eq_exp_neg_one_of_mem h fun h2 ↦ ?_
  haveI := w.isPrime
  have hm : (c : 𝓞 D.E) * (D.g i : 𝓞 D.E) ∈ w.1 ^ 2 := by
    rw [mul_comm, ← hc]; exact (w.1 ^ 2).mul_mem_right _ h2
  have hcw : (c : 𝓞 D.E) ∉ w.1 := fun h ↦ by
    rw [w.natCast_mem_iff_dvd hi] at h
    exact ((Nat.Prime.coprime_iff_not_dvd (D.g_prime i)).1 hcop) h
  rcases Ideal.IsPrime.mul_mem_pow w.1 hm with h3 | h3
  · exact hcw h3
  · exact D.host.natCast_notMem_sq (D.g_not_dvd i) hi h3

/-- The ideal of `π̄_G` is the product of the chosen primes (compact `span_piGBar`). -/
lemma span_piGBar : Ideal.span {D.piGBar} = ∏ i, (D.chosen i).1 := by
  ext; simpa [mem_prod_finPlace_iff D.isConjApart_chosen.1, mem_span_singleton,
    ← dvd_iff_Ô D.piGBar_ne_zero, D.range_chosen, dvd_iff_reduceAt_eq_zero fun h ↦
    D.intValuation_piGBar h] using! Set.forall_mem_range (f := D.chosen)

variable {p : ℕ} [Fact p.Prime] [PadicPlace p] (σ : D.Φ) (Λ : Finset (FinPlace D.E))

/-- The prime of the host above `p` induced by `ι ∘ σ` (compact `Data.inducedPlace`). -/
def inducedPlace := placeOfEmb (ιₚ.comp (Φ σ))

/-- `p < x₁` is non-split, `Λ` is a set of primes induced by tops, disjoint from its conjugate,
and empty unless `p` is served (compact `Data.IsMarked`). -/
structure IsMarked : Prop where
  star_notMem : ∀ l ∈ Λ, star l ∉ Λ
  served : Λ.Nonempty → D.IsServed p
  served_top : ∀ l ∈ Λ, ∃ τ ∈ D.topsΦ, D.inducedPlace τ = l
  nonsplit : D.IsSmallNonsplit p

/-- `Λ` is marked and covers every top (compact `Data.IsFullMark`). -/
structure IsFullMark extends D.IsMarked Λ (p := p) : Prop where
  cover : ∀ τ ∈ D.topsΦ, D.inducedPlace τ ∈ Λ ∨ star (D.inducedPlace τ) ∈ Λ

/-- The integral columns (compact `Data.integralColumns`). -/
abbrev integralColumns :=
  (integralFormsAt D.Column 1).comap (D.Column.subtype.restrictScalars embValRing)

open Classical in
/-- The even places for `Λ` (compact `Data.evenPlaces`). -/
abbrev evenPlaces : Finset D.Φ := {σ | D.inducedPlace σ ∈ Λ}

open Classical in
/-- `A_l = a · #{tops inducing l}` (compact `Data.markExponent`). -/
def markExponent (l : FinPlace D.E) := D.a * #{τ ∈ D.topsΦ | D.inducedPlace τ = l}

/-- The columns at `τ` of height below `n_{j+1}` other than `1` (compact `Data.lowColumns`). -/
def lowColumns (j : ℕ) (τ : D.Φ) := ∑ h ∈ range (D.n (j + 1)), ite (h = 1) 0 (D.κΦ τ h)

/-- The boxes of those columns (compact `Data.lowBoxes`). -/
def lowBoxes (j : ℕ) (τ : D.Φ) := ∑ h ∈ range (D.n (j + 1)), h * ite (h = 1) 0 (D.κΦ τ h)

attribute [local simp↓] absNorm_span_natCast NumberField.RingOfIntegers.rank
  finrank_eq_two_mul_card_infinitePlace pow_mul

lemma card_resRing_le {𝔪 : Modulus D.E} {k : ℕ} (h : ↑k ∈ 𝔪.ideal) (hk : 0 < k) :
    Nat.card 𝔪.ResRing ≤ k ^ (2 * numInfPlaces D.E) :=
  Nat.le_of_dvd (by bound) ((map_dvd absNorm (dvd_span_singleton.2 h)).trans (by simp))

end KData

namespace KHost

open Ideal

variable {P : KParams} {S c A : ℕ} [NeZero A] (H : KHost P S c A) (Cfr Qfr : ℕ)
  {n n' : Type} [Fintype n] [Fintype n'] {𝔪 : Modulus H.E} {Ψ : Matrix n' n 𝔪.ResRing → ℂ}

/-- If `qN ∈ 𝔪`, `Ψ` is integral away from `q` and `l ∤ q`, then `N^{2f nn'} θ°`-datum `Ψ ⊗ θ°`
is standard for `N` at `l` (compact `Parameters.smul_vacuumDatum_mem_standardData`). -/
lemma smul_vacuumDatum_mem_standardData {N q l : ℕ} [Fact l.Prime] [PadicPlace l]
    (hd : ↑(q * N) ∈ 𝔪.ideal) (hΨ : ∀ x, Ψ x ∈ integralAway q) (hl : l.Coprime q) :
    ((N ^ (2 * numInfPlaces H.E * Fintype.card (n' × n)) : ℕ) : ℂ) •
      H.vacuumScale Cfr Qfr ^ Fintype.card (n' × n) •
      (vacuumDatum (stdSpace ..) (stdSpace ..) 𝔪 Ψ).1 ∈ H.standardData Cfr Qfr _ N := by
  simpa [intVacuum, Function.comp_def, vacuumDatum, Algebra.norm_natCast, pow_mul,
    NumberField.RingOfIntegers.rank, finrank_eq_two_mul_card_infinitePlace] using
    (isAdmissibleComb_name (g := N)
    (u := H.intVacuum Cfr Qfr _) _ _ (by grind [mul_comm]) (hΨ <| vecToMat ·) le_ciSup
    rfl).smul_mem (M := H.standardData Cfr Qfr _ (N : 𝓞 (QuadField P.d))) hl fun y x ↦
      Submodule.subset_span ⟨y, by
      simpa [integralAfter] using (x · · ∘ IsPrime.notMem_of_isCoprime_of_mem hl.cast), by
      simp [intVacuum]⟩

/-- If all conjugates of the values of `Ψ` are at most `M`, `Ψ ⊗ θ°` is an admissible combination
of size `|O/𝔪|^{nn'} M` (compact `Parameters.isAdmissibleComb_vacuumDatum`). -/
lemma isAdmissibleComb_vacuumDatum (M : ℝ) (hM : ∀ (σ : ℂ ≃+* ℂ) x, ‖σ (Ψ x)‖ ≤ M) :
    IsAdmissibleComb (Space.finHeisOp _ · (H.intVacuum Cfr Qfr _)) .univ 0 0 True
      (Fintype.card (n' × n → 𝔪.ResRing) * M)
      (H.vacuumScale Cfr Qfr ^ Fintype.card (n' × n) •
        (vacuumDatum (stdSpace ..) (stdSpace ..) 𝔪 Ψ).1) := by
  erw [← map_smul]
  exact .bind (isAdmissibleComb_name (g := 0) _ _ (by simp) (fun _ _ ⟨p⟩ ↦ by aesop) (fun _ _ ↦ by
    grw [Function.comp_def, hM]) rfl) 1 1 (by simp [IsAdmissibleComb.single, intVacuum])

end KHost

end RealQuadraticHecke
