import K.Seesaw.RelIndexTypes
import Lib.Shimura.IntegralModel.NeatLevel
import Lib.SiegelWeil.Formula.SiegelWeilFormula

/-!
# Chosen places, residue characters and the chosen level (port of compact
`New/Seesaw/IndexTypes.lean:35–85, 297–306` and `New/Data/ChosenPlaceLevels.lean`)

For the relative datum `KData` with host `E_s`:
* the chosen places: the finite places dividing `π̄_G`, `π_G ∈ 𝓞_K` of norm `g₀ g₁` (`piGBar`,
  `IsChosen`, `ChosenPlace`, `chosen`), finitely many, each of norm `g_i` (compact `Data.q_eq_g`, there
  from `g ≡ 1 mod N₁ d` in the cyclotomic host; here from the complete splitting of `g_i` in `E_s`,
  the datum field `KData.g_split`);
* the residue characters `ω_w` of exact order `M_ω` at the chosen places (compact `Data.ω`,
  `orderOf_ω`);
* compact `ChosenPlaceLevels`: `chosenEquiv` (the infinite places are in bijection with the chosen
  places above each `g_i`, through `CMHost.nonempty_equiv_finPlace` and the splitting of `g_i`),
  `card_chosenPlace`, the valuations of `N` and `π_N`, `chosenGroupOrder`, `prod_q_chosenPlace`,
  `chosenLevel`, `isChosen_star_iff`, `card_GL_dvd_chosenGroupOrder`, `isConjApart_chosen`,
  `range_chosen`, `principalLevel_le_chosenLevel`, `classAut_eq_bot_of_le_chosenLevel`,
  `card_classAut_dvd_chosenGroupOrder`, `IsChosen.not_star`, `omega_zpow_ne_one`, and the size
  bounds `HasLogUpper M_ω (log b / 9)`, `HasLogUpper (log chosenGroupOrder) (32 log x)`.
The level-structure lemmas (`levelOf`, `classAut_eq_bot`, `Kf.reduceFamily`, ...) are Lib and
field-generic; they are used as they are.
-/

noncomputable section

open Real Set Finset NumberField Ideal

namespace RealQuadraticHecke

/-- A finite place `w` with `r ∈ w` and `r ∉ w²` has `v_w(r) = exp(-1)` (compact: `intValuation_p`
and `intValuation_eq_of_mul_star`, through `intValuation_eq_exp_neg_multiplicity`). -/
lemma intValuation_eq_exp_neg_one_of_mem {E : Type*} [Field E] [NumberField E] {w : FinPlace E}
    {r : 𝓞 E} (h1 : r ∈ w.1) (h2 : r ∉ w.1 ^ 2) : w.intValuation r = WithZero.exp (-1) := by
  have hr : r ≠ 0 := fun h ↦ h2 (h ▸ Ideal.zero_mem _)
  have hle : w.intValuation r ≤ WithZero.exp (-((1 : ℕ) : ℤ)) :=
    (w.intValuation_le_pow_iff_mem r 1).2 (by simpa using h1)
  have hgt : ¬w.intValuation r ≤ WithZero.exp (-((2 : ℕ) : ℤ)) :=
    fun h ↦ h2 ((w.intValuation_le_pow_iff_mem r 2).1 h)
  rw [w.intValuation_if_neg hr] at hle hgt ⊢
  rw [WithZero.exp_le_exp] at hle hgt
  congr 1
  omega

namespace KData

variable {P : KParams} (D : KData P)

/-- The infinite places of the host (compact `Data.Φ`). -/
protected abbrev Φ := InfinitePlace D.E

/-! ### Chosen places (compact `New/Seesaw/IndexTypes.lean:35–66`) -/

/-- The complex conjugate of `π_G ∈ 𝓞_K` (norm `g₀ g₁`) as an integer of the host; the chosen
places are its prime divisors (compact `Data.piGBar`). -/
abbrev piGBar : 𝓞 D.E := star (algebraMap (𝓞 (QuadField P.d)) (𝓞 D.E) D.piG)

/-- The finite place `w` is chosen: it divides `π̄_G` (compact `Data.IsChosen`). -/
def IsChosen (w : FinPlace D.E) : Prop := D.piGBar ∈ w.1

/-- The chosen places above `g_i` (compact `Data.ChosenPlace`). -/
protected abbrev ChosenPlace (i : Fin 2) :=
  {w : FinPlace D.E // D.piGBar ∈ w.1 ∧ (D.g i : 𝓞 D.E) ∈ w.1}

lemma piGBar_mul_star : D.piGBar * star D.piGBar = D.gProd := by
  rw [star_star, piGBar, D.host.star_algebraMap, ← map_mul, mul_comm, D.norm_piG]
  simp [gProd]

lemma gProd_pos : 0 < D.gProd := Nat.mul_pos (D.g_prime 0).pos (D.g_prime 1).pos

lemma piG_ne_zero : D.piG ≠ 0 := by
  intro h
  have h1 := D.norm_piG
  rw [h, zero_mul] at h1
  have h0 : ((D.g 0 * D.g 1 : ℕ) : 𝓞 (QuadField P.d)) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.mul_pos (D.g_prime 0).pos (D.g_prime 1).pos).ne'
  push_cast at h0
  exact h0 h1.symm

lemma piGBar_ne_zero : D.piGBar ≠ 0 := by
  intro h
  have h1 := D.piGBar_mul_star
  rw [h, zero_mul] at h1
  have h0 : ((D.gProd : ℕ) : 𝓞 D.E) ≠ 0 := Nat.cast_ne_zero.2 D.gProd_pos.ne'
  exact h0 h1.symm

lemma g_mul_g_rev (i : Fin 2) : D.g i * D.g i.rev = D.gProd := by
  unfold gProd
  fin_cases i
  · rfl
  · exact mul_comm _ _

lemma g_ne_g_rev (i : Fin 2) : D.g i ≠ D.g i.rev := by
  intro h
  have := D.g_injective h
  fin_cases i <;> simp [Fin.ext_iff, Fin.val_rev] at this

/-- `π̄_G π_G = g_i · g_{1-i}` with `g_i ∤ g_{1-i}` (compact `Data.exists_cofactor`). -/
lemma exists_cofactor (i : Fin 2) :
    ∃ c : ℕ, D.piGBar * star D.piGBar = D.g i * c ∧ (D.g i).Coprime c := by
  refine ⟨D.g i.rev, ?_, (Nat.coprime_primes (D.g_prime i) (D.g_prime i.rev)).2 (D.g_ne_g_rev i)⟩
  rw [D.piGBar_mul_star, ← D.g_mul_g_rev i, Nat.cast_mul]

lemma isChosen_iff {w : FinPlace D.E} :
    D.IsChosen w ↔ ∃ i, D.IsChosen w ∧ (D.g i : 𝓞 D.E) ∈ w.1 := by
  refine ⟨fun h ↦ ?_, fun ⟨_, h, _⟩ ↦ h⟩
  have hm : (D.g 0 : 𝓞 D.E) * (D.g 1 : 𝓞 D.E) ∈ w.1 := by
    have := w.1.mul_mem_right (star D.piGBar) h
    rw [D.piGBar_mul_star, gProd, Nat.cast_mul] at this
    exact this
  rcases w.isPrime.mem_or_mem hm with h0 | h1
  · exact ⟨0, h, h0⟩
  · exact ⟨1, h, h1⟩

/-- A place above `g_i` has norm `g_i` (compact `Data.q_eq_g`; here from the complete splitting of
`g_i` in the host, `KData.g_split`). -/
lemma q_eq_g {i : Fin 2} {w : FinPlace D.E} (h : (D.g i : 𝓞 D.E) ∈ w.1) : w.q = D.g i :=
  (D.g_split i).q_eq w h

lemma finite_isChosen : {w : FinPlace D.E | D.IsChosen w}.Finite := by
  have h := Ideal.finite_factors (I := Ideal.span {D.piGBar}) (by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact D.piGBar_ne_zero)
  simpa [IsChosen, Ideal.dvd_span_singleton] using h

/-- `N₀ d A ∣ M_ω`. -/
lemma N₀_d_A_dvd_Mω : P.N₀ * P.d * D.A ∣ P.Mω D.S D.cr D.A :=
  Nat.mul_dvd_mul (dvd_pow_self _ (by omega)) dvd_rfl

/-- `g_i ∤ N₀ d A`: `N₀ d A ∣ M_ω² ∣ g_i - 1`. -/
lemma g_not_dvd (i : Fin 2) : ¬D.g i ∣ P.N₀ * P.d * D.A := by
  intro h
  have h0 := D.N₀_d_A_dvd_Mω
  have h1 : P.N₀ * P.d * D.A ∣ D.g i - 1 :=
    (h0.trans (dvd_pow_self _ two_ne_zero)).trans (D.dvd_g_sub_one i)
  have hg := (D.g_prime i).two_le
  have := Nat.le_of_dvd (by omega) (h.trans h1)
  omega

/-- At a chosen place, the residue field has a character of exact order `M_ω²` (compact
`Data.exists_residue_char_of_order`). -/
lemma exists_residue_char_of_order {w : FinPlace D.E} (h : D.IsChosen w) :
    ∃ T : MulChar (ResField w) ℂ, orderOf T = P.Mω D.S D.cr D.A ^ 2 := by
  obtain ⟨i, -, hi⟩ := D.isChosen_iff.1 h
  letI := Fintype.ofFinite (ResField w)
  have hq : Fintype.card (ResField w) = D.g i := by
    rw [← Nat.card_eq_fintype_card, card_ResField, D.q_eq_g hi]
  refine MulChar.exists_mulChar_orderOf (ResField w) ?_ (Complex.isPrimitiveRoot_exp _ (NeZero.ne _))
  rw [hq]
  exact D.dvd_g_sub_one i

/-- The residue characters `ω_w`: at a chosen place the `M_ω`-th power of a character of order
`M_ω²`, trivial elsewhere (compact `Data.ω`). -/
def ω (w : FinPlace D.E) : MulChar (ResField w) ℂ :=
  if h : D.IsChosen w then (D.exists_residue_char_of_order h).choose ^ P.Mω D.S D.cr D.A else 1

/-- At a chosen place, `ω_w` has exact order `M_ω` (compact `Data.orderOf_ω`). -/
lemma orderOf_ω {w : FinPlace D.E} (h : D.IsChosen w) : orderOf (D.ω w) = P.Mω D.S D.cr D.A := by
  have hT := (D.exists_residue_char_of_order h).choose_spec
  have hM : P.Mω D.S D.cr D.A ≠ 0 := NeZero.ne _
  rw [ω, dif_pos h, orderOf_pow_of_dvd hM (by rw [hT]; exact dvd_pow_self _ two_ne_zero), hT, sq,
    Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hM)]

@[simp] lemma omega_eq_one_of_not_isChosen {w : FinPlace D.E} (h : ¬D.IsChosen w) : D.ω w = 1 := by
  rw [ω, dif_neg h]

lemma omega_zpow_mul_pow_eq_one {w : FinPlace D.E} {ψ : ∀ w : FinPlace D.E, MulChar (ResField w) ℂ}
    (n : ℤ) (h : ψ w = 1) : (D.ω ^ n * ψ) w ^ P.Mω D.S D.cr D.A = 1 := by
  rw [Pi.mul_apply, show (D.ω ^ n) w = D.ω w ^ n from rfl, h, mul_one, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
    zpow_natCast]
  by_cases hc : D.IsChosen w
  · rw [← D.orderOf_ω hc, pow_orderOf_eq_one, one_zpow]
  · rw [D.omega_eq_one_of_not_isChosen hc, one_pow, one_zpow]

/-- The pair `(i, w)`, `w` a chosen place above `g_i`, gives the place `w` (compact `Data.chosen`). -/
def chosen (x : Σ i, D.ChosenPlace i) : FinPlace D.E := x.2.1

instance (i : Fin 2) : Fintype (D.ChosenPlace i) :=
  (D.finite_isChosen.subset (t := {w : FinPlace D.E | D.piGBar ∈ w.1 ∧ (D.g i : 𝓞 D.E) ∈ w.1})
    fun _ hw ↦ hw.1).fintype

/-! ### Compact `New/Data/ChosenPlaceLevels.lean` -/

/-- A chosen bijection from the infinite places of `E_s` to the chosen places above `g_i` (compact
`Data.chosenEquiv`): `CMHost.nonempty_equiv_finPlace`, with `g_i` unramified (`g_i ∤ N₀ d`) and split
completely (`KData.g_split`). -/
def chosenEquiv (i : Fin 2) : D.Φ ≃ D.ChosenPlace i :=
  (D.host.nonempty_equiv_finPlace (D.exists_cofactor i).choose_spec.1
    (D.exists_cofactor i).choose_spec.2
    (fun _ hw ↦ D.host.natCast_notMem_sq (D.g_not_dvd i) hw)
    (D.g_split i).eq_one_of_smul_eq (D.g_split i).smul_ne_star).some

/-- There are `f` chosen places above each `g_i` (compact `Data.card_chosenPlace`). -/
lemma card_chosenPlace (i : Fin 2) : Fintype.card (D.ChosenPlace i) = D.f := by
  rw [← Fintype.card_congr (D.chosenEquiv i), D.card_places]

/-- `N ∤ N₀ d A`: `N₀ d A ∣ M_ω² ∣ N - 1`. -/
lemma N_not_dvd : ¬D.N ∣ P.N₀ * P.d * D.A := by
  intro h
  have h0 := D.N₀_d_A_dvd_Mω
  have hN := D.N_prime.two_le
  have h1 : P.N₀ * P.d * D.A ∣ D.N - 1 := (h0.trans (dvd_pow_self _ two_ne_zero)).trans
    ((Nat.modEq_iff_dvd' D.N_prime.one_le).1 D.N_modEq_one.symm)
  have := Nat.le_of_dvd (by omega) (h.trans h1)
  omega

/-- `v_w(N) = exp(-1)` at a place above the level `N` (compact `Data.v_N_eq_exp_neg_one`). -/
lemma intValuation_N {w : FinPlace D.E} (h : (D.N : 𝓞 D.E) ∈ w.1) :
    w.intValuation (D.N : 𝓞 D.E) = WithZero.exp (-1) :=
  intValuation_eq_exp_neg_one_of_mem h (D.host.natCast_notMem_sq D.N_not_dvd h)

lemma v_N_eq_exp_neg_one {w : FinPlace D.E} (h : (D.N : 𝓞 D.E) ∈ w.1) :
    Valued.v (D.N : LocField w) = WithZero.exp (-1) := by
  have := v_algebraMap_eq_intValuation (w := w) (D.N : 𝓞 D.E)
  rw [D.intValuation_N h] at this
  rw [← this]
  simp

/-- `v_w(π_N) = exp(-1)` at a place dividing `π_N` (compact `Data.intValuation_pi`). -/
lemma intValuation_piN {w : FinPlace D.E} (h : D.piN ∈ w.1) :
    w.intValuation D.piN = WithZero.exp (-1) := by
  have hN : (D.N : 𝓞 D.E) ∈ w.1 := by
    rw [← D.piN_mul_star]; exact w.1.mul_mem_right _ h
  refine intValuation_eq_exp_neg_one_of_mem h fun h2 ↦ D.host.natCast_notMem_sq D.N_not_dvd hN ?_
  rw [← D.piN_mul_star]
  exact (w.1 ^ 2).mul_mem_right _ h2

/-- The product over the chosen places `w` (above `g₀` and `g₁`) of `#GL_{rt}(𝔽_w)` (compact
`Data.chosenGroupOrder`). -/
def chosenGroupOrder : ℕ := Nat.card (∀ x, GL (Fin (D.r * D.t)) (ResField (D.chosen x)))

instance : NeZero D.chosenGroupOrder := ⟨Nat.card_pos.ne'⟩

/-- `∏_w N(w) = g^f` over the chosen places (compact `Data.prod_q_chosenPlace`). -/
lemma prod_q_chosenPlace : ∏ x, (D.chosen x).q = D.gProd ^ D.f := by
  rw [Fintype.prod_sigma]
  have h : ∀ i : Fin 2, ∏ w : D.ChosenPlace i, (D.chosen ⟨i, w⟩).q = D.g i ^ D.f := fun i ↦ by
    rw [Finset.prod_congr rfl (fun w _ ↦ D.q_eq_g w.2.2), Finset.prod_const, Finset.card_univ,
      D.card_chosenPlace]
  rw [Fin.prod_univ_two, h, h, gProd, mul_pow]

variable {n : Type} [Fintype n] {K : Subgroup (Gf D.E n)}

/-- The principal congruence subgroup of level `π̄_G` (1 at the chosen places) in the finite
adelic unitary group of rank `n` (compact `Data.chosenLevel`). -/
abbrev chosenLevel := levelOf (n := n) D.chosen ⊥

/-- At a place above `g_i`, `w̄` is chosen iff `w` is not (compact `Data.isChosen_star_iff`). -/
lemma isChosen_star_iff {i : Fin 2} {w : FinPlace D.E} (hw : (D.g i : 𝓞 D.E) ∈ w.1) :
    D.IsChosen (star w) ↔ ¬D.IsChosen w := by
  obtain ⟨c, hc, hcop⟩ := D.exists_cofactor i
  unfold IsChosen
  rw [mem_star_place]
  exact D.host.star_mem_iff_of_mul_star hw (D.host.natCast_notMem_sq (D.g_not_dvd i) hw) hc hcop

/-- For `#n ≤ rt`, `#∏_w GL_n(𝔽_w)` divides `chosenGroupOrder` (compact
`Data.card_GL_dvd_chosenGroupOrder`). -/
lemma card_GL_dvd_chosenGroupOrder (h : Fintype.card n ≤ D.r * D.t) :
    Nat.card (∀ x, GL n (ResField (D.chosen x))) ∣ D.chosenGroupOrder :=
  Subgroup.card_dvd_of_injective (.piMap fun _ ↦ extendGL (Function.Embedding.nonempty_of_card_le
    (by simpa)).some) (by simp [Function.Injective, funext_iff]; grind [extendGL_spec, Units.ext])

/-- The chosen places are pairwise distinct and none is conjugate to another (compact
`Data.isConjApart_chosen`). -/
instance isConjApart_chosen : IsConjApart D.chosen where
  injective := by
    rintro ⟨i, w⟩ ⟨j, w'⟩ h
    simp only [chosen] at h
    have hq1 : w.1.q = D.g i := D.q_eq_g w.2.2
    have hq2 : w.1.q = D.g j := by rw [h]; exact D.q_eq_g w'.2.2
    have hij : i = j := D.g_injective (hq1.symm.trans hq2)
    subst hij
    have : w = w' := Subtype.ext h
    subst this
    rfl
  star_ne x y := by
    intro h
    have hy : D.IsChosen (D.chosen y) := y.2.2.1
    rw [← h, D.isChosen_star_iff (w := D.chosen x) x.2.2.2] at hy
    exact hy x.2.2.1

lemma range_chosen : Set.range D.chosen = {w | D.IsChosen w} := by
  ext w
  constructor
  · rintro ⟨x, rfl⟩
    exact x.2.2.1
  · intro h
    obtain ⟨i, h, hi⟩ := D.isChosen_iff.1 h
    exact ⟨⟨i, ⟨w, h, hi⟩⟩, rfl⟩

lemma principalLevel_le_chosenLevel {a : 𝓞 D.E} (h : D.piGBar ∣ a) :
    principalLevel n a ≤ D.chosenLevel (n := n) :=
  principalLevel_le_levelOf fun x ↦ Ideal.mem_of_dvd _ h x.2.2.1

/-- The host has more than one infinite place (`f ≥ x¹¹`). -/
lemma one_lt_f : 1 < D.f := D.nat_lt_of_hasLogBound

instance : Nontrivial (InfinitePlace D.E) :=
  Fintype.one_lt_card_iff_nontrivial.1 (by rw [D.card_places]; exact D.one_lt_f)

/-- For `#n ≤ 2 n_m`, every subgroup of the chosen level is a free level (compact
`Data.classAut_eq_bot_of_le_chosenLevel`). -/
lemma classAut_eq_bot_of_le_chosenLevel (hK : K ≤ D.chosenLevel) (h : Fintype.card n ≤ 2 * D.n D.m) :
    ∀ g, classAut stdRatPoints K g = ⊥ := classAut_eq_bot D.isConjApart_chosen.1 (by
  rw [D.prod_q_chosenPlace, finrank_eq_two_mul_card_infinitePlace, numInfPlaces, D.card_places,
    pow_mul]
  have hf : D.f ≠ 0 := by have := D.one_lt_f; omega
  have h2 : (2 * Fintype.card n) ^ 2 < D.gProd := by
    have h3 : (2 * Fintype.card n) ^ 2 ≤ (2 * (2 * D.n D.m)) ^ 2 := by gcongr
    exact h3.trans_lt D.nat_lt_of_hasLogBound
  exact Nat.pow_lt_pow_left h2 hf) hK

/-- Minkowski's lemma: the stabiliser of `gK` in the rational unitary group has order dividing
`chosenGroupOrder` (compact `Data.card_classAut_dvd_chosenGroupOrder`). -/
lemma card_classAut_dvd_chosenGroupOrder (hn : Fintype.card n ≤ 2 * D.n D.m) (hK : K ≤ Kf _ n) (g) :
    Nat.card (classAut stdRatPoints K g) ∣ D.chosenGroupOrder := .trans
  (Subgroup.card_dvd_of_injective
  ((Kf.reduceFamily _).comp (.comp (.subgroupComap ..) (Subgroup.inclusion fun _ ↦ (hK ·.2))))
  ((injective_iff_map_eq_one _).2 (Subtype.ext <| (D.classAut_eq_bot_of_le_chosenLevel le_rfl hn
  _).le ⟨·.2.1, _, ·, rfl⟩))) (D.card_GL_dvd_chosenGroupOrder (hn.trans D.nat_le_of_hasLogBound))

lemma IsChosen.not_star {w : FinPlace D.E} (h : D.IsChosen w) : ¬D.IsChosen (star w) := by
  obtain ⟨i, -, hi⟩ := D.isChosen_iff.1 h
  rw [D.isChosen_star_iff hi]
  exact not_not.2 h

/-- `8 m < M_ω`: `M_ω ≥ N_s ≥ #C_s ≥ x¹¹`. -/
lemma eight_m_lt_Mω : 8 * D.m < P.Mω D.S D.cr D.A := by
  obtain ⟨hm1, hm2⟩ := D.m_mem
  have hC := D.card_C_mem.1
  have hCN := D.card_C_le_N₁
  have hNM : D.N₁ ≤ P.Mω D.S D.cr D.A := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _))
    ((dvd_mul_right _ _).trans (P.Ns_mul_d_dvd_Mω _ _ _))
  obtain ⟨s1, s2, -, -, -⟩ := D.scale
  have hc := P.c_ge.1
  have hX : 1 ≤ D.logX := by nlinarith
  have h17 : (17 : ℝ) ≤ exp (D.logX * (21 / 2)) := by
    have := add_one_le_exp (D.logX * (21 / 2)); nlinarith
  have h11 : exp (D.logX * (21 / 2)) * exp (D.logX / 2) = exp (11 * D.logX) := by
    rw [← exp_add]; ring_nf
  have hlt : (8 * D.m : ℝ) < D.N₁ := by
    have he := exp_pos (D.logX / 2)
    calc (8 * D.m : ℝ) ≤ 16 * exp (D.logX / 2) := by linarith
      _ < 17 * exp (D.logX / 2) := by linarith
      _ ≤ exp (D.logX * (21 / 2)) * exp (D.logX / 2) := mul_le_mul_of_nonneg_right h17 he.le
      _ = exp (11 * D.logX) := h11
      _ ≤ _ := hC.trans hCN
  have : 8 * D.m < D.N₁ := by exact_mod_cast hlt
  omega

/-- For `0 < |n| ≤ 8m`, `ω_w^n ≠ 1` iff `w` is chosen (compact `Data.omega_zpow_ne_one`). -/
lemma omega_zpow_ne_one (n : ℤ) (h : n ≠ 0 ∧ n.natAbs ≤ 8 * D.m) (w : FinPlace D.E) :
    (D.ω ^ n) w ≠ 1 ↔ D.IsChosen w := by
  change D.ω w ^ n ≠ 1 ↔ D.IsChosen w
  by_cases hc : D.IsChosen w
  · simp only [hc, iff_true]
    intro h1
    have hdvd := orderOf_dvd_iff_zpow_eq_one.2 h1
    rw [D.orderOf_ω hc] at hdvd
    have hd : P.Mω D.S D.cr D.A ∣ n.natAbs := Int.natCast_dvd.1 hdvd
    have hpos : 0 < n.natAbs := Int.natAbs_pos.2 h.1
    have := Nat.le_of_dvd hpos hd
    have := D.eight_m_lt_Mω
    omega
  · simp [hc, D.omega_eq_one_of_not_isChosen hc]

/-! ### Sizes of `M_ω` and of `chosenGroupOrder` -/

/-- `cr ≤ 3 log Q` (from `2^{cr} ≤ rt^{cr} ≤ 2 φ(rt^{cr}) ≤ 2 #C ≤ 2 Q`). -/
lemma cr_le : (D.cr : ℝ) ≤ 3 * D.logQ := by
  have hC : Fintype.card D.C =
      Nat.totient (P.q ^ D.S) * Nat.totient (P.rt ^ D.cr) * Nat.totient D.A := by
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card_units_eq_totient,
      ZMod.card_units_eq_totient, ZMod.card_units_eq_totient]
  have h1 := pow_le_two_mul_totient P.rt_prime D.cr
  have hq1 : 1 ≤ Nat.totient (P.q ^ D.S) := Nat.totient_pos.2 (pow_pos P.q_prime.pos _)
  have hA1 : 1 ≤ Nat.totient D.A := Nat.totient_pos.2 D.A_pos
  have h2 : 2 ^ D.cr ≤ 2 * Fintype.card D.C := by
    calc 2 ^ D.cr ≤ P.rt ^ D.cr := Nat.pow_le_pow_left P.rt_prime.two_le _
      _ ≤ 2 * Nat.totient (P.rt ^ D.cr) := h1
      _ ≤ 2 * Fintype.card D.C := by
          rw [hC]; apply Nat.mul_le_mul_left
          calc Nat.totient (P.rt ^ D.cr) ≤ Nat.totient (P.q ^ D.S) * Nat.totient (P.rt ^ D.cr) :=
                Nat.le_mul_of_pos_left _ hq1
            _ ≤ _ := Nat.le_mul_of_pos_right _ hA1
  have h3 : ((2 : ℝ) ^ D.cr) ≤ 2 * exp D.logQ := by
    have := D.card_C_mem.2
    have h2' : ((2 ^ D.cr : ℕ) : ℝ) ≤ ((2 * Fintype.card D.C : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h2'
    linarith
  have h4 := Real.log_le_log (by positivity) h3
  rw [Real.log_pow, Real.log_mul (by norm_num) (exp_pos _).ne', Real.log_exp] at h4
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2' : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  obtain ⟨s1, s2, -, -, -, s6⟩ := D.scale
  have hc := P.c_ge.1
  have hX : 1 ≤ D.logX := by nlinarith
  have hQ : 1 ≤ D.logQ := by linarith
  have h5 : (D.cr : ℝ) * Real.log 2 ≤ (1 + 2 * D.logQ) * Real.log 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hl2 (by linarith : (0 : ℝ) ≤ D.logQ)]
  have h6 : (D.cr : ℝ) ≤ 1 + 2 * D.logQ := le_of_mul_le_mul_right h5 (by linarith)
  linarith

/-- `log (N₀ d) ≤ 2 c`. -/
lemma log_N₀_d_le : Real.log ((P.N₀ * P.d : ℕ) : ℝ) ≤ 2 * P.c := by
  have hc := P.c_ge
  have hN : (1 : ℝ) ≤ P.N₀ := by exact_mod_cast P.N₀_pos
  have hd : (1 : ℝ) ≤ P.d := by exact_mod_cast P.d_prime.pos
  push_cast
  rw [Real.log_mul (by positivity) (by positivity)]
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < P.N₀ by linarith)
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < P.d by linarith)
  linarith [hc.2.2.1, hc.2.2.2.1]

/-- `A ≤ N`. -/
lemma A_le_N₁ : (D.A : ℝ) ≤ D.N₁ := by
  have h : D.A ≤ D.N₁ := Nat.le_of_dvd D.N₁_pos (by
    show D.A ∣ Host.towerModulus P.Npr P.q P.rt D.S D.cr * D.A
    exact dvd_mul_left _ _)
  exact_mod_cast h

/-- `M_ω ≤ b^{1/9}` (compact: `instance : D.HasLogUpper (P.Mω D.s) (D.logB / 9)`). -/
lemma log_Mω_le : Real.log (P.Mω D.S D.cr D.A : ℝ) ≤ D.logB / 9 := by
  have hMω : ((P.Mω D.S D.cr D.A : ℕ) : ℝ) =
      ((P.N₀ * P.d : ℕ) : ℝ) ^ (D.S + D.cr + 6) * (D.A : ℝ) := by
    simp [KParams.Mω]
  have hA0 : (0 : ℝ) < D.A := by exact_mod_cast D.A_pos
  have hNd0 : (0 : ℝ) < ((P.N₀ * P.d : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mul_ne_zero (NeZero.ne _) P.d_prime.ne_zero)
  rw [hMω, Real.log_mul (by positivity) hA0.ne', Real.log_pow]
  have hlog := log_N₀_d_le (P := P)
  have hlog0 : 0 ≤ Real.log ((P.N₀ * P.d : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _))
  have hS : (D.S : ℝ) ≤ D.logQ := D.S_le
  have hcr := D.cr_le
  have hlA : Real.log D.A ≤ D.logQ := by
    have := Real.log_le_log hA0 (D.A_le_N₁.trans D.Ns_le_Q)
    rwa [Real.log_exp] at this
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := D.scale
  have hc := P.c_ge.1
  set L := Real.log D.logB with hL
  have hBpos : 0 < D.logB := D.scale_pos.2.2.2.1
  have hX₁pos : 0 < D.logX₁ := D.scale_pos.2.2.1
  -- `log x₁ ≤ L/6`, so `x₁ ≤ e^{L/6}`, and `log Q ≤ x₁ / 10⁶`
  have hX₁ : D.logX₁ ≤ exp (L / 6) := by
    rw [← Real.exp_log hX₁pos]; exact exp_le_exp.2 (by linarith)
  have hB : D.logB = exp L := (Real.exp_log hBpos).symm
  have hX : 1 ≤ D.logX := by nlinarith
  have hQ1 : 1 ≤ D.logQ := by linarith
  -- `(S + cr + 6) log (N₀ d) ≤ 9 log Q · 2c`
  have hSc : ((D.S + D.cr + 6 : ℕ) : ℝ) ≤ 10 * D.logQ := by push_cast; linarith
  have h1 : ((D.S + D.cr + 6 : ℕ) : ℝ) * Real.log ((P.N₀ * P.d : ℕ) : ℝ) ≤ 10 * D.logQ * (2 * P.c) :=
    mul_le_mul hSc hlog hlog0 (by linarith)
  have hcL : P.c ≤ L := by nlinarith
  have hLe : L ≤ exp (L / 2) := by
    have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ L / 2 by linarith)
    nlinarith
  have hlQ : D.logQ ≤ exp (L / 6) / 1e6 := by rw [le_div_iff₀ (by norm_num)]; linarith
  have hfin : 20 * P.c * D.logQ + D.logQ ≤ exp L / 9 := by
    have h23 : exp (L / 2) * exp (L / 6) ≤ exp L / 1e6 := by
      rw [← exp_add]
      have : exp (L / 2 + L / 6) * 1e6 ≤ exp L := by
        have h6 : (1e6 : ℝ) ≤ exp (L / 3) := by
          have := add_one_le_exp (L / 3); nlinarith
        calc exp (L / 2 + L / 6) * 1e6 ≤ exp (L / 2 + L / 6) * exp (L / 3) :=
              mul_le_mul_of_nonneg_left h6 (exp_pos _).le
          _ = exp L := by rw [← exp_add]; ring_nf
      linarith
    have hpos6 := exp_pos (L / 6)
    have hL6 : exp (L / 6) ≤ exp L := exp_le_exp.2 (by linarith)
    have hc1 : 1 ≤ exp (L / 2) := one_le_exp (by linarith)
    calc 20 * P.c * D.logQ + D.logQ ≤ 21 * exp (L / 2) * (exp (L / 6) / 1e6) := by
          have := mul_le_mul (show 20 * P.c + 1 ≤ 21 * exp (L / 2) by linarith) hlQ
            (by linarith) (by positivity)
          nlinarith
      _ = 21 / 1e6 * (exp (L / 2) * exp (L / 6)) := by ring
      _ ≤ 21 / 1e6 * (exp L / 1e6) := by gcongr
      _ ≤ exp L / 9 := by have := exp_pos L; nlinarith
  rw [hB]
  nlinarith

instance hasLogUpper_Mω : D.HasLogUpper (P.Mω D.S D.cr D.A) (D.logB / 9) := by
  refine ⟨?_⟩
  simp only [↓reduceIte]
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  have hpos : (0 : ℝ) < P.Mω D.S D.cr D.A := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  rw [← Real.exp_log hpos]
  exact exp_le_exp.2 D.log_Mω_le

/-- `log chosenGroupOrder ≤ Q²` (compact: `instance : D.HasLogUpper (.log D.chosenGroupOrder)
(32 * D.logX)`, `≤ x³²`; here `f ≤ e^c Q`). -/
lemma chosenGroupOrder_le :
    (D.chosenGroupOrder : ℝ) ≤ ((D.gProd : ℝ) ^ D.f) ^ ((D.r * D.t) ^ 2) := by
  unfold chosenGroupOrder
  rw [Nat.card_pi]
  have h : ∀ x, Nat.card (GL (Fin (D.r * D.t)) (ResField (D.chosen x))) ≤
      (D.chosen x).q ^ ((D.r * D.t) ^ 2) := fun x ↦ by
    have := card_GL_le (n := Fin (D.r * D.t)) (ResField (D.chosen x))
    rwa [card_ResField, Fintype.card_fin] at this
  have h2 : ∏ x, Nat.card (GL (Fin (D.r * D.t)) (ResField (D.chosen x))) ≤
      ∏ x, (D.chosen x).q ^ ((D.r * D.t) ^ 2) :=
    Finset.prod_le_prod' (fun x _ ↦ h x)
  rw [Finset.prod_pow, D.prod_q_chosenPlace] at h2
  exact_mod_cast h2

/-- `log chosenGroupOrder ≤ (rt)² f log g ≤ Q²`. -/
lemma log_chosenGroupOrder_le : Real.log D.chosenGroupOrder ≤ exp (2 * D.logQ) := by
  have hJ : (0 : ℝ) < D.chosenGroupOrder := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hg : (0 : ℝ) < D.gProd := by exact_mod_cast D.gProd_pos
  have h1 := Real.log_le_log hJ D.chosenGroupOrder_le
  rw [Real.log_pow, Real.log_pow] at h1
  -- the three factors
  obtain ⟨hr1, hr2⟩ := D.r_mem
  have hrt : ((D.r * D.t : ℕ) : ℝ) ^ 2 ≤ 2025 * exp (20 * D.logX) := by
    have ht : (D.t : ℝ) = 5 * D.r := by simp [t]
    push_cast; rw [ht]
    have hr0 : (0 : ℝ) ≤ D.r := Nat.cast_nonneg _
    have h20 : exp (20 * D.logX) = exp (5 * D.logX) ^ 4 := by rw [← exp_nat_mul]; ring_nf
    rw [h20]
    have : (D.r : ℝ) ^ 4 ≤ (3 * exp (5 * D.logX)) ^ 4 := pow_le_pow_left₀ hr0 hr2 4
    nlinarith
  have hf : (D.f : ℝ) ≤ exp (D.logQ + P.c) := by
    have h := D.scaleF.2.2.2
    have hf0 := D.f_pos
    calc (D.f : ℝ) = exp (Real.log D.f) := (exp_log hf0).symm
      _ ≤ _ := exp_le_exp.2 h
  have hgl : Real.log D.gProd ≤ 22 * D.logB := by
    have h0 : (D.gProd : ℝ) ≤ exp D.logB ^ 22 := by
      have := (D.g_mem 0).2; have := (D.g_mem 1).2
      have e : (D.gProd : ℝ) = D.g 0 * D.g 1 := by simp [gProd]
      rw [e, show exp D.logB ^ 22 = exp D.logB ^ 11 * exp D.logB ^ 11 by ring]
      exact mul_le_mul (by assumption) (by assumption) (Nat.cast_nonneg _) (by positivity)
    have := Real.log_le_log hg h0
    rwa [Real.log_pow, Real.log_exp] at this
  have hgl0 : 0 ≤ Real.log D.gProd := Real.log_nonneg (by exact_mod_cast D.gProd_pos)
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := D.scale
  have hc := P.c_ge.1
  set L := Real.log D.logB
  have hB : D.logB = exp L := (Real.exp_log D.scale_pos.2.2.2.1).symm
  have hprod : ((D.r * D.t : ℕ) : ℝ) ^ 2 * (D.f * Real.log D.gProd) ≤
      2025 * exp (20 * D.logX) * (exp (D.logQ + P.c) * (22 * exp L)) := by
    rw [← hB]
    apply mul_le_mul hrt (mul_le_mul hf hgl hgl0 (exp_pos _).le) (by positivity) (by positivity)
  have hcomb : 2025 * exp (20 * D.logX) * (exp (D.logQ + P.c) * (22 * exp L)) =
      44550 * exp (20 * D.logX + (D.logQ + P.c) + L) := by
    simp only [exp_add]
    ring
  have hfin : 44550 * exp (20 * D.logX + (D.logQ + P.c) + L) ≤ exp (2 * D.logQ) := by
    have hgap : 44550 ≤ 2 * D.logQ - (20 * D.logX + (D.logQ + P.c) + L) := by nlinarith
    have h11 : (44550 : ℝ) ≤ exp (2 * D.logQ - (20 * D.logX + (D.logQ + P.c) + L)) := by
      have := add_one_le_exp (2 * D.logQ - (20 * D.logX + (D.logQ + P.c) + L))
      linarith
    calc 44550 * exp (20 * D.logX + (D.logQ + P.c) + L) ≤
        exp (2 * D.logQ - (20 * D.logX + (D.logQ + P.c) + L)) *
          exp (20 * D.logX + (D.logQ + P.c) + L) :=
          mul_le_mul_of_nonneg_right h11 (exp_pos _).le
      _ = exp (2 * D.logQ) := by rw [← exp_add]; ring_nf
  have hcast : ((D.r * D.t : ℕ) : ℝ) ^ 2 = (((D.r * D.t) ^ 2 : ℕ) : ℝ) := by push_cast; ring
  rw [hcast] at hprod
  calc Real.log D.chosenGroupOrder ≤ (((D.r * D.t) ^ 2 : ℕ) : ℝ) * (D.f * Real.log D.gProd) := h1
    _ ≤ _ := hprod
    _ = _ := hcomb
    _ ≤ _ := hfin

instance hasLogUpper_log_chosenGroupOrder :
    D.HasLogUpper (Real.log D.chosenGroupOrder) (2 * D.logQ) := ⟨by
  simp only [↓reduceIte]
  have h0 : 0 ≤ Real.log D.chosenGroupOrder :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _))
  rw [abs_of_nonneg h0]
  exact D.log_chosenGroupOrder_le⟩

end KData

end RealQuadraticHecke
