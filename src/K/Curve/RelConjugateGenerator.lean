import K.Curve.RelThetaProducts
import K.Curve.RelFrameSections

/-!
# The vacuum generator and the conjugation of jets (port of compact
`New/Curve/ConjugateGenerator.lean`, and of `Parameters.norm_gal_vacuumRoot` of
`New/Curve/PeriodDefs.lean`)

* `KHost.bigOmega` (compact `Parameters.bigOmega`, `KData.bigOmega` for the host of a datum),
  `KHost.bigOmega_pos`;
* `KHost.ideleAbs_α`, `KHost.prod_γ_eq`: `|α|_fin = ∏_v |γ|_v = (rd(E)/√d)^f` (readable (5.22),
  (10.10)), from `v(α ᾱ γ) = 0` and `𝔇_{E/ℚ} = (γ √-d)`;
* `KHost.norm_gal_vacuumRoot` (compact `Parameters.norm_gal_vacuumRoot`; readable (5.23)):
  `|σ(s₀)|² = rd(E)/√d`; `KHost.jetScale_ne_zero` (compact name);
* `KParams.card_C_le`, `KHost.card_places_le`: `#C ≤ N`, `f ≤ #G₀ N`;
* `KParams.exists_isJetConjugate_generator` (compact `Parameters.exists_isJetConjugate_generator`;
  readable §10.2, (10.5), (10.7), Fact B.32). The frame is the vacuum frame of the interface
  `KHost.HasFrames` (scalar `(Q_fr N)²`, at most `C_fr N²` vectors, `δ_vac = Q_fr N`) in place of
  the `N₁` powers of `ζ`; the coordinates are `−Tr_{E/K}(γ w̄_j)/(Q_fr N)` (readable (10.5)). The
  constant is explicit, `KParams.jetConstN Cfr Qfr` (`K/Data/RelData.lean`: from the compactness
  bound `cmBoundD d` of the CM theta functions, `#G₀` and the frame constants), uniform in the
  level: it serves every host of every level with frames of constants `Cfr, Qfr` (compact:
  `∃ C, ∀ s`). The frame constants of the host family are the fields `KParams.Cfr, Qfr`, and
  `jetConstN P.Cfr P.Qfr + 2d + 6 ≤ P.c` (`KParams.jetConst_le_c`), so the scale conditions of
  `KData` absorb it (compact: `Parameters.c` contains the generator's constant).
  `KParams.exists_isJetConjugate_generator` is the same statement with the constant hidden.
-/
noncomputable section

open Real NumberField ComplexConjugate Finset

namespace RealQuadraticHecke

namespace KHost

variable {P : KParams} {S c A : ℕ} [NeZero A] (H : KHost P S c A)

/-- The real number `Ω = exp(ℓ) 2π/rd_E` (compact `Parameters.bigOmega`; `KData.bigOmega` for the
host of a datum, `KData.bigOmega_eq`). -/
def bigOmega : ℝ := P.ℓ.exp * (2 * π / rootDiscr H.E)

omit [NeZero A] in
lemma bigOmega_pos : 0 < H.bigOmega := by
  unfold bigOmega
  have := rootDiscr_pos H.E
  positivity

/-- `|α|_fin = ∏_v |γ|_v` (readable (5.22), (10.10)): the idele `α ᾱ γ` is a unit at every finite
place (`KHost.v_α_mul_star_mul_γ`) and `γ` is principal (product formula). -/
lemma ideleAbs_α : ideleAbs (finIdeleIncl H.α) = ∏ v : H.Φ, v (H.γ : H.E) := by
  have hγ0 : (H.γ : H.E) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 H.γ_ne_zero
  set z : (𝔸 H.E)ˣ := finIdeleIncl H.α * star (finIdeleIncl H.α) *
    (Units.mk0 (H.γ : H.E) hγ0).map (toAdele (E := H.E)) with hz
  have h1 : ideleAbs z = ideleAbs (finIdeleIncl H.α) ^ 2 := by
    rw [hz, map_mul, map_mul, ideleAbs_star, ideleAbs_toAdele, mul_one, sq]
  have h2 : ideleAbs z = ∏ v : H.Φ, ‖z.1.1 v‖ ^ 2 := ideleAbs_eq_prod_of_v_eq_one (fun w ↦ by
    simpa [hz] using H.v_α_mul_star_mul_γ w)
  have h3 : ∀ v : H.Φ, ‖z.1.1 v‖ = v (H.γ : H.E) := fun v ↦ by
    simp [hz, ← InfinitePlace.apply]
  rw [h2] at h1
  simp only [h3] at h1
  rw [Finset.prod_pow] at h1
  have hpos : 0 ≤ ∏ v : H.Φ, v (H.γ : H.E) := Finset.prod_nonneg fun v _ ↦ apply_nonneg v _
  exact ((pow_left_inj₀ (ideleAbs_pos).le hpos two_ne_zero).1 h1.symm)

/-- `∏_v |γ|_v = (rd(E)/√d)^f` (readable (5.22)): `γ √-d` generates the different of `E/ℚ`. -/
lemma prod_γ_eq : ∏ v : H.Φ, v (H.γ : H.E) = (rootDiscr H.E / √P.d) ^ numInfPlaces H.E := by
  have h := prod_apply_eq_rootDiscr_pow (H.γ * H.sqrtNegDInE) H.different_eq_span_γ_mul
  have hs : ∀ v : H.Φ, v ((H.γ * H.sqrtNegDInE : 𝓞 H.E) : H.E) = v (H.γ : H.E) * √P.d := by
    intro v
    rw [show ((H.γ * H.sqrtNegDInE : 𝓞 H.E) : H.E) = (H.γ : H.E) * H.sqrtNegDInE from rfl,
      map_mul, H.sqrtNegDInE_coe]
    congr 1
    rw [← mk_Φ v, InfinitePlace.apply, CMHost.phi_algebraMap, QuadField.sqrtNegD_coe, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  simp only [hs, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] at h
  have hd : 0 < √(P.d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast P.d_prime.pos)
  rw [div_pow, eq_div_iff (pow_ne_zero _ hd.ne'), ← h]

lemma norm_chiFin_α : ‖chiFin H.α‖ = (√(ideleAbs (finIdeleIncl H.α)))⁻¹ := by
  simp [chiFin, chiAdelic, Circle.norm_coe]

/-- Every automorphism `σ` of `ℂ` over `K` preserves the absolute value of `s₀`:
`|σ(s₀)|² = rd(E)/√d` (compact `Parameters.norm_gal_vacuumRoot`; readable (5.23), (10.10)). -/
lemma norm_gal_vacuumRoot (σ : ℂ ≃ₐ[QuadField P.d] ℂ) :
    ‖σ H.vacuumRoot‖ ^ 2 = rootDiscr H.E / √P.d := by
  set f := numInfPlaces H.E
  have hf : f ≠ 0 := Fintype.card_ne_zero
  obtain ⟨k, hk, y, -, hy⟩ := WeilData.exists_chiFin_pow_eq_prod H.α
  have hK : σ (chiFin H.α ^ k) = chiFin H.α ^ k := by
    rw [hy, CMHost.prod_phi_eq_norm]
    exact σ.commutes _
  have hσx : ‖σ (chiFin H.α)‖ = ‖chiFin H.α‖ := by
    have := congrArg norm hK
    rw [map_pow, norm_pow, norm_pow] at this
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hk.ne').1 this
  have hvac : σ H.vacuumRoot ^ f = σ ((chiFin H.α)⁻¹) := by
    rw [← map_pow, vacuumRoot]
    congr 1
    exact Complex.cpow_nat_inv_pow _ hf
  have h2f : (‖σ H.vacuumRoot‖ ^ 2) ^ f = (rootDiscr H.E / √P.d) ^ f := by
    rw [← pow_mul, mul_comm, pow_mul, ← norm_pow, hvac, map_inv₀, norm_inv, hσx, H.norm_chiFin_α,
      inv_inv, Real.sq_sqrt ideleAbs_pos.le, H.ideleAbs_α, H.prod_γ_eq]
  exact (pow_left_inj₀ (by positivity) (div_nonneg (rootDiscr_pos _).le (Real.sqrt_nonneg _))
    hf).1 h2f

/-- The scale `per` of the derivatives is nonzero (compact `Parameters.jetScale_ne_zero`). -/
@[simp] lemma jetScale_ne_zero : H.jetScale ≠ 0 := by
  simpa [jetScale, periodFactor, ne_of_gt, rootDiscr_pos, NeZero.ne] using
    (congr($(H.norm_gal_vacuumRoot 1) / $(P.cmCurve.chowla_selberg.choose_spec.2 1) ≠ 0)).mpr

/-- `#C ≤ N`. -/
lemma _root_.RealQuadraticHecke.KParams.card_C_le (P : KParams) (S c A : ℕ) [NeZero A] :
    Fintype.card (P.C S c A) ≤ P.Ns S c A := by
  simp only [KParams.C, Host.CentralKernel, Fintype.card_prod, ZMod.card_units_eq_totient]
  unfold KParams.Ns Host.towerModulus
  have h1 := Nat.totient_le (P.q ^ S)
  have h2 := Nat.totient_le (P.rt ^ c)
  have h3 := Nat.totient_le A
  have h4 : 1 ≤ P.Npr := P.Npr_pos
  calc (P.q ^ S).totient * (P.rt ^ c).totient * A.totient ≤ P.q ^ S * P.rt ^ c * A := by gcongr
    _ = 1 * (P.q ^ S) * P.rt ^ c * A := by ring
    _ ≤ P.Npr * P.q ^ S * P.rt ^ c * A := by gcongr

/-- The number of places of the host is at most `#G₀ · N` (`#C ≤ N`). -/
lemma card_places_le : (Fintype.card H.Φ : ℝ) ≤ Fintype.card P.G₀ * P.Ns S c A := by
  rw [CMHost.card_places, Fintype.card_prod]
  have := P.card_C_le S c A
  push_cast
  rw [mul_comm]
  gcongr

end KHost

open NeZero Space CMLattice Submodule MvPowerSeries Fintype Set Notation in
/-- **Integral bounded scaled vacuum values and the conjugation of jets of the vacuum generator**
(compact `Parameters.exists_isJetConjugate_generator`; readable §10.2, (10.5), (10.7), Fact B.32).
The constant `C` is uniform in the level: it depends only on the fixed parameters and on the frame
constants `Cfr, Qfr` of the interface `KHost.HasFrames` (compact: `∃ C, ∀ s`, the frames being
powers of `ζ`). Decision (in place of fields of `KParams`): the frame constants are quantified
before `C`, so that `C` serves every host of every level with frames of constants `Cfr, Qfr`; the
host family is to provide `HasFrames Cfr Qfr` with fixed `Cfr, Qfr` (readable §10.1–10.2). -/
lemma KParams.isJetConjugate_generator (P : KParams) (Cfr Qfr : ℕ) :
    ∀ {S cr A : ℕ} [NeZero A] (H : KHost P S cr A), H.HasFrames Cfr Qfr →
    ∃ B : (ℂ ≃ₐ[QuadField P.d] ℂ) → 𝔸f H.E, ∀ {n : Type} [Fintype n] {ε}
    (V : Space H.E n ε) [V.IsStd], (∃ c ≠ 0, (∀ p [Fact p.Prime] [PadicPlace p] x,
      ‖ιₚ (c * V.vacElem (finVec x))‖ ≤ 1) ∧ ∀ (σ : ℂ ≃ₐ[QuadField P.d] ℂ) x,
      ‖σ (c * V.vacElem (finVec x))‖ ≤ rexp (P.jetConstN Cfr Qfr * P.Ns S cr A ^ 2) ^ card n) ∧
    ∃ F ∈ V.finitePart, V.θ F = 1 ∧ V.finitePart ≤ span ℂ (.range fun x ↦ V.ϱ (finVec x) F) ∧
      ∀ σ : ℂ ≃ₐ[QuadField P.d] ℂ, ∃ t, ∃ F' ∈ V.finitePart, ‖t‖ ^ 2 = H.bigOmega⁻¹ ∧ ∀ x,
        IsJetConjugate σ (H.placePerm σ) H.jetScale t (V.ϱ (finVec x) F)
          (V.ϱ (finVec (B σ • x)) F') := by
  choose Ω hA e he β a hb HC using (complex_multiplication_theta _ · P.latticeModule_cmCurve)
  obtain ⟨p, hp, hm⟩ := cmBoundD_spec P.d
  set M := cmBoundD P.d with hMdef
  intro S cr A _ H hFr
  refine ⟨finAdeleIncl .. ∘ β, fun {n} [hn : Fintype n] {ε} V [hV : V.IsStd] ↦ ?_⟩
  obtain ⟨Iv, _, wv, hwv, hcard, -⟩ := hFr.vacuum_frame
  let N := P.Ns S cr A
  let Q₀ := Qfr * N
  have hQfr : Qfr ≠ 0 := by have := hFr.one_lt_Qfr; omega
  have hQ₀ : Q₀ ≠ 0 := Nat.mul_ne_zero hQfr (P.Ns_pos S cr A).ne'
  have fr (e : ℕ+) := H.exists_finitePart_of_isTightFrame V ((Q₀ * e : ℕ) : 𝓞 (QuadField P.d))
    (pow_ne_zero 2 (Nat.mul_ne_zero hQ₀ e.ne_zero)) (by simp [sq]) hwv (fun _ ↦ (1, 0))
    (by simp)
  obtain ⟨F, W, hF, hI, K, x, m, -, hJ, hs⟩ := fr 1 P.omega₀_mem_cmCurve_lattice
    (by simp [QuadField.area_eq_of_eq_scaledIdeal P.latticeModule_cmCurve, field, Q₀, N, hQfr])
  have h1 := by simpa [monomialSection] using (hF 0).1
  obtain ⟨j, hj⟩ := by simpa [h1] using
    (congr(V.dataInner V.vacElem $(hs V.θ)).symm.trans (map_sum ..)).trans ∘ sum_eq_zero
  have hc := (hs ((m⁻¹ : ℂ) • V.dataInner V.vacElem ∘L V.ϱ (finVec (-x j)))).symm
  set c : ℂ := _ * _
  simp [hj, ↓rho_finVec, congr($(V.heisRep_right_rho _) _) ▸ (V.dataInner_rho_of_vacElem _).trans
    ((adelicSum ..).vac_equiv _), realVac, stdLattice.finVac, ← sum_filter] at hc
  refine have c0 := by simp [c, hj]
    (forall_and.1 fun σ ↦ ?_).imp (⟨c, c0, ?_, ·⟩) (⟨F, W, h1, ?_, ·⟩)
  refine (fr (e σ) (he σ) (by simp [hA, field, Q₀, N])).elim fun _ ⟨W', h', _⟩ ↦
    (fun J ↦ ⟨fun _ ↦ ?_, σ H.periodFactor / Ω σ * P.areaScale, _, W', ?_,
    J⟩) (denseRange_finiteImage.induction_on · ⟨(isLocallyConstant_rho_finVec
    W).comp₂ ((isLocallyConstant_rho_finVec W').comp_continuous (by fun_prop)) (IsJetConjugate _ _ _
    _) Not⟩ fun γ ↦ ?_)
  any_goals simp_rw [← V.smul_apply, hc, ← θ_ϱ, map_sum]
  · grw [norm_sum_le, sum_le_card_nsmul _ _ (M.exp ^ _), card_le_univ, hJ]; swap
    simp_intro .. [↓rho_finVec, by simpa [rho_finVec_mem_finitePart, W, W'] using
      (congrArg constantCoeff <| J ·)]
    rw [← θ_ϱ, ← (exists_finiteImage_approx W' _).choose_spec.2, (h' _).1, norm_prod,
      ← prod_const]; gcongr
    grw [← add_one_le_exp, ← hm
      ⟨_, ⟨⟨σ • ⟨_, p.mem_rootSet.2 hp⟩, exists_galConjugate ..⟩, rfl⟩, _, rfl⟩]; bound
    simp
    have hQpos : (0 : ℝ) < Q₀ := by exact_mod_cast Nat.pos_of_ne_zero hQ₀
    have hQ1 : (1 : ℝ) ≤ Q₀ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hQ₀
    have hlog0 : 0 ≤ Real.log (Q₀ : ℝ) := Real.log_nonneg hQ1
    have hQ : (Q₀ : ℝ) = Qfr * N := by simp [Q₀, N]
    have hlogQ : Real.log (Q₀ : ℝ) ≤ Qfr * N := by
      have := Real.log_le_sub_one_of_pos hQpos
      linarith
    have hM : M ≤ ⌈M⌉₊ := Nat.le_ceil M
    have hf : (Fintype.card (InfinitePlace H.E) : ℝ) ≤ Fintype.card P.G₀ * N := H.card_places_le
    have hI : (Fintype.card Iv : ℝ) ≤ Cfr * N ^ 2 := by exact_mod_cast hcard
    have P1 : (Fintype.card (InfinitePlace H.E) : ℝ) * Real.log Q₀ ≤
        (Fintype.card P.G₀ * N) * (Qfr * N) := mul_le_mul hf hlogQ hlog0 (by positivity)
    have P2 : (Fintype.card Iv : ℝ) * M ≤ (Cfr * N ^ 2) * ⌈M⌉₊ :=
      (mul_le_mul_of_nonneg_left hM (by positivity)).trans
        (mul_le_mul_of_nonneg_right hI (by positivity))
    have P3 : (4 * Fintype.card P.G₀ * Qfr + Cfr * ⌈M⌉₊ : ℝ) ≤
        (⌈M⌉₊ + 4) * (Cfr + 1) * (Qfr + 1) * (Fintype.card P.G₀ + 1) := by
      have a1 : (0 : ℝ) ≤ ⌈M⌉₊ := by positivity
      have a2 : (0 : ℝ) ≤ Cfr := by positivity
      have a3 : (0 : ℝ) ≤ Qfr := by positivity
      have a4 : (0 : ℝ) ≤ Fintype.card P.G₀ := by positivity
      nlinarith [mul_nonneg a1 a2, mul_nonneg a3 a4, mul_nonneg (mul_nonneg a1 a2) a3,
        mul_nonneg (mul_nonneg a1 a2) a4, mul_nonneg (mul_nonneg a3 a4) a1,
        mul_nonneg (mul_nonneg a3 a4) a2, mul_nonneg (mul_nonneg (mul_nonneg a1 a2) a3) a4,
        mul_nonneg a1 a3, mul_nonneg a1 a4, mul_nonneg a2 a3, mul_nonneg a2 a4]
    rw [← pow_mul, ← Real.exp_log hQpos, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
      ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    have hk : (0 : ℝ) ≤ Fintype.card n := by positivity
    have hN2 : (0 : ℝ) ≤ (N : ℝ) ^ 2 := by positivity
    simp only [KParams.jetConstN, ← hMdef]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left P1 hk, mul_le_mul_of_nonneg_left P2 hk,
      mul_le_mul_of_nonneg_left P3 (mul_nonneg hk hN2)]
  convert congr($(H.norm_gal_vacuumRoot σ) * π / $(P.cmCurve.chowla_selberg.choose_spec.2
    σ)) <;> clear * - hA <;> simp [hA, KHost.periodFactor, KParams.areaScale, KHost.bigOmega,
    KParams.ℓ, div_pow, mul_pow, pi_nonneg] <;> field [ne]
  let t i j := -Algebra.trace (QuadField P.d) H.E (γ i * star (wv j)) / Q₀
  choose T g h₂ using ((hb σ).frequently ((by fun_prop :
    ContinuousAt (finAdeleIncl _ H.E · • finiteImage γ) _).eventually
    ((isLocallyConstant_rho_finVec W').eventually_eq _))).forall_exists_of_atTop (image₂ t ⊤ ⊤)
  erw [← h₂, adeleMap_algebraMap, algebraMap_smul, ← map_smul]
  simp [IsJetConjugate, hF, ↓h', map_subst, PowerSeries.subst, rename_eq_subst,
    subst_comp_subst_apply]
  congr! 3 with i
  · simp [← rename_eq_subst, linearSeries, ↓smul_eq_C_mul]
    apply Fintype.sum_equiv ((H.placePerm σ).prodCongr 1); rintro ⟨⟩
    simp [KHost.jetScale, starRingEnd_apply, ← map_star_complex, CMHost.placePerm_spec,
      apply_ite σ, ← smul_eq_C_mul]; field_simp
  convert! HC σ T (t i.2 i.1) (g (by simp)) using 2 <;>
    simp [t, monomialSection, CMHost.coe_trace_eq_sum, mul_assoc, ← mul_sum] <;> field_simp
  · simp [IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg, ↓rho_finVec, *, finitePart,
      span_le, (eq_inv_smul_iff₀ c0).2 hc, finHeisOp, smul_sum, smul_smul, sum_smul_mem,
      mem_span_of_mem]
  · simp [IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg, ↓rho_finVec, *, finitePart,
      span_le, (eq_inv_smul_iff₀ c0).2 hc, finHeisOp, smul_sum, smul_smul, sum_smul_mem,
      mem_span_of_mem]

open NeZero Space CMLattice Submodule MvPowerSeries Fintype Set Notation in
/-- `KParams.isJetConjugate_generator` with its constant hidden (the earlier form of the statement,
compact `Parameters.exists_isJetConjugate_generator`). -/
lemma KParams.exists_isJetConjugate_generator (P : KParams) (Cfr Qfr : ℕ) : ∃ C : ℕ,
    ∀ {S cr A : ℕ} [NeZero A] (H : KHost P S cr A), H.HasFrames Cfr Qfr →
    ∃ B : (ℂ ≃ₐ[QuadField P.d] ℂ) → 𝔸f H.E, ∀ {n : Type} [Fintype n] {ε}
    (V : Space H.E n ε) [V.IsStd], (∃ c ≠ 0, (∀ p [Fact p.Prime] [PadicPlace p] x,
      ‖ιₚ (c * V.vacElem (finVec x))‖ ≤ 1) ∧ ∀ (σ : ℂ ≃ₐ[QuadField P.d] ℂ) x,
      ‖σ (c * V.vacElem (finVec x))‖ ≤ rexp (C * P.Ns S cr A ^ 2) ^ card n) ∧
    ∃ F ∈ V.finitePart, V.θ F = 1 ∧ V.finitePart ≤ span ℂ (.range fun x ↦ V.ϱ (finVec x) F) ∧
      ∀ σ : ℂ ≃ₐ[QuadField P.d] ℂ, ∃ t, ∃ F' ∈ V.finitePart, ‖t‖ ^ 2 = H.bigOmega⁻¹ ∧ ∀ x,
        IsJetConjugate σ (H.placePerm σ) H.jetScale t (V.ϱ (finVec x) F)
          (V.ϱ (finVec (B σ • x)) F') :=
  ⟨P.jetConstN Cfr Qfr, P.isJetConjugate_generator Cfr Qfr⟩

end RealQuadraticHecke
