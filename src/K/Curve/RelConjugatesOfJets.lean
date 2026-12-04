import K.Curve.RelIntegralVacuum
import New.Curve.ConjugatesOfJets

/-!
# Standard data and the integrality of jets (partial port of compact
`New/Curve/ConjugatesOfJets.lean`)

For frames of constants `Cfr, Qfr` (`KHost.HasFrames`): `KHost.integralAfter.of_integral`,
`KHost.finHeisOp_mem_standardData`, `KHost.omega_mem_standardData`, `KHost.norm_jetSeries_le`
(hypothesis `H.HasFrames Cfr Qfr`; the frame of length `M²`, `M = p C_fr N^{18} + 1` prime to `p`,
is that of `HasFrames.exists_isTightFrame` in place of compact's `exists_isTightFrame` with
`M = p (dN₁)⁶ + 1`), `KHost.norm_jet_jetSeries_le_one` (compact names; the proofs are compact's).

Also, below: `Kernel.raisesE`, `Kernel.smul_mem_raisesE` (compact `Kernel.raises`,
`Kernel.smul_mem_raises`, stated for any field with `[CMType E] [WeilData E]`, since compact's are tied
to `P.E s`), `KHost.pairWeil_mem_standardData`, `KHost.mem_raises_of_jet_bound`,
`KHost.mem_raises_of_standardData`, `KHost.mem_raises_of_dvd`, `KParams.cJet`, `KParams.cJet_le_c`,
`KHost.exists_semilinear_isJetConjugate` (compact's `N₁` replaced by an integer `M` with `γ ∣ M`,
`#Φ ≤ M`, `N ≤ M`, e.g. from `KHost.γ_dvd_le`). With these, all of compact
`Curve/ConjugatesOfJets` is ported; every declaration depends only on propext, Classical.choice,
Quot.sound.
-/
noncomputable section

open CMLattice Fintype Function stdLattice LinearMap Matrix MvPowerSeries NeZero Real Space
  Submodule Subtype NumberField

namespace RealQuadraticHecke

namespace KHost

variable {P : KParams} {S c A : ℕ} [NeZero A] (H : KHost P S c A) (Cfr Qfr : ℕ)

omit [NeZero A] in
/-- (compact `Parameters.integralAfter.of_integral`) -/
lemma integralAfter.of_integral {n : Type} [Fintype n] {δ S'} :
    stdLattice H.E n ≤ H.integralAfter δ S' :=
  fun _ h i w _ ↦ mem_Ô.1 (mul_mem (coe_mem_Ô (algebraMap _ _ δ)) (h i)) w

/-- The standard data are stable under `ϱ(x)` for `δx` integral above `p` (compact
`Parameters.finHeisOp_mem_standardData`). -/
lemma finHeisOp_mem_standardData {n : Type} [Fintype n] {ε} {V : Space H.E n ε} {p : ℕ}
    [q : Fact p.Prime] [PadicPlace p] {δ f x} (h : x ∈ H.integralAfter δ (↑p ∈ ·.1)) :
    f ∈ H.standardData Cfr Qfr V δ → V.finHeisOp x f ∈ H.standardData Cfr Qfr V δ := by
  apply span_induction <;> simp_all [add_mem, smul_mem, finHeisOp_finHeisOp]
  use fun _ k ↦
    smul_mem _ (⟨_, (H.norm_map_psi₀ ..).le⟩ : embValRing) (subset_span ⟨_, add_mem h k, rfl⟩)

/-- `ω(1, g)` preserves the standard data for `g` integral above `p` (compact
`Parameters.omega_mem_standardData`). -/
lemma omega_mem_standardData {n : Type} [Fintype n] {ε} {V : Space H.E n ε} {p : ℕ}
    [q : Fact p.Prime] [PadicPlace p] {δ f g} (hg : g ∈ integralAbove n p)
    (hf : f ∈ H.standardData Cfr Qfr V δ) : V.ω (1, g) f ∈ H.standardData Cfr Qfr V δ :=
  have m {x} (h : x ∈ H.integralAfter (n := n) δ (↑p ∈ ·.1)) :
      g.1.1 *ᵥ x ∈ H.integralAfter δ (↑p ∈ ·.1) := fun i w e ↦ by
    simpa [Finset.mul_sum, mulVec, dotProduct, mul_left_comm] using!
      (mulVec_mem_intVectors_iff (hg w e)).2 (h · w e) i
  span_induction (by simp [intVacuum, omega_vacElem_sum,
    smul_comm (_ ^ _)]; exact fun _ h ↦ smul_mem _ (⟨_, show ‖_‖ ≤ 1 by simp_all
    [Parameters.norm_finMultiplier_eq_one, ← Complex.mul_conj', ← finMultiplier_inv]⟩ : embValRing) (by
    simpa only [← map_smul, smul_finsum] using! H.finHeisOp_mem_standardData Cfr Qfr (m h)
      (finsum_induction _ (by simp) (by bound) fun q ↦ subset_span ⟨_, m
        (integralAfter.of_integral H q.out.2), rfl⟩)))
    (by simp) (by aesop) (by aesop) hf

/-- Let `V` be standard, `f` standard data for `ι` and `δ`, and `L` a `ℂ`-linear form on power
series. If `|ι L(Θ)| ≤ r` whenever `ιΘ` is a theta product in `KHost.thetaProducts` with scale
`c·s₁`, then `|ι L| ≤ r` at the Taylor series of `f` scaled by `c·per` (compact
`Parameters.norm_jetSeries_le`; the frame of large length prime to `p` is that of
`KHost.HasFrames.exists_isTightFrame`, threshold `C_fr N^{18}`, readable (10.4)). -/
lemma norm_jetSeries_le (hFr : H.HasFrames Cfr Qfr) {n : Type} [Fintype n] {ε}
    {V : Space H.E n ε} {p : ℕ} [q : Fact p.Prime] [PadicPlace p] {δ f}
    [V.IsStd] (hf : f ∈ H.standardData Cfr Qfr V δ) (sc : ℂ) (L : _ →ₗ[ℂ] ℂ) {r : NNReal}
    (HL : ∀ Θ, .map ιₚ Θ ∈ H.thetaProducts δ ‖ιₚ (sc * H.periodFactor)‖ n → ‖ιₚ (L Θ)‖ ≤ r) :
    ‖ιₚ (L (V.jetSeries (sc * H.jetScale) f))‖ ≤ r := by
  let M := p * (Cfr * P.Ns S c A ^ 18) + 1
  have hle : Cfr * P.Ns S c A ^ 18 * (0 + 1) ≤ M * M := by
    have : 1 ≤ M := Nat.le_add_left _ _
    calc Cfr * P.Ns S c A ^ 18 * (0 + 1) ≤ p * (Cfr * P.Ns S c A ^ 18) := by
          rw [zero_add, mul_one]; exact Nat.le_mul_of_pos_left _ q.1.pos
      _ ≤ M := Nat.le_succ _
      _ ≤ M * M := Nat.le_mul_of_pos_left _ this
  obtain ⟨hM, _, _, w, k, hw, -⟩ := (by simp [M] : p.Coprime M), hFr.exists_isTightFrame hle p
  obtain ⟨F, hW, hF, -, K, y, _, hy, _, hs⟩ := H.exists_finitePart_of_isTightFrame V
    ((M : ℕ) : 𝓞 (QuadField P.d)) (by simp : M * M ≠ 0) (by simp) hw.repeat_vectors
    (fun _ ↦ (1, 0)) (by simp) P.omega₀_mem_cmCurve_lattice
    (by simp [QuadField.area_eq_of_eq_scaledIdeal P.latticeModule_cmCurve])
  apply span_le (p :=
    (Valuation.leSubmodule _ r).comap (.restrictScalars _ (L ∘ₗ V.jetSeries _))).2 _ hf
  rintro _ ⟨x, h, rfl⟩
  simp_rw [intVacuum, ← by simpa [by simpa [monomialSection] using hF 0, mul_div_cancel₀, *] using
         hs <| (H.vacuumScale Cfr Qfr ^ card n / card K) • V.θ, map_sum, map_smul]
  refine sum_mem fun j _ ↦ smul_mem _ (⟨_, mul_mem (by simp) (by simpa [hM.norm_natCast_eq_one,
    intVacuum] using (H.norm_intVacuum_le_one Cfr Qfr hFr) : ‖_‖ ≤ 1)⟩ : embValRing)
    (?_ : ‖_‖ ≤ r)
  have ⟨γ, hγ, e⟩ := exists_finiteImage_approx hW (x + -y j)
  simp [finHeisOp, semichar, ↓rho_finVec, ← e]
  have ⟨_, h', hN⟩ := exists_forall_mul_mem_Ô
    (finiteImage (algebraMap (QuadField P.d) _ δ * M • γ ·))
  obtain ⟨_, m, _, ⟨⟩⟩ := WfDvdMonoid.max_power_factor h' q.1
  use HL _ ⟨_, _, _, _, m * M * M, _ / M / _ * (_ * _), _, hw.repeat_vectors, by
    simp [hF, PowerSeries.map_subst, linearSeries, smul_eq_C_mul, apply_ite, monomialSection]
    rfl, by grind [q.1.dvd_mul, q.1.coprime_iff_not_dvd], by simp [hM.norm_natCast_eq_one,
    KHost.jetScale, field], fun (i, t) ↦ by
      convert neg_mem (mul_mem_of_quadInt _
    (H.herm_mem_quadInt (x := _ * m • M • _)
    (mem_Ô.2 fun w ↦ by_cases (by simpa [finiteImage, add_sub, -smul_eq_mul] using nsmul_mem
                                    (sub_mem (nsmul_mem (add_mem h
                                      (integralAfter.of_integral H hγ))
    M) (integralAfter.of_integral H (hy j))) m t w ·) (by simpa [by simpa using v_algebraMap_eq_one ·,
    finiteImage, (mul_left_comm _ m.cast)] using (mem_Ô.1 (hN t) w))) (hw.1 i.1))
    P.omega₀_mem_cmCurve_lattice); simp [← Finset.mul_sum, mul_assoc, field]⟩

/-- Integrality of jets (compact `Parameters.norm_jet_jetSeries_le_one`). -/
lemma norm_jet_jetSeries_le_one (hFr : H.HasFrames Cfr Qfr) {n : Type} [Fintype n] {ε}
    {V : Space H.E n ε} [V.IsStd] {p} [Fact p.Prime] [PadicPlace p] {δ : 𝓞 (QuadField P.d)}
    (h0 : δ ≠ 0) {f} (hf : f ∈ H.standardData Cfr Qfr V δ) {Q Q'} : .map
    embValRing.subtype Q = Q' →
      ‖ιₚ (jet ℂ Q' (V.jetSeries (star ↑δ * P.d * H.jetScale) f))‖ ≤ 1
  | rfl => H.norm_jetSeries_le Cfr Qfr hFr hf _ _ (r := 1)
      fun _ ⟨_, _, _, _, m, _, _, hw, _, hk, _, hy⟩ ↦ by
    have := hk.2.norm_natCast_eq_one ℂ_[p]
    simpa [map_jet, *] using! P.cmCurve.jet_theta_prod_integral (by simpa [apply_ite, ite_apply,
      field, *, ne] using (fun _ _ ↦ H.norm_periodFactor_mul_conj_le_one (hw.1 _))) ⟨m * δ,
      rfl⟩ (by clear * - h0 this; aesop) hy Q

end KHost

end RealQuadraticHecke

/-! ### Gauge-raising data (compact `Kernel.raises`, `Kernel.smul_mem_raises`, for any CM field)

Compact states these for its host `P.E s`; the definitions only use the Weil datum of the field, so
they are stated here for every field `E` with `[CMType E] [WeilData E]`. -/

section raises

variable {E n n' : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [Fintype n']
  {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e ea : NumberField.InfinitePlace E → ℤ}
  {K : Subgroup (Gf E n)} {p : ℕ} [Fact p.Prime] [PadicPlace p] {S : Type*} [AddCommGroup S]
  [Module ℂ S] (k : Kernel n n' κ e ea K S)

/-- The additive monoid of data `Φ` such that, for all `g, h, ξ`, the gauge of `ker(ω(g,h)Φ)ξ` at
`hd'` is at most `max(c,0)` times the gauge of `ξ` at `gd` (compact `Kernel.raises`, for any
field). -/
def _root_.Kernel.raisesE (d : Gf E n) (d' : Gf E n') (c : ℝ) : AddSubmonoid S := by
  use! {Φ | ∀ g h ξ, weylGauge _ ea (h * d') (k.jetMatrix (k.ω (g, h) Φ) ξ) ≤ max c 0 * weylGauge κ
    e (g * d) ξ} <;> simp_all [weylGauge, (IsUltrametricDist.norm_add_le_max ..).trans, mul_nonneg]

/-- (compact `Kernel.smul_mem_raises`, for any field) -/
lemma _root_.Kernel.smul_mem_raisesE {c c' : ℝ} {Φ : S} {d : Gf E n} {d' : Gf E n'} {z : ℂ}
    (h : Φ ∈ k.raisesE d d' c) (H : ‖ιₚ z‖ * c ≤ c') : z • Φ ∈ k.raisesE d d' c' := by
  intro _ _ _; simp [weylGauge_smul]; grw [h ..,
  ← H] <;> simp [weylGauge, mul_max_of_nonneg, ← mul_assoc]

end raises

namespace RealQuadraticHecke

namespace KHost

open CMLattice Fintype Function stdLattice LinearMap Matrix MvPowerSeries NeZero Real Space
  Submodule Subtype NumberField

variable {P : KParams} {S c A : ℕ} [NeZero A] (H : KHost P S c A) (Cfr Qfr : ℕ)
  {n n' : Type} [Fintype n] [Fintype n'] {κ : InfinitePlace H.E → ℕ → ℕ}
  {e ea eb : InfinitePlace H.E → ℤ} {cs : ℂ} {K : Subgroup (Gf H.E n)}
  {a b : AutChar H.E} {ψ ψ' : (w : FinPlace H.E) → MulChar (ResField w) ℂ}
  {ha : a.HasWeight ea ψ} {hb : b.HasWeight eb ψ'} {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {hκ : IsLiftWeight n n' κ eb e}

/-- For characters `a, b` with given weights and tame parts, the action `ω` of a pair `(g, h)` of
finite points integral above `p` preserves the standard data on `Hom(I_n, I_{n'})` (compact
`Parameters.pairWeil_mem_standardData`). -/
lemma pairWeil_mem_standardData {δ f} (ha : a.HasWeight e ψ) (hb : b.HasWeight ea ψ')
    (hf : f ∈ H.standardData Cfr Qfr ((stdSpace H.E n).hom (stdSpace H.E n')) δ) {g h}
    (hg : g ∈ integralAbove n p) (hh : h ∈ integralAbove n' p) :
    pairWeil (stdSpace H.E n) (stdSpace H.E n') a b ((1, g), 1, h) f ∈
      H.standardData Cfr Qfr ((stdSpace H.E n).hom (stdSpace H.E n')) δ :=
  (H.standardData Cfr Qfr _ δ).smul_mem
    ⟨_, show ‖_‖ ≤ 1 by simp [AutChar.HasWeight.norm_padic_det, *]⟩
    (G.onHom_fin g h ▸ H.omega_mem_standardData Cfr Qfr (by simp_all [localLevel]) hf)

/-- Theta kernel of scale `c`, `Ψ` standard, `x, y` integral above `p`, `d` diagonal `(u_τ)` under
`adeleExtension` at each `τ`. If all jet entries of all standard `f`, weighted by the `u_τ`, have
`p`-adic norm `≤ B`, then `ω(1, x d y) Ψ` multiplies gauges by at most `max(B, 0)` (compact
`Parameters.mem_raises_of_jet_bound`). -/
lemma mem_raises_of_jet_bound {Ψ δ}
    (hΦ : Ψ.1 ∈ H.standardData Cfr Qfr ((stdSpace H.E n).hom (stdSpace H.E n')) δ) {x d y}
    (hx : x ∈ integralAbove _ p) (hy : y ∈ integralAbove _ p) {u : _ → _}
    (hu : ∀ τ, d.1.1.map (adeleExtension (weightEmbedding ιₚ τ)) = diagonal (u τ)) {B}
    (h : ∀ f ∈ H.standardData Cfr Qfr ((stdSpace H.E n).hom (stdSpace H.E n')) δ, ∀ i' i,
      (∏ τ, (∏ b, ‖u τ b‖) ^ ea τ * ∏ h, ∏ j, ∏ t, ‖u τ ((i' τ).1 h j t)‖) * ‖ιₚ (schurJet κ
      (((stdSpace _ n).hom (stdSpace ..)).jetSeries cs f) i' i)‖ ≤ B) :
    let k := thetaKernel hκ cs ha hb K
    k.ω (1, x * d * y) Ψ ∈ k.raisesE 1 1 B := fun g g' ξ ↦ by
  obtain ⟨⟨γ, k, -⟩, ε, _, hd⟩ := exists_mul_mem_integralAbove p g 1,
    exists_mul_mem_integralAbove p (g' * x * d) d
  rw [← weylGauge_embFin, ← Kernel.equivariant _ γ ε, ← weylGauge_mul _ (div_mem hx hd),
    ← weylGauge_embFin _ γ, ← weylGauge_mul _ (inv_mem k)]
  simp_all (maxDischargeDepth := 4) [-smul_mulVec, thetaKernel, rep_apply_apply, ιₚ.map_mulVec,
    ← mul_assoc, weylGauge, comp_def, weylRep, norm_mulVec_le, Units.smul_def, mul_mem,
    schur_diagonal_eq_prod, H.pairWeil_mem_standardData Cfr Qfr ha hb]

/-- For a theta kernel of scale `c·per` and `δ ≠ 0`, a standard datum multiplies gauges by at most
`|ι(c)/ι(δ̄ d)|^L`, `L` the number of boxes of `κ` in columns of height below `|n'|` (compact
`Parameters.mem_raises_of_standardData`; the host has frames of constants `Cfr, Qfr`). -/
lemma mem_raises_of_standardData (hFr : H.HasFrames Cfr Qfr) {Φ δ} (h0 : δ ≠ 0)
    (hΦ : Φ.1 ∈ H.standardData Cfr Qfr ((stdSpace H.E n).hom (stdSpace H.E n')) δ) :
    Φ ∈ (thetaKernel hκ (cs * H.jetScale) ha hb K).raisesE 1 1
      ((‖ιₚ cs‖ / ‖ιₚ (star ↑δ * P.d)‖) ^ boxes κ (card n')) := by
  have : P.d ≠ 0 := P.d_prime.ne_zero
  convert H.mem_raises_of_jet_bound Cfr Qfr hΦ (x := 1) (d := 1) (y := 1) (u := 1) _
    _ _ fun _ hf i' i ↦ .trans _ (mul_le_of_le_one_left (a := ‖ιₚ
    (schurJet κ _ i' i)‖) _ (H.norm_jet_jetSeries_le_one Cfr Qfr hFr h0 hf
      (.trans (map_schur hκ.1 (.X ⟨·, ·, ·⟩) _ i' i) _))) <;>
    simp [field, *, mul_pow, div_pow, schurJet_jetSeries_eq_smul hκ (_ * _)]

/-- If `d·f` is standard for `N`, `c` is `p`-adically integral and `d (N d_K)^L` divides `M`, then
the theta kernel of scale `c·per` with datum `M·f` does not increase `p`-adic gauges (compact
`Parameters.mem_raises_of_dvd`). -/
lemma mem_raises_of_dvd (hFr : H.HasFrames Cfr Qfr) {N d M : ℕ} [NeZero N] f
    (hf : (d : ℂ) • f.1 ∈ H.standardData Cfr Qfr ((stdSpace H.E n).hom (stdSpace H.E n')) N)
    (hc : ‖ιₚ cs‖ ≤ 1) (hM : d * (N * P.d) ^ boxes κ (card n') ∣ M) :
    (M : ℂ) • f ∈ (thetaKernel hκ (cs * H.jetScale) ha hb K).raisesE 1 1 1 := by
  rw [hM.choose_spec, mul_rotate, Nat.cast_mul, mul_smul]
  have : P.d ≠ 0 := P.d_prime.ne_zero
  use Kernel.smul_mem_raisesE _ (H.mem_raises_of_standardData Cfr Qfr hFr out hf)
    (by have := @ne ℕ _; grw [hc]; simp [IsUltrametricDist.norm_natCast_le_one, mul_pow, field, *])

end KHost

/-- The constant of `KHost.exists_semilinear_isJetConjugate` (the part of compact `Parameters.c`
used there): the explicit uniform constant `KParams.jetConstN` of `KParams.isJetConjugate_generator`
for frames of constants `Cfr, Qfr`, plus `2d + 6`. -/
def KParams.cJet (P : KParams) (Cfr Qfr : ℕ) : ℝ :=
  P.jetConstN Cfr Qfr + (2 * P.d + 6)

/-- The jet constant of the host family is bounded by `P.c` (from `KParams.jetConst_le_c`). -/
lemma KParams.cJet_le_c (P : KParams) : P.cJet P.Cfr P.Qfr ≤ P.c := P.jetConst_le_c

namespace KHost

open CMLattice Fintype Function stdLattice LinearMap Matrix MvPowerSeries NeZero Real Space
  Submodule Subtype NumberField

variable {P : KParams} {S c A : ℕ} [NeZero A] (H : KHost P S c A) (Cfr Qfr : ℕ)
  {n : Type} [Fintype n]

attribute [local simp] smul_eq_C_mul IsJetConjugate

/-- **Conjugates of jets** (compact `Parameters.exists_semilinear_isJetConjugate`). For `V`
standard of rank `n`, `R ∩ R̄ = ∅` and `σ ∈ Aut(ℂ/K)`, there are `|t|² = 1/Ω`, `c ≠ 0`, a
norm-one finite adele `z` and a `σ`-semilinear `L` such that `σ(T_per f) = T_t(Lf)` (places
permuted), `Lω(g)f = (σΔ(g)/Δ(g))ω(g)Lf`, `|Lϱ(αx)ω(g)θ°| ≤ exp(C(M n + 1)²)` everywhere, and
`L(Ψ⊗vac) = cω(z)(σΨ⊗vac)` for `Ψ` Schwartz–Bruhat above `R`. Compact uses `N₁` for the integer
`M`, in three roles: `N₁ α` is integral (`Parameters.N₁_mul_α_mem`), the number of places is at
most `N₁`, and the generator's bound is `exp(C N₁²)`; here `M` is any integer with these three
properties (`γ ∣ M`, `#Φ ≤ M`, `N ≤ M`), supplied by the caller with its size. -/
lemma exists_semilinear_isJetConjugate (hFr : H.HasFrames Cfr Qfr) {M : ℕ}
    (hM : H.γ ∣ (M : 𝓞 H.E)) (hf : numInfPlaces H.E ≤ M) (hN : P.Ns S c A ≤ M) {ε}
    (V : Space H.E n ε)
    [i : V.IsStd] {R} (hR : Set.IsConjDisjoint R) (σ : ℂ ≃ₐ[QuadField P.d] ℂ) :
    ∃ t c z, ∃ L : _ →ₛₗ[(σ : ℂ →+* ℂ)] _, ‖t‖ ^ 2 = H.bigOmega⁻¹ ∧
    c ≠ (0 : ℂ) ∧ (∀ f ∈ V.finitePart, IsJetConjugate σ (H.placePerm σ) H.jetScale t f (L f)) ∧
    (∀ᵉ (f ∈ V.finitePart) (g), L (V.ω (1, g) f) = multiplierRatio σ g • V.ω (1, g) (L f)) ∧
    (∀ x g y, ‖L (V.ϱ (finVec x) (V.ω (1, g) (H.intVacuum Cfr Qfr V))) y‖ ≤
      exp (P.cJet Cfr Qfr * (M * card n + 1) ^ 2)) ∧
    ∀ Ψ, IsSchwartzBruhat R Ψ → L (V.name R Ψ V.vacElem) =
      c • V.ω (1, scalarFin n z) (V.name R (σ ∘ Ψ) V.vacElem) := by
  cases i.1
  choose B _ _ W h₀ sp t _ W' ht hJ using P.isJetConjugate_generator Cfr Qfr H hFr
  let L := (((rename ((H.placePerm σ).symm.prodCongr 1)).toLinearMap ∘ₗ V.jetSeries
    (t V σ)).domRestrict V.finitePart).leftInverse ∘ₛₗ .mk (R := ℂ) (σ :=
    σ) ⟨MvPowerSeries.map σ ∘ V.jetSeries H.jetScale, by simp⟩ (by simp)
  have key x : L _ = _ := (congrArg _ (hJ V σ x)).trans (leftInverse_apply_of_inj (ker_eq_bot'.2
    (coe_inj.1 <| eq_zero_of_jetSeries_eq_zero ·.2 (by grind [H.bigOmega_pos, norm_zero]) <|
    (renameEquiv ..).map_eq_zero_iff.1 ·)) ⟨_, rho_finVec_mem_finitePart _ (W' ..)⟩)
  have Wv : H.intVacuum Cfr Qfr V ∈ _ := V.finitePart.smul_mem _ (by simp)
  refine have hψ z := ?_; have hϱ := ?_; have h := ?_
        have e x := by simpa [hϱ, Wv, rho_finVec_mem_finitePart]
          using congr(constantCoeff $(h _ (rho_finVec_mem_finitePart x Wv)))
        (semilinear_intertwines_weil (B σ) hR hψ hϱ).elim fun hB ⟨k, o, hk, hω, hn⟩ ↦ ⟨_, k, o,
          V.finitePart.subtype ∘ₛₗ L, ht V σ, ((H.exists_intVacuum_ne_zero Cfr Qfr).choose_spec <|
          by simpa [·, hk, intVacuum] using e _), h, hω, fun x g y ↦ ?_, hn⟩
  choose n h H' using exists_natCast_smul_mem_of_isCompact H.E (Set.toFinite {1,
    B σ • 1}).isCompact (((isLocallyConstant_rho_finVec (W (stdSpace _ Unit))).prodMk
    (isLocallyConstant_rho_finVec (W' (stdSpace ..) σ))).eventually_eq _)
  obtain ⟨⟨x, rfl⟩, e, e'⟩ := (isUnit_natCast_finAdele h).dvd (a := z), by simpa [eq_comm] using H'
  have k := e.1 ▸ e'.2 ▸ hJ _ σ (x • 2)
  simp [↓rho_finVec, ← hJ, ← smul_add, smul_comm _ (B σ)] at k ⊢
  grind [eq_zero_of_jetSeries_eq_zero, rho_finVec_mem_finitePart, H.jetScale_ne_zero,
    Heisenberg.Rep.norm_map, norm_eq_zero]
  any_goals refine fun f h ↦ span_induction ?_ ?_ ?_ ?_ (sp V h) <;> simp +contextual [*,
    -Heisenberg.Rep.mul, rho_finVec, mul_left_comm half, mul_assoc]
  have k := sqrt_le_sqrt (H.norm_dataInner_le
    (hB.smul_bijective.2.forall.2 (e · ▸ H.norm_intVacuum_le Cfr Qfr hFr σ)))
  unfold KParams.cJet; set C : ℕ := P.jetConstN Cfr Qfr
  simp [*, rep_apply_apply, intVacuum, omega_mem_finitePart, smul_smul, sqrt_mul_self_eq_abs, by
    simpa [WeilData.upsilonU1_hasWeight.norm_map_eq_one,
      funext_iff] using congr(√‖$(multiplierRatio_sq σ g)‖)] at k ⊢
  -- The supremum of the unit vacuum `ω g vacElem`.
  have hM0 : 0 < M := lt_of_lt_of_le (Fintype.card_pos (α := InfinitePlace H.E)) hf
  set g := (_, g * _); clear * - k hM hf hN hM0
  let T := {γ | ∀ i, WeilData.α⁻¹.1 * ((V.move g).vecAtPoint γ i).2 ∈ Ô _}
  choose hs hl using tsum_le_of_separated (I := T) one_pos (Nat.cast_nonneg _)
    (fun γ δ _ ↦ (one_le_firstMinimum).trans (map_sub (V.move g).archCoords .. ▸ firstMinimum_le (by
    simpa [WeilData.α, baseLattice, ↓← nsmul_eq_mul, mul_sub] using fun i ↦
      mul_mem (H.natCast_mul_α_mem hM) (sub_mem (γ.2 i) (δ.2 i)))
      (by simpa [-nsmul_eq_mul, hM0.ne', sub_ne_zero, coe_inj]))) (fun _ ↦
    one_le_exp (norm_nonneg _)) (by grw [map_nsmul, norm_nsmul_le, lt_add_one ‖archCoords _ ·‖,
    add_one_le_exp]) (lt_add_one _) (by simpa using add_one_le_exp _)
  set D : ℝ := Nat.cast _ + 1
  grw [k, ← θ_ϱ, norm_eq_sqrt_real_inner, Complex.inner, Complex.re_le_norm,
    (hasSum_dataInner ..).norm_le_of_bounded ((hasSum_extend_zero val_injective).2
    (hs.hasSum.mul_left (√P.d * D ^ 2).exp)) fun γ ↦ ?_, hl, add_comm, add_one_le_exp]
  simp [← exp_nat_mul, ← exp_half, ← exp_add, field]
  grw [← numInfPlaces, hf, hN, sqrt_le_self_iff.2 (mod_cast by lia), ← sub_nonneg]
  cases card n <;> rify <;> ring_nf <;> bound
  by_cases γ ∈ T <;> simp_all [T, -Heisenberg.Rep.mul, ϱ_swap _ _ (y + _),
    vacuumFn, -Complex.ofReal_exp, ← exp_mul, WeilData.j, H.phi_j, dataInner_omega_left, ω_ϱ,
    rep_apply_apply, ← move_vecAtPoint, ← sum_prod_type_right',
    ← exp_add, ← Finset.mul_sum, extend_val_apply, sqrt_div_self]
  field [pos]
  erw [← (archCoords _ γ).norm_sq_eq]; nlinarith [two_le_pi,
    sq_nonneg (‖(V.move g).archCoords γ‖ - √P.d * D)]

end KHost

end RealQuadraticHecke
