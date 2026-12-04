import New.Columns.MarkedPrimeType
import K.Columns.RelTwistedHeckeType

/-!
# The scaled Hecke operator at a marked prime (port of compact `New/Columns/MarkedPrimeType.lean`)

For `Λ` marked at an inert `p` and `l ∈ Λ` the twisting data of `Columns.hasType_markOperator` are
built on the orbit `t_s = (u^{o₀})^s τ` of a top `τ` inducing `l`, `u = k T(p) k⁻¹`. Compact reads the
Frobenius congruence of the embeddings off the cyclotomic generators (`frob_ext`) and the residue
cardinality off `q_eq_inert`; for the relative host:
* `KData.norm_phi_pk_star_sub_le`: `|ι(Φ_{pk e σ}(ȳ)) − ι(Φ_σ(y))^{p^e}| ≤ |p|` for integers `y`, from
  the Frobenius property of the partners at the place of `ιₚ ∘ lift` (`KHost.frobPartner_frob`) and
  the unramifiedness of `p` (`KData.norm_le_norm_p_of_mem`);
* `KData.card_quotient_inducedPlace`: the induced places have `p^{ord u}` residues when `ord u` is
  even (`Host.card_quotient_eq` for the Frobenius `u ∘ c` of `w₀`, conjugated to `σ • w₀`; the
  Frobenius has the order of `u` because `c` moves `√-d` while `u` fixes it);
* the residue bound `ceilLogM p ≤ log x₁` (`KData.ceilLogM_le_logX₁`, from `m = 2^{e+1}`; compact
  bounds `ceilLogM` by its tower exponent `s`);
* the error term `x^{40}` of compact becomes `Q³`: the orbit has at most `f` elements and `f ≤ e^c Q`
  (compact: `f ≤ e^c x¹¹ (log b)^{1/5}`).
-/

noncomputable section

open Finset NumberField

namespace RealQuadraticHecke

namespace KData

variable {P : KParams} {D : KData P} {p : ℕ} [h₀ : Fact p.Prime] [PadicPlace p]

/-- At an embedding `φ` whose place is unramified over `p` (`v(p) = e⁻¹`), the integers of the place
have `|φ z| ≤ |φ p|`. -/
lemma norm_le_norm_p_of_mem {E : Type*} [Field E] [NumberField E] {φ : E →+* ℂ_[p]} {z : 𝓞 E}
    (hz : z ∈ (placeOfEmb φ).1) (hv : (placeOfEmb φ).valuation E p = WithZero.exp (-1)) :
    ‖φ z‖ ≤ ‖φ p‖ := by
  have h1 : (placeOfEmb φ).valuation E (z : E) ≤ (placeOfEmb φ).valuation E (p : E) := by
    rw [hv, show (z : E) = algebraMap (𝓞 E) E z from rfl,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    have := ((placeOfEmb φ).intValuation_le_pow_iff_mem z 1).2 (by simpa using hz)
    simpa using this
  have h2 := (isEquiv_placeOfEmb (σ := φ) (z : E) (p : E)).2 h1
  have h3 : ‖φ z‖₊ ≤ ‖φ p‖₊ := by simpa [NormedField.valuation_apply] using h2
  exact NNReal.coe_le_coe.2 h3

variable (D) in
lemma valuation_p_padicPlace (hχ : chiK P.d p = -1) :
    (D.host.padicPlace p).valuation D.E p = WithZero.exp (-1) := by
  have hw : (p : 𝓞 D.E) ∈ (D.host.padicPlace p).1 := natCast_mem_placeOfEmb _
  have hN := KHost.not_dvd_N₀_d_A (A := D.A) hχ
    (D.not_dvd_N₀_mul_A h₀.out (chiK_ne_one_of_eq hχ))
  have h2 := D.host.natCast_notMem_sq hN hw
  rw [show ((p : ℕ) : D.E) = algebraMap (𝓞 D.E) D.E (p : 𝓞 D.E) by simp,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    intValuation_eq_exp_neg_one_of_mem hw h2]

variable (D) in
/-- **Frobenius congruence for the jet partners** (readable §10.4, (10.13); compact `frob_ext`): for
inert `p`, odd `e`, a place `σ` and an integer `y`,
`|ι(Φ_{pk e σ}(ȳ)) − ι(Φ_σ(y))^{p^e}| ≤ |p|`. -/
lemma norm_phi_pk_star_sub_le (hχ : chiK P.d p = -1) {e : ℕ} (he : Odd e) (σ : D.Φ)
    (y : 𝓞 D.E) :
    ‖ιₚ (Φ (D.pk p e σ) (star (y : D.E))) - ιₚ (Φ σ (y : D.E)) ^ p ^ e‖ ≤ ‖(p : ℂ_[p])‖ := by
  set z := D.host.galOfPlaceInt σ y with hz
  have hfr := D.host.frobPartner_frob (D.isFrobConj (chiK_ne_one_of_eq hχ)) (.inl he) z
  have h := norm_le_norm_p_of_mem (φ := D.host.padicEmb (p := p)) hfr
    (D.valuation_p_padicPlace hχ)
  have e1 : D.host.padicEmb (p := p) ((D.host.galOfPlaceInt (D.host.frobPartner (D.frobConj p) p e)
      (star z) - z ^ p ^ e : 𝓞 D.E) : D.E) =
      ιₚ (Φ (D.pk p e σ) (star (y : D.E))) - ιₚ (Φ σ (y : D.E)) ^ p ^ e := by
    have e2 : ((star z : 𝓞 D.E) : D.E) = D.host.galOfPlace σ (star (y : D.E)) := by
      rw [coe_star_ringOfIntegers, hz, CMHost.coe_galOfPlaceInt, D.host.galOfPlace_star]
    have e0 : ((D.host.galOfPlaceInt (D.host.frobPartner (D.frobConj p) p e) (star z) - z ^ p ^ e :
        𝓞 D.E) : D.E) = ((D.host.galOfPlaceInt (D.host.frobPartner (D.frobConj p) p e) (star z) :
        𝓞 D.E) : D.E) - ((z : 𝓞 D.E) : D.E) ^ p ^ e := by norm_cast
    rw [e0, map_sub, map_pow,
      CMHost.coe_galOfPlaceInt, e2, D.host.padicEmb_galOfPlace, ← CMHost.phi_mul, hz,
      CMHost.coe_galOfPlaceInt, D.host.padicEmb_galOfPlace]
    rfl
  rw [e1, map_natCast] at h
  exact h

variable (D) in
/-- The powers `uⁱ τ` of a top that are tops are those with `o₀ ∣ i`. -/
lemma u_pow_mul_mem_topsΦ_iff {τ : D.Φ} (hτ : τ ∈ D.topsΦ) (i : ℕ) :
    D.u p ^ i * τ ∈ D.topsΦ ↔ D.o₀ p ∣ i := by
  rw [mem_topsΦ, mem_tops_iff] at hτ ⊢
  simp only [map_mul, map_pow, placeEquiv_u, Prod.snd_mul, Prod.pow_snd, Prod.snd_inv, hτ,
    mul_one, conj_pow]
  rw [conj_eq_one_iff, o₀, orderOf_dvd_iff_pow_eq_one]

attribute [local instance] Ideal.Quotient.field in
variable (D) in
/-- **Residue cardinality of the induced places** (readable §6.5): if `ord u` is even, the places
above the inert `p` have `p^{ord u}` residues. The Frobenius of `w₀` is `F = u ∘ c`; as `u` fixes
`√-d` and `c` does not, `Fⁿ = 1` iff `n` is even and `uⁿ = 1`, so `ord F = ord u`; at `σ • w₀` the
Frobenius is `g⁻¹ F g`, `g = σ`. -/
lemma card_quotient_inducedPlace (hχ : chiK P.d p = -1) (hev : Even (orderOf (D.u p))) (σ : D.Φ) :
    Nat.card (𝓞 D.E ⧸ (D.inducedPlace (p := p) σ).1) = p ^ orderOf (D.u p) := by
  have hN := KHost.not_dvd_N₀_d_A (A := D.A) hχ
    (D.not_dvd_N₀_mul_A h₀.out (chiK_ne_one_of_eq hχ))
  have hw : (p : 𝓞 D.E) ∈ (D.inducedPlace (p := p) σ).1 := D.p_mem_inducedPlace σ
  haveI := D.host.isUnramifiedAt_int hN hw
  set ρ := D.host.galOfPlace (D.u p) with hρ
  set φ : D.E ≃ₐ[ℚ] D.E := ρ.restrictScalars ℚ * D.host.conjQ with hφ
  set g : D.E ≃ₐ[ℚ] D.E := (D.host.galOfPlace σ).restrictScalars ℚ with hg
  have hφ1 : ∀ x : 𝓞 D.E, φ • x - x ^ p ∈ (D.host.padicPlace p).1 := fun x ↦ by
    have hφx : φ • x = D.host.galOfPlaceInt (D.u p) (star x) := by
      rw [hφ, mul_smul, D.host.conjQ_smul, D.host.restrictScalars_smul]; rfl
    rw [hφx]
    have := D.host.frobPartner_frob (D.isFrobConj (chiK_ne_one_of_eq hχ)) (e := 1) (.inl odd_one) x
    rwa [pow_one] at this
  have hgx : ∀ y : 𝓞 D.E, D.host.galOfPlaceInt σ y = g • y := fun y ↦ by
    rw [hg, D.host.restrictScalars_smul]; rfl
  have hφ' : ∀ x : 𝓞 D.E, (g⁻¹ * φ * g) • x - x ^ p ∈ (D.inducedPlace (p := p) σ).1 := fun x ↦ by
    rw [D.inducedPlace_eq_smul, CMHost.mem_smul, hgx]
    simp only [smul_sub, smul_pow', mul_smul, smul_inv_smul]
    exact hφ1 (g • x)
  rw [Host.card_quotient_eq _ hw hφ', show g⁻¹ * φ * g = MulAut.conj g⁻¹ φ by
    rw [MulAut.conj_apply, inv_inv], MulEquiv.orderOf_eq]
  congr 1
  have hρu : orderOf ρ = orderOf (D.u p) := MulEquiv.orderOf_eq _ _
  have hev' : Even (orderOf ρ) := hρu ▸ hev
  have hcomm : ρ.restrictScalars ℚ * D.host.conjQ = D.host.conjQ * ρ.restrictScalars ℚ := by
    ext x
    exact D.host.galOfPlace_star _ x
  have hconj2 : D.host.conjQ ^ 2 = 1 := by
    rw [sq]
    ext x
    exact star_star x
  have hpowR : ∀ m : ℕ, (ρ.restrictScalars ℚ) ^ m = (ρ ^ m).restrictScalars ℚ := by
    intro m
    induction m with
    | zero => ext x; rfl
    | succ m ih => rw [pow_succ, ih, pow_succ]; ext x; rfl
  have hfix : ∀ σ' : D.E ≃ₐ[QuadField P.d] D.E,
      σ'.restrictScalars ℚ (D.host.sqrtNegDInE : D.E) = D.host.sqrtNegDInE := fun σ' ↦ by
    show σ' (D.host.sqrtNegDInE : D.E) = _
    rw [D.host.sqrtNegDInE_coe, AlgEquiv.commutes]
  have hstar : D.host.conjQ (D.host.sqrtNegDInE : D.E) = -(D.host.sqrtNegDInE : D.E) := by
    show star (D.host.sqrtNegDInE : D.E) = _
    rw [← coe_star_ringOfIntegers, D.host.star_sqrtNegDInE]
    rfl
  rw [← hρu]
  refine orderOf_eq_orderOf_iff.2 fun n ↦ ?_
  rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [hφ, Commute.mul_pow hcomm, ← two_mul, pow_mul D.host.conjQ, hconj2, one_pow, mul_one,
      hpowR]
    exact ⟨fun h ↦ AlgEquiv.restrictScalars_injective ℚ (h.trans (AlgEquiv.ext fun _ ↦ rfl)),
      fun h ↦ by rw [h]; exact AlgEquiv.ext fun _ ↦ rfl⟩
  · have hodd : ¬ρ ^ (2 * j + 1) = 1 := fun h ↦ by
      have := (even_iff_two_dvd.1 hev').trans (orderOf_dvd_of_pow_eq_one h)
      omega
    refine iff_of_false (fun h ↦ ?_) hodd
    rw [hφ, Commute.mul_pow hcomm, pow_succ D.host.conjQ, pow_mul D.host.conjQ, hconj2, one_pow,
      one_mul, hpowR] at h
    have e := congrArg (fun f : D.E ≃ₐ[ℚ] D.E ↦ f (D.host.sqrtNegDInE : D.E)) h
    simp only [AlgEquiv.mul_apply, hstar, map_neg, hfix, AlgEquiv.one_apply] at e
    have h2 : (2 : D.E) * (D.host.sqrtNegDInE : D.E) = 0 := by linear_combination -e
    exact D.host.sqrtNegDInE_ne_zero ((mul_eq_zero.1 h2).resolve_left two_ne_zero)

variable (D) in
/-- `𝔯 = ⌈log_p m⌉ ≤ log x₁`: `m = 2^{e+1}` with `(e + 1) log 2 ≤ log 2 + log x / 2`. -/
lemma ceilLogM_le_logX₁ : (D.ceilLogM p : ℝ) ≤ D.logX₁ := by
  obtain ⟨e, he⟩ := D.m_pow
  have h1 : D.ceilLogM p ≤ e + 1 :=
    Nat.clog_le_of_le_pow (by rw [he]; exact Nat.pow_le_pow_left h₀.out.two_le _)
  have h2 : ((e + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log 2 + D.logX / 2 := by
    have hm := D.m_mem.2
    rw [he] at hm
    push_cast at hm
    have := Real.log_le_log (by positivity) hm
    rw [Real.log_pow, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at this
    exact_mod_cast this
  have hl2 : 0.69 < Real.log 2 := Real.log_two_gt_d9.trans' (by norm_num)
  have hX := D.scale_pos.2.1
  have h3 : ((e + 1 : ℕ) : ℝ) ≤ 1 + D.logX := by nlinarith
  have hsc := D.scale
  have hc := P.c_ge.1
  have h4 : 1 + D.logX ≤ D.logX₁ := by
    have : (1 : ℝ) ≤ D.logX := by nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 1 by norm_num)]
    linarith [hsc.2.2.1, hsc.2.2.2.2.2]
  calc (D.ceilLogM p : ℝ) ≤ ((e + 1 : ℕ) : ℝ) := by exact_mod_cast h1
    _ ≤ D.logX₁ := h3.trans h4

instance instUbCeilLogMLogX₁ : D.HasLogUpper (D.ceilLogM p) (Real.log D.logX₁) :=
  D.hasLogUpper_of_le_of_nonneg (F := D.logX₁) (D.ceilLogM_le_logX₁)

lemma mem_embValRing_iff {x : ℂ} : x ∈ embValRing ↔ ‖ιₚ x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, Valuation.comap_apply, NormedField.valuation_apply,
    ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]

/-- In `O_ι`, `|ι z| ≤ |p|` gives `p ∣ z`. -/
lemma natCast_dvd_of_norm_le {z : embValRing} (h : ‖ιₚ (z : ℂ)‖ ≤ ‖(p : ℂ_[p])‖) :
    (p : embValRing) ∣ z := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₀.out.ne_zero
  have hpn : 0 < ‖(p : ℂ_[p])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 h₀.out.ne_zero)
  have hmem : (z : ℂ) / p ∈ embValRing := by
    rw [mem_embValRing_iff, map_div₀, norm_div, map_natCast]
    exact (div_le_one hpn).2 h
  refine ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  push_cast
  field_simp

open IsLocalization AtPrime Classical in
/-- For `Λ` marked at `p`, `l ∈ Λ` and any `s`, the operator `p^{A_l} T_{l,𝔯}`
(`KData.IsMarked.markOperator`) keeps the integral columns and is onto modulo `p^s` up to an index
of exponent at most `(128 A_l log b/(m p) + s/Q⁴ + Q⁶) · dim(columns)` (`HasType`; compact
`Data.IsMarked.hasType_markOperator`, with `s/x^{14} + x^{40}` there: the `m #Λ ≤ m f` copies of `s/x^{14}`,
`s = ⌈2mfa/p⌉`, are not below `loss(p)` when `f` exceeds `x^{14}`). -/
theorem IsMarked.hasType_markOperator {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked (p := p) Λ)
    (s : ℕ) {l : FinPlace D.E} (hl : l ∈ Λ) :
    HasType ↑p D.integralColumns s (hΛ.markOperator ⟨l, hl⟩) ((128 * D.markExponent (p := p) l *
      (D.logB / (D.m * p)) + 1 / D.Q ^ 4 * s + D.Q ^ 6) * Module.finrank ℂ D.Column) := by
  have hsv : D.IsServed p := hΛ.served ⟨l, hl⟩
  have hs : D.m ∣ orderOf (D.u p) := hsv.m_dvd_orderOf
  obtain ⟨hL, -, hd, hx⟩ := hsv
  set d := D.o₀ p with hd_def
  set c := D.u p ^ d with hc_def
  obtain ⟨τ, hτ, e⟩ := hΛ.served_top l hl
  obtain ⟨z, hz⟩ := (Complex.isSquare (p : ℂ)).exists_sq
  have h' : l.IsSplit := hΛ.star_ne hl
  have h13 : 13 ≤ p := P.thirteen_le_of_chiK_ne_one h₀.out (chiK_ne_one_of_eq hL)
  haveI : NeZero (orderOf c) := NeZero.of_pos (orderOf_pos c)
  haveI : D.HasLogUpper (D.ceilLogM p) (Real.log D.logX₁) := instUbCeilLogMLogX₁
  haveI := D.hasLogUpper_of_le hx
  haveI := D.hasLogUpper_of_le (A := D.f) ((orderOf_le_card_univ (x := c)).trans_eq D.card_places)
  have hdvd : d ∣ orderOf (D.u p) := by
    rw [D.orderOf_u]
    exact orderOf_map_dvd (MonoidHom.snd D.C P.G₀) (D.T p)
  have hN : orderOf (D.u p) = d * orderOf c := by
    rw [hc_def, orderOf_pow_of_dvd hd.pos.ne' hdvd, Nat.mul_div_cancel' hdvd]
  have hev : Even (orderOf (D.u p)) := even_iff_two_dvd.2 (D.m_even.two_dvd.trans hs)
  have hu : ¬IsUnit (p : embValRing) := (Valuation.mem_maximalIdeal_iff ..).2 (by
    simpa using! norm_p_lt_one)
  have hW := l.valuationSubringAtPrime_eq_valuationSubring (K := D.E)
  have r0 : 0 < D.ceilLogM p := hd.pos.trans_le hx
  let t (s : ZMod (orderOf c)) : D.Φ := c ^ s.val * τ
  have ht (s : ZMod (orderOf c)) : t (s + 1) = D.pk p d (t s) := by
    rw [D.pk_odd hd]
    show c ^ (s + 1).val * τ = D.u p ^ d * (c ^ s.val * τ)
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod, pow_mod_orderOf, pow_succ',
      mul_assoc]
  have hi : Function.Injective t := fun a b hab ↦ by
    have h2 : c ^ a.val = c ^ b.val := mul_right_cancel hab
    rw [pow_inj_mod, Nat.mod_eq_of_lt (ZMod.val_lt a), Nat.mod_eq_of_lt (ZMod.val_lt b)] at h2
    exact ZMod.val_injective _ h2
  have htj (j : ZMod (orderOf c)) : t j = D.u p ^ (d * j.val) * τ := by
    show (D.u p ^ d) ^ j.val * τ = _
    rw [← pow_mul]
  have hS (σ : D.Φ) : σ ∈ Set.range t ↔
      σ ∈ D.topsΦ ∧ (D.inducedPlace σ = l ∨ D.inducedPlace σ = star l) := by
    rw [← e]
    constructor
    · rintro ⟨j, rfl⟩
      rw [htj]
      exact ⟨(D.u_pow_mul_mem_topsΦ_iff hτ _).2 (dvd_mul_right d _),
        (D.inducedPlace_eq_or_star_iff hL _ τ).2 ⟨_, rfl⟩⟩
    · rintro ⟨htop, hind⟩
      obtain ⟨i, rfl⟩ := (D.inducedPlace_eq_or_star_iff hL σ τ).1 hind
      obtain ⟨j, rfl⟩ := (D.u_pow_mul_mem_topsΦ_iff hτ i).1 htop
      refine ⟨(j : ZMod (orderOf c)), ?_⟩
      show c ^ (j : ZMod _).val * τ = D.u p ^ (d * j) * τ
      rw [ZMod.val_natCast, pow_mod_orderOf]
      show (D.u p ^ d) ^ j * τ = _
      rw [← pow_mul]
  have w (s : ZMod (orderOf c)) := ((hS _).1 ⟨s, rfl⟩).2
  have hind (s : ZMod (orderOf c)) : D.inducedPlace (t (s + 1)) = star (D.inducedPlace (t s)) := by
    rw [ht]
    exact D.inducedPlace_pk (chiK_ne_one_of_eq hL) (.inl hd) (t s)
  let v (s : ZMod (orderOf c)) : Bool := decide (D.inducedPlace (t s) = l)
  have hv_succ (s : ZMod (orderOf c)) : v (s + 1) = !v s := by
    simp only [v, hind]
    rcases w s with h | h <;> rw [h] <;> simp [h']
  let φ (s : ZMod (orderOf c)) : D.E →+* ℂ :=
    if v s then Φ (t s) else (Φ (t s)).comp (starRingEnd D.E)
  have hφpl (s : ZMod (orderOf c)) : placeOfEmb (ιₚ.comp (φ s)) = l := by
    by_cases h : v s
    · simp only [φ, if_pos h]
      exact (of_decide_eq_true h : D.inducedPlace (t s) = l)
    · simp only [φ, if_neg h]
      rw [← RingHom.comp_assoc, placeOfEmb_comp_star]
      have : D.inducedPlace (t s) = star l := (w s).resolve_left (by simpa [v] using h)
      rw [show placeOfEmb (ιₚ.comp (Φ (t s))) = D.inducedPlace (t s) from rfl, this, star_star]
  let g (s : ZMod (orderOf c)) : l.valuationSubringAtPrime D.E →+* embValRing :=
    (φ s).restrict _ _ fun x hx ↦ by
      have hx' : l.valuation D.E x ≤ 1 := by
        rw [hW] at hx
        exact (Valuation.mem_valuationSubring_iff _ _).1 hx
      have := (isEquiv_placeOfEmb (ιₚ.comp (φ s))).le_one_iff_le_one (x := x)
      rw [hφpl s] at this
      exact this.2 hx'
  have key (s : ZMod (orderOf c)) (a : 𝓞 D.E) :
      ‖ιₚ (φ (s + 1) (a : D.E)) - ιₚ (φ s (a : D.E)) ^ p ^ d‖ ≤ ‖(p : ℂ_[p])‖ := by
    have hind' := hind s
    rcases w s with h | h
    · have hv : v s = true := by simp [v, h]
      have hv1 : v (s + 1) = false := by simp [v, hind', h, h']
      simp only [φ, hv, hv1, Bool.false_eq_true, ↓reduceIte, RingHom.comp_apply,
        starRingEnd_apply]
      rw [ht]
      exact D.norm_phi_pk_star_sub_le hL hd (t s) a
    · have hv : v s = false := by simp [v, h, h']
      have hv1 : v (s + 1) = true := by simp [v, hind', h]
      simp only [φ, hv, hv1, Bool.false_eq_true, ↓reduceIte, RingHom.comp_apply,
        starRingEnd_apply]
      rw [ht]
      have := D.norm_phi_pk_star_sub_le hL hd (t s) (star a)
      rwa [coe_star_ringOfIntegers, star_star] at this
  have hfrob (s : ZMod (orderOf c)) (x : l.valuationSubringAtPrime D.E) :
      (p : embValRing) ∣ g (s + 1) x - g s x ^ p ^ d := by
    haveI := CharP.quotient embValRing p hu
    have H : (Ideal.Quotient.mk (Ideal.span {(p : embValRing)})).comp (g (s + 1)) =
        (iterateFrobenius _ p d).comp
          ((Ideal.Quotient.mk (Ideal.span {(p : embValRing)})).comp (g s)) := by
      refine IsLocalization.ringHom_ext l.1.primeCompl (RingHom.ext fun a ↦ ?_)
      simp only [RingHom.comp_apply, iterateFrobenius_def, ← map_pow]
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      apply natCast_dvd_of_norm_le
      have hpow : ((a ^ p ^ d : 𝓞 D.E) : D.E) = (a : D.E) ^ p ^ d := by norm_cast
      change ‖ιₚ (φ (s + 1) (a : D.E) - φ s ((a ^ p ^ d : 𝓞 D.E) : D.E))‖ ≤ _
      rw [hpow, map_pow, map_sub, map_pow]
      exact key s a
    have := RingHom.congr_fun H x
    simp only [RingHom.comp_apply, iterateFrobenius_def, ← map_pow] at this
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at this
    rwa [map_pow] at this
  let T : TwistingData (orderOf c) (l.valuationSubringAtPrime D.E) embValRing :=
    { p := p, o₀ := d, ι := g, isEven := v,
      w := ⟨z, by simpa [hz, pow_le_one_iff] using (p : embValRing).2⟩
      prime := h₀.out
      five_le_P := le_trans (by omega : 5 ≤ p) (Nat.le_self_pow hd.pos.ne' p)
      w_sq := Subtype.ext (by push_cast; exact hz.symm)
      frobenius_congr := hfrob
      isEven_succ := hv_succ
      card_residueField := (Nat.card_congr (equivQuotMaximalIdeal l.1
        (l.valuationSubringAtPrime D.E)).toEquiv).symm.trans (by
          rw [← e, D.card_quotient_inducedPlace hL hev τ, hN, pow_mul]) }
  have A : D.markExponent (p := p) l = D.a * #{s | T.isEven s} := by
    rw [markExponent, ← Finset.card_image_of_injective _ hi]
    congr 2
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨htop, hσ⟩
      obtain ⟨j, rfl⟩ := (hS σ).2 ⟨htop, .inl hσ⟩
      exact ⟨j, by simpa [T, v] using hσ, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨((hS _).1 ⟨j, rfl⟩).1, by simpa [T, v] using hj⟩
  have ecount := Finset.card_add_card_compl {s | T.isEven s}
  rw [@Finset.card_equiv _ _ _ᶜ {s | T.isEven s} (.addRight 1) (by simp [T.isEven_succ]),
    ZMod.card] at ecount
  set ℓ := #{s | T.isEven s} with hℓ
  have hℓN : ℓ ≤ orderOf c := le_self_add.trans_eq ecount
  have hd2 : d * orderOf c = 2 * (d * ℓ) := by rw [← ecount]; ring
  have hmN : D.m ≤ 2 * (d * ℓ) := (hN ▸ Nat.le_of_dvd (orderOf_pos _) hs).trans hd2.le
  have big : HeckeSizes (p ^ d) d (orderOf c) D.k D.a (D.ceilLogM p) ℓ (1 / D.Q ^ 4) (D.Q ^ 6)
      (128 * D.markExponent (p := p) l * (D.logB / (D.m * p))) := by
    refine ⟨r0, D.nat_le_of_hasLogBound, D.le_of_hasLogBound, D.le_of_hasLogBound, ecount, ?_,
      D.le_of_hasLogBound, D.le_of_hasLogBound, ?_, ?_⟩
    · have h1 : ((orderOf c * (D.a * (D.k * (ℓ + 2))) + D.a + D.k : ℕ) : ℝ) <
          Real.exp (D.logB * 2) := by
        have h1' : ((orderOf c * (D.a * (D.k * (ℓ + 2))) + D.a + D.k : ℕ) : ℝ) ≤
            orderOf c * (D.a * (D.k * (orderOf c + 2))) + D.a + D.k := by
          push_cast
          gcongr
        exact h1'.trans_lt D.lt_of_hasLogBound
      have h2 : Real.exp (D.logB * 2) ≤ Real.exp D.m := Real.exp_le_exp.2 D.le_of_hasLogBound
      have h3 : Real.exp D.m ≤ (3 : ℝ) ^ D.m := by
        rw [← Real.exp_one_pow]
        exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le _
      have h4 : 3 ^ D.m ≤ (p ^ d) ^ ℓ := by
        calc 3 ^ D.m ≤ 3 ^ (2 * (d * ℓ)) := Nat.pow_le_pow_right (by norm_num) hmN
          _ = 9 ^ (d * ℓ) := by rw [pow_mul]; norm_num
          _ ≤ p ^ (d * ℓ) := Nat.pow_le_pow_left (by omega) _
          _ = (p ^ d) ^ ℓ := by rw [pow_mul]
      have h5 := h1.trans_le (h2.trans (h3.trans (by exact_mod_cast h4 : (3 : ℝ) ^ D.m ≤ ((p ^ d : ℕ) : ℝ) ^ ℓ)))
      exact_mod_cast h5
    · have hp1 : (p : ℝ) ≤ D.x₁ := hΛ.nonsplit.1.le
      have hP : ((p ^ d : ℕ) : ℝ) ^ (3 * D.ceilLogM p) ≤ Real.exp (D.logB / 2) := by
        push_cast
        have h1 : ((p : ℝ) ^ d) ^ (3 * D.ceilLogM p) ≤ (D.x₁ ^ d) ^ (3 * D.ceilLogM p) := by
          gcongr
        refine h1.trans ((Real.log_le_iff_le_exp (by positivity)).1 ?_)
        rw [← pow_mul, Real.log_pow, Real.log_exp]
        push_cast
        exact D.le_of_hasLogBound
      calc _ ≤ (D.Q ^ 6 + (orderOf c : ℝ) * (D.k + 1)) * D.k * Real.exp (D.logB / 2) + D.k + 2 := by
            gcongr
        _ ≤ _ := D.le_of_hasLogBound
    · have hA' : (D.markExponent (p := p) l : ℝ) = D.a * ℓ := by exact_mod_cast A
      have hNℓ : ((orderOf c : ℕ) : ℝ) = ℓ + ℓ := by exact_mod_cast ecount.symm
      have hk : (100 * D.m : ℝ) ≤ D.k := by exact_mod_cast D.hundred_mul_m_le_k
      have hm0 : (0 : ℝ) < D.m := by exact_mod_cast (show 0 < D.m by have := D.le_m; omega)
      have hp0 : (0 : ℝ) < p := by exact_mod_cast h₀.out.pos
      have hpP : (p : ℝ) ≤ ((p ^ d : ℕ) : ℝ) := by exact_mod_cast Nat.le_self_pow hd.pos.ne' p
      have hPr : (D.m : ℝ) * p ≤ ((p ^ d : ℕ) : ℝ) ^ (2 * D.ceilLogM p) := by
        have h1 : D.m ≤ p ^ D.ceilLogM p := Nat.le_pow_clog h₀.out.one_lt _
        have h2 : D.m * p ≤ (p ^ d) ^ (2 * D.ceilLogM p) := by
          calc D.m * p ≤ p ^ D.ceilLogM p * p := Nat.mul_le_mul_right _ h1
            _ = p ^ (D.ceilLogM p + 1) := (pow_succ _ _).symm
            _ ≤ p ^ (d * (2 * D.ceilLogM p)) :=
              Nat.pow_le_pow_right h₀.out.pos (by nlinarith [hd.pos])
            _ = (p ^ d) ^ (2 * D.ceilLogM p) := pow_mul _ _ _
        exact_mod_cast h2
      have hr2 : (D.ceilLogM p : ℝ) ^ 2 + 1 ≤ D.logB := D.le_of_hasLogBound
      have hmp : (0 : ℝ) < D.m * p := by positivity
      have hsum : 1 / ((p ^ d : ℕ) : ℝ) ^ (2 * D.ceilLogM p) +
          (D.ceilLogM p : ℝ) ^ 2 / (D.k * ((p ^ d : ℕ) : ℝ)) ≤ D.logB / (D.m * p) := by
        have ha : 1 / ((p ^ d : ℕ) : ℝ) ^ (2 * D.ceilLogM p) ≤ 1 / (D.m * p) :=
          one_div_le_one_div_of_le hmp hPr
        have hb : (D.ceilLogM p : ℝ) ^ 2 / (D.k * ((p ^ d : ℕ) : ℝ)) ≤
            (D.ceilLogM p : ℝ) ^ 2 / (D.m * p) :=
          div_le_div_of_nonneg_left (sq_nonneg _) hmp
            (mul_le_mul (by linarith) hpP hp0.le (by positivity))
        calc _ ≤ 1 / (D.m * p) + (D.ceilLogM p : ℝ) ^ 2 / (D.m * p) := add_le_add ha hb
          _ = ((D.ceilLogM p : ℝ) ^ 2 + 1) / (D.m * p) := by ring
          _ ≤ D.logB / (D.m * p) := div_le_div_of_nonneg_right hr2 hmp.le
      have hY : 0 ≤ D.logB / (D.m * p) :=
        div_nonneg (by nlinarith [hr2, sq_nonneg (D.ceilLogM p : ℝ)]) hmp.le
      have hNa : (0 : ℝ) ≤ (orderOf c : ℝ) * D.a := by positivity
      calc (orderOf c : ℝ) * D.a * (1 / ((p ^ d : ℕ) : ℝ) ^ (2 * D.ceilLogM p) +
            (D.ceilLogM p : ℝ) ^ 2 / (D.k * ((p ^ d : ℕ) : ℝ)))
          ≤ (orderOf c : ℝ) * D.a * (D.logB / (D.m * p)) := mul_le_mul_of_nonneg_left hsum hNa
        _ ≤ 128 * D.markExponent (p := p) l * (D.logB / (D.m * p)) := by
          rw [hA', hNℓ]
          have : (0 : ℝ) ≤ D.a * ℓ * (D.logB / (D.m * p)) := mul_nonneg (by positivity) hY
          nlinarith
  exact Columns.hasType_markOperator hΛ hl hW T hu rfl (.ofInjective t hi) hS (fun _ _ ↦ rfl) A
    big s

end KData

end RealQuadraticHecke
