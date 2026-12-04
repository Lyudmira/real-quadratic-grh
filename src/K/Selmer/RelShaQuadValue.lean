import K.Selmer.RelShaValues
import K.Selmer.RelShaAlg

/-! Integral, twice-smoothed quadratic Stickelberger values.

At a coefficient prime p, Deligne–Ribet is applied with all the places over p
removed. At least one of the two smoothing norms is prime to p. The second
smoothing is an integral linear operator. For n ≥ 2 each additional Euler
factor is invertible over the p-adic integers: in a quadratic group the
inverse of 1 - q d is (1 + q d)/(1 - q²), with q = Nv^(n-1).
We descend rational coefficients using this explicit inverse and identify
the resulting rational vectors at different primes by character separation.
Thus no integrality assertion for an unsmoothed value is needed.
-/

noncomputable section
open NumberField Filter Set
open scoped BigOperators Topology

namespace RealQuadraticHecke.RelSha

section Algebra

variable {G : Type} [CommGroup G] [Fintype G]

private def qvSmooth {R : Type} [CommRing R] (d : G) (q : R) (a : G → R) : G → R :=
  fun g ↦ a g - q * a (d⁻¹ * g)

private theorem qv_smooth_sum {R : Type} [CommRing R] (d : G) (q : R) (a f : G → R) :
    ∑ g, qvSmooth d q a g * f g = ∑ g, a g * (f g - q * f (d * g)) := by
  classical
  have h : ∑ g : G, a (d⁻¹ * g) * f g = ∑ g : G, a g * f (d * g) := by
    simpa [mul_assoc] using
      (Equiv.sum_comp (Equiv.mulLeft d) (fun g : G ↦ a (d⁻¹ * g) * f g)).symm
  calc
    _ = (∑ g, a g * f g) - q * ∑ g : G, a (d⁻¹ * g) * f g := by
      simp only [qvSmooth, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
    _ = (∑ g, a g * f g) - q * ∑ g : G, a g * f (d * g) := by rw [h]
    _ = _ := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro g _
      ring

private theorem qv_smooth_comm {R : Type} [CommRing R] (d t : G) (q r : R) (a : G → R) :
    qvSmooth d q (qvSmooth t r a) = qvSmooth t r (qvSmooth d q a) := by
  funext g
  have he : t⁻¹ * (d⁻¹ * g) = d⁻¹ * (t⁻¹ * g) := by ac_rfl
  simp only [qvSmooth, he]
  ring

private def qvEval (a : G → ℚ) (χ : G →* ℂˣ) : ℂ :=
  ∑ g, (a g : ℂ) * (χ g : ℂ)

private theorem qv_eval_smooth (d : G) (q : ℚ) (a : G → ℚ) (χ : G →* ℂˣ) :
    qvEval (qvSmooth d q a) χ = (1 - (χ d : ℂ) * (q : ℂ)) * qvEval a χ := by
  simp only [qvEval, qvSmooth, Rat.cast_sub, Rat.cast_mul]
  change (∑ g, qvSmooth d (q : ℂ) (fun t ↦ (a t : ℂ)) g * (χ g : ℂ)) = _
  rw [qv_smooth_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  simp only [map_mul, Units.val_mul]
  ring

private def qvUnfilter (d : G) (q : ℚ) (b : G → ℚ) : G → ℚ :=
  fun g ↦ (b g + q * b (d⁻¹ * g)) / (1 - q ^ 2)

private theorem qv_filter_unfilter (d : G) (hd : d * d = 1) (q : ℚ)
    (hq : 1 - q ^ 2 ≠ 0) (b : G → ℚ) :
    qvSmooth d q (qvUnfilter d q b) = b := by
  funext g
  have hg : d⁻¹ * (d⁻¹ * g) = g := by
    rw [← mul_assoc, ← mul_inv_rev, hd, inv_one, one_mul]
  simp only [qvSmooth, qvUnfilter, hg]
  field_simp [hq] <;> ring

private theorem qv_padic_smooth (p : ℕ) [Fact p.Prime] (d : G) (q k : ℕ)
    (a : G → ℚ) (ha : ∀ g, ‖(a g : ℚ_[p])‖ ≤ 1) :
    ∀ g, ‖((qvSmooth d ((q : ℚ) ^ k) a g : ℚ) : ℚ_[p])‖ ≤ 1 := by
  intro g
  have hq : ‖(q : ℚ_[p])‖ ≤ 1 := by
    simpa using Padic.norm_int_le_one (p := p) (q : ℤ)
  -- Push the casts through the rational subtraction before rewriting it as addition.
  change ‖((a g - (q : ℚ) ^ k * a (d⁻¹ * g) : ℚ) : ℚ_[p])‖ ≤ 1
  rw [Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, sub_eq_add_neg]
  apply (Padic.nonarchimedean _ _).trans
  apply max_le (ha g)
  rw [norm_neg, norm_mul, norm_pow]
  calc
    _ ≤ (1 : ℝ) ^ k * 1 :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hq _) (ha _) (norm_nonneg _) (by positivity)
    _ = 1 := by simp

private theorem qv_padic_unfilter (p : ℕ) [Fact p.Prime] (d : G) (q k : ℕ)
    (hq : p ∣ q) (hk : 0 < k) (b : G → ℚ) (hb : ∀ g, ‖(b g : ℚ_[p])‖ ≤ 1) :
    ∀ g, ‖(qvUnfilter d ((q : ℚ) ^ k) b g : ℚ_[p])‖ ≤ 1 := by
  intro g
  have hq' : ‖(q : ℚ_[p])‖ < 1 := Padic.norm_natCast_lt_one_iff.mpr hq
  have hr : ‖(q : ℚ_[p]) ^ k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq' (Nat.ne_of_gt hk)
  have hr2 : ‖-(((q : ℚ_[p]) ^ k) ^ 2)‖ < 1 := by
    rw [norm_neg, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hr (by decide)
  have hne : ‖(1 : ℚ_[p])‖ ≠ ‖-(((q : ℚ_[p]) ^ k) ^ 2)‖ := by
    rw [norm_one]
    exact hr2.ne'
  have hden : ‖1 - ((q : ℚ_[p]) ^ k) ^ 2‖ = 1 := by
    rw [sub_eq_add_neg, Padic.add_eq_max_of_ne hne,
      norm_one, max_eq_left hr2.le]
  simp only [qvUnfilter, Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_sub,
    Rat.cast_one, Rat.cast_pow, Rat.cast_natCast, norm_div, hden, div_one]
  apply (Padic.nonarchimedean _ _).trans
  apply max_le (hb g)
  rw [norm_mul]
  calc
    _ ≤ (1 : ℝ) * 1 := mul_le_mul hr.le (hb _) (norm_nonneg _) zero_le_one
    _ = 1 := by norm_num

/-- The intersection of all p-adic unit balls inside Q is Z. -/
private theorem qv_integral (r : ℚ) (h : ∀ (p : ℕ) [Fact p.Prime], ‖(r : ℚ_[p])‖ ≤ 1) :
    (r.num : ℚ) = r := by
  apply Rat.coe_int_num_of_den_eq_one
  by_contra hn
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hn
  letI : Fact p.Prime := ⟨hp⟩
  have hu := PadicInt.isUnit_den r (h p)
  have he := PadicInt.isUnit_iff.mp hu
  have hl := PadicInt.norm_natCast_lt_one_iff.mpr hd
  rw [he] at hl
  exact (lt_irrefl (1 : ℝ)) hl

end Algebra

section NumberFields

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [Algebra F Ω] [Algebra H Ω] [IsScalarTower F H Ω] [Normal F H]
  (G : Type) [CommGroup G] [Fintype G] (e : G ≃* Gal(H/F))

private def qvFrob (v : FinPlace F) : G := resG F H G e (frobAt F v)

private def qvFactor (χ : G →* ℂˣ) (v : FinPlace F) (n : ℕ) : ℂ :=
  1 - (χ (qvFrob F H G e v) : ℂ) * (v.q : ℂ) ^ n

private def qvValue (S : Finset (FinPlace F)) (v w : FinPlace F) (n : ℕ)
    (b : G → ℚ) : Prop :=
  ∀ χ : G →* ℂˣ, ∃ f : ℂ → ℂ, IsArtinContinuation F H G e χ ↑S f ∧
    qvEval b χ = (qvFactor F H G e χ v n * qvFactor F H G e χ w n) * f (1 - (n : ℂ))

private theorem qv_point (n : ℕ) (hn : 2 ≤ n) :
    1 - (n : ℂ) ∈ ({1} : Set ℂ)ᶜ := by
  simp only [mem_compl_iff, mem_singleton_iff]
  intro he
  have he' := congrArg Complex.re he
  simp only [Complex.sub_re, Complex.one_re, Complex.natCast_re] at he'
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

private theorem qv_cont_unique (χ : G →* ℂˣ) (S : Finset (FinPlace F))
    (f g : ℂ → ℂ) (hf : IsArtinContinuation F H G e χ ↑S f)
    (hg : IsArtinContinuation F H G e χ ↑S g) : EqOn f g ({1} : Set ℂ)ᶜ := by
  have ho : IsOpen ({1} : Set ℂ)ᶜ := isOpen_compl_singleton
  refine (hf.1.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
    (hg.1.analyticOnNhd ho)
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
    (z₀ := (2 : ℂ)) (by norm_num) ?_
  have h : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  filter_upwards [h] with s hs
  rw [hf.2 s hs, hg.2 s hs]

private theorem qv_cont_insert (χ : G →* ℂˣ) (S : Finset (FinPlace F))
    (v : FinPlace F) (hv : v ∉ S) (f : ℂ → ℂ)
    (hf : IsArtinContinuation F H G e χ ↑S f) :
    IsArtinContinuation F H G e χ ↑(insert v S)
      (fun s ↦ f s * (1 - charAt F H G e χ v * (v.q : ℂ) ^ (-s))) := by
  constructor
  · apply hf.1.mul
    apply Differentiable.differentiableOn
    haveI : NeZero (v.q : ℂ) :=
      ⟨by exact_mod_cast (Nat.ne_of_gt (lt_trans Nat.zero_lt_one v.one_lt_q))⟩
    exact (differentiable_const _).sub ((differentiable_const _).mul
      ((differentiable_const_cpow_of_neZero (v.q : ℂ)).comp differentiable_id.neg))
  · intro s hs
    change f s * (1 - charAt F H G e χ v * (v.q : ℂ) ^ (-s)) =
      artinL F H G e χ ↑(insert v S) s
    rw [hf.2 s hs, Finset.coe_insert, artinL_insert F H G e χ _ v (by simpa using hv) hs]

private theorem qv_cont_exists (hdeg : Module.finrank F H = 2)
    (hreal : ∀ v : InfinitePlace F, v.IsReal) (c : G)
    (hc : ∀ (φ : H →+* ℂ) (x : H), φ (e c x) = starRingEnd ℂ (φ x))
    (S : Finset (FinPlace F)) (χ : G →* ℂˣ) :
    ∃ f : ℂ → ℂ, IsArtinContinuation F H G e χ ↑S f := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨Q, W, L, _, _, _, hL, _⟩ :=
      Imported.artin_quadratic_functional_equation F H G e hreal hdeg c hc χ
    exact ⟨L, by simpa using hL⟩
  | @insert v S hv ih =>
    obtain ⟨f, hf⟩ := ih
    exact ⟨_, qv_cont_insert F H G e χ S v hv f hf⟩

private theorem qv_charAt (χ : G →* ℂˣ) (v : FinPlace F)
    (hv : IsUnramifiedIn F H v) :
    charAt F H G e χ v = (χ (qvFrob F H G e v) : ℂ) := by
  classical
  have hu : CharUnramifiedAt F H G e χ v := by
    intro σ hσ
    have hh := hv (placeOver v) (FinPlace.isPlaceOver_placeOver v) σ hσ
    simp only [resG, MonoidHom.comp_apply, hh, map_one]
  simp [charAt, hu, qvFrob]

private theorem qv_factor_bound (χ : G →* ℂˣ) (v : FinPlace F) (k : ℕ) (hk : 0 < k) :
    qvFactor F H G e χ v k ≠ 0 ∧
      ‖qvFactor F H G e χ v k‖ ≤ 2 * (v.q : ℝ) ^ k := by
  have hq : (1 : ℝ) < v.q := by exact_mod_cast v.one_lt_q
  have hp : (1 : ℝ) < (v.q : ℝ) ^ k := one_lt_pow₀ hq (Nat.ne_of_gt hk)
  refine ⟨?_, ?_⟩
  · intro h
    have he := congrArg (fun x : ℂ ↦ ‖x‖) (sub_eq_zero.mp (show
      1 - (χ (qvFrob F H G e v) : ℂ) * (v.q : ℂ) ^ k = 0 from h))
    simp only [norm_one, norm_mul, norm_coe_char, one_mul, norm_pow,
      Complex.norm_natCast] at he
    linarith
  · unfold qvFactor
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖(χ (qvFrob F H G e v) : ℂ) * (v.q : ℂ) ^ k‖ := norm_sub_le _ _
      _ = 1 + (v.q : ℝ) ^ k := by
        simp only [norm_one, norm_mul, norm_coe_char, norm_pow, Complex.norm_natCast, one_mul]
      _ ≤ _ := by linarith

private theorem qv_norm_dvd_iff (p : ℕ) (hp : p.Prime) (v : FinPlace F) :
    p ∣ v.q ↔ v ∈ placesDividing F p := by
  classical
  letI := v.isMaximal
  obtain ⟨r, k, hk, hrmem, hr, hq⟩ := v.asIdeal.exists_prime_and_absNorm_eq_pow
  change v.q = r ^ k at hq
  constructor
  · intro hd
    rw [hq] at hd
    have he := (Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow hd)
    subst p
    exact hrmem
  · intro hm
    change (p : 𝓞 F) ∈ v.asIdeal at hm
    have he : p = r := by
      by_contra hne
      obtain ⟨u, t, hut⟩ := Nat.Coprime.cast (R := 𝓞 F) ((Nat.coprime_primes hp hr).mpr hne)
      apply v.isPrime.ne_top
      rw [Ideal.eq_top_iff_one, ← hut]
      exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left u hm) (v.asIdeal.mul_mem_left t hrmem)
    subst p
    rw [hq]
    exact dvd_pow_self r (Nat.ne_of_gt hk)

private theorem qv_cyc_frob (p : ℕ) [Fact p.Prime] (v : FinPlace F)
    (hv : v ∉ placesDividing F p) : (cycChar Ω p (frobAt F v) : ℤ_[p]) = v.q := by
  have hf : IsFrob (placeOver v) v.q (frobAt F v) := by
    unfold frobAt
    exact Classical.epsilon_spec (v.isPlaceOver_placeOver.exists_isFrob Gal(Ω/F))
  exact hf.cycChar_eq p (v.isPlaceOver_placeOver.valuation_natCast_eq_one_iff.2 hv)

private theorem qv_value_unique (S : Finset (FinPlace F)) (v w : FinPlace F)
    (n : ℕ) (hn : 2 ≤ n) (a b : G → ℚ)
    (ha : qvValue F H G e S v w n a) (hb : qvValue F H G e S v w n b) : a = b := by
  have hz : (fun g : G ↦ (a g : ℂ) - (b g : ℂ)) = 0 := by
    apply eq_zero_of_forall_char
    intro χ
    obtain ⟨f, hf, hfa⟩ := ha χ
    obtain ⟨l, hl, hlb⟩ := hb χ
    have he := qv_cont_unique F H G e χ S f l hf hl (qv_point n hn)
    simp only [sub_mul, Finset.sum_sub_distrib]
    change qvEval a χ - qvEval b χ = 0
    rw [hfa, hlb, he, sub_self]
  funext g
  have he : (a g : ℂ) - (b g : ℂ) = 0 := congrFun hz g
  exact_mod_cast (sub_eq_zero.mp he)

/-- Remove a single extra p-place, preserving the integrality at p.
The equality of analytic continuations is used at the integer, not an
evaluation of the Dirichlet series outside its half-plane. -/
private theorem qv_remove_place (p : ℕ) [Fact p.Prime]
    (hcont : ∀ (S : Finset (FinPlace F)) (χ : G →* ℂˣ),
      ∃ f : ℂ → ℂ, IsArtinContinuation F H G e χ ↑S f)
    (hquad : ∀ d : G, d * d = 1)
    (S : Finset (FinPlace F)) (v w u : FinPlace F) (hu : u ∉ S)
    (hur : IsUnramifiedIn F H u) (hup : u ∈ placesDividing F p)
    (n : ℕ) (hn : 2 ≤ n) (b : G → ℚ)
    (hb : qvValue F H G e (insert u S) v w n b)
    (hbp : ∀ g, ‖(b g : ℚ_[p])‖ ≤ 1) :
    ∃ a : G → ℚ, qvValue F H G e S v w n a ∧ ∀ g, ‖(a g : ℚ_[p])‖ ≤ 1 := by
  classical
  let d := qvFrob F H G e u
  let r : ℚ := (u.q : ℚ) ^ (n - 1)
  let a := qvUnfilter d r b
  have hr : (1 : ℚ) < r := one_lt_pow₀ (by exact_mod_cast u.one_lt_q) (by omega)
  have hr2 : (1 : ℚ) < r ^ 2 := one_lt_pow₀ hr (by decide)
  have hrden : 1 - r ^ 2 ≠ 0 := sub_ne_zero.mpr hr2.ne
  have hfilter : qvSmooth d r a = b := qv_filter_unfilter d (hquad d) r hrden b
  refine ⟨a, ?_, qv_padic_unfilter p d u.q (n - 1)
    ((qv_norm_dvd_iff F p (Fact.out : p.Prime) u).mpr hup) (by omega) b hbp⟩
  intro χ
  obtain ⟨f, hf⟩ := hcont S χ
  obtain ⟨l, hl, hval⟩ := hb χ
  have he := qv_cont_unique F H G e χ (insert u S) l _ hl
    (qv_cont_insert F H G e χ S u hu f hf) (qv_point n hn)
  have h_exp : -(1 - (n : ℂ)) = ((n - 1 : ℕ) : ℂ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast
    ring
  change l (1 - (n : ℂ)) = f (1 - (n : ℂ)) *
    (1 - charAt F H G e χ u * (u.q : ℂ) ^ (-(1 - (n : ℂ)))) at he
  rw [qv_charAt F H G e χ u hur, h_exp, Complex.cpow_natCast] at he
  have he' : l (1 - (n : ℂ)) =
      f (1 - (n : ℂ)) * qvFactor F H G e χ u (n - 1) := he
  have hmul := qv_eval_smooth d r a χ
  rw [hfilter] at hmul
  have hm : qvEval b χ = qvFactor F H G e χ u (n - 1) * qvEval a χ := by
    simpa [qvFactor, d, r] using hmul
  refine ⟨f, hf, ?_⟩
  apply mul_left_cancel₀ ((qv_factor_bound F H G e χ u (n - 1) (by omega)).1)
  calc
    _ = qvEval b χ := hm.symm
    _ = _ := by rw [hval, he']; ring

/-- Deligne–Ribet at p, followed by removal of the additional p-Euler
factors. This gives rational coefficients for the original imprimitive
value, with denominator prime to p. -/
private theorem qv_at_prime [IsTotallyReal F]
    (hF : 1 < Module.finrank ℚ F)
    (hcont : ∀ (S : Finset (FinPlace F)) (χ : G →* ℂˣ),
      ∃ f : ℂ → ℂ, IsArtinContinuation F H G e χ ↑S f)
    (hquad : ∀ d : G, d * d = 1)
    (S : Finset (FinPlace F)) (hS : ∀ v ∉ S, IsUnramifiedIn F H v)
    (v w : FinPlace F) (hq : Nat.Coprime v.q w.q)
    (n : ℕ) (hn : 2 ≤ n) (p : ℕ) [Fact p.Prime] :
    ∃ b : G → ℚ, qvValue F H G e S v w n b ∧ ∀ g, ‖(b g : ℚ_[p])‖ ≤ 1 := by
  classical
  let P : Finset (FinPlace F) :=
    Finset.univ.image (fun x : placesDividing F p ↦ x.val)
  let U := P \ S
  let S' := S ∪ U
  have hP (u : FinPlace F) : u ∈ P ↔ u ∈ placesDividing F p := by
    constructor
    · intro hu
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hu
      rw [← hx]
      exact x.property
    · intro hu
      exact Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_univ _, rfl⟩
  have hpS' : ∀ u ∈ placesDividing F p, u ∈ S' := by
    intro u hu
    have hp := (hP u).mpr hu
    by_cases hs : u ∈ S
    · exact Finset.mem_union_left _ hs
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hp, hs⟩)
  have hS' : ∀ u ∉ S', IsUnramifiedIn F H u := by
    intro u hu
    exact hS u (fun hs ↦ hu (Finset.mem_union_left _ hs))
  obtain ⟨Z, a, hZ, ha, hK⟩ := Imported.deligne_ribet_kummer F H G e hF S' hS' p hpS'
  let k := n - 1
  have hk : k + 1 = n := by dsimp [k]; omega
  let a₀ := a k
  -- Indicator tests pick out individual coefficients of a single smoothing.
  have hsingle (u : FinPlace F) (hu : u ∉ placesDividing F p) (t : G) :
      ‖((qvSmooth (qvFrob F H G e u) ((u.q : ℚ) ^ n) a₀ t : ℚ) : ℚ_[p])‖ ≤ 1 := by
    let i : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
    let f : G → ℚ_[p] := fun g ↦ if g = t then 1 else 0
    let ε : Fin (k + 1) → G → ℚ_[p] := fun j g ↦ if j = i then f g else 0
    have hε : ∀ I : Ideal (𝓞 F), IdealPrimeTo F S' I →
        ∃ z : ℤ_[p], (z : ℚ_[p]) =
          ∑ j, ε j (artinSymbol F H G e I) * (Ideal.absNorm I : ℚ_[p]) ^ j.val := by
      intro I _
      refine ⟨(if artinSymbol F H G e I = t then 1 else 0) *
        (Ideal.absNorm I : ℤ_[p]) ^ k, ?_⟩
      rw [Finset.sum_eq_single i]
      · by_cases ht : artinSymbol F H G e I = t <;> simp [ε, i, f, ht]
      · intro j _ hj
        simp [ε, hj]
      · simp
    obtain ⟨z, hz⟩ := hK (k + 1) ε hε (frobAt F u)
    have hcyc := qv_cyc_frob F p u hu
    have hz' : (z : ℚ_[p]) =
        ∑ g : G, (a₀ g : ℚ_[p]) *
          (f g - (u.q : ℚ_[p]) ^ n * f (qvFrob F H G e u * g)) := by
      rw [hz, Finset.sum_eq_single i]
      · simp [ε, i, a₀, hk, hcyc, qvFrob]
      · intro j _ hj
        simp [ε, hj]
      · simp
    rw [← qv_smooth_sum (qvFrob F H G e u) ((u.q : ℚ_[p]) ^ n)
      (fun g ↦ (a₀ g : ℚ_[p])) f] at hz'
    rw [Finset.sum_eq_single t] at hz'
    · have hz'' : (z : ℚ_[p]) =
          ((qvSmooth (qvFrob F H G e u) ((u.q : ℚ) ^ n) a₀ t : ℚ) : ℚ_[p]) := by
        simpa [f, qvSmooth, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast] using hz'
      rw [← hz'', PadicInt.norm_coe]
      exact z.norm_le_one
    · intro g _ hg
      simp [f, hg]
    · simp
  let b := qvSmooth (qvFrob F H G e v) ((v.q : ℚ) ^ n)
    (qvSmooth (qvFrob F H G e w) ((w.q : ℚ) ^ n) a₀)
  have hbp : ∀ g, ‖(b g : ℚ_[p])‖ ≤ 1 := by
    by_cases hw : w ∈ placesDividing F p
    · have hv : v ∉ placesDividing F p := by
        intro hv
        have hpv := (qv_norm_dvd_iff F p (Fact.out : p.Prime) v).mpr hv
        have hpw := (qv_norm_dvd_iff F p (Fact.out : p.Prime) w).mpr hw
        have hp1 : p ∣ 1 := by simpa [hq.gcd_eq_one] using Nat.dvd_gcd hpv hpw
        exact (Fact.out : p.Prime).not_dvd_one hp1
      dsimp only [b]
      rw [qv_smooth_comm]
      exact qv_padic_smooth p _ w.q n _ (hsingle v hv)
    · exact qv_padic_smooth p _ v.q n _ (hsingle w hw)
  have hb : qvValue F H G e S' v w n b := by
    intro χ
    let f : ℂ → ℂ := fun s ↦ ∑ g : G, (χ g : ℂ) * Z g s
    have hf : IsArtinContinuation F H G e χ ↑S' f := by
      constructor
      · exact DifferentiableOn.fun_sum fun g _ ↦ (hZ g).1.const_mul (χ g : ℂ)
      · intro s hs
        change (∑ g : G, (χ g : ℂ) * Z g s) = _
        rw [artinL_eq_sum_partialZeta F H G e χ S' (by simpa using hS') hs]
        exact Finset.sum_congr rfl fun g _ ↦ by rw [(hZ g).2 s hs]
    refine ⟨f, hf, ?_⟩
    have hpoint : -(k : ℂ) = 1 - (n : ℂ) := by
      have he : (k : ℂ) + 1 = (n : ℂ) := by exact_mod_cast hk
      linear_combination -he
    have haeval : qvEval a₀ χ = f (1 - (n : ℂ)) := by
      unfold qvEval f
      apply Finset.sum_congr rfl
      intro g _
      rw [show (a₀ g : ℂ) = Z g (-(k : ℂ)) from ha k g, hpoint, mul_comm]
    dsimp only [b]
    rw [qv_eval_smooth, qv_eval_smooth, haeval]
    simp only [qvFactor, Rat.cast_pow, Rat.cast_natCast]
    ring
  -- Strip the additional p-Euler factors one at a time.
  have hremove (V : Finset (FinPlace F)) :
      (∀ u ∈ V, u ∉ S ∧ u ∈ placesDividing F p) →
      ∀ B : G → ℚ, qvValue F H G e (S ∪ V) v w n B →
        (∀ g, ‖(B g : ℚ_[p])‖ ≤ 1) →
        ∃ A : G → ℚ, qvValue F H G e S v w n A ∧ ∀ g, ‖(A g : ℚ_[p])‖ ≤ 1 := by
    induction V using Finset.induction_on with
    | empty =>
      intro _ B hB hBp
      exact ⟨B, by simpa using hB, hBp⟩
    | @insert u V hu ih =>
      intro hV B hB hBp
      have hu' := hV u (Finset.mem_insert_self _ _)
      have huSV : u ∉ S ∪ V := by simp [hu'.1, hu]
      have he : S ∪ insert u V = insert u (S ∪ V) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_insert]
        tauto
      rw [he] at hB
      obtain ⟨A, hA, hAp⟩ := qv_remove_place F H G e p hcont hquad (S ∪ V) v w u
        huSV (hS u hu'.1) hu'.2 n hn B hB hBp
      exact ih (fun t ht ↦ hV t (Finset.mem_insert_of_mem ht)) A hA hAp
  apply hremove U _ b hb hbp
  intro u hu
  exact ⟨(Finset.mem_sdiff.mp hu).2, (hP u).mp (Finset.mem_sdiff.mp hu).1⟩

/-- The integral involuted, twice-smoothed special value and its explicit
quadratic Artin bound. The smoothing norms are coprime so every coefficient
prime admits at least one prime-to-p smoothing.

The parentheses around the S-product are essential: Mathlib's big-product
body has precedence 67, so an unparenthesized following multiplication
would incorrectly put the two smoothing factors inside that product
(and lose them altogether when S is empty). -/
theorem exists_smoothedStickelberger_value
    (F H : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field H] [NumberField H]
    [Algebra F H] [Algebra F Ω] [Algebra H Ω] [IsScalarTower F H Ω] [Normal F H]
    (G : Type) [CommGroup G] [Fintype G] (e : G ≃* Gal(H/F))
    (hdeg : Module.finrank F H = 2) (hF : 1 < Module.finrank ℚ F)
    (c : G) (hc : ∀ (φ : H →+* ℂ) (x : H), φ (e c x) = starRingEnd ℂ (φ x))
    (S : Finset (FinPlace F)) (hS : ∀ v ∉ S, IsUnramifiedIn F H v)
    (v₁ v₂ : FinPlace F) (h₁ : v₁ ∉ S) (h₂ : v₂ ∉ S) (hq : Nat.Coprime v₁.q v₂.q)
    (n : ℕ) (hn : 2 ≤ n) :
    ∃ θ : MonoidAlgebra ℤ G, IsDualStickelberger F H G e S {v₁, v₂} n θ ∧
      ∀ χ : G →* ℂˣ, (χ c : ℂ) = (-1) ^ n →
        ∑ g : G, (θ.coeff g : ℂ) * (χ g : ℂ) ≠ 0 ∧
        ‖∑ g : G, (θ.coeff g : ℂ) * (χ g : ℂ)‖ ≤
          ((discr H).natAbs : ℝ) ^ n * ((n : ℝ) ^ n * 3) ^ Module.finrank ℚ F *
            (∏ v ∈ S, (2 * (v.q : ℝ) ^ n)) * (4 * ((v₁.q : ℝ) * v₂.q) ^ n) := by
  classical
  haveI : IsGalois F H := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  have hcard : Fintype.card G = 2 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr e.toEquiv,
      IsGalois.card_aut_eq_finrank F H, hdeg]
  have hquad : ∀ d : G, d * d = 1 := by
    intro d
    have hd : d ^ Fintype.card G = 1 := pow_card_eq_one
    rw [hcard, pow_two] at hd
    exact hd
  have hreal : ∀ v : InfinitePlace F, v.IsReal := IsTotallyReal.isReal
  have hcont := qv_cont_exists F H G e hdeg hreal c hc
  have hp (p : ℕ) [Fact p.Prime] :
      ∃ b : G → ℚ, qvValue F H G e S v₁ v₂ n b ∧ ∀ g, ‖(b g : ℚ_[p])‖ ≤ 1 :=
    qv_at_prime F H G e hF hcont hquad S hS v₁ v₂ hq n hn p
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨b, hb, _⟩ := hp 2
  have hbint (g : G) : ((b g).num : ℚ) = b g := by
    apply qv_integral
    intro p hp'
    obtain ⟨a, ha, hap⟩ := hp p
    have he := qv_value_unique F H G e S v₁ v₂ n hn b a hb ha
    rw [he]
    exact hap g
  let θ : MonoidAlgebra ℤ G := MonoidAlgebra.ofCoeff
    (Finsupp.equivFunOnFinite.symm fun g ↦ (b g).num)
  have hθ (g : G) : (θ.coeff g : ℂ) = (b g : ℂ) := by
    change (((b g).num : ℤ) : ℂ) = (b g : ℂ)
    exact_mod_cast hbint g
  have hv : v₁ ≠ v₂ := by
    intro he
    subst v₂
    have he' : v₁.q = 1 := by simpa using hq.gcd_eq_one
    exact v₁.one_lt_q.ne' he'
  have hsum (χ : G →* ℂˣ) :
      (∑ g : G, (θ.coeff g : ℂ) * (χ g : ℂ)) = qvEval b χ := by
    unfold qvEval
    exact Finset.sum_congr rfl fun g _ ↦ by rw [hθ]
  refine ⟨θ, ?_, ?_⟩
  · intro χ
    obtain ⟨f, hf, hval⟩ := hb χ
    refine ⟨f, hf, ?_⟩
    rw [hsum, hval]
    simp [qvFactor, qvFrob, Finset.prod_insert, hv]
  · intro χ hχ
    obtain ⟨f, hf, hval⟩ := hb χ
    obtain ⟨hfne, hfB⟩ := artinContinuation_value_bound F H G e hreal hdeg c hc χ n hn hχ S f hf
    obtain ⟨hvne, hvB⟩ := qv_factor_bound F H G e χ v₁ n (by omega)
    obtain ⟨hwne, hwB⟩ := qv_factor_bound F H G e χ v₂ n (by omega)
    rw [hsum, hval]
    refine ⟨mul_ne_zero (mul_ne_zero hvne hwne) hfne, ?_⟩
    rw [norm_mul, norm_mul]
    calc
      _ ≤ ((2 * (v₁.q : ℝ) ^ n) * (2 * (v₂.q : ℝ) ^ n)) *
          (((discr H).natAbs : ℝ) ^ n * ((n : ℝ) ^ n * 3) ^ Module.finrank ℚ F *
            ∏ v ∈ S, (2 * (v.q : ℝ) ^ n)) := by
        exact mul_le_mul (mul_le_mul hvB hwB (norm_nonneg _) (by positivity))
          hfB (norm_nonneg _) (by positivity)
      _ = _ := by simp only [mul_pow]; ring

end NumberFields

end RealQuadraticHecke.RelSha
