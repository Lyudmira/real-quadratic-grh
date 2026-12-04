import Mathlib

/-!
# Window balls in the mixed space and the count of prime elements of higher degree

Elementary inputs for the prime windows of `K/PrimeWindow/FixedFieldWindows.lean` (readable
PAPER.md §8.3–8.4), over an arbitrary number field `L` unless stated otherwise:

* `norm_pos_of_isTotallyComplex`: in a totally complex field the norm of a nonzero element is
  positive; `norm_int_modEq_one_of_sub_mem`: `x ≡ 1 mod M 𝓞_L` gives `N_{L/ℚ} x ≡ 1 mod M`;
  `splits_of_absNorm_span_eq_prime`: in a Galois field, a principal prime ideal of prime norm `p`
  with `p ∤ disc L` makes `p` split completely.
* `windowBall L ρ η`: the sup-norm ball of radius `ρ η` around `ρ · (1, …, 1)` in the mixed space
  `ℝ^{r₁} × ℂ^{r₂}`; its points have all `|x|_w ∈ (ρ(1-η), ρ(1+η))`, its volume is
  `(ρ η)^n · vol(B(0,1))`.
* `card_badSet_le`: the elements of a window ball generating a prime ideal of non-prime norm number
  at most `κ n (√T + 1)`, `T = (ρ(1+η))^n` (readable (8.11): each such ideal lies over a prime
  `p ≤ √T`, has at most `n` conjugates over `p`, and at most `κ` generators in the ball, the ratio
  of two generators being an integer with all conjugates at most `2`).
* `exists_window_ineq`: the numerical inequality (8.10) in the Landau–Page range `log Q ≤ c √U`.
* `integral_window_ge`: the lower bound `1 - N(z)^{β-1} ≥ (1 - β)/2` for the integrand of Kai's
  main term over a window (readable §8.4).
-/

noncomputable section
open NumberField

namespace RealQuadraticHecke.PrimeWindow

variable {L : Type*} [Field L] [NumberField L]

/-- In a totally complex number field the norm of a nonzero element is positive. -/
theorem norm_pos_of_isTotallyComplex [IsTotallyComplex L] {x : L} (hx : x ≠ 0) :
    0 < Algebra.norm ℚ x := by
  classical
  have key : algebraMap ℚ ℂ (Algebra.norm ℚ x) =
      ((∏ w : InfinitePlace L, Complex.normSq (w.embedding x) : ℝ) : ℂ) := by
    rw [Algebra.norm_eq_prod_embeddings ℚ ℂ x]
    rw [← Fintype.prod_equiv (RingHom.equivRatAlgHom L ℂ) (fun f => f x) (fun φ => φ x)
      fun _ => by simp [RingHom.equivRatAlgHom_apply]]
    rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ => φ x)]
    push_cast
    refine Finset.prod_congr rfl fun w _ => ?_
    have hc : ComplexEmbedding.conjugate w.embedding ≠ w.embedding := by
      intro h
      exact (InfinitePlace.not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex w))
        (InfinitePlace.isReal_iff.mpr (ComplexEmbedding.isReal_iff.mpr h))
    have hfib : (Finset.univ.filter fun φ : L →+* ℂ => InfinitePlace.mk φ = w) =
        {w.embedding, ComplexEmbedding.conjugate w.embedding} := by
      ext φ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro h
        rcases InfinitePlace.mk_eq_iff.mp (h.trans (InfinitePlace.mk_embedding w).symm) with
          h1 | h1
        · exact Or.inl h1
        · right
          rw [← h1]; exact (star_star φ).symm
      · rintro (rfl | rfl)
        · exact InfinitePlace.mk_embedding w
        · rw [InfinitePlace.mk_conjugate_eq, InfinitePlace.mk_embedding]
    rw [hfib, Finset.prod_pair hc.symm, ComplexEmbedding.conjugate_coe_eq, Complex.mul_conj]
  have hpos : 0 < ∏ w : InfinitePlace L, Complex.normSq (w.embedding x) :=
    Finset.prod_pos fun w _ => Complex.normSq_pos.mpr ((map_ne_zero _).mpr hx)
  have h2 : ((Algebra.norm ℚ x : ℝ) : ℂ) =
      ((∏ w : InfinitePlace L, Complex.normSq (w.embedding x) : ℝ) : ℂ) := by
    rw [← key]; simp
  have h3 := Complex.ofReal_injective h2
  exact_mod_cast h3 ▸ hpos

/-- If `x ≡ 1 mod M 𝓞_L` then `N_{L/ℚ}(x) ≡ 1 mod M`. -/
theorem norm_int_modEq_one_of_sub_mem {M : ℕ} {x : 𝓞 L}
    (hx : x - 1 ∈ Ideal.span {(M : 𝓞 L)}) : Algebra.norm ℤ x ≡ 1 [ZMOD M] := by
  classical
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp hx
  let b := RingOfIntegers.basis L
  let f : ℤ →+* ZMod M := Int.castRingHom (ZMod M)
  let g : 𝓞 L →+* Matrix _ _ (ZMod M) :=
    f.mapMatrix.comp (Algebra.leftMulMatrix b).toRingHom
  have hM : (M : Matrix (Module.Free.ChooseBasisIndex ℤ (𝓞 L))
      (Module.Free.ChooseBasisIndex ℤ (𝓞 L)) (ZMod M)) = 0 := by
    rw [← map_natCast (algebraMap (ZMod M) _), ZMod.natCast_self, map_zero]
  have hgx : g x = 1 := by
    have : x = 1 + y * (M : 𝓞 L) := by rw [hy]; ring
    rw [this, map_add, map_one, map_mul, map_natCast, hM, mul_zero, add_zero]
  rw [Algebra.norm_eq_matrix_det b, ← ZMod.intCast_eq_intCast_iff]
  have := f.map_det (Algebra.leftMulMatrix b x)
  simp only [f, eq_intCast] at this
  rw [this, Int.cast_one]
  have h2 : f.mapMatrix (Algebra.leftMulMatrix b x) = 1 := hgx
  simp only [f] at h2
  rw [h2, Matrix.det_one]

/-- A Galois number field: if `(π)` is a prime ideal of absolute norm a prime `p` not dividing the
discriminant, then `p` splits completely: every prime of `𝓞 L` above `p` is unramified and has
absolute norm `p`. -/
theorem splits_of_absNorm_span_eq_prime [IsGalois ℚ L] {π : 𝓞 L} {p : ℕ} (hp : p.Prime)
    (hπ : Ideal.absNorm (Ideal.span {π}) = p) (hdisc : ¬ (p : ℤ) ∣ discr L) :
    ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime], (p : 𝓞 L) ∈ Q →
      Algebra.IsUnramifiedAt ℤ Q ∧ Ideal.absNorm Q = p := by
  intro Q hQ hpQ
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  refine ⟨(NumberField.not_dvd_discr_iff_forall_mem L (𝓞 L) hpZ).mp hdisc Q hQ
    (by simpa using hpQ), ?_⟩
  set P := Ideal.span {π} with hPdef
  have hPprime : P.IsPrime :=
    Ideal.isPrime_of_irreducible_absNorm (by rw [hπ]; exact hp.prime.irreducible)
  have := hPprime
  have hpP : ((p : ℤ) : 𝓞 L) ∈ P := by
    have := Ideal.absNorm_mem P
    rw [hπ] at this
    simpa using this
  have hPov : P.LiesOver (Ideal.span {(p : ℤ)}) :=
    (Ideal.liesOver_span_iff hPprime.ne_top hpZ).mpr hpP
  have hQov : Q.LiesOver (Ideal.span {(p : ℤ)}) :=
    (Ideal.liesOver_span_iff hQ.ne_top hpZ).mpr (by simpa using hpQ)
  have hdeg := Ideal.inertiaDeg_eq_of_isGaloisGroup (Ideal.span {(p : ℤ)}) P Q (L ≃ₐ[ℚ] L)
  have hP1 := Ideal.natAbs_pow_inertiaDeg (p : ℤ) P
  have hQ1 := Ideal.natAbs_pow_inertiaDeg (p : ℤ) Q
  rw [hπ, Int.natAbs_natCast] at hP1
  rw [Int.natAbs_natCast] at hQ1
  have hf : P.inertiaDeg ℤ = 1 := by
    have := Nat.pow_right_injective hp.two_le (hP1.trans (pow_one p).symm)
    exact this
  rw [← hQ1, ← hdeg, hf, pow_one]

end RealQuadraticHecke.PrimeWindow

open scoped Classical
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Metric MeasureTheory

namespace RealQuadraticHecke.PrimeWindow

variable (L : Type*) [Field L] [NumberField L]

/-- The ball of radius `ρ η` (sup norm) around the point `ρ · (1, …, 1)` of the mixed space. -/
def windowBall (ρ η : ℝ) : Set (mixedSpace L) := Metric.ball (ρ • (1 : mixedSpace L)) (ρ * η)

variable {L}

lemma normAtPlace_le_norm (w : InfinitePlace L) (x : mixedSpace L) : normAtPlace w x ≤ ‖x‖ := by
  classical
  rw [norm_eq_sup'_normAtPlace]
  exact Finset.le_sup' (fun w => normAtPlace w x) (Finset.mem_univ w)

omit [NumberField L] in
lemma normAtPlace_smul_one {ρ : ℝ} (hρ : 0 < ρ) (w : InfinitePlace L) :
    normAtPlace w (ρ • (1 : mixedSpace L)) = ρ := by
  rw [normAtPlace_smul, map_one, mul_one, abs_of_pos hρ]

lemma normAtPlace_mem_of_mem_windowBall {ρ η : ℝ} (hρ : 0 < ρ) {z : mixedSpace L}
    (hz : z ∈ windowBall L ρ η) (w : InfinitePlace L) :
    ρ * (1 - η) < normAtPlace w z ∧ normAtPlace w z < ρ * (1 + η) := by
  have hd : ‖z - ρ • (1 : mixedSpace L)‖ < ρ * η := by
    simpa [windowBall, dist_eq_norm] using hz
  have h1 : normAtPlace w (z - ρ • (1 : mixedSpace L)) < ρ * η :=
    (normAtPlace_le_norm w _).trans_lt hd
  have hc := normAtPlace_smul_one (L := L) hρ w
  constructor
  · have h2 := normAtPlace_add_le w z (ρ • (1 : mixedSpace L) - z)
    rw [add_sub_cancel, hc, ← neg_sub, normAtPlace_neg] at h2
    linarith
  · have h2 := normAtPlace_add_le w (ρ • (1 : mixedSpace L)) (z - ρ • (1 : mixedSpace L))
    rw [add_sub_cancel, hc] at h2
    linarith

lemma norm_le_of_mem_windowBall {ρ η : ℝ} (hρ : 0 < ρ) {z : mixedSpace L}
    (hz : z ∈ windowBall L ρ η) :
    mixedEmbedding.norm z ≤ (ρ * (1 + η)) ^ Module.finrank ℚ L := by
  rw [mixedEmbedding.norm_apply, ← sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun w _ => pow_nonneg (normAtPlace_nonneg w z) _)
    fun w _ => pow_le_pow_left₀ (normAtPlace_nonneg w z)
      (normAtPlace_mem_of_mem_windowBall hρ hz w).2.le _

lemma le_norm_of_mem_windowBall {ρ η : ℝ} (hρ : 0 < ρ) (hη : η ≤ 1) {z : mixedSpace L}
    (hz : z ∈ windowBall L ρ η) :
    (ρ * (1 - η)) ^ Module.finrank ℚ L ≤ mixedEmbedding.norm z := by
  have hρη : 0 ≤ ρ * (1 - η) := mul_nonneg hρ.le (by linarith)
  rw [mixedEmbedding.norm_apply, ← sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun w _ => pow_nonneg hρη _)
    fun w _ => pow_le_pow_left₀ hρη
      (normAtPlace_mem_of_mem_windowBall hρ hz w).1.le _

variable (L) in
/-- The volume of the unit ball of the mixed space. -/
def unitBallVolume : ℝ := (volume (Metric.ball (0 : mixedSpace L) 1)).toReal

lemma unitBallVolume_pos : 0 < unitBallVolume L :=
  ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne

lemma volume_windowBall {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η) :
    (volume (windowBall L ρ η)).toReal = (ρ * η) ^ Module.finrank ℚ L * unitBallVolume L := by
  rw [windowBall, Measure.addHaar_ball_of_pos _ _ (mul_pos hρ hη), mixedEmbedding.finrank,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (mul_pos hρ hη).le _), unitBallVolume]

lemma volume_windowBall_ne_top (ρ η : ℝ) : volume (windowBall L ρ η) ≠ ⊤ :=
  measure_ball_lt_top.ne

variable (L) in
/-- The integers of `L` all of whose conjugates have absolute value at most `B` form a finite
set. -/
lemma finite_setOf_place_le (B : ℝ) :
    {x : 𝓞 L | ∀ w : InfinitePlace L, w (x : L) ≤ B}.Finite := by
  have h := NumberField.Embeddings.finite_of_norm_le L ℂ B
  refine (h.preimage (Set.injOn_of_injective RingOfIntegers.coe_injective)).subset ?_
  intro x hx
  refine ⟨x.isIntegral_coe, fun φ => ?_⟩
  rw [← InfinitePlace.apply]
  exact hx _

variable (L) in
/-- The finite set of integers of `L` all of whose conjugates have absolute value at most `2`;
it contains the ratio of any two generators of a principal ideal lying in a window ball. -/
def smallIntegers : Set L := {x : L | IsIntegral ℤ x ∧ ∀ φ : L →+* ℂ, ‖φ x‖ ≤ 2}

lemma smallIntegers_finite : (smallIntegers L).Finite :=
  NumberField.Embeddings.finite_of_norm_le L ℂ 2

lemma mem_windowBall_ne_zero {ρ η : ℝ} (hρ : 0 < ρ) (hη : η ≤ 1) {x : 𝓞 L}
    (hx : mixedEmbedding L (x : L) ∈ windowBall L ρ η) : x ≠ 0 := by
  rintro rfl
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace L))
  have := (normAtPlace_mem_of_mem_windowBall hρ hx w).1
  simp at this
  nlinarith

/-- Two elements of a window ball (`η ≤ 1/4`) generating the same ideal differ by a factor in
`smallIntegers`. -/
lemma div_mem_smallIntegers {ρ η : ℝ} (hρ : 0 < ρ) (hη : η ≤ 1 / 4) {x y : 𝓞 L}
    (hx : mixedEmbedding L (x : L) ∈ windowBall L ρ η)
    (hy : mixedEmbedding L (y : L) ∈ windowBall L ρ η)
    (hxy : Ideal.span {x} = Ideal.span {y}) : (x : L) / (y : L) ∈ smallIntegers L := by
  have hy0 : y ≠ 0 := mem_windowBall_ne_zero hρ (by linarith) hy
  obtain ⟨u, hu⟩ := (Ideal.span_singleton_eq_span_singleton.mp hxy).symm
  -- hu : y * u = x
  have hdiv : (x : L) / (y : L) = ((u : 𝓞 L) : L) := by
    rw [← hu]
    push_cast
    field_simp [show (y : L) ≠ 0 from by exact_mod_cast hy0]
  refine ⟨hdiv ▸ (u : 𝓞 L).isIntegral_coe, fun φ => ?_⟩
  have hxw := normAtPlace_mem_of_mem_windowBall hρ hx (InfinitePlace.mk φ)
  have hyw := normAtPlace_mem_of_mem_windowBall hρ hy (InfinitePlace.mk φ)
  rw [normAtPlace_apply, InfinitePlace.apply] at hxw hyw
  rw [map_div₀, norm_div, div_le_iff₀ (by nlinarith)]
  nlinarith

lemma absNorm_span_eq_norm (x : 𝓞 L) :
    (Ideal.absNorm (Ideal.span {x}) : ℝ) = mixedEmbedding.norm (mixedEmbedding L (x : L)) := by
  rw [mixedEmbedding.norm_eq_norm, Ideal.absNorm_span_singleton, ← Algebra.coe_norm_int]
  simp [Nat.cast_natAbs]

variable (L) in
/-- The elements of a window ball generating a prime ideal whose absolute norm is not prime. -/
def badSet (ρ η : ℝ) : Set (𝓞 L) :=
  {x | mixedEmbedding L (x : L) ∈ windowBall L ρ η ∧ (Ideal.span {x}).IsPrime ∧
    ¬ (Ideal.absNorm (Ideal.span {x})).Prime}

lemma badSet_finite {ρ η : ℝ} (hρ : 0 < ρ) : (badSet L ρ η).Finite :=
  (finite_setOf_place_le L (ρ * (1 + η))).subset fun x hx w => by
    have := (normAtPlace_mem_of_mem_windowBall hρ hx.1 w).2
    rw [normAtPlace_apply] at this
    exact this.le

/-- For a nonzero prime `P`, `p = minFac (N P)` is prime and lies in `P`. -/
lemma minFac_absNorm_mem {P : Ideal (𝓞 L)} (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
    (Ideal.absNorm P).minFac.Prime ∧ (((Ideal.absNorm P).minFac : ℕ) : 𝓞 L) ∈ P := by
  have h1 : Ideal.absNorm P ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact hP.ne_top
  have hp := Nat.minFac_prime h1
  refine ⟨hp, ?_⟩
  obtain ⟨P', hP'max, hP'under, hdvd⟩ :=
    Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp P (Nat.minFac_dvd _)
  have hle : P ≤ P' := Ideal.le_of_dvd hdvd
  have hPmax : P.IsMaximal := hP.isMaximal hP0
  have hEq : P = P' := hPmax.eq_of_le hP'max.ne_top hle
  subst hEq
  have : ((Ideal.absNorm P).minFac : ℤ) ∈ P.under ℤ := by
    rw [hP'under]; exact Ideal.mem_span_singleton_self _
  simpa [Ideal.under, Ideal.mem_comap] using this

/-- The number of bad elements in a window ball is at most `κ n (√T + 1)`, where `T` bounds the
norms in the ball and `κ` is the number of `smallIntegers`. -/
theorem card_badSet_le {ρ η : ℝ} (hρ : 0 < ρ) (hη0 : 0 < η) (hη : η ≤ 1 / 4) :
    ((badSet_finite (L := L) (η := η) hρ).toFinset.card : ℝ) ≤
      (smallIntegers_finite (L := L)).toFinset.card * (Module.finrank ℚ L *
        (Real.sqrt ((ρ * (1 + η)) ^ Module.finrank ℚ L) + 1)) := by
  set s := (badSet_finite (L := L) (η := η) hρ).toFinset with hs
  set T : ℝ := (ρ * (1 + η)) ^ Module.finrank ℚ L with hT
  set B := ⌊Real.sqrt T⌋₊ with hBdef
  set κ := (smallIntegers_finite (L := L)).toFinset.card with hκ
  have hmem : ∀ x ∈ s, mixedEmbedding L (x : L) ∈ windowBall L ρ η ∧
      (Ideal.span {x}).IsPrime ∧ ¬ (Ideal.absNorm (Ideal.span {x})).Prime :=
    fun x hx => by rw [hs, Set.Finite.mem_toFinset] at hx; exact hx
  have hne0 : ∀ x ∈ s, Ideal.span {x} ≠ ⊥ := fun x hx => by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact mem_windowBall_ne_zero hρ (by linarith) (hmem x hx).1
  have step1 : s.card ≤ κ * (s.image fun x => Ideal.span {x}).card := by
    refine Finset.card_le_mul_card_image s κ fun P hP => ?_
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hP
    have hx₀0 : x₀ ≠ 0 := mem_windowBall_ne_zero hρ (by linarith) (hmem x₀ hx₀).1
    refine Finset.card_le_card_of_injOn (fun x : 𝓞 L => (x : L) / (x₀ : L)) ?_ ?_
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter] at hx
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      exact div_mem_smallIntegers hρ hη (hmem x hx.1).1 (hmem x₀ hx₀).1 hx.2
    · intro x _ y _ hxy
      have h0 : (x₀ : L) ≠ 0 := by exact_mod_cast hx₀0
      have hxy' : (x : L) = (y : L) := (div_left_inj' h0).mp hxy
      exact_mod_cast hxy'
  have step2 : (s.image fun x => Ideal.span {x}).card ≤ Module.finrank ℚ L * (B + 1) := by
    have := Finset.card_le_mul_card_image_of_maps_to (s := s.image fun x => Ideal.span {x})
      (f := fun P => (Ideal.absNorm P).minFac) (t := Finset.range (B + 1)) ?_
      (Module.finrank ℚ L) ?_
    · rwa [Finset.card_range] at this
    · intro P hP
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hP
      obtain ⟨hball, _, hnp⟩ := hmem x hx
      rw [Finset.mem_range, Nat.lt_succ_iff]
      apply Nat.le_floor
      have hpos : 0 < Ideal.absNorm (Ideal.span {x}) :=
        Nat.pos_of_ne_zero (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hne0 x hx)
      have hsq := Nat.minFac_sq_le_self hpos hnp
      have hTx : (Ideal.absNorm (Ideal.span {x}) : ℝ) ≤ T := by
        rw [absNorm_span_eq_norm]; exact norm_le_of_mem_windowBall hρ hball
      apply Real.le_sqrt_of_sq_le
      calc ((Ideal.absNorm (Ideal.span {x})).minFac : ℝ) ^ 2
          ≤ Ideal.absNorm (Ideal.span {x}) := by exact_mod_cast hsq
        _ ≤ T := hTx
    · intro p _
      by_cases hne : ((s.image fun x => Ideal.span {x}).filter
          fun P => (Ideal.absNorm P).minFac = p).Nonempty
      · obtain ⟨P₀, hP₀⟩ := hne
        rw [Finset.mem_filter] at hP₀
        obtain ⟨x₀, hx₀, hx₀P⟩ := Finset.mem_image.mp hP₀.1
        have hp := (minFac_absNorm_mem (hx₀P ▸ (hmem x₀ hx₀).2.1) (hx₀P ▸ hne0 x₀ hx₀)).1
        rw [hP₀.2] at hp
        have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        have hbot : Ideal.span {(p : ℤ)} ≠ ⊥ := by
          rw [Ne, Ideal.span_singleton_eq_bot]; exact hpZ.ne_zero
        have : (Ideal.span {(p : ℤ)}).IsMaximal :=
          ((Ideal.span_singleton_prime hpZ.ne_zero).mpr hpZ).isMaximal hbot
        calc _ ≤ (IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 L)).card := by
              apply Finset.card_le_card
              intro P hP
              rw [Finset.mem_filter] at hP
              obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hP.1
              have hPprime := (hmem x hx).2.1
              have hmemP := (minFac_absNorm_mem hPprime (hne0 x hx)).2
              rw [hP.2] at hmemP
              rw [IsDedekindDomain.mem_primesOverFinset_iff hbot]
              exact ⟨hPprime, (Ideal.liesOver_span_iff hPprime.ne_top hpZ).mpr
                (by simpa using hmemP)⟩
          _ ≤ Module.finrank ℚ L := Ideal.card_primesOverFinset_le_finrank (𝓞 L) ℚ L hbot
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le _
  have hB : (B : ℝ) ≤ Real.sqrt T := Nat.floor_le (Real.sqrt_nonneg _)
  have h3 : (s.card : ℝ) ≤ κ * (Module.finrank ℚ L * (B + 1)) := by
    exact_mod_cast step1.trans (Nat.mul_le_mul_left _ step2)
  calc (s.card : ℝ) ≤ κ * (Module.finrank ℚ L * (B + 1)) := h3
    _ ≤ κ * (Module.finrank ℚ L * (Real.sqrt T + 1)) := by gcongr

/-! ### The numerical inequality -/

open Filter in
/-- In the range `log Q ≤ c √U` (Landau–Page range, for a small fixed `c`), the surviving main term
`κ₂ e^U Q^{-3/2}` dominates Kai's error term and the contribution of the prime elements of higher
degree, for every large `U`. -/
lemma exists_window_ineq {κ₂ E₁ B₁ C A M₁ : ℝ} (hκ₂ : 0 < κ₂) (hE₁ : 0 ≤ E₁) (hB₁ : 0 ≤ B₁)
    (hC : 0 < C) (hA : 0 < A) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ U : ℝ in atTop, ∀ Q : ℝ, 0 < Q → Real.log Q ≤ c * Real.sqrt U →
      M₁ ≤ U ∧ 64 ≤ U ∧ Real.log Q < Real.sqrt U / A ∧
      E₁ * Real.exp U * Real.exp (-(Real.sqrt U / C)) +
          B₁ * (Real.exp ((U + 3 / 4) / 2) + 1) * (U + 1) <
        κ₂ * Real.exp U * Q⁻¹ * Q ^ (-(1 / 2 : ℝ)) := by
  set C' := max C 1 with hC'
  have hC'pos : 0 < C' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hCC' : C ≤ C' := le_max_left _ _
  set K := E₁ + 2 * B₁ * Real.exp (3 / 8) with hK
  have hK0 : 0 ≤ K := by positivity
  have hden : 0 < 3 * C' + 2 * A := by positivity
  refine ⟨1 / (3 * C' + 2 * A), by positivity, ?_⟩
  filter_upwards [Real.tendsto_sqrt_atTop.eventually_ge_atTop
      (2 * C' * (Real.log (K / κ₂ + 1) + 1)),
    eventually_ge_atTop (max M₁ 64)] with U hv2 hv3
  intro Q hQ hQv
  have hU64 : 64 ≤ U := le_trans (le_max_right _ _) hv3
  have hUM : M₁ ≤ U := le_trans (le_max_left _ _) hv3
  set a := Real.sqrt U with ha
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have h16 : (4 : ℝ) ≤ a := by
    rw [ha, show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  set c := 1 / (3 * C' + 2 * A) with hcdef
  have hc0 : 0 < c := by positivity
  refine ⟨hUM, hU64, ?_, ?_⟩
  · calc Real.log Q ≤ c * a := hQv
      _ < a / A := by
        rw [hcdef, div_mul_eq_mul_div, one_mul, div_lt_div_iff₀ hden hA]
        nlinarith
  · have haU : a ≤ U / 4 := by
      have hsqU : a * a = U := Real.mul_self_sqrt (by linarith)
      nlinarith
    have haC : a / C' ≤ a := div_le_self ha0 (le_max_right _ _)
    have hU1 : U + 1 ≤ Real.exp (U / 4) := by
      have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ U / 4 by linarith)
      nlinarith
    -- the left side is at most `K e^U e^{-a/C'}`
    have hT1 : E₁ * Real.exp U * Real.exp (-(a / C)) ≤
        E₁ * Real.exp U * Real.exp (-(a / C')) := by
      gcongr
    have hT2 : B₁ * (Real.exp ((U + 3 / 4) / 2) + 1) * (U + 1) ≤
        2 * B₁ * Real.exp (3 / 8) * Real.exp U * Real.exp (-(a / C')) := by
      have he1 : 1 ≤ Real.exp ((U + 3 / 4) / 2) := Real.one_le_exp (by linarith)
      have hkey : Real.exp ((U + 3 / 4) / 2) * (U + 1) ≤
          Real.exp (3 / 8) * Real.exp U * Real.exp (-(a / C')) := by
        calc Real.exp ((U + 3 / 4) / 2) * (U + 1)
            ≤ Real.exp ((U + 3 / 4) / 2) * Real.exp (U / 4) := by gcongr
          _ = Real.exp (3 / 8 + (U / 2 + U / 4)) := by
            rw [← Real.exp_add]; ring_nf
          _ ≤ Real.exp (3 / 8 + (U - a / C')) := by
            gcongr
            linarith
          _ = Real.exp (3 / 8) * Real.exp U * Real.exp (-(a / C')) := by
            rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      calc B₁ * (Real.exp ((U + 3 / 4) / 2) + 1) * (U + 1)
          ≤ B₁ * (2 * Real.exp ((U + 3 / 4) / 2)) * (U + 1) := by
            gcongr; linarith
        _ = 2 * B₁ * (Real.exp ((U + 3 / 4) / 2) * (U + 1)) := by ring
        _ ≤ 2 * B₁ * (Real.exp (3 / 8) * Real.exp U * Real.exp (-(a / C'))) := by gcongr
        _ = 2 * B₁ * Real.exp (3 / 8) * Real.exp U * Real.exp (-(a / C')) := by ring
    -- the right side is at least `κ₂ e^U e^{-(3/2) c a}`
    have hQ1 : Real.exp (-(c * a)) ≤ Q⁻¹ := by
      rw [Real.exp_neg]
      apply inv_anti₀ hQ
      calc Q = Real.exp (Real.log Q) := (Real.exp_log hQ).symm
        _ ≤ Real.exp (c * a) := Real.exp_le_exp.mpr hQv
    have hQ2 : Real.exp (-(c * a / 2)) ≤ Q ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_def_of_pos hQ]
      apply Real.exp_le_exp.mpr
      nlinarith
    have hR : κ₂ * Real.exp U * Real.exp (-(3 / 2 * (c * a))) ≤
        κ₂ * Real.exp U * Q⁻¹ * Q ^ (-(1 / 2 : ℝ)) := by
      have : Real.exp (-(3 / 2 * (c * a))) =
          Real.exp (-(c * a)) * Real.exp (-(c * a / 2)) := by
        rw [← Real.exp_add]; ring_nf
      rw [this, ← mul_assoc]
      gcongr
    -- comparison of exponents
    have hgap : Real.log (K / κ₂ + 1) < a / C' - 3 / 2 * (c * a) := by
      have h32 : 3 / 2 * (c * a) ≤ a / (2 * C') := by
        rw [hcdef, show 3 / 2 * (1 / (3 * C' + 2 * A) * a) = 3 * a / (2 * (3 * C' + 2 * A)) by
          field_simp]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have : Real.log (K / κ₂ + 1) + 1 ≤ a / (2 * C') := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have hsplit : a / C' = a / (2 * C') + a / (2 * C') := by field_simp; ring
      linarith
    have hfinal : K * Real.exp (-(a / C')) < κ₂ * Real.exp (-(3 / 2 * (c * a))) := by
      have hexp : K / κ₂ + 1 < Real.exp (a / C' - 3 / 2 * (c * a)) := by
        rw [← Real.exp_log (show 0 < K / κ₂ + 1 by positivity)]
        exact Real.exp_lt_exp.mpr hgap
      have : Real.exp (-(3 / 2 * (c * a))) =
          Real.exp (a / C' - 3 / 2 * (c * a)) * Real.exp (-(a / C')) := by
        rw [← Real.exp_add]; ring_nf
      rw [this]
      have hpos := Real.exp_pos (-(a / C'))
      have : K < κ₂ * Real.exp (a / C' - 3 / 2 * (c * a)) := by
        have := mul_lt_mul_of_pos_left hexp hκ₂
        rw [mul_add, mul_div_cancel₀ _ hκ₂.ne', mul_one] at this
        linarith
      calc K * Real.exp (-(a / C'))
          < κ₂ * Real.exp (a / C' - 3 / 2 * (c * a)) * Real.exp (-(a / C')) :=
            mul_lt_mul_of_pos_right this hpos
        _ = κ₂ * (Real.exp (a / C' - 3 / 2 * (c * a)) * Real.exp (-(a / C'))) := by ring
    have hU0 := Real.exp_pos U
    calc E₁ * Real.exp U * Real.exp (-(a / C)) +
          B₁ * (Real.exp ((U + 3 / 4) / 2) + 1) * (U + 1)
        ≤ E₁ * Real.exp U * Real.exp (-(a / C')) +
          2 * B₁ * Real.exp (3 / 8) * Real.exp U * Real.exp (-(a / C')) := add_le_add hT1 hT2
      _ = Real.exp U * (K * Real.exp (-(a / C'))) := by rw [hK]; ring
      _ < Real.exp U * (κ₂ * Real.exp (-(3 / 2 * (c * a)))) := by gcongr
      _ = κ₂ * Real.exp U * Real.exp (-(3 / 2 * (c * a))) := by ring
      _ ≤ κ₂ * Real.exp U * Q⁻¹ * Q ^ (-(1 / 2 : ℝ)) := hR
lemma integral_window_ge {C : Set (mixedSpace L)} (hCm : MeasurableSet C) (hCf : volume C ≠ ⊤)
    {U β s₀ : ℝ} (hU : 1 ≤ U) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hs₀ : |s₀| ≤ 1)
    (hN : ∀ z ∈ C, Real.exp U ≤ mixedEmbedding.norm z) :
    (1 - β) / 2 * (volume C).toReal ≤
      ∫ z in C, (1 - s₀ * mixedEmbedding.norm z ^ (β - 1)) := by
  have hs₀' := abs_le.mp hs₀
  have hbd : ∀ z ∈ C, 0 ≤ mixedEmbedding.norm z ^ (β - 1) ∧
      mixedEmbedding.norm z ^ (β - 1) ≤ Real.exp (-(U * (1 - β))) ∧
      mixedEmbedding.norm z ^ (β - 1) ≤ 1 := by
    intro z hz
    have hNz := hN z hz
    have hNpos : 0 < mixedEmbedding.norm z := lt_of_lt_of_le (Real.exp_pos U) hNz
    refine ⟨Real.rpow_nonneg hNpos.le _, ?_, ?_⟩
    · calc mixedEmbedding.norm z ^ (β - 1) ≤ Real.exp U ^ (β - 1) :=
            Real.rpow_le_rpow_of_nonpos (Real.exp_pos U) hNz (by linarith)
        _ = Real.exp (-(U * (1 - β))) := by rw [← Real.exp_mul]; ring_nf
    · exact Real.rpow_le_one_of_one_le_of_nonpos
        ((Real.one_le_exp (by linarith)).trans hNz) (by linarith)
  have hpt : ∀ z ∈ C, (1 - β) / 2 ≤ 1 - s₀ * mixedEmbedding.norm z ^ (β - 1) := by
    intro z hz
    obtain ⟨ht0, ht1, -⟩ := hbd z hz
    set t := mixedEmbedding.norm z ^ (β - 1)
    set x := U * (1 - β) with hx
    have hx0 : 0 < x := mul_pos (by linarith) (by linarith)
    have hex : Real.exp (-x) ≤ 1 / (1 + x) := by
      rw [Real.exp_neg, ← one_div]
      apply one_div_le_one_div_of_le (by linarith)
      linarith [Real.add_one_le_exp x]
    have hst : s₀ * t ≤ t := by nlinarith
    have hxb : (1 - β) / 2 ≤ 1 - 1 / (1 + x) := by
      rw [show 1 - 1 / (1 + x) = x / (1 + x) by field_simp; ring, le_div_iff₀ (by linarith), hx]
      have : 0 ≤ (1 - β) * (U + U * β - 1) := mul_nonneg (by linarith) (by nlinarith)
      nlinarith [this]
    linarith
  have hmeas : Measurable fun z : mixedSpace L => 1 - s₀ * mixedEmbedding.norm z ^ (β - 1) :=
    (((mixedEmbedding.continuous_norm L).measurable.pow_const _).const_mul _).const_sub _
  have hint : IntegrableOn (fun z : mixedSpace L => 1 - s₀ * mixedEmbedding.norm z ^ (β - 1))
      C volume := by
    refine Measure.integrableOn_of_bounded (M := 2) hCf hmeas.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem hCm fun z hz => ?_
    obtain ⟨ht0, -, ht2⟩ := hbd z hz
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  have := setIntegral_ge_of_const_le_real hCm hCf hpt hint
  rwa [measureReal_def] at this

/-- If no prime element of a window ball has prime norm, Kai's sum over it is at most the number of
`badSet` elements times `U + 1`. -/
lemma one_le_absNorm {q : Ideal (𝓞 L)} (hq : q ≠ ⊥) : (1 : ℝ) ≤ Ideal.absNorm q := by
  have : Ideal.absNorm q ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr this

/-- `φ_L(q) ≤ N(q)` and `φ_L(q) > 0`. -/
lemma card_units_quot_le {q : Ideal (𝓞 L)} (hq : q ≠ ⊥) :
    0 < Nat.card (𝓞 L ⧸ q)ˣ ∧ Nat.card (𝓞 L ⧸ q)ˣ ≤ Ideal.absNorm q := by
  have hcard : Nat.card (𝓞 L ⧸ q) = Ideal.absNorm q := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hne : Nat.card (𝓞 L ⧸ q) ≠ 0 := by
    rw [hcard, Ne, Ideal.absNorm_eq_zero_iff]; exact hq
  have : Finite (𝓞 L ⧸ q) := Nat.finite_of_card_ne_zero hne
  have : Finite (𝓞 L ⧸ q)ˣ := Finite.of_injective _ Units.val_injective
  exact ⟨Nat.card_pos, hcard ▸ Nat.card_le_card_of_injective _ Units.val_injective⟩

end RealQuadraticHecke.PrimeWindow
