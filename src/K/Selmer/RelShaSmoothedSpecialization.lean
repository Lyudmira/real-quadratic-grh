import K.Selmer.RelShaWeightCongruence
import K.Selmer.RelShaAlg

/-! Rational coefficients of the dual Stickelberger element and the
two-smoothing-place form of the Kummer congruence. A finite character
modulo p^M need not lift to a character in characteristic zero: lift its
values as a test function instead. -/

noncomputable section
open NumberField Filter Set
open scoped BigOperators Topology

namespace RealQuadraticHecke.RelSha

section Algebra

variable {G R : Type} [CommGroup G] [Fintype G] [CommRing R]

def smoothCoeff (d : G) (q : R) (a : G → R) : G → R :=
  fun g ↦ a g - q * a (d⁻¹ * g)

def smoothTest (d : G) (q : R) (f : G → R) : G → R :=
  fun g ↦ f g - q * f (d * g)

theorem sum_smoothCoeff_mul (d : G) (q : R) (a f : G → R) :
    ∑ g, smoothCoeff d q a g * f g = ∑ g, a g * smoothTest d q f g := by
  classical
  have h : ∑ g : G, a (d⁻¹ * g) * f g = ∑ g : G, a g * f (d * g) := by
    simpa [mul_assoc] using
      (Equiv.sum_comp (Equiv.mulLeft d) (fun g : G ↦ a (d⁻¹ * g) * f g)).symm
  calc
    _ = (∑ g, a g * f g) - q * ∑ g : G, a (d⁻¹ * g) * f g := by
      simp only [smoothCoeff, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
    _ = (∑ g, a g * f g) - q * ∑ g : G, a g * f (d * g) := by rw [h]
    _ = _ := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro g _
      simp only [smoothTest]
      ring

theorem sum_smoothCoeff_char (d : G) (q : R) (a : G → R) (χ : G →* Rˣ) :
    ∑ g, smoothCoeff d q a g * (χ g : R) =
      (1 - q * (χ d : R)) * ∑ g, a g * (χ g : R) := by
  rw [sum_smoothCoeff_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  simp only [smoothTest, map_mul, Units.val_mul]
  ring

theorem map_smoothCoeff {R' : Type} [CommRing R'] (f : R →+* R')
    (d : G) (q : R) (a : G → R) (g : G) :
    f (smoothCoeff d q a g) = smoothCoeff d (f q) (fun t ↦ f (a t)) g := by
  simp [smoothCoeff]

end Algebra

section Continuation

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [Algebra F Ω] [Algebra H Ω] [IsScalarTower F H Ω] [Normal F H]
  (G : Type) [CommGroup G] [Fintype G] (j : G ≃* Gal(H/F))
  (S : Finset (FinPlace F))

theorem artinContinuation_eqOn (χ : G →* ℂˣ) (f g : ℂ → ℂ)
    (hf : IsArtinContinuation F H G j χ S f)
    (hg : IsArtinContinuation F H G j χ S g) : EqOn f g ({1} : Set ℂ)ᶜ := by
  have ho : IsOpen ({1} : Set ℂ)ᶜ := isOpen_compl_singleton
  refine (hf.1.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
    (hg.1.analyticOnNhd ho)
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
    (z₀ := (2 : ℂ)) (by norm_num) ?_
  have h : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  filter_upwards [h] with s hs
  rw [hf.2 s hs, hg.2 s hs]

theorem artinContinuation_partialZeta_sum (hS : ∀ v ∉ S, IsUnramifiedIn F H v)
    (Z : G → ℂ → ℂ)
    (hZ : ∀ g, DifferentiableOn ℂ (Z g) ({1} : Set ℂ)ᶜ ∧
      ∀ s : ℂ, 1 < s.re → Z g s = partialZeta F H G j S g s)
    (χ : G →* ℂˣ) :
    IsArtinContinuation F H G j χ S (fun s ↦ ∑ g, (χ g : ℂ) * Z g s) := by
  constructor
  · exact DifferentiableOn.fun_sum fun g _ ↦ (hZ g).1.const_mul (χ g : ℂ)
  · intro s hs
    rw [artinL_eq_sum_partialZeta F H G j χ S (by simpa using hS) hs]
    exact Finset.sum_congr rfl fun g _ ↦ by rw [(hZ g).2 s hs]

/-- The rational coefficients of an integral, twice-smoothed dual
Stickelberger element are the twice-smoothed partial zeta values. The
identification is over Q, so it can subsequently be cast into Q_p. -/
theorem dualStickelberger_coeff_two (hS : ∀ v ∉ S, IsUnramifiedIn F H v)
    (Z : G → ℂ → ℂ)
    (hZ : ∀ g, DifferentiableOn ℂ (Z g) ({1} : Set ℂ)ᶜ ∧
      ∀ s : ℂ, 1 < s.re → Z g s = partialZeta F H G j S g s)
    (a : G → ℚ) (ha : ∀ g, (a g : ℂ) = Z g 0)
    (v w : FinPlace F) (hvw : v ≠ w) (θ : MonoidAlgebra ℤ G)
    (hθ : IsDualStickelberger F H G j S {v, w} 1 θ) :
    ∀ g, (θ.coeff g : ℚ) =
      smoothCoeff (resG F H G j (frobAt F w)) (w.q : ℚ)
        (smoothCoeff (resG F H G j (frobAt F v)) (v.q : ℚ) a) g := by
  classical
  let d := resG F H G j (frobAt F v)
  let c := resG F H G j (frobAt F w)
  let b : G → ℚ := smoothCoeff c (w.q : ℚ) (smoothCoeff d (v.q : ℚ) a)
  have hzero : (fun g : G ↦ (θ.coeff g : ℂ) - (b g : ℂ)) = 0 := by
    apply eq_zero_of_forall_char
    intro χ
    obtain ⟨f, hf, hval⟩ := hθ χ
    have heq := artinContinuation_eqOn F H G j S χ f _ hf
      (artinContinuation_partialZeta_sum F H G j S hS Z hZ χ)
      (show (0 : ℂ) ∈ ({1} : Set ℂ)ᶜ by simp)
    simp only [Nat.cast_one, sub_self, pow_one, Finset.prod_insert,
      Finset.mem_singleton, hvw, not_false_eq_true, Finset.prod_singleton] at hval
    have hb : ∑ g, (b g : ℂ) * (χ g : ℂ) =
        (1 - (χ c : ℂ) * (w.q : ℂ)) * (1 - (χ d : ℂ) * (v.q : ℂ)) * f 0 := by
      simp only [b, smoothCoeff, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast]
      change ∑ g, smoothCoeff c (w.q : ℂ)
        (smoothCoeff d (v.q : ℂ) (fun g ↦ (a g : ℂ))) g * (χ g : ℂ) = _
      rw [sum_smoothCoeff_char, sum_smoothCoeff_char, heq]
      simp_rw [ha]
      rw [show (∑ g, Z g 0 * (χ g : ℂ)) = ∑ g, (χ g : ℂ) * Z g 0 from
        Finset.sum_congr rfl fun g _ ↦ mul_comm _ _]
      ring
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [hval, hb]
    dsimp [c, d]
    ring
  intro g
  have he := sub_eq_zero.mp (congrFun hzero g)
  exact_mod_cast he

end Continuation

section Kummer

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [Algebra F Ω] [Algebra H Ω] [IsScalarTower F H Ω] [Normal F H]
  (G : Type) [CommGroup G] [Fintype G] (j : G ≃* Gal(H/F))
  (S : Finset (FinPlace F)) (p : ℕ) [Fact p.Prime]

lemma frobAt_isFrob (v : FinPlace F) : IsFrob (placeOver v) v.q (frobAt F v) := by
  unfold frobAt
  exact Classical.epsilon_spec (v.isPlaceOver_placeOver.exists_isFrob Gal(Ω/F))

lemma cycChar_frobAt (v : FinPlace F) (hv : v ∉ placesDividing F p) :
    (cycChar Ω p (frobAt F v) : ℤ_[p]) = v.q :=
  (frobAt_isFrob F v).cycChar_eq p (v.isPlaceOver_placeOver.valuation_natCast_eq_one_iff.2 hv)

lemma idealPrimeTo_mul_place (w : FinPlace F) (hw : w ∉ S)
    (I : Ideal (𝓞 F)) (hI : IdealPrimeTo F S I) : IdealPrimeTo F S (w.asIdeal * I) := by
  refine ⟨fun h ↦ (Ideal.mul_eq_bot.1 h).elim w.ne_bot hI.1, ?_⟩
  intro v hv h
  rcases v.isPrime.mul_le.1 h with h | h
  · haveI := w.isMaximal
    have he : w.asIdeal = v.asIdeal := w.isMaximal.eq_of_le v.isPrime.ne_top h
    have hev : w = v := by
      cases w
      cases v
      cases he
      rfl
    exact hw (hev ▸ hv)
  · exact hI.2 v hv h

lemma artinSymbol_mul_place (w : FinPlace F) (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    artinSymbol F H G j (w.asIdeal * I) =
      resG F H G j (frobAt F w) * artinSymbol F H G j I := by
  rw [artinSymbol_mul F H G j w.asIdeal I w.ne_bot hI]
  congr 1
  unfold artinSymbol
  rw [UniqueFactorizationMonoid.normalizedFactors_irreducible w.irreducible,
    associated_iff_eq.1 (normalize_associated w.asIdeal), Multiset.map_singleton,
    Multiset.prod_singleton, frobIdeal, dif_pos ⟨w.isPrime, w.ne_bot⟩]

/-- Apply the two-weight Kummer congruence after a second smoothing.
The congruence of the new tests at an ideal I follows by applying the
original congruence at I and at w*I. Thus the lifted finite character
never has to be multiplicative over the p-adic integers. -/
theorem drDelta_two_smoothing_congr {a : ℕ → G → ℚ}
    (hK : DRKummer F H G j S p a) (e M : ℕ) (he : e ≠ 0)
    (f₀ f₁ : G → ℤ_[p])
    (h : ∀ I : Ideal (𝓞 F), IdealPrimeTo F S I → ∃ z : ℤ_[p],
      (f₁ (artinSymbol F H G j I) : ℚ_[p]) * (Ideal.absNorm I : ℚ_[p]) ^ e -
        (f₀ (artinSymbol F H G j I) : ℚ_[p]) = (p : ℚ_[p]) ^ M * (z : ℚ_[p]))
    (v w : FinPlace F) (hw : w ∉ S) :
    ∃ z : ℤ_[p],
      drDelta p a ((cycChar Ω p (frobAt F v) : ℤ_[p]) : ℚ_[p])
        (resG F H G j (frobAt F v)) e
        (fun g ↦ ((smoothTest (resG F H G j (frobAt F w)) ((w.q : ℤ_[p]) ^ (e + 1)) f₁ g : ℤ_[p]) : ℚ_[p])) -
      drDelta p a ((cycChar Ω p (frobAt F v) : ℤ_[p]) : ℚ_[p])
        (resG F H G j (frobAt F v)) 0
        (fun g ↦ ((smoothTest (resG F H G j (frobAt F w)) (w.q : ℤ_[p]) f₀ g : ℤ_[p]) : ℚ_[p])) =
      (p : ℚ_[p]) ^ M * (z : ℚ_[p]) := by
  apply drDelta_weight_congr F H G j S p hK e M he _ _ _ (frobAt F v)
  intro I hI
  obtain ⟨z, hz⟩ := h I hI
  obtain ⟨z', hz'⟩ := h (w.asIdeal * I) (idealPrimeTo_mul_place F S w hw I hI)
  rw [artinSymbol_mul_place F H G j w I hI.1, map_mul Ideal.absNorm, Nat.cast_mul] at hz'
  change _ * ((w.q : ℚ_[p]) * (Ideal.absNorm I : ℚ_[p])) ^ e - _ = _ at hz'
  refine ⟨z - (w.q : ℤ_[p]) * z', ?_⟩
  simp only [smoothTest, PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow,
    PadicInt.coe_natCast]
  rw [mul_pow] at hz'
  rw [pow_succ]
  linear_combination hz - (w.q : ℚ_[p]) * hz'

end Kummer

end RealQuadraticHecke.RelSha
