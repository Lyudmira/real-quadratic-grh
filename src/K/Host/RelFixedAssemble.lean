import K.Host.RelFixedTorsion
import K.Host.RelFrameFixedConstruct

/-! Assembly of the host from a principalized fixed cyclotomic quotient. -/

noncomputable section

open NumberField IntermediateField

namespace RealQuadraticHecke.Host

variable (M : IntermediateField ℚ ℂ) [NumberField M] [IsGalois ℚ M]

/-- A fixed field with a real different generator and exact torsion in its quadratic compositum. -/
structure PrincipalizedQuotient (n : ℕ) where
  zeta_mem : zetaC n ∈ M
  discr_support : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr M → p ∣ n
  γ : 𝓞 M
  γ_real : starRingEnd ℂ ((γ : M) : ℂ) = ((γ : M) : ℂ)
  different : differentIdeal ℤ (𝓞 M) = Ideal.span {γ}
  a : ℕ
  a_pos : 0 < a
  a_support : ∀ p : ℕ, p.Prime → p ∣ a → p ∣ n
  γ_dvd : γ ∣ (a : 𝓞 M)

/-- Once the absolute different has a real generator, its integer support is automatic:
the absolute discriminant itself belongs to the different. -/
def principalizedQuotientOfDifferent (n : ℕ) (hz : zetaC n ∈ M)
    (hs : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr M → p ∣ n)
    (γ : 𝓞 M) (hγ : starRingEnd ℂ ((γ : M) : ℂ) = ((γ : M) : ℂ))
    (hD : differentIdeal ℤ (𝓞 M) = Ideal.span {γ}) : PrincipalizedQuotient M n where
  zeta_mem := hz
  discr_support := hs
  γ := γ
  γ_real := hγ
  different := hD
  a := (discr M).natAbs
  a_pos := Int.natAbs_pos.mpr (discr_ne_zero M)
  a_support p hp h := hs p hp (Int.natCast_dvd.2 h)
  γ_dvd := by
    have h := discr_mem_differentIdeal M (𝓞 M)
    rw [hD, Ideal.mem_span_singleton] at h
    rw [← Int.cast_natCast (R := 𝓞 M)]
    rcases Int.natAbs_eq (discr M) with h₁ | h₁
    · rw [← h₁]; exact h
    · have h₂ : ((discr M).natAbs : ℤ) = -(discr M) := by omega
      rw [h₂, Int.cast_neg]
      exact dvd_neg.mpr h

variable {M} {n : ℕ} (Y : PrincipalizedQuotient M n)

lemma PrincipalizedQuotient.γ_ne_zero : Y.γ ≠ 0 := by
  intro h
  have := Y.different
  rw [h, Ideal.span_singleton_zero] at this
  exact differentIdeal_ne_bot this

variable (d : ℕ) [PrimeSevenModEight d]

def PrincipalizedQuotient.γQuad : 𝓞 (fixedQuad d M) := intIncl le_sup_left Y.γ

lemma PrincipalizedQuotient.γQuad_ne_zero : Y.γQuad d ≠ 0 := by
  intro h
  have he := congrArg (fun x : 𝓞 (fixedQuad d M) ↦ ((x : fixedQuad d M) : ℂ)) h
  simp only [γQuad, coe_intIncl, map_zero] at he
  exact Y.γ_ne_zero (RingOfIntegers.ext (Subtype.ext he))

/-- Choose a common bound for all the finitely many archimedean factors and the root discriminant. -/
theorem PrincipalizedQuotient.exists_bounds (hn : 0 < n) :
    ∃ C : ℝ, 1 ≤ C ∧ (Y.a : ℝ) ≤ C ∧
      (∀ φ : fixedQuad d M →+* ℂ, ‖φ (Y.γQuad d : fixedQuad d M)‖ * √(d : ℝ) ≤ C) ∧
      (∀ φ : fixedQuad d M →+* ℂ, 2 ≤ C * (‖φ (Y.γQuad d : fixedQuad d M)‖ * √(d : ℝ))) ∧
      rootDiscr (fixedQuad d M) ≤ C * n := by
  classical
  let b (φ : fixedQuad d M →+* ℂ) := ‖φ (Y.γQuad d : fixedQuad d M)‖ * √(d : ℝ)
  have hb (φ : fixedQuad d M →+* ℂ) : 0 < b φ := by
    apply mul_pos
    · exact norm_pos_iff.mpr ((map_ne_zero φ).2 (by exact_mod_cast Y.γQuad_ne_zero d))
    · exact Real.sqrt_pos.2 (by exact_mod_cast (Fact.out : d.Prime).pos)
  let C : ℝ := max 1 (max Y.a (max (rootDiscr (fixedQuad d M) / n)
    (∑ φ : fixedQuad d M →+* ℂ, (b φ + 2 / b φ))))
  have hC : 1 ≤ C := le_max_left _ _
  have ha : (Y.a : ℝ) ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hsum : (∑ φ : fixedQuad d M →+* ℂ, (b φ + 2 / b φ)) ≤ C :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hterm (φ : fixedQuad d M →+* ℂ) : b φ + 2 / b φ ≤ C :=
    (Finset.single_le_sum (fun ψ _ ↦ add_nonneg (hb ψ).le (div_nonneg (by norm_num) (hb ψ).le))
      (Finset.mem_univ φ)).trans hsum
  refine ⟨C, hC, ha, fun φ ↦ ?_, fun φ ↦ ?_, ?_⟩
  · exact (le_add_of_nonneg_right (div_nonneg (by norm_num) (hb φ).le)).trans (hterm φ)
  · exact (div_le_iff₀ (hb φ)).mp ((le_add_of_nonneg_left (hb φ).le).trans (hterm φ))
  · exact (div_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).mp
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

/-- Assemble the fixed host once the principalization and torsion claims have been supplied. -/
theorem exists_fixedHost_of_quotient (P : KParams)
    (Y : PrincipalizedQuotient M P.Npr)
    (e : (M ≃ₐ[ℚ] M) ≃* P.G₀)
    (hec : e (conjQ.restrictNormal M) = P.c₀)
    (hef : ∀ p, e (ClassField.frobRat M p) = P.frob₀ p)
    (htors : ∀ x : ℂ, x ∈ fixedQuad P.d M → IsOfFinOrder x → x ^ P.Npr = 1)
    (ha : (Y.a : ℝ) ≤ P.Crd)
    (hb : ∀ φ : fixedQuad P.d M →+* ℂ, ‖φ (Y.γQuad P.d : fixedQuad P.d M)‖ * √(P.d : ℝ) ≤ P.Crd)
    (hbi : ∀ φ : fixedQuad P.d M →+* ℂ, 2 ≤ P.Crd * (‖φ (Y.γQuad P.d : fixedQuad P.d M)‖ * √(P.d : ℝ)))
    (hrd : rootDiscr (fixedQuad P.d M) ≤ P.Crd * P.Npr) :
    ∃ X : KFixedField P, Nonempty (FixedRelativeFrames P.d X.L X.K_le X.γ₀ X.M₀) := by
  classical
  have hc : IsCoprime (discr M) (discr (QuadField P.d)) := by
    apply isCoprime_of_prime_dvd _ Y.discr_support (fun p hp h ↦ prime_dvd_discr_quad P.d hp h)
    exact Nat.Coprime.of_dvd_left (show P.Npr ∣ P.N₀ from ⟨P.q * P.rt, by rw [P.N₀_eq]; ring⟩) P.coprime_N₀_d
  obtain ⟨j, hj, hjs, hji⟩ := exists_fixedQuad_inertia P.d M hc
  let res := e.toMonoidHom.comp ((MonoidHom.fst _ _).comp (quadRes P.d M))
  refine ⟨{ L := fixedQuad P.d M
            K_le := le_sup_right
            zeta_mem := (le_sup_left : M ≤ fixedQuad P.d M) Y.zeta_mem
            prime_dvd_of_dvd_discr := ?_
            torsion := htors
            sL := fixedQuad_s P.d M
            coe_sL := fixedQuad_s_coe P.d M
            res := res
            res_injOn := ?_
            finrank_eq := ?_
            res_conj := ?_
            res_frob := ?_
            jL := j
            res_jL := ?_
            jL_sL := hjs
            j_inertia := hji
            γ₀ := Y.γQuad P.d
            γ₀_real := ?_
            different₀ := fixedQuad_different P.d M hc Y.different
            M₀ := Y.a
            M₀_pos := Y.a_pos
            M₀_prime := Y.a_support
            γ₀_dvd_M₀ := ?_
            M₀_le := ha
            γ₀_le := hb
            le_γ₀ := hbi
            rootDiscr_le := hrd }, ?_⟩
  · intro p hp h
    rcases prime_dvd_discr_sup hc hp h with h | h
    · exact dvd_mul_of_dvd_left (Y.discr_support p hp h) _
    · exact dvd_mul_of_dvd_right (prime_dvd_discr_quad P.d hp h) _
  · intro g hg hs
    apply fixedQuad_res_injOn P.d M g _ hs
    apply e.injective
    exact hg.trans e.map_one.symm
  · rw [finrank_sup_of_isCoprime_discr M (QuadField P.d) hc, QuadField.finrank_K, mul_comm]
    congr 1
    rw [← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
    exact Fintype.card_congr e.toEquiv
  · change e ((quadRes P.d M (conjQ.restrictNormal (fixedQuad P.d M))).1) = P.c₀
    rw [fixedQuad_res_conj, hec]
  · intro p hp hn Q hQ hpQ g hg
    letI : Q.IsPrime := hQ
    obtain ⟨τ, hτ⟩ := fixedQuad_res_frob P.d M hp (fun h ↦ hn (Y.discr_support p hp h)) Q hpQ g hg
    refine ⟨e τ, ?_⟩
    change e ((quadRes P.d M g).1) = _
    rw [hτ, map_mul, map_mul, map_inv, hef]
  · change e ((quadRes P.d M j).1) = 1
    rw [hj, map_one]
  · simpa only [PrincipalizedQuotient.γQuad, coe_intIncl] using Y.γ_real
  · simpa only [PrincipalizedQuotient.γQuad, map_natCast] using map_dvd (intIncl (le_sup_left : M ≤ fixedQuad P.d M)) Y.γ_dvd
  · -- the fixed relative frames (readable §10.1)
    have hcentral : ∀ g : M ≃ₐ[ℚ] M, conjQ.restrictNormal M * g = g * conjQ.restrictNormal M := by
      intro g
      apply e.injective
      rw [map_mul, map_mul, hec]
      exact P.c₀_comm (e g)
    have hs : ∀ p : ℕ, p.Prime → p ∣ Y.a → p ∣ (P.d + 1) / 4 := by
      intro p hp hpa
      have hpN : p ∣ P.N₀ := by
        rw [P.N₀_eq]
        exact (Y.a_support p hp hpa).trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      exact prime_dvd_quarter P.d P.d_mod_eight P.d_congr.1 hp hpN
    exact exists_fixedQuad_relativeFrames P.d M hcentral Y.γ
      (by rw [Y.different]; exact Ideal.mem_span_singleton_self _) Y.γ_real Y.γ_ne_zero Y.γ_dvd
      Y.a_pos hs

/-- Joint construction of the numerical parameters and fixed host, using a single
Galois group and a single choice of Frobenius throughout. -/
theorem exists_params_fixedHost_of_cyclo (F : IntermediateField ℚ ℂ)
    [NumberField F] [IsGalois ℚ F] (n : ℕ) [NeZero n]
    (Y : PrincipalizedQuotient (fixedCyclo F n) n)
    (hcentral : ∀ g : F ≃ₐ[ℚ] F, conjQ.restrictNormal F * g = g * conjQ.restrictNormal F)
    (h5040 : 5040 ∣ n) (S₀ : Finset ℕ) (κ : ℝ) {q r d : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hqodd : Odd q) (hrodd : Odd r) (hqr : q ≠ r)
    (hN₀ : 18480 ∣ n * q * r) (hqN : q ∣ n * q * r) (hrN : r ∣ n * q * r)
    (hNd : n * q * r ∣ 2 * (d + 1) ∧ ¬n * q * r ∣ d + 1)
    (hcop : (n * q * r).Coprime d) (hd : d.Prime) (hd8 : d % 8 = 7) (hd64 : 64 < d)
    (hS₀ : ∀ p ∈ S₀, p ≠ d ∧ @legendreSym d ⟨hd⟩ (p : ℤ) = 1)
    (hNq : n.Coprime q) (hNr : n.Coprime r) (Cfr Qfr : ℕ)
    [PrimeSevenModEight d]
    (hab : (IntermediateField.fixedField (commutator (F ≃ₐ[ℚ] F))).map F.val ≤ cycloC n) :
    ∃ (Crd : ℝ) (hCrd : 1 ≤ Crd),
      letI : IsTotallyComplex (fixedCyclo F n) := fixedCyclo_totallyComplex F n ((by decide : 4 ∣ 5040).trans h5040)
      let P := fixedParamsOfField (fixedCyclo F n) S₀ κ hq hr hqodd hrodd hqr hN₀ hqN hrN hNd hcop
        hd hd8 hd64 hS₀ Crd hCrd Cfr Qfr rfl hNq hNr h5040 (fixedZeta F n) (fixedZeta_primitive F n)
        (conjQ.restrictNormal (fixedCyclo F n))
        ⟨conjQ_sq _, fixedCyclo_conj_ne_one F n ((by decide : 4 ∣ 5040).trans h5040), fixedCyclo_central F n hcentral⟩
        (fixedZeta_conj F n)
      Nonempty (KFixedField P) := by
  classical
  obtain ⟨C, hC, ha, hb, hbi, hrd⟩ := Y.exists_bounds d (NeZero.pos n)
  refine ⟨C, hC, ?_⟩
  dsimp only
  refine (exists_fixedHost_of_quotient _ Y (MulEquiv.refl _) ?_ ?_ ?_ ?_ ?_ ?_ ?_).elim
    fun X _ ↦ ⟨X⟩
  · rfl
  · intro p; rfl
  · intro x hx hfin
    apply fixedCyclo_torsion F n (even_iff_two_dvd.2 ((by decide : 2 ∣ 5040).trans h5040)) hab x _ hfin
    apply fixedQuad_torsion_mem (fixedCyclo F n) d (by omega) _ hx hfin
    intro h
    have hdn := Y.discr_support d hd h
    have hcop' : n.Coprime d := hcop.of_dvd_left (dvd_mul_right n q |>.trans (dvd_mul_right (n * q) r))
    exact (hd.coprime_iff_not_dvd.mp hcop'.symm) hdn
  · exact ha
  · exact hb
  · exact hbi
  · exact hrd

end RealQuadraticHecke.Host
