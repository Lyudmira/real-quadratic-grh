import K.Curve.RelPeriod
import New.Curve.FrameSections

/-!
# Theta products along tight frames for the host (port of compact `New/Curve/FrameSections.lean`)

The generic lemmas of compact `FrameSections` (`Space.taylor_line_eq_subst_jetSeries`,
`Space.eq_zero_of_jetSeries_eq_zero`, `Space.jetSeries_eq_prod`) are stated for any CM field with
Weil data and are reused as they are. The host-dependent part is
`Parameters.exists_finitePart_of_isTightFrame`: here `KHost.exists_finitePart_of_isTightFrame`, the
same proof with the trace pairing of the host (`KHost.herm_mem_quadInt`) in place of the cyclotomic
one; and `Parameters.norm_map_psi₀` (here `KHost.norm_map_psi₀`, the same proof).
-/

open Finset CMLattice Complex ComplexConjugate Fintype MeasureTheory MvPowerSeries NormedSpace
  NumberField Space WeilData

namespace RealQuadraticHecke

namespace KParams

variable (P : KParams)

/-- The period `Ω₀` lies in the lattice of `cmCurve` (compact
`Parameters.omega₀_mem_cmCurve_lattice`). -/
lemma omega₀_mem_cmCurve_lattice : ↑P.Ω₀ ∈ P.cmCurve.Λ :=
  (P.latticeModule_cmCurve ▸ QuadField.mem_scaledIdeal).2 (by simp)

end KParams

namespace KHost

variable {P : KParams} {S c A : ℕ} [NeZero A] (H : KHost P S c A) {n : Type} [Fintype n] {ε : _}
  (V : Space H.E n ε) [i : V.IsStd]

attribute [local simp] KParams.areaScale WeilData.j dotProduct funext_iff mul_assoc
  thetaShift_prod KHost.phi_j

/-- For `V` standard, `(w, m)` a tight frame of length `M`, `δδ̄ = N ≠ 0`, `a ∈ Λ` with
`area(C) = |a|² M √d/(2N)`: a product of degree-`m_i` monomials at `(a/δ̄) w_i† z_k` comes from some
`F ∈ 𝒲_f`, compatibly with rational translations, integral-valued, with data
`Space.VacuumExpansion` (compact `Parameters.exists_finitePart_of_isTightFrame`). -/
lemma exists_finitePart_of_isTightFrame {M N : ℕ} {I} [Fintype I] {w m}
    (δ : 𝓞 (QuadField P.d)) (h0 : N ≠ 0) (hN : δ * conj (δ : ℂ) = N) (hw : IsTightFrame w m M)
    (x : I × n → _) (hx : ∀ i, CMLattice.monomialDeg (x i) = m i.1) ⦃C : CMLattice P.d⦄ ⦃a⦄
    (ha : a ∈ C.Λ) (hA : C.area = ‖a‖ ^ 2 / N * M * √P.d / 2) : ∃ F ∈ V.finitePart,
    (∀ γ, let G i := C.twistedTranslate (m i.1) (a / conj ↑δ * -∑ τ,
      Φ τ (γ i.2) * conj (Φ τ (w i.1))) (C.monomialSection (x i))
    V.θ (V.ϱ (finVec (finiteImage γ)) F) = ∏ i, G i 0 ∧ ∀ c, V.jetSeries c (V.ϱ (finVec
      (finiteImage γ)) F) = ∏ i, (taylorAtZero (G i)).subst (linearSeries fun y ↦ if y.2 = i.2
      then a / conj ↑δ / P.areaScale * c * conj (Φ y.1 (w i.1)) else 0)) ∧
    (∀ p [Fact p.Prime] [PadicPlace p] x, ‖ιₚ (F (finVec x))‖ ≤ 1) ∧
    Nonempty (V.VacuumExpansion (algebraMap (QuadField P.d) _ δ) N F) := by
  generalize e : a / _ = b
  obtain ⟨⟨⟩, ⟨⟩⟩ := (div_eq_iff (by grind [Nat.cast_ne_zero])).1 e, i.1
  exact have hl i {y} h := mul_comm _ (b * _) ▸ C.5 (H.herm_mem_quadInt (x := y) h (hw.1 i)) ha
    let A (i : I × n) : _ →L[ℂ] ℂ := ∑ τ, (b / P.areaScale * conj (Φ τ (w i.1))) • .proj (τ, i.2)
    have B u v : (∑ i, (m i.1 • C.hermitianForm).pullForm (A i)) u v = star u ⬝ᵥ v := by
      have := by simpa [*] using (area_pos C.1).ne'
      convert congr(∑ k, ∑ σ, ∑ τ, conj (u (τ, k)) * v (σ, k) / M * $(hw.2 τ σ)) <;>
        simp [A, *, mul_pow, ← mul_conj', mul_sum, sum_prod_type_right, @sum_comm I]
      congr! 4
      simp [← ofReal_pow √_, field, Real.pi_nonneg, *]
    have R γ i : A i (realImage γ) = b * ∑ τ, Φ τ (γ i.2) * conj (Φ τ (w i.1)) := by
      simp [A, mul_sum, realImage, realCoord, val_scaleIdele_fst]
      have := NeZero.ne P.d; congr; simp [field, *]
    (V.exists_entireTheta_eq (b := conj (quadGen P.d) • 1) (S := ∏ i, C.monomialSection (x i) ∘ A i)
      (by simp [traceOne, quadGen, map_ofNat]; exact fun _ _ _ ↦ .inl (mul_comm _ _)) B (by exact coe_mem_Ô (algebraMap _ _ δ)) h0 ((Φ
      1).injective (by simpa)) (by rw [prod_fn]; fun_prop) fun γ hγ ↦ by simp [R, normalizedShift,
      riemannForm_pullForm, ← mul_sum, canonicalMultiplier, multiplier_eq_canonicalMultiplier,
      by simpa using (hl · <| hγ ·), ← Complex.exp_sum, hx _ ▸ thetaShift_of_mem
      (monomialSection_mem ..), ← Complex.exp_nsmul, mul_left_comm (m _ : ℂ)]).imp fun F ⟨hF, _,
      D⟩ ↦ (fun H ↦ ⟨hF, H, fun _ _ _ x ↦ (exists_finiteImage_approx hF x).elim fun γ e ↦
      (exists_forall_mul_mem_Ô (finiteImage γ)).elim fun M h ↦ by
    grw [← θ_ϱ, ← e.2, (H γ).1, map_prod, norm_prod, Finset.prod_le_one₀ (by simp) fun i _ ↦ ?_]
    grw [← hx, ← mul_zero 0, C.norm_translate_le_naiveHeight_pow (N := 0) _ _ (N * M) _ _
      (C.norm_monomialSection_le _)] <;> simp [*]
    simpa [← hN, mul_left_comm b, ← mul_sum] using! C.latticeModule.smul_mem δ (@hl _ (M * _) (by
      simpa [finiteImage, mul_left_comm] using h.2 _)), D⟩) fun γ ↦
      jetSeries_eq_prod (rho_finVec_mem_finitePart _ hF) (by fun_prop) (by
      simp [entireTheta_translate_finiteImage _ V B, *]; simp [A, sum_prod_type, mul_sum]; grind)

end KHost

namespace KHost

variable {P : KParams} {S c A : ℕ} [NeZero A] (H : KHost P S c A)

/-- Values of the root-of-unity character `ψ₀` have norm one (compact
`Parameters.norm_map_psi₀`). -/
@[simp] lemma norm_map_psi₀ {F R : Type*} [NormedField R] [FunLike F ℂ R] [MonoidHomClass F ℂ R]
    (ι : F) (z : 𝔸f H.E) : ‖ι (stdLattice.psi₀ H.E z)‖ = 1 :=
  ((ι : ℂ →* R).isOfFinOrder (isOfFinOrder_ψf _)).norm_eq_one

end KHost

end RealQuadraticHecke