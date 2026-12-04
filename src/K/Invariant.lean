import Main
import K.Imported
import K.Packet.CliffordTheory
import K.ClassField.Packet

/-!
# The Galois-invariant character case (Proposition 1.10)

Formalizes `math/PAPER-working.md` §1.3 (`math/PAPER-readable.md` §1.4, Proposition 1.10) directly
from class field theory (`ClassField.takagi_artin_packet`, derived in `K/ClassField/` from Artin's
reciprocity law and Takagi's ray class field, `Imported` section 2), explicit
Clifford character extension (`Packet.extendInvariantChar`, `Packet.inducedTrace_eq_add_extendInvariantChar`),
Artin 1-dimensional induction (`Imported.artin_abelian_induction_over_Q`), and compact's proved
rational Dirichlet GRH (`Main.LFunction_ne_zero_of_half_lt_re`).
-/

noncomputable section

open Complex

universe u

namespace RealQuadraticHecke

open FiniteOrderHeckeCharacter

/-- **Proposition 1.10 (`math/PAPER-readable.md` §1.4)**:
For any parallel Galois-invariant finite-order Hecke character `ψ` of a real quadratic field `K`,
`L_K(s, ψ) ≠ 0` throughout `re s > 1 / 2`, with the simple pole `s = 1` of a principal character
excepted. -/
theorem nonvanishing_of_isGaloisInvariant
    {K : Type u} [Field K] [NumberField K]
    (hK : IsRealQuadraticField K)
    (ψ : FiniteOrderHeckeCharacter K)
    (hpar : ψ.HasParallelInfinityType)
    (hinv : IsGaloisInvariant ψ)
    (s : ℂ) (hs : 1 / 2 < s.re) (hpole : ¬ψ.IsPrincipal ∨ s ≠ 1) :
    ψ.LFunction s ≠ 0 := by
  classical
  obtain ⟨F, _L₀, instFieldF, instNFF, instGalF, instAlgKF, _instFieldL₀, _instNFL₀, _instGalL₀,
    _hL₀_real, A, instNormA, s₀, ξ_ψ,
    _N_ram, _condMax, _frob, charOfArtin, _twistChar, _twistType,
    _hN_pos, _hcond, hAb, hs₀_not, hidx2, hA_fix, hArtin, _hinfType, hinv_iff, _htriv_char,
    ⟨htriv_ξ, hzero_iff⟩, _htwist⟩ :=
    ClassField.takagi_artin_packet hK ψ hpar
  letI : Field F := instFieldF
  letI : NumberField F := instNFF
  letI : IsGalois ℚ F := instGalF
  letI : Algebra K F := instAlgKF
  letI : A.Normal := instNormA
  have hconj_ξ : Packet.conjChar A s₀ ξ_ψ = ξ_ψ := by
    ext a
    exact congrArg Units.val (hinv_iff.mp hinv a)
  have hs2 : s₀ ^ 2 ∈ A := Packet.sq_mem_of_index_two A hs₀_not hidx2
  obtain ⟨z_cpx, hz_cpx⟩ := IsAlgClosed.exists_pow_nat_eq ((ξ_ψ ⟨s₀ ^ 2, hs2⟩ : ℂˣ) : ℂ) two_pos
  have hz_ne : z_cpx ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hz_cpx
    exact (ξ_ψ ⟨s₀ ^ 2, hs2⟩).ne_zero hz_cpx.symm
  let z : ℂˣ := Units.mk0 z_cpx hz_ne
  have hz_sq : z ^ 2 = ξ_ψ ⟨s₀ ^ 2, hs2⟩ := by
    apply Units.ext
    simpa [z, sq] using hz_cpx
  let ω₁ := Packet.extendInvariantChar A hs₀_not hidx2 hAb ξ_ψ hconj_ξ z hz_sq
  let ε_A := Packet.quadSignChar A hs₀_not hidx2
  let ω₂ := ω₁ * ε_A
  have htrace :=
    Packet.inducedTrace_eq_add_extendInvariantChar A hs₀_not hidx2 hAb ξ_ψ hconj_ξ z hz_sq
  have htriv_ext : (ω₁ = 1 ∨ ω₂ = 1) → ξ_ψ = 1 := by
    rintro (h1 | h2)
    · ext a
      have ha : ω₁ a.1 = 1 := DFunLike.congr_fun h1 a.1
      simpa [ω₁, Packet.extendInvariantChar, a.2] using congrArg Units.val ha
    · ext a
      have ha : ω₂ a.1 = 1 := DFunLike.congr_fun h2 a.1
      have hε : ε_A a.1 = 1 := by simp [ε_A, Packet.quadSignChar, a.2]
      simpa [ω₂, ω₁, Packet.extendInvariantChar, a.2, hε] using congrArg Units.val ha
  have htrace_ind : ∀ g : F ≃ₐ[ℚ] F,
      (if hg : g ∈ A then
          ((ξ_ψ ⟨g, hg⟩ : ℂˣ) : ℂ) +
            ((ξ_ψ ⟨s₀ * g * s₀⁻¹, instNormA.conj_mem g hg s₀⟩ : ℂˣ) : ℂ)
        else 0) =
        ((ω₁ g : ℂˣ) : ℂ) + ((ω₂ g : ℂˣ) : ℂ) := by
    intro g
    have h : (if hg : g ∈ A then ((ξ_ψ ⟨g, hg⟩ : ℂˣ) : ℂ) else 0) * 2 =
        ((ω₁ g : ℂˣ) : ℂ) + ((ω₂ g : ℂˣ) : ℂ) := htrace g
    by_cases hg : g ∈ A
    · rw [dif_pos hg] at h ⊢
      have hc : ((ξ_ψ ⟨s₀ * g * s₀⁻¹, instNormA.conj_mem g hg s₀⟩ : ℂˣ) : ℂ) =
          ((ξ_ψ ⟨g, hg⟩ : ℂˣ) : ℂ) :=
        congrArg Units.val (hinv_iff.mp hinv ⟨g, hg⟩)
      rw [hc, ← h]
      ring
    · rw [dif_neg hg] at h ⊢
      rw [← h, zero_mul]
  obtain ⟨N_dir, hN_dir, χ₁, χ₂, E, _hχ₁_artin, _hχ₂_artin, hχ₁_triv, hχ₂_triv, hE_ne, hfac⟩ :=
    Imported.artin_abelian_induction_over_Q A hA_fix s₀ hs₀_not hidx2 (charOfArtin ξ_ψ) ξ_ψ
      (hArtin ξ_ψ) ω₁ ω₂ htrace_ind
  have hχ_triv : (χ₁ = 1 ∨ χ₂ = 1) → ξ_ψ = 1 := fun h ↦
    htriv_ext (h.imp hχ₁_triv.mp hχ₂_triv.mp)
  have hs0 : 0 < s.re := by linarith
  have hpole_ξ : ξ_ψ ≠ 1 ∨ s ≠ 1 := hpole.imp htriv_ξ.mp id
  intro hzero
  have hchar_zero : (charOfArtin ξ_ψ).LFunction s = 0 :=
    (hzero_iff s hs0 hpole).mp hzero
  rw [hfac s hs0 hpole_ξ] at hchar_zero
  have hEs : E s ≠ 0 := hE_ne s hs0
  have hpole₁ : χ₁ ≠ 1 ∨ s ≠ 1 :=
    hpole_ξ.imp (fun hn h1 ↦ hn (hχ_triv (Or.inl h1))) id
  have hpole₂ : χ₂ ≠ 1 ∨ s ≠ 1 :=
    hpole_ξ.imp (fun hn h2 ↦ hn (hχ_triv (Or.inr h2))) id
  have hL₁ : DirichletCharacter.LFunction χ₁ s ≠ 0 :=
    @LFunction_ne_zero_of_half_lt_re N_dir hN_dir χ₁ s hs hpole₁
  have hL₂ : DirichletCharacter.LFunction χ₂ s ≠ 0 :=
    @LFunction_ne_zero_of_half_lt_re N_dir hN_dir χ₂ s hs hpole₂
  exact mul_ne_zero (mul_ne_zero hEs hL₁) hL₂ hchar_zero

end RealQuadraticHecke
