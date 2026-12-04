import StatementsK

/-!
# Basic facts about the public definitions

* `IsLFunction.eq`: the L-function of `src/StatementsK.lean` is well defined. Two functions with
  `IsLFunction ψ` agree at every `s ≠ 1`, and also at `s = 1` unless `ψ` is principal (identity
  theorem on the connected open set `ℂ \ {1}`). So `LFunction ψ` does not depend on the choice made
  by `Classical.epsilon` at any point used in the public statements.
* `IsGaloisInvariant`: invariance of `ψ` under a nontrivial automorphism of `𝓞 K` (for a quadratic
  field, under `Gal(K/ℚ)`), the dividing line of the proof (manuscript §1.3).
* `hasParallelInfinityType_dual`, `isPrincipal_dual_iff`: the contragredient keeps both properties.
-/

noncomputable section

open NumberField Filter Topology

universe u

namespace RealQuadraticHecke

namespace FiniteOrderHeckeCharacter

variable {K : Type u} [Field K] [NumberField K] {ψ : FiniteOrderHeckeCharacter K}

/-- Uniqueness of the L-function away from `s = 1`. -/
theorem IsLFunction.eqOn_compl {L L' : ℂ → ℂ} (h : ψ.IsLFunction L) (h' : ψ.IsLFunction L') :
    Set.EqOn L L' {1}ᶜ := by
  have hU : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hconn : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
  have hA : AnalyticOnNhd ℂ L {1}ᶜ :=
    DifferentiableOn.analyticOnNhd (fun s hs ↦ (h.2.1 s hs).differentiableWithinAt) hU
  have hA' : AnalyticOnNhd ℂ L' {1}ᶜ :=
    DifferentiableOn.analyticOnNhd (fun s hs ↦ (h'.2.1 s hs).differentiableWithinAt) hU
  have h2 : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  refine hA.eqOn_of_preconnected_of_eventuallyEq hA' hconn h2 ?_
  have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hmem : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) := hopen.mem_nhds (by norm_num)
  filter_upwards [hmem] with s hs
  rw [h.1 s hs, h'.1 s hs]

/-- Uniqueness of the L-function at every point where it is asked for in the public statements. -/
theorem IsLFunction.eq {L L' : ℂ → ℂ} (h : ψ.IsLFunction L) (h' : ψ.IsLFunction L') {s : ℂ}
    (hs : ¬ψ.IsPrincipal ∨ s ≠ 1) : L s = L' s := by
  by_cases hs1 : s = 1
  · subst hs1
    have hnp : ¬ψ.IsPrincipal := hs.resolve_right (fun h ↦ h rfl)
    have hc : ContinuousAt L 1 := (h.2.2 hnp).continuousAt
    have hc' : ContinuousAt L' 1 := (h'.2.2 hnp).continuousAt
    have heq : L =ᶠ[𝓝[≠] (1 : ℂ)] L' :=
      eventually_nhdsWithin_of_forall fun z hz ↦ h.eqOn_compl h' hz
    exact tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds)
      ((hc'.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm)
  · exact h.eqOn_compl h' hs1

/-- Whenever some `L` has `IsLFunction ψ`, so does `ψ.LFunction`. -/
theorem isLFunction_LFunction (h : ∃ L, ψ.IsLFunction L) : ψ.IsLFunction ψ.LFunction :=
  Classical.epsilon_spec h

lemma hasParallelInfinityType_dual (hψ : ψ.HasParallelInfinityType) :
    ψ.dual.HasParallelInfinityType := fun a ha hmod hnorm ↦ by
  change star (ψ.coeff (Ideal.span {a})) = 1
  rw [hψ a ha hmod hnorm, star_one]

lemma isPrincipal_dual_iff : ψ.dual.IsPrincipal ↔ ψ.IsPrincipal := by
  refine forall_congr' fun I ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  change star (ψ.coeff I) = 1 ↔ ψ.coeff I = 1
  rw [star_eq_iff_star_eq, star_one, eq_comm]

end FiniteOrderHeckeCharacter

open FiniteOrderHeckeCharacter

/-- `ψ` is invariant under a nontrivial ring automorphism `τ` of `𝓞 K`: `ψ(τ 𝔞) = ψ(𝔞)` for every
ideal `𝔞` prime to the modulus and to its image under `τ`. For a quadratic field `τ` is the
nontrivial element of `Gal(K/ℚ)`, and this says `ψ^τ = ψ`. -/
def IsGaloisInvariant {K : Type u} [Field K] [NumberField K]
    (ψ : FiniteOrderHeckeCharacter K) : Prop :=
  ∃ τ : 𝓞 K ≃+* 𝓞 K, τ ≠ RingEquiv.refl (𝓞 K) ∧
    ∀ I : Ideal (𝓞 K), IsCoprime I ψ.conductor → IsCoprime I (Ideal.map τ ψ.conductor) →
      ψ.coeff (Ideal.map τ I) = ψ.coeff I

end RealQuadraticHecke
