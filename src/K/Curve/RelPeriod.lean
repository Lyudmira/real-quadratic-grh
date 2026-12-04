import K.Seesaw.RelChars
import Lib.ClassField.HeckeL.AutCharLFunction
import Lib.CM.FormalGroup.FormalHeight
import Lib.Weil.Construction.FockThetaFunctions

/-!
# Periods, the trace pairing and the tight frames of the host (port of compact
`New/Curve/PeriodDefs.lean` and of the host-generic part of `New/Curve/TightFrameExists.lean`)

* `KParams.cmCurve`, `Ω₀`, `areaScale` (compact `Parameters.cmCurve`, `Ω₀`, `areaScale`): they
  depend only on `d`.
* `KHost.vacuumRoot`, `periodFactor`, `jetScale` (compact names), from the Weil data of the host
  (`KHost.instWeilData`, idele `α`).
* `CMHost.coe_trace_eq_sum` (compact `Parameters.coe_trace_eq_sum`): `Tr_{E/K} z = ∑_τ Φ_τ z`.
* `KHost.herm_mem_quadInt` (compact `Parameters.herm_mem_quadInt`): for `x, y` in the
  half-codifferent lattice `E ∩ α Ô`, `∑_τ Φ_τ(x) conj Φ_τ(y) ∈ 𝓞_K`. Compact uses the cyclotomic
  relative different generator `P'(ζ)`; here the generator `γ` of `𝔇_{E/K}` (`KHost.differentK_eq`)
  and the self-duality `v(α ᾱ γ) = 1` (`KHost.v_α_mul_star_mul_γ`).
* `KHost.HasFrames` — the tight frames of the host. Compact constructs them from the powers of `ζ`
  (`Parameters.isTightFrame_zeta_pow`, `Parameters.exists_isTightFrame`, which use `𝓞_E = 𝓞_K[ζ]`
  and `E = K(ζ)`); for `E_s ⊋ K(ζ)` the powers of `ζ` are not a tight frame (two places agreeing on
  `ζ` are not separated). Readable §10.1–10.2 builds them as tensor products of two fixed relative
  frames of coprime scalars `Q_fr, c_*` at the fixed bottom `C₀` with the cyclotomic frames of `ζ_N`
  and of the vectors (10.3), giving: (10.4)–(10.6) every scalar `m ≥ C N^{18} (R + 1)` with
  multiplicities `≥ R` and a vector of unit index at every `p`, and (10.5) a vacuum frame of scalar
  `(Q_fr N)²`, length `≤ C N²` and bounded conjugates. `HasFrames Cfr Qfr` records these two
  statements (fixed constants `Cfr, Qfr`); it is part of the host-family hypothesis, with
  `KHost.SplitCompatible`.
-/

noncomputable section

open Real NumberField ComplexConjugate
open scoped nonZeroDivisors

namespace RealQuadraticHecke

namespace KParams

variable (P : KParams)

/-- A chosen CM datum whose lattice is `Ω₀ 𝓞_K` (compact `Parameters.cmCurve`). -/
def cmCurve := (@QuadField.exists_latticeModule_eq_scaledIdeal P.d _ 1).choose

/-- The period `Ω₀` of `cmCurve` (compact `Parameters.Ω₀`). -/
def Ω₀ := (@QuadField.exists_latticeModule_eq_scaledIdeal P.d _ 1).choose_spec.choose

lemma latticeModule_cmCurve : P.cmCurve.latticeModule = QuadField.scaledIdeal _ (P.Ω₀, 1) :=
  (@QuadField.exists_latticeModule_eq_scaledIdeal P.d _ 1).choose_spec.choose_spec

/-- The number `(2π/√d)^{1/2}` as a unit of `ℂ` (compact `Parameters.areaScale`). -/
def areaScale : ℂˣ :=
  .mk0 (√(2 * π / √P.d) : ℝ) (by
    have hd : (0 : ℝ) < P.d := by exact_mod_cast P.d_prime.pos
    have : 0 < √(2 * π / √P.d) := Real.sqrt_pos.2 (by positivity)
    exact_mod_cast this.ne')

end KParams

namespace CMHost

variable {d : ℕ} [Fact d.Prime] [Fact (d % 4 = 3)] {Γ : Type} [Group Γ] (H : CMHost d Γ)

/-- `Tr_{E/K} z = ∑_τ Φ_τ z` (compact `Parameters.coe_trace_eq_sum`). -/
lemma coe_trace_eq_sum (z : H.E) :
    ((Algebra.trace (QuadField d) H.E z : QuadField d) : ℂ) = ∑ τ : H.Φ, Φ τ z := by
  have h1 : ∑ τ : H.Φ, Φ τ z = ∑ g : H.E ≃ₐ[QuadField d] H.E, H.lift (g z) := by
    simp_rw [H.phi_def]
    exact Fintype.sum_equiv H.galOfPlace.toEquiv _ _ (fun _ ↦ rfl)
  rw [h1, ← map_sum, ← trace_eq_sum_automorphisms, AlgHom.commutes]
  rfl

end CMHost

namespace KHost

variable {P : KParams} {S c A : ℕ} [NeZero A] (H : KHost P S c A)

/-- The principal `f`-th root of `χ_fin(α)⁻¹` (compact `Parameters.vacuumRoot`). -/
def vacuumRoot : ℂ := (chiFin H.α)⁻¹ ^ ((numInfPlaces H.E : ℂ)⁻¹)

/-- `s₁ = s₀/u₀`, `u₀` the Chowla–Selberg unit of `cmCurve` (compact `Parameters.periodFactor`). -/
def periodFactor : ℂ := H.vacuumRoot / P.cmCurve.chowla_selberg.choose

/-- `per = s₁ (2π/√d)^{1/2} / Ω₀`, the scale of the Taylor series of theta functions (compact
`Parameters.jetScale`). -/
def jetScale : ℂ := H.periodFactor * P.areaScale / P.Ω₀

/-- `x ∈ αÔ` reads `α⁻¹ x ∈ Ô` (`finiteImage`, Lib). -/
lemma finiteImage_apply (x : H.E) :
    finiteImage (E := H.E) id x = (H.α⁻¹).1 * algebraMap H.E (𝔸f H.E) x := rfl

/-- For `x, y` in the half-codifferent lattice `E ∩ αÔ`, `x ȳ γ` is integral. -/
lemma isIntegral_mul_star_mul_γ {x y : H.E} (hx : finiteImage (E := H.E) id x ∈ Ô H.E)
    (hy : finiteImage (E := H.E) id y ∈ Ô H.E) : IsIntegral ℤ (x * star y * (H.γ : H.E)) := by
  rw [← algebraMap_mem_Ô]
  have hu : H.α.1 * star H.α.1 * algebraMap H.E (𝔸f H.E) (H.γ : H.E) ∈ Ô H.E :=
    mem_Ô.2 fun w ↦ (H.v_α_mul_star_mul_γ w).le
  have hprod := mul_mem (mul_mem hx (star_mem_Ô hy)) hu
  rw [finiteImage_apply, finiteImage_apply] at hprod
  convert hprod using 1
  have hstar : star (algebraMap H.E (𝔸f H.E) y) = algebraMap H.E (𝔸f H.E) (star y) :=
    star_algebraMap_finAdele y
  have hinv : (H.α⁻¹).1 * H.α.1 = 1 := by simp
  have hinv' : star (H.α⁻¹).1 * star H.α.1 = 1 := by rw [← star_mul, mul_comm, hinv, star_one]
  rw [map_mul, map_mul, star_mul, hstar]
  set X := algebraMap H.E (𝔸f H.E) x
  set Y := algebraMap H.E (𝔸f H.E) (star y)
  set G := algebraMap H.E (𝔸f H.E) (H.γ : H.E)
  linear_combination (-(X * Y * G * star (H.α⁻¹).1 * star H.α.1)) * hinv - (X * Y * G) * hinv'

/-- For `x, y` in `E ∩ αÔ`, `∑_τ Φ_τ(x) conj Φ_τ(y) ∈ 𝓞_K` (compact
`Parameters.herm_mem_quadInt`): `x ȳ γ` is integral and `γ` generates `𝔇_{E/K}`, so
`Tr_{E/K}(x ȳ) ∈ 𝓞_K`. -/
lemma herm_mem_quadInt {x y : H.E} (hx : finiteImage (E := H.E) id x ∈ Ô H.E)
    (hy : finiteImage (E := H.E) id y ∈ Ô H.E) :
    ∑ τ : H.Φ, Φ τ x * conj (Φ τ y) ∈ quadInt P.d := by
  set K := QuadField P.d
  have hconj : ∀ τ : H.Φ, conj (Φ τ y) = Φ τ (star y) := fun τ ↦ (map_star_complex _ _).symm
  simp_rw [hconj, ← map_mul]
  rw [← CMHost.coe_trace_eq_sum]
  -- `z = x ȳ` lies in `𝔇_{E/K}⁻¹ = γ⁻¹ 𝓞_E`
  set z := x * star y
  obtain ⟨b, hb⟩ : ∃ b : 𝓞 H.E, (b : H.E) = z * (H.γ : H.E) :=
    ⟨⟨_, H.isIntegral_mul_star_mul_γ hx hy⟩, rfl⟩
  have hγ0 : (H.γ : H.E) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 H.γ_ne_zero
  have hI : Ideal.span {H.γ} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact H.γ_ne_zero
  have hle := (differentialIdeal_le_iff (A := 𝓞 K) (K := K) (L := H.E) hI).1
    (le_of_eq H.differentK_eq)
  have hz : z ∈ (((Ideal.span {H.γ} : Ideal (𝓞 H.E)) : FractionalIdeal (𝓞 H.E)⁰ H.E)⁻¹ :
      FractionalIdeal (𝓞 H.E)⁰ H.E) := by
    rw [FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_inv,
      FractionalIdeal.mem_spanSingleton]
    refine ⟨b, ?_⟩
    rw [Algebra.smul_def]
    change (b : H.E) * ((H.γ : H.E))⁻¹ = z
    rw [hb]
    field_simp
  have htr : Algebra.trace K H.E z ∈ (1 : Submodule (𝓞 K) K) :=
    hle ⟨z, hz, rfl⟩
  obtain ⟨a, ha⟩ := Submodule.mem_one.1 htr
  refine ⟨a, ?_⟩
  simp only [RingHom.coe_comp, Function.comp_apply]
  rw [ha]
  rfl

/-- **The tight frames of the host** (readable §10.1–10.2; compact `Parameters.exists_isTightFrame`
and `(Parameters.isTightFrame_zeta_pow s N).repeat_vectors`), with fixed constants `Cfr, Qfr`:
* every length `m ≥ Cfr N_s^{18} (R + 1)` carries a tight frame with multiplicities `≥ R`, one of
  whose vectors has `ι_p(s₁ · conj Φ_τ(v)) ` a unit at every place, for each prime `p` and
  `ι_p : ℂ → ℂ_p` (readable (10.4), (10.6), the reserves `v_p`);
* the vacuum frame: a tight frame of length `(Qfr N_s)²` with multiplicities one, at most
  `Cfr N_s²` vectors, and conjugates bounded by `Cfr` (readable (10.5); compact: the `N₁` powers of
  `ζ`, each repeated `N₁` times, `δ_vac = N₁`). -/
structure HasFrames (Cfr Qfr : ℕ) : Prop where
  exists_isTightFrame : ∀ {m R : ℕ}, Cfr * P.Ns S c A ^ 18 * (R + 1) ≤ m →
    ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ∃ (I : Type) (_ : Fintype I) (v : I → H.E)
      (μ : I → ℕ), IsTightFrame v μ m ∧ (∀ i, R ≤ μ i) ∧
        ∃ i, ∀ τ : H.Φ, ‖ιₚ (H.periodFactor * conj (Φ τ (v i)))‖ = 1
  vacuum_frame : ∃ (I : Type) (_ : Fintype I) (w : I → H.E),
    IsTightFrame w 1 ((Qfr * P.Ns S c A) ^ 2) ∧ Fintype.card I ≤ Cfr * P.Ns S c A ^ 2 ∧
      ∀ i (τ : H.Φ), ‖Φ τ (w i)‖ ≤ Cfr
  one_lt_Qfr : 1 < Qfr

end KHost

end RealQuadraticHecke
