import K.Data.RelDataExist
import K.Host.RelCompositum

/-!
# The fixed host field `L = M₀' K` (readable §5.1–5.4 at the fixed level)

The host of level `(S, c, A)` is `E = L · ℚ(ζ_n)`, `n = q^S rt^c A`, inside `ℂ`, where
`L = M₀' K ⊆ ℂ`, `M₀' = F ℚ(ζ_{N_pr})`, is fixed before `x`. `KFixedField P` records what the
host family uses of `L`:
* `L` is a Galois number field containing `K = ℚ(√-d)` and `ζ_{N_pr}`, ramified only above
  `N_pr d`, whose roots of unity are the `N_pr`-th roots of unity (readable (5.14) at level
  `N_pr`: `L^{ab} = ℚ(ζ_{N_pr}) K` by (5.12));
* the restriction `res : Gal(L/ℚ) → G₀ = Gal(M₀'/ℚ)`, injective on `Gal(L/K)`, with
  `[L : ℚ] = 2 #G₀` (`M₀' ∩ K = ℚ`), sending complex conjugation to `c₀` and arithmetic Frobenius
  elements above `p ∤ N_pr` (`d` included: `M₀'` is unramified there) to conjugates of `frob₀ p`;
  the nontrivial element of `Gal(L/M₀')` is the inertia involution above `d`;
* a real `γ₀ ∈ 𝓞_L` with `𝔇_{L/ℚ} = (γ₀ √-d)` (readable (5.3)–(5.4), (5.15)–(5.17) at level
  `N_pr`: `γ₀ = η θ_{N_pr}`, `η` the real principalizer of `𝔇_{M₀'/ℚ(ζ_{N_pr})}`), dividing an
  integer supported on `N_pr`;
* the constant `C_rd` of `KParams` bounds `|γ₀|_v √d` above and `2/(|γ₀|_v √d)`, and
  `rd(L) ≤ C_rd N_pr`.

How the main theorem provides it: `F` and the data of `BaseHostData` (`K/Host/Principalization`)
give `M₀' = F ℚ(ζ_{N_pr})` and `G₀ = Gal(M₀'/ℚ)`; `L = M₀' K` is linearly disjoint from `K`
(coprime discriminants, `K/Host/RelCompDiff`); `γ₀` comes from Jaulent's principalizer `η`
(`Imported.jaulent_controlled_principalization`) times the balanced cyclotomic generator
`θ_{N_pr}` (`K/Host/RelCycloDiff`, `K/Host/RelHostDiff`); `C_rd` is chosen after `L`.
-/

noncomputable section

open NumberField IntermediateField

namespace RealQuadraticHecke

namespace Host

/-- Complex conjugation as a `ℚ`-automorphism of `ℂ`. -/
def conjQ : ℂ ≃ₐ[ℚ] ℂ := Complex.conjAe.restrictScalars ℚ

@[simp] lemma conjQ_apply (z : ℂ) : conjQ z = starRingEnd ℂ z := rfl

lemma sqrt_mul_I_sq (d : ℕ) : (Complex.I * (√(d : ℝ) : ℂ)) ^ 2 = -(d : ℂ) := by
  rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  push_cast; ring

lemma conj_sqrt_mul_I (d : ℕ) :
    starRingEnd ℂ (Complex.I * (√(d : ℝ) : ℂ)) = -(Complex.I * (√(d : ℝ) : ℂ)) := by
  rw [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring

end Host

/-- The fixed host field `L = M₀' K ⊆ ℂ` and its data (see the module docstring). -/
structure KFixedField (P : KParams) where
  L : IntermediateField ℚ ℂ
  [instNF : NumberField L]
  [instGal : IsGalois ℚ L]
  K_le : QuadField P.d ≤ L
  zeta_mem : Host.zetaC P.Npr ∈ L
  /-- `L` is unramified outside `N_pr d`. -/
  prime_dvd_of_dvd_discr : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr L → p ∣ P.Npr * P.d
  /-- The roots of unity of `L` are the `N_pr`-th roots of unity. -/
  torsion : ∀ x : ℂ, x ∈ L → IsOfFinOrder x → x ^ P.Npr = 1
  /-- `√-d` as an integer of `L`. -/
  sL : 𝓞 L
  coe_sL : (((sL : L) : ℂ)) = Complex.I * √(P.d : ℝ)
  /-- Restriction to `M₀'` followed by `Gal(M₀'/ℚ) ≅ G₀`. -/
  res : (L ≃ₐ[ℚ] L) →* P.G₀
  /-- `res` is injective on `Gal(L/K)` (`K = ℚ(√-d)`). -/
  res_injOn : ∀ g : L ≃ₐ[ℚ] L, res g = 1 → g (sL : L) = (sL : L) → g = 1
  finrank_eq : Module.finrank ℚ L = 2 * Fintype.card P.G₀
  res_conj : res (Host.conjQ.restrictNormal L) = P.c₀
  /-- Arithmetic Frobenius elements of `L` above `p ∤ N_pr` restrict to conjugates of `frob₀ p`
  (`M₀'` is unramified at `p`; this includes `p = d`). -/
  res_frob : ∀ p : ℕ, p.Prime → ¬p ∣ P.Npr → ∀ Q : Ideal (𝓞 L), Q.IsPrime →
    (p : 𝓞 L) ∈ Q → ∀ σ : L ≃ₐ[ℚ] L, (∀ x : 𝓞 L, σ • x - x ^ p ∈ Q) →
      ∃ τ : P.G₀, res σ = τ * P.frob₀ p * τ⁻¹
  /-- The inertia involution above `d` (`M₀'` is unramified at `d`, `K` totally ramified): the
  element `jL` of `Gal(L/M₀')` acting as complex conjugation on `K` acts trivially modulo every
  prime above `d`. -/
  jL : L ≃ₐ[ℚ] L
  res_jL : res jL = 1
  jL_sL : jL (sL : L) = -(sL : L)
  j_inertia : ∀ Q : Ideal (𝓞 L), Q.IsPrime → (P.d : 𝓞 L) ∈ Q → ∀ x : 𝓞 L, jL • x - x ∈ Q
  /-- The real generator `γ₀ = η θ_{N_pr}` of `𝔇_{L/K}`: `𝔇_{L/ℚ} = (γ₀ √-d)`. -/
  γ₀ : 𝓞 L
  γ₀_real : starRingEnd ℂ ((γ₀ : L) : ℂ) = ((γ₀ : L) : ℂ)
  different₀ : differentIdeal ℤ (𝓞 L) = Ideal.span {γ₀ * sL}
  /-- `γ₀` divides a fixed integer `M₀` supported on `N_pr`, with `M₀ ≤ C_rd`. -/
  M₀ : ℕ
  M₀_pos : 0 < M₀
  M₀_prime : ∀ p : ℕ, p.Prime → p ∣ M₀ → p ∣ P.Npr
  γ₀_dvd_M₀ : γ₀ ∣ (M₀ : 𝓞 L)
  M₀_le : (M₀ : ℝ) ≤ P.Crd
  /-- The constant `C_rd` dominates the fixed factor `|γ₀|_v √d` of `|ϖ|_v` and its inverse. -/
  γ₀_le : ∀ φ : L →+* ℂ, ‖φ (γ₀ : L)‖ * √(P.d : ℝ) ≤ P.Crd
  le_γ₀ : ∀ φ : L →+* ℂ, 2 ≤ P.Crd * (‖φ (γ₀ : L)‖ * √(P.d : ℝ))
  /-- `rd(L) ≤ C_rd N_pr` (readable (5.20) at level `N_pr`). -/
  rootDiscr_le : rootDiscr L ≤ P.Crd * P.Npr

attribute [instance] KFixedField.instNF KFixedField.instGal

namespace KFixedField

variable {P : KParams} (X : KFixedField P)

/-- Complex conjugation restricted to `L`. -/
def conjL : X.L ≃ₐ[ℚ] X.L := Host.conjQ.restrictNormal X.L

@[simp] lemma coe_conjL (x : X.L) : ((X.conjL x : X.L) : ℂ) = starRingEnd ℂ (x : ℂ) :=
  AlgEquiv.restrictNormal_commutes Host.conjQ X.L x

lemma sL_sq : ((X.sL : X.L)) ^ 2 = -(P.d : X.L) := by
  apply Subtype.val_injective
  simp only [IntermediateField.coe_pow, IntermediateField.coe_neg, X.coe_sL, Host.sqrt_mul_I_sq]
  norm_cast

lemma sL_ne_zero : ((X.sL : X.L)) ≠ 0 := by
  intro h
  have := X.sL_sq
  rw [h, zero_pow two_ne_zero, eq_comm, neg_eq_zero, Nat.cast_eq_zero] at this
  exact P.d_prime.ne_zero this

lemma apply_sL (g : X.L ≃ₐ[ℚ] X.L) : g (X.sL : X.L) = X.sL ∨ g (X.sL : X.L) = -X.sL := by
  have h : (g (X.sL : X.L)) ^ 2 = ((X.sL : X.L)) ^ 2 := by
    rw [← map_pow, X.sL_sq, map_neg, map_natCast]
  exact sq_eq_sq_iff_eq_or_eq_neg.1 h

lemma conjL_sL : X.conjL (X.sL : X.L) = -X.sL := by
  apply Subtype.val_injective
  rw [coe_conjL, X.coe_sL, Host.conj_sqrt_mul_I, IntermediateField.coe_neg, X.coe_sL]

lemma res_conjL : X.res X.conjL = P.c₀ := X.res_conj

/-- Two automorphisms of `L` with the same restriction to `M₀'` and to `K` are equal. -/
lemma eq_of_res_eq {g h : X.L ≃ₐ[ℚ] X.L} (hr : X.res g = X.res h)
    (hs : g (X.sL : X.L) = h (X.sL : X.L)) : g = h := by
  have h1 : X.res (h⁻¹ * g) = 1 := by rw [map_mul, hr, map_inv, inv_mul_cancel]
  have h2 : (h⁻¹ * g) (X.sL : X.L) = X.sL := by
    rw [AlgEquiv.mul_apply, hs]; exact h.symm_apply_apply _
  have := X.res_injOn _ h1 h2
  rw [inv_mul_eq_one] at this
  exact this.symm

/-- Complex conjugation is central in `Gal(L/ℚ)`. -/
lemma conjL_comm (g : X.L ≃ₐ[ℚ] X.L) : X.conjL * g = g * X.conjL := by
  apply X.eq_of_res_eq
  · rw [map_mul, map_mul, X.res_conjL, P.c₀_comm]
  · rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, X.conjL_sL, map_neg]
    rcases X.apply_sL g with h | h <;> rw [h]
    · rw [X.conjL_sL]
    · rw [map_neg, X.conjL_sL]

lemma card_gal : Fintype.card (X.L ≃ₐ[ℚ] X.L) = 2 * Fintype.card P.G₀ := by
  rw [← X.finrank_eq, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]

end KFixedField

end RealQuadraticHecke
