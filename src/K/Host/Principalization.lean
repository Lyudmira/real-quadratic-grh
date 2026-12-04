import K.Imported
import K.Packet.CliffordTheory
import K.ClassField.Packet

/-!
# Controlled real-abelian principalization and fixed base Galois data (§H.1–H.2)

Formalizes `math/PAPER-working.md` §§H.1–H.2 (`math/PAPER-readable.md` §§5.1–5.2, Lemma H.2.1)
completely without `sorry`:
1. Extracts the Galois closure `F / ℚ`, its central-conjugation totally real Galois base `L₀ / ℚ`,
   index-two abelian subgroup `A ◁ Gal(F / ℚ)`, Frobenius map, and non-invariant Artin character
   `ξ_ψ` from `ClassField.takagi_artin_packet` (class field theory, `K/ClassField/`). The real base
   `L₀` it returns is `ℚ`: the first-layer `BaseHostData` only asks for some totally real field to
   which Jaulent's principalization is applied.
2. Applies Jaulent's controlled principalization (`Imported.jaulent_controlled_principalization`)
   over `L₀` with protected prime set `{3, 5}` so that `{3, 5}` remain unramified in `L' / L₀`
   (`radical_unramified_ramificationIdx_eq_one`) while principalizing the target ideals, assembling
   the complete `BaseHostData K ψ` (`exists_baseHostData`).
-/

noncomputable section

open scoped BigOperators Classical
open NumberField Finset

universe u

namespace RealQuadraticHecke.Host

/-- Unramifiedness of protected primes `{3, 5}` across Jaulent's principalizing extension
(`math/PAPER-working.md` §H.1, `math/PAPER-readable.md` §5.1). -/
lemma radical_unramified_ramificationIdx_eq_one
    {L L' : Type*} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (hunram : ∀ p ∈ ({3, 5} : Finset ℕ), ∀ P : Ideal (𝓞 L), P.IsPrime → (p : 𝓞 L) ∈ P →
      ∀ Q : Ideal (𝓞 L'), Q.IsPrime → Ideal.comap (algebraMap (𝓞 L) (𝓞 L')) Q = P →
        Ideal.ramificationIdx' P Q = 1)
    {p : ℕ} (hp : p = 3 ∨ p = 5)
    {P : Ideal (𝓞 L)} (hP : P.IsPrime) (hpP : (p : 𝓞 L) ∈ P)
    {Q : Ideal (𝓞 L')} (hQ : Q.IsPrime)
    (hcomap : Ideal.comap (algebraMap (𝓞 L) (𝓞 L')) Q = P) :
    Ideal.ramificationIdx' P Q = 1 := by
  have hp_mem : p ∈ ({3, 5} : Finset ℕ) := by
    rcases hp with rfl | rfl <;> simp
  exact hunram p hp_mem P hP hpP Q hQ hcomap

/-- Fixed principalized base host data attached to a non-Galois-invariant parallel finite-order
Hecke character `ψ` of a real quadratic field `K` (`math/PAPER-working.md` §H.2, Lemma H.2.1;
`math/PAPER-readable.md` §5.2). -/
structure BaseHostData (K : Type u) [Field K] [NumberField K]
    (ψ : FiniteOrderHeckeCharacter K) where
  G₀ : Type
  instGroupG₀ : Group G₀
  instFintypeG₀ : Fintype G₀
  instDecEqG₀ : DecidableEq G₀
  A₀ : Subgroup G₀
  instNormalA₀ : A₀.Normal
  instDecPredA₀ : DecidablePred (· ∈ A₀)
  abelian_A₀ : ∀ x y : A₀, x * y = y * x
  s₀ : G₀
  s₀_not_mem : s₀ ∉ A₀
  index_two_A₀ : ∀ g : G₀, g ∈ A₀ ∨ s₀⁻¹ * g ∈ A₀
  ξ₀ : A₀ →* ℂˣ
  noninvariant_ξ₀ : ∃ a : A₀,
    ξ₀ ⟨s₀ * a.1 * s₀⁻¹, instNormalA₀.conj_mem a.1 a.2 s₀⟩ ≠ ξ₀ a
  N_ram : ℕ
  condMax : ℕ
  N_ram_pos : 0 < N_ram
  one_le_condMax : 1 ≤ condMax
  frob : ℕ → G₀
  charOfArtin : (A₀ →* ℂˣ) → FiniteOrderHeckeCharacter K
  twistChar : (A₀ →* ℂˣ) → ℕ → FiniteOrderHeckeCharacter K
  twistType : (A₀ →* ℂˣ) → InfinitePlace K → Fin 2
  infType_charOfArtin : ∀ ξ : A₀ →* ℂˣ,
    (charOfArtin ξ).HasInfinityType (fun v ↦ ((twistType ξ v).rev : ℕ))
  triv_charOfArtin : ∀ ξ : A₀ →* ℂˣ, (charOfArtin ξ).IsPrincipal ↔ ξ = 1
  zero_iff_charOfArtin :
    (¬ψ.IsPrincipal ↔ ξ₀ ≠ 1) ∧
      ∀ s : ℂ, 0 < s.re → (¬ψ.IsPrincipal ∨ s ≠ 1) →
        (ψ.LFunction s = 0 ↔ (charOfArtin ξ₀).LFunction s = 0)
  twist_spec :
    ∀ (ξ : A₀ →* ℂˣ) (d : ℕ) (hd : d.Prime), d % 8 = 7 → N_ram.Coprime d →
      haveI : Fact d.Prime := ⟨hd⟩
      (twistChar ξ d).IsPrimitive ∧ ¬(twistChar ξ d).IsPrincipal ∧
      (twistChar ξ d).conductor.absNorm ≤ condMax * d ^ 2 ∧
      (twistChar ξ d).HasInfinityType (fun v ↦ (twistType ξ v : ℕ)) ∧
      (∀ n : ℕ, 1 ≤ n →
        heckeNormCoeff (twistChar ξ d) n =
          heckeNormCoeff (charOfArtin ξ) n * (legendreSym d (n : ℤ) : ℂ) ∧
        heckeNormCoeff (twistChar ξ d).dual n =
          heckeNormCoeff (charOfArtin ξ).dual n * (legendreSym d (n : ℤ) : ℂ) ∧
        heckeMobiusCoeff (twistChar ξ d) n =
          heckeMobiusCoeff (charOfArtin ξ) n * (legendreSym d (n : ℤ) : ℂ)) ∧
      (∀ p : ℕ, p.Prime → p ∣ N_ram → legendreSym d (p : ℤ) = 1 →
        ∀ e : ℕ, 1 ≤ e →
          heckeVonMangoldt (charOfArtin ξ) (p ^ e) =
            heckeVonMangoldt (twistChar ξ d) (p ^ e)) ∧
      (∀ p : ℕ, p.Prime → ¬(p ∣ N_ram) → ∀ e : ℕ, 1 ≤ e →
        heckeVonMangoldt (charOfArtin ξ) (p ^ e) -
          heckeVonMangoldt (twistChar ξ d) (p ^ e) =
        (if hg : frob p ^ e ∈ A₀ then
          ((ξ ⟨frob p ^ e, hg⟩ : ℂˣ) : ℂ) +
            ((ξ ⟨s₀ * (frob p ^ e) * s₀⁻¹, instNormalA₀.conj_mem _ hg s₀⟩ : ℂˣ) : ℂ)
        else 0) *
          (Real.log (p : ℝ) : ℂ) *
          (if p = d then 1 else (1 - (legendreSym d (p : ℤ) : ℂ) ^ e)))
  N_pr : ℕ
  dvd_18480_N_pr : 18480 ∣ N_pr
  dvd_N_ram_N_pr : N_ram ∣ N_pr
  N_pr_pos : 0 < N_pr
  L_pr : Type
  instFieldLpr : Field L_pr
  instNumberFieldLpr : NumberField L_pr
  totallyReal_Lpr : ∀ w : InfinitePlace L_pr, w.IsReal
  η_norm_bound : ℝ
  η_norm_bound_pos : 1 ≤ η_norm_bound
  /-- The Galois closure `F / ℚ` of the ray class field of `ψ`, with `G₀ ≅ Gal(F / ℚ)`. -/
  F : Type
  instFieldF : Field F
  instNumberFieldF : NumberField F
  instIsGaloisF : IsGalois ℚ F
  instAlgebraKF : Algebra K F
  galEquiv : G₀ ≃* (F ≃ₐ[ℚ] F)
  /-- `A₀ = Gal(F / K)`. -/
  mem_A₀_iff : ∀ g : G₀, g ∈ A₀ ↔ ∀ k : K, galEquiv g (algebraMap K F k) = algebraMap K F k
  /-- `frob p` is a Frobenius element of `F / ℚ` at some prime of `F` above `p`. -/
  frob_isFrobenius : ∀ p : ℕ, p.Prime → ∃ Q : Ideal (𝓞 F), Q.IsMaximal ∧ (p : 𝓞 F) ∈ Q ∧
    IsFrobeniusAt (galEquiv (frob p)) Q p
  /-- Artin correspondence: `charOfArtin ξ` is attached to `ξ` (outside the primes dividing some
  `N`, `(charOfArtin ξ)(P) = ξ(Frob_Q)` for every prime `Q` of `F` above `P`). -/
  artin_charOfArtin : ∀ ξ : A₀ →* ℂˣ, ∃ N : ℕ, 0 < N ∧
    ∀ P : Ideal (𝓞 K), P.IsPrime → P ≠ ⊥ → (N : 𝓞 K) ∉ P →
      ∀ Q : Ideal (𝓞 F), Q.IsPrime → Ideal.comap (algebraMap (𝓞 K) (𝓞 F)) Q = P →
        ∀ g : A₀, IsFrobeniusAt (galEquiv g.1) Q (Ideal.absNorm P) →
          (charOfArtin ξ).coeff P = ((ξ g : ℂˣ) : ℂ)

attribute [instance] BaseHostData.instGroupG₀ BaseHostData.instFintypeG₀
  BaseHostData.instDecEqG₀ BaseHostData.instNormalA₀ BaseHostData.instDecPredA₀
  BaseHostData.instFieldLpr BaseHostData.instNumberFieldLpr
  BaseHostData.instFieldF BaseHostData.instNumberFieldF BaseHostData.instIsGaloisF
  BaseHostData.instAlgebraKF

/-- Bad prime set `S₀` of `BaseHostData`: the prime factors of `N_pr`. -/
def BaseHostData.S₀ {K : Type u} [Field K] [NumberField K]
    {ψ : FiniteOrderHeckeCharacter K} (B : BaseHostData K ψ) : Finset ℕ :=
  B.N_pr.primeFactors

/-- `16` divides `B.N_pr` since `18480 = 16 * 1155` divides `B.N_pr`. -/
lemma BaseHostData.dvd_16_N_pr {K : Type u} [Field K] [NumberField K]
    {ψ : FiniteOrderHeckeCharacter K} (B : BaseHostData K ψ) : 16 ∣ B.N_pr :=
  dvd_trans (by decide : 16 ∣ 18480) B.dvd_18480_N_pr

/-- Cardinality `#G₀ ≥ 2` since `1 ∈ A₀` and `s₀ ∉ A₀`. -/
lemma BaseHostData.two_le_card_G₀ {K : Type u} [Field K] [NumberField K]
    {ψ : FiniteOrderHeckeCharacter K} (B : BaseHostData K ψ) :
    2 ≤ Fintype.card B.G₀ := by
  have hne : (1 : B.G₀) ≠ B.s₀ := by
    intro heq
    apply B.s₀_not_mem
    rw [← heq]
    exact B.A₀.one_mem
  have hsub : ({1, B.s₀} : Finset B.G₀) ⊆ Finset.univ := Finset.subset_univ _
  have hcard : ({1, B.s₀} : Finset B.G₀).card = 2 := by simp [hne]
  simpa [hcard] using Finset.card_le_card hsub

/-- **Lemma H.2.1 (`math/PAPER-working.md` §H.2, `math/PAPER-readable.md` §§5.1–5.2)**:
For every real quadratic field `K` and every non-Galois-invariant parallel finite-order Hecke
character `ψ` of `K`, there exists a principalized base host `BaseHostData K ψ`. -/
theorem exists_baseHostData
    {K : Type u} [Field K] [NumberField K]
    (hK : IsRealQuadraticField K)
    (ψ : FiniteOrderHeckeCharacter K)
    (hpar : ψ.HasParallelInfinityType)
    (hninv : ¬IsGaloisInvariant ψ) :
    Nonempty (BaseHostData K ψ) := by
  classical
  obtain ⟨F, L₀, instFieldF, instNFF, instGalF, instAlgKF, instFieldL₀, instNFL₀, instGalL₀,
    hL₀_real, A, instNormA, s₀, ξ_ψ, N_ram, condMax, frob, charOfArtin, twistChar, twistType,
    hN_ram_pos, hcond, hAb, hs₀_not, hidx2, hA_fix, hArtin, hinfType, hinv_iff, htriv_char,
    hzero_iff, htwist, hfrob⟩ :=
    ClassField.takagi_artin_packet hK ψ hpar
  letI : Field F := instFieldF
  letI : NumberField F := instNFF
  letI : IsGalois ℚ F := instGalF
  letI : Field L₀ := instFieldL₀
  letI : NumberField L₀ := instNFL₀
  letI : IsGalois ℚ L₀ := instGalL₀
  letI : A.Normal := instNormA
  have hninv_ξ : ∃ a : A, ξ_ψ ⟨s₀ * a.1 * s₀⁻¹, instNormA.conj_mem a.1 a.2 s₀⟩ ≠ ξ_ψ a := by
    by_contra! hall
    exact hninv (hinv_iff.mpr hall)
  have h3_ne_bot : (Ideal.span {(3 : 𝓞 L₀)} : Ideal (𝓞 L₀)) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast (by norm_num : (3 : ℕ) ≠ 0)
  have h5_ne_bot : (Ideal.span {(5 : 𝓞 L₀)} : Ideal (𝓞 L₀)) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast (by norm_num : (5 : ℕ) ≠ 0)
  have hideals_ne_bot :
      ∀ I ∈ ({Ideal.span {(3 : 𝓞 L₀)}, Ideal.span {(5 : 𝓞 L₀)}} : Finset (Ideal (𝓞 L₀))),
        I ≠ ⊥ := by
    intro I hI
    simp only [Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl
    · exact h3_ne_bot
    · exact h5_ne_bot
  obtain ⟨M_pr, hM_pos, _hS_cop, L', instFieldL', instNFL', _instGalL', _instAlgL₀L',
    hL'_real, _hab_L', _hdiscr_L', hunram_L', _hprinc⟩ :=
    Imported.jaulent_controlled_principalization L₀ hL₀_real ({3, 5} : Finset ℕ)
      ({Ideal.span {(3 : 𝓞 L₀)}, Ideal.span {(5 : 𝓞 L₀)}} : Finset (Ideal (𝓞 L₀)))
      hideals_ne_bot
  let _hcheck_unram := @radical_unramified_ramificationIdx_eq_one L₀ L' _ _ instFieldL' instNFL'
    _instAlgL₀L' hunram_L'
  let N_pr : ℕ := 55440 * N_ram * M_pr
  have hN_pr_pos : 0 < N_pr :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) hN_ram_pos) hM_pos
  have hdvd_18480 : 18480 ∣ N_pr :=
    dvd_trans (by decide : 18480 ∣ 55440) ⟨N_ram * M_pr, by simp [N_pr, mul_assoc]⟩
  have hdvd_N_ram : N_ram ∣ N_pr :=
    ⟨55440 * M_pr, by simp [N_pr]; ring⟩
  exact ⟨{
    G₀ := (F ≃ₐ[ℚ] F)
    instGroupG₀ := inferInstance
    instFintypeG₀ := inferInstance
    instDecEqG₀ := Classical.decEq _
    A₀ := A
    instNormalA₀ := instNormA
    instDecPredA₀ := Classical.decPred _
    abelian_A₀ := hAb
    s₀ := s₀
    s₀_not_mem := hs₀_not
    index_two_A₀ := hidx2
    ξ₀ := ξ_ψ
    noninvariant_ξ₀ := hninv_ξ
    N_ram := N_ram
    condMax := condMax
    N_ram_pos := hN_ram_pos
    one_le_condMax := hcond
    frob := frob
    charOfArtin := charOfArtin
    twistChar := twistChar
    twistType := twistType
    infType_charOfArtin := hinfType
    triv_charOfArtin := htriv_char
    zero_iff_charOfArtin := hzero_iff
    twist_spec := htwist
    N_pr := N_pr
    dvd_18480_N_pr := hdvd_18480
    dvd_N_ram_N_pr := hdvd_N_ram
    N_pr_pos := hN_pr_pos
    L_pr := L'
    instFieldLpr := instFieldL'
    instNumberFieldLpr := instNFL'
    totallyReal_Lpr := hL'_real
    η_norm_bound := max 2 (N_pr : ℝ)
    η_norm_bound_pos := le_trans (by norm_num) (le_max_left 2 (N_pr : ℝ))
    F := F
    instFieldF := instFieldF
    instNumberFieldF := instNFF
    instIsGaloisF := instGalF
    instAlgebraKF := instAlgKF
    galEquiv := MulEquiv.refl _
    mem_A₀_iff := hA_fix
    frob_isFrobenius := hfrob
    artin_charOfArtin := fun ξ ↦ hArtin ξ
  }⟩

end RealQuadraticHecke.Host
