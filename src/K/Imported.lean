import Statements
import StatementsK
import K.Basic
import Lib.ClassField.Places.SelmerDefs
import Lib.General.Algebra.FittingDuality
import New.Heights.OneDeterminant
import K.Selmer.RelShaDefs

/-!
# Literature inputs for the real-quadratic extension

Results taken from the published literature and not proved in `src/Lib`, `src/New` or `src/K`.
Each axiom below cites its source in its docstring. The remaining literature inputs are in
`K/Imported/FixedField.lean`, `K/Imported/PrimeWindow.lean` and `K/Imported/Selmer.lean`.
`AXIOMS.md` at the root of the repository lists all of them with their sources.

1. Analytic theory of finite-order Hecke L-functions: E. Hecke, Math. Z. 1 (1918), 357鈥?76 and
   Math. Z. 6 (1920), 11鈥?1; J. Tate, *Fourier analysis in number fields and Hecke's
   zeta-functions* (1950), in Cassels鈥揊r枚hlich, *Algebraic Number Theory*, Ch. XV; S. Lang,
   *Algebraic Number Theory*, GTM 110; J. Neukirch, *Algebraic Number Theory*, Ch. VII.
2. Class field theory and Artin L-functions: E. Artin, Abh. Math. Sem. Univ. Hamburg 5 (1927),
   353鈥?63; T. Takagi, J. Coll. Sci. Imp. Univ. Tokyo 41 (1920), 1鈥?33; J. S. Milne, *Class Field
   Theory*, Ch. V; J. Neukirch, *Algebraic Number Theory*, Ch. VII, 搂10.
3. H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I*, Theorem 13.7.
4. D. R. Heath-Brown, Acta Arith. 72 (1995), 235鈥?75, Theorem 1.
-/

noncomputable section

open scoped BigOperators Classical
open Complex NumberField Set Finset Filter MeasureTheory Matrix

universe u

namespace RealQuadraticHecke

/-! `IsGaloisInvariant` (Galois invariance of `ψ` under the nontrivial automorphism of `𝓞 K`,
`math/PAPER-readable.md` §1.4) is defined in `K/Basic.lean`, in the corrected form: `ψ(τ 𝔞) = ψ(𝔞)`
for every ideal `𝔞` prime to the modulus and to its image under `τ`. -/

/-- The infinity type of `ψ` is `e`: on every principal ideal `(a)` with `a ≡ 1 mod conductor`,
`ψ((a)) = ∏_v sgn(v(a))^{e v}`. For a totally real field this records the signs of `ψ` at the real
places; unlike membership in `infiniteConductor` it does not depend on the chosen modulus. -/
def FiniteOrderHeckeCharacter.HasInfinityType {L : Type u} [Field L] [NumberField L]
    (ψ : FiniteOrderHeckeCharacter L) (e : InfinitePlace L → ℕ) : Prop :=
  ∀ a : 𝓞 L, a ≠ 0 → a - 1 ∈ ψ.conductor →
    ψ.coeff (Ideal.span {a}) =
      ∏ v : InfinitePlace L, (if 0 < (v.embedding (a : L)).re then (1 : ℂ) else -1) ^ e v

/-- Pole-cleared Hecke L-function of a finite-order Hecke character `ψ` over a number field `L`:
for a non-principal character this is `ψ.LFunction`, and for a principal character it is
`s ↦ (s - 1) * ψ.LFunction s` extended analytically across `s = 1` by its Dedekind residue
(analogous to `entireL` in `Lib.Analytic.Landau.PolarLandau`). -/
def entireHeckeL {L : Type u} [Field L] [NumberField L]
    (ψ : FiniteOrderHeckeCharacter L) : ℂ → ℂ :=
  if ψ.IsPrincipal then
    Function.update (fun s : ℂ ↦ (s - 1) * ψ.LFunction s) 1
      (limUnder (nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ) (fun s : ℂ ↦ (s - 1) * ψ.LFunction s))
  else
    ψ.LFunction

/-- Standard von Mangoldt Dirichlet coefficients of the Euler-product logarithmic derivative
`-L'_L(s, ψ) / L_L(s, ψ) = ∑_{n ≥ 1} Λ_ψ(n) n^{-s}` of a finite-order Hecke character `ψ` over an
arbitrary number field `L`. -/
def heckeVonMangoldt {L : Type u} [Field L] [NumberField L]
    (ψ : FiniteOrderHeckeCharacter L) (n : ℕ) : ℂ :=
  if n < 2 then 0
  else
    ∑' P : {P : Ideal (𝓞 L) // P ≠ ⊥ ∧ P.IsPrime},
      ∑ e ∈ (Finset.Icc 1 n).filter (fun e ↦ P.1.absNorm ^ e = n),
        (ψ.coeff P.1) ^ e * (Real.log (P.1.absNorm : ℝ) : ℂ)

/-- Norm-summed Dirichlet series coefficients `a_ψ(n) = ∑_{N(I) = n} ψ(I)` of a finite-order Hecke
character `ψ` over a number field `L`. -/
def heckeNormCoeff {L : Type u} [Field L] [NumberField L]
    (ψ : FiniteOrderHeckeCharacter L) (n : ℕ) : ℂ :=
  if n = 0 then 0
  else ∑' I : {I : Ideal (𝓞 L) // I.absNorm = n}, ψ.coeff I.1

/-- Squarefree-ideal Möbius Dirichlet coefficients `b_ψ(n) = ∑_{I squarefree, N(I) = n} μ_L(I) ψ(I)`
of the reciprocal Euler product `L_L(s, ψ)⁻¹ = ∏_P (1 - ψ(P) N(P)^{-s})` over a number field `L`. -/
def heckeMobiusCoeff {L : Type u} [Field L] [NumberField L]
    (ψ : FiniteOrderHeckeCharacter L) (n : ℕ) : ℂ :=
  if n = 0 then 0
  else
    ∑' I : {I : Ideal (𝓞 L) // Squarefree I ∧ I.absNorm = n},
      (-1 : ℂ) ^ (Multiset.card (UniqueFactorizationMonoid.normalizedFactors I.1)) * ψ.coeff I.1

/-- Primitive finite-order Hecke character predicate. -/
def FiniteOrderHeckeCharacter.IsPrimitive {L : Type u} [Field L] [NumberField L]
    (ψ : FiniteOrderHeckeCharacter L) : Prop :=
  ∀ J : Ideal (𝓞 L), ψ.conductor < J →
    ∃ a : 𝓞 L, a ≠ 0 ∧ a - 1 ∈ J ∧ IsCoprime (Ideal.span {a}) ψ.conductor ∧
      (∀ v ∈ ψ.infiniteConductor, 0 < (v.embedding a.1).re) ∧
      ψ.coeff (Ideal.span {a}) ≠ 1

/-- Archimedean gamma factor `γ_e(s) = ∏_i Γ_ℝ(s + e_i)` of a Hecke character of infinity type
`e : Fin n → Fin 2` over a totally real field of degree `n`, with `Γ_ℝ(s) = π^{-s/2} Γ(s/2)`
(Hecke, *Math. Z.* **6** (1920); J. Neukirch, *Algebraic Number Theory*, Ch. VII, §8). -/
def heckeGammaFactor {n : ℕ} (sig : Fin n → Fin 2) (s : ℂ) : ℂ :=
  ∏ i, Complex.Gammaℝ (s + ((sig i : ℕ) : ℂ))

/-- `g` acts on `𝓞 F` as the arithmetic Frobenius `x ↦ x ^ q` modulo the prime `Q`: for every
integer `x` of `F`, the integer `g x` is congruent to `x ^ q` modulo `Q`. -/
def IsFrobeniusAt {F : Type*} [Field F] [NumberField F] (g : F ≃ₐ[ℚ] F) (Q : Ideal (𝓞 F))
    (q : ℕ) : Prop :=
  ∀ x : 𝓞 F, ∃ y : 𝓞 F, (y : F) = g (x : F) ∧ y - x ^ q ∈ Q

/-- Artin reciprocity correspondence over `K ⊆ F` with `A = Gal(F/K)`: the Hecke character `χ` of
`K` is attached to the character `ξ` of `A`, i.e. outside a finite set of primes, `χ(P) = ξ(Frob_Q)`
for every prime `Q` of `F` above `P` and every Frobenius element `Frob_Q ∈ A` at `Q`. -/
def IsArtinHeckeCharacter {K : Type u} [Field K] [NumberField K]
    {F : Type*} [Field F] [NumberField F] [Algebra K F]
    (A : Subgroup (F ≃ₐ[ℚ] F)) (χ : FiniteOrderHeckeCharacter K) (ξ : A →* ℂˣ) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∀ P : Ideal (𝓞 K), P.IsPrime → P ≠ ⊥ → (N : 𝓞 K) ∉ P →
    ∀ Q : Ideal (𝓞 F), Q.IsPrime → Ideal.comap (algebraMap (𝓞 K) (𝓞 F)) Q = P →
      ∀ g : A, IsFrobeniusAt g.1 Q (Ideal.absNorm P) → χ.coeff P = ((ξ g : ℂˣ) : ℂ)

/-- Artin reciprocity correspondence over `ℚ`: the Dirichlet character `χ₁` is attached to the
character `ω` of `Gal(F/ℚ)`, i.e. outside a finite set of primes, `χ₁(p) = ω(Frob_Q)` for every prime
`Q` of `F` above `p` and every Frobenius element `Frob_Q` at `Q`. -/
def IsArtinDirichletCharacter {F : Type*} [Field F] [NumberField F] {M : ℕ}
    (χ₁ : DirichletCharacter ℂ M) (ω : (F ≃ₐ[ℚ] F) →* ℂˣ) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∀ p : ℕ, p.Prime → ¬p ∣ N →
    ∀ Q : Ideal (𝓞 F), Q.IsPrime → ((p : 𝓞 F) ∈ Q) →
      ∀ g : F ≃ₐ[ℚ] F, IsFrobeniusAt g Q p → χ₁ p = ((ω g : ℂˣ) : ℂ)

namespace Imported

open FiniteOrderHeckeCharacter

/-! ### 1. Classical Hecke analytic theory over arbitrary number fields (Hecke 1918, 1920) -/

/-- Classical meromorphic continuation of a finite-order Hecke L-series over an arbitrary number
field (E. Hecke, *Math. Z.* **1** (1918), 357–409; J. Tate, 1950, Ch. XV). -/
axiom heckeLFunction_exists
    {L : Type u} [Field L] [NumberField L]
    (ψ : FiniteOrderHeckeCharacter L) :
    ∃ L_fn : ℂ → ℂ, ψ.IsLFunction L_fn

/-- Entirety of the pole-cleared Hecke L-function `entireHeckeL ψ` and residue nonvanishing at
`s = 1` (Dedekind–Hecke class number formula; Hecke, *Math. Z.* **1** (1918); Tate, 1950, Ch. XV). -/
axiom entireHeckeL_differentiable_and_ne_zero_at_one
    {L : Type u} [Field L] [NumberField L]
    (ψ : FiniteOrderHeckeCharacter L) :
    Differentiable ℂ (entireHeckeL ψ) ∧
    entireHeckeL ψ 1 ≠ 0 ∧
    (ψ.IsPrincipal →
      Tendsto (fun s : ℂ ↦ (s - 1) * ψ.LFunction s)
        (nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ) (nhds (entireHeckeL ψ 1)))

/-- Classical nonvanishing of a finite-order Hecke L-function on and to the right of `re s = 1`,
with the simple pole of a principal character at `s = 1` excluded (Hecke, *Math. Z.* **1** (1918);
S. Lang, *Algebraic Number Theory*, Part VII). -/
axiom heckeLFunction_ne_zero_of_one_le_re
    {L : Type u} [Field L] [NumberField L]
    (ψ : FiniteOrderHeckeCharacter L) (s : ℂ) :
    1 ≤ s.re → (¬ψ.IsPrincipal ∨ s ≠ 1) → ψ.LFunction s ≠ 0

/-- Zero-reflection consequence of the completed Hecke functional equation
`Λ(s, ψ) = W(ψ) Λ(1 - s, ψ̄)`: a zero `s` in the open critical strip `0 < re s < 1` gives a zero
`1 - s` of `L(·, ψ̄)` (Hecke, *Math. Z.* **1** (1918); Tate, 1950, Ch. XV). -/
axiom heckeLFunction_zero_reflection
    {L : Type u} [Field L] [NumberField L]
    (ψ : FiniteOrderHeckeCharacter L) (s : ℂ) :
    0 < s.re → s.re < 1 → ψ.LFunction s = 0 →
      ψ.dual.LFunction (1 - s) = 0

/-- Classical Euler-product logarithmic-derivative identity for a finite-order Hecke L-function
over an arbitrary number field `L` in `re s > 1` (Hecke, *Math. Z.* **1** (1918); Lang, Part VII). -/
axiom heckeLFunction_LSeriesHasSum_vonMangoldt
    {L : Type u} [Field L] [NumberField L]
    (ψ : FiniteOrderHeckeCharacter L) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (heckeVonMangoldt ψ) s
      ((if ψ.IsPrincipal then (1 : ℂ) else 0) / (s - 1) - logDeriv (entireHeckeL ψ) s)

/-- Hecke's theorem in theta form over a number field `L` of degree `[L : ℚ]`, for the gamma factor
`G = heckeGammaFactor sig` of infinity type `sig`. `W` is the inverse Mellin transform of `G`
(`∫_0^∞ W(t) t^{s-1} dt = G(s)` for `re s > 0`), so the theta series `θ_c(t) = ∑ c(n) W(n t)` has
Mellin transform `G(s) ∑ c(n) n^{-s}`. For a primitive non-principal character `χ` of infinity type
`sig` and `Q_χ = |d_L| N(f_χ)`, the completed L-function `Λ(s, χ) = Q_χ^{s/2} G(s) L(s, χ)` is entire
and satisfies `Λ(s, χ) = w(χ) Λ(1 - s, χ̄)` with `|w(χ)| = 1`; by Mellin inversion this reads
`√Q_χ · t · θ_χ(t) = w(χ) · θ_χ̄(1 / (Q_χ t))` (E. Hecke, *Math. Z.* **6** (1920), 11–51, §3;
J. Tate, 1950, Ch. XV; J. Neukirch, *Algebraic Number Theory*, Ch. VII, §8; cf.
`Lib.Analytic.DirichletTheta.MellinTheta` for `L = ℚ`). -/
axiom hecke_completed_theta_mellin
    (L : Type u) [Field L] [NumberField L]
    (sig : Fin (Module.finrank ℚ L) → Fin 2) :
    ∃ W : ℝ → ℝ,
      (∀ s : ℂ, 0 < s.re → mellin (fun t : ℝ ↦ (W t : ℂ)) s = heckeGammaFactor sig s) ∧
      DifferentiableOn ℂ (heckeGammaFactor sig) {z : ℂ | 0 < z.re} ∧
      (∀ z : ℂ, 0 < z.re → heckeGammaFactor sig z ≠ 0) ∧
      (∃ M_G > (0 : ℝ), ∀ z : ℂ, z.re ∈ Set.Icc (1 / 2 : ℝ) 2 → ‖heckeGammaFactor sig z‖ ≤ M_G) ∧
      Measurable W ∧
      (∀ (δ A : ℝ), 0 < δ → 0 < A →
        ∃ C_W > (0 : ℝ), ∀ u : ℝ, 0 < u →
          |W u| ≤ C_W * min (u ^ (-δ)) (u ^ (-A))) ∧
      (∀ (c : ℕ → ℂ) {ε C_c : ℝ}, 0 ≤ ε → ε ≤ 1 / 8 → 0 < C_c →
        (∀ n : ℕ, 1 ≤ n → ‖c n‖ ≤ C_c * (n : ℝ) ^ ε) →
        (∀ t : ℝ, 0 < t → Summable (fun n : ℕ+ ↦ c n * (W ((n : ℝ) * t) : ℂ))) ∧
        (∀ s : ℂ, 1 + ε < s.re →
          mellin (fun t : ℝ ↦ ∑' n : ℕ+, c n * (W ((n : ℝ) * t) : ℂ)) s =
            heckeGammaFactor sig s * LSeries c s)) ∧
      (∀ (ψ : FiniteOrderHeckeCharacter L),
        (∀ ε : ℝ, 0 < ε → ∃ C_div > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
          ‖heckeNormCoeff ψ n‖ ≤ C_div * (n : ℝ) ^ ε ∧
          ‖heckeMobiusCoeff ψ n‖ ≤ C_div * (n : ℝ) ^ ε) ∧
        (∀ s : ℂ, 2 ≤ s.re →
          LSeries (heckeNormCoeff ψ) s = ψ.LFunction s ∧
          LSeries (heckeNormCoeff ψ) s * LSeries (heckeMobiusCoeff ψ) s = 1 ∧
          (Module.finrank ℚ L ≤ 2 → ‖ψ.LFunction s‖ ≤ 4))) ∧
      ∀ (χ : FiniteOrderHeckeCharacter L),
        χ.IsPrimitive → ¬χ.IsPrincipal →
        Fintype.card (InfinitePlace L) = Module.finrank ℚ L →
        (∃ i_eq : InfinitePlace L ≃ Fin (Module.finrank ℚ L),
          χ.HasInfinityType (fun v ↦ (sig (i_eq v) : ℕ))) →
        (Module.finrank ℚ L ≤ 2 →
          ∃ D_bd > (0 : ℝ), ∀ t : ℝ, 0 < t →
            ‖∑' n : ℕ+, heckeNormCoeff χ n * (W ((n : ℝ) * t) : ℂ)‖ ≤
              D_bd * Real.exp (-t) ∧
            ‖∑' n : ℕ+, heckeNormCoeff χ.dual n * (W ((n : ℝ) * t) : ℂ)‖ ≤
              D_bd * Real.exp (-t) ∧
            ‖∑' n : ℕ+, heckeMobiusCoeff χ n * (W ((n : ℝ) * t) : ℂ)‖ ≤
              D_bd * max (t ^ (-9 / 8 : ℝ)) 1 * Real.exp (-t / 2)) ∧
        (∀ s : ℂ, 0 < s.re →
          mellin (fun t : ℝ ↦ ∑' n : ℕ+, heckeNormCoeff χ n * (W ((n : ℝ) * t) : ℂ)) s =
            heckeGammaFactor sig s * χ.LFunction s) ∧
        (let Q_χ : ℝ := ((NumberField.discr L).natAbs * χ.conductor.absNorm : ℕ)
         1 ≤ Q_χ ∧
         (Module.finrank ℚ L = 2 →
           ∃ w : ℂ, ‖w‖ = 1 ∧ ∀ t : ℝ, 0 < t →
             ((Real.sqrt Q_χ * t : ℝ) : ℂ) *
                 ∑' n : ℕ+, heckeNormCoeff χ n * (W ((n : ℝ) * t) : ℂ) =
               w * ∑' n : ℕ+, heckeNormCoeff χ.dual n * (W ((n : ℝ) * (Q_χ * t)⁻¹) : ℂ)))

/-! ### 2. Classical Takagi–Artin class field reciprocity and Artin L-function induction -/

/-- **Artin's reciprocity law** (E. Artin, *Beweis des allgemeinen Reziprozitätsgesetzes*, Abh.
Math. Sem. Univ. Hamburg **5** (1927), 353–363; J. S. Milne, *Class Field Theory*, Ch. V,
Theorem 3.5). Let `L / K` be a finite abelian extension of number fields. Then the Artin map
`I ↦ ∏ (P, L/K)^{v_P(I)}` on the ideals prime to the ramified primes admits a modulus `𝔪` (whose
finite part is divisible exactly by the ramified primes), and it maps the group of ideals prime to
`𝔪` onto `Gal(L/K)`.

Encoding: `𝔪` is the finite part of the modulus; the infinite part is taken to be all real places
(a modulus admitted with a smaller infinite part is admitted with this one). `Art P` for a prime
`P ∤ 𝔪` is its Frobenius element (`Art P • x ≡ x ^ N(P) mod Q` for every prime `Q ∣ P` of `L` and
every integer `x` of `L`); `Art` is multiplicative on the ideals prime to `𝔪`, onto, and trivial on
`(a)` for `a ≡ 1 mod 𝔪` totally positive. The integral ideals generate the group of fractional
ideals prime to `𝔪`, so this is the statement on that group. The identification of the kernel
(`P_{𝔪,1} · N_{L/K}(I_L^𝔪)`), also part of the theorem, is not stated here. -/
axiom artin_reciprocity_law
    (K : Type u) [Field K] [NumberField K] (L : Type*) [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (hab : ∀ σ τ : L ≃ₐ[K] L, σ * τ = τ * σ) :
    ∃ (𝔪 : Ideal (𝓞 K)) (Art : Ideal (𝓞 K) → (L ≃ₐ[K] L)), 𝔪 ≠ ⊥ ∧
      (∀ P : Ideal (𝓞 K), P.IsPrime → P ≠ ⊥ → IsCoprime P 𝔪 →
        Algebra.IsUnramifiedIn (𝓞 L) P) ∧
      (∀ P : Ideal (𝓞 K), P.IsPrime → P ≠ ⊥ → IsCoprime P 𝔪 →
        ∀ Q : Ideal (𝓞 L), Q.IsPrime → Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) Q = P →
          ∀ x : 𝓞 L, Art P • x - x ^ Ideal.absNorm P ∈ Q) ∧
      (∀ I J : Ideal (𝓞 K), I ≠ ⊥ → J ≠ ⊥ → IsCoprime I 𝔪 → IsCoprime J 𝔪 →
        Art (I * J) = Art I * Art J) ∧
      (∀ σ : L ≃ₐ[K] L, ∃ I : Ideal (𝓞 K), I ≠ ⊥ ∧ IsCoprime I 𝔪 ∧ Art I = σ) ∧
      (∀ a : 𝓞 K, a ≠ 0 → a - 1 ∈ 𝔪 →
        (∀ v : InfinitePlace K, v.IsReal → 0 < (v.embedding (a : K)).re) →
        Art (Ideal.span {a}) = 1)

/-- **Takagi's existence theorem: the ray class field** (T. Takagi, *Über eine Theorie des
relativ Abel'schen Zahlkörpers*, J. Coll. Sci. Imp. Univ. Tokyo **41** (1920), 1–133;
J. S. Milne, *Class Field Theory*, Ch. V, Theorem 3.6 and the remark following it: "for each modulus
`m` there is a field `L_m`, called the ray class field modulo `m`, such that the Artin map defines
an isomorphism `C_m → Gal(L_m/K)`"; `L_m` is unramified at the primes not dividing `m`). For every
modulus `𝔪 · S` of a number field `K` (`𝔪` a nonzero ideal, `S` a set of real places) there is a
finite abelian extension `L / K`, unramified at the primes not dividing `𝔪`, whose Artin map is an
isomorphism of the ray class group `I^𝔪 / P_{𝔪,1}` onto `Gal(L/K)`.

Encoding on the integral ideals prime to `𝔪` (which represent every ray class): `Art` is
multiplicative, sends a prime `P` to its Frobenius element, is onto, and `Art I = 1` exactly when
`I (b) = (a)` for some `a, b ≡ 1 mod 𝔪` positive at the places of `S`, i.e. `I ∈ P_{𝔪,1}`. -/
axiom takagi_ray_class_field
    (K : Type u) [Field K] [NumberField K] (𝔪 : Ideal (𝓞 K)) (h𝔪 : 𝔪 ≠ ⊥)
    (S : Set (InfinitePlace K)) (hS : ∀ v ∈ S, v.IsReal) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : IsGalois K L)
      (Art : Ideal (𝓞 K) → (L ≃ₐ[K] L)),
      (∀ σ τ : L ≃ₐ[K] L, σ * τ = τ * σ) ∧
      (∀ P : Ideal (𝓞 K), P.IsPrime → P ≠ ⊥ → IsCoprime P 𝔪 →
        Algebra.IsUnramifiedIn (𝓞 L) P) ∧
      (∀ P : Ideal (𝓞 K), P.IsPrime → P ≠ ⊥ → IsCoprime P 𝔪 →
        ∀ Q : Ideal (𝓞 L), Q.IsPrime → Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) Q = P →
          ∀ x : 𝓞 L, Art P • x - x ^ Ideal.absNorm P ∈ Q) ∧
      (∀ I J : Ideal (𝓞 K), I ≠ ⊥ → J ≠ ⊥ → IsCoprime I 𝔪 → IsCoprime J 𝔪 →
        Art (I * J) = Art I * Art J) ∧
      (∀ σ : L ≃ₐ[K] L, ∃ I : Ideal (𝓞 K), I ≠ ⊥ ∧ IsCoprime I 𝔪 ∧ Art I = σ) ∧
      (∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I 𝔪 →
        (Art I = 1 ↔ ∃ a b : 𝓞 K, a ≠ 0 ∧ b ≠ 0 ∧ a - 1 ∈ 𝔪 ∧ b - 1 ∈ 𝔪 ∧
          (∀ v ∈ S, 0 < (v.embedding (a : K)).re) ∧ (∀ v ∈ S, 0 < (v.embedding (b : K)).re) ∧
          I * Ideal.span {b} = Ideal.span {a}))

/-- Artin's induction theorem for L-functions and Artin reciprocity over `ℚ`, for an abelian
normal subgroup `A = Gal(F/K)` of index two in `Gal(F/ℚ)`: if the Hecke character `χ` of `K` is
attached to the character `ξ` of `A` by Artin reciprocity and `Ind_A^{Gal(F/ℚ)} ξ = ω₁ ⊕ ω₂`
(character identity `Ind ξ (g) = ξ(g) + ξ(s₀ g s₀⁻¹)` on `A`, `0` off `A`), then the characters
`ω_i` are attached to Dirichlet characters `χ_i` (trivial exactly when `ω_i` is), and
`L(s, χ) = E(s) L(s, χ₁) L(s, χ₂)`, where `E` is the ratio of the finitely many Euler factors at
which the two sides differ, holomorphic and zero-free on `re s > 0` (E. Artin, *Abh. Math. Sem. Univ.
Hamburg* **3** (1923), 89–108; **5** (1927), 353–363; **8** (1930), 292–306; J. Neukirch,
*Algebraic Number Theory*, Ch. VII, §10; J. Tate, 1950). -/
axiom artin_abelian_induction_over_Q
    {K : Type u} [Field K] [NumberField K]
    {F : Type} [Field F] [NumberField F] [IsGalois ℚ F] [Algebra K F]
    (A : Subgroup (F ≃ₐ[ℚ] F)) [A.Normal]
    (hA : ∀ g : F ≃ₐ[ℚ] F, g ∈ A ↔ ∀ k : K, g (algebraMap K F k) = algebraMap K F k)
    (s₀ : F ≃ₐ[ℚ] F) (hs₀ : s₀ ∉ A) (hcov : ∀ g : F ≃ₐ[ℚ] F, g ∈ A ∨ s₀⁻¹ * g ∈ A)
    (χ : FiniteOrderHeckeCharacter K) (ξ : A →* ℂˣ) (hχ : IsArtinHeckeCharacter A χ ξ)
    (ω₁ ω₂ : (F ≃ₐ[ℚ] F) →* ℂˣ)
    (htrace : ∀ g : F ≃ₐ[ℚ] F,
      (if hg : g ∈ A then
          ((ξ ⟨g, hg⟩ : ℂˣ) : ℂ) + ((ξ ⟨s₀ * g * s₀⁻¹, ‹A.Normal›.conj_mem g hg s₀⟩ : ℂˣ) : ℂ)
        else 0) =
        ((ω₁ g : ℂˣ) : ℂ) + ((ω₂ g : ℂˣ) : ℂ)) :
    ∃ (N_dir : ℕ) (_ : NeZero N_dir) (χ₁ χ₂ : DirichletCharacter ℂ N_dir) (E : ℂ → ℂ),
      IsArtinDirichletCharacter χ₁ ω₁ ∧ IsArtinDirichletCharacter χ₂ ω₂ ∧
      (χ₁ = 1 ↔ ω₁ = 1) ∧ (χ₂ = 1 ↔ ω₂ = 1) ∧
      (∀ s : ℂ, 0 < s.re → E s ≠ 0) ∧
      ∀ s : ℂ, 0 < s.re → (ξ ≠ 1 ∨ s ≠ 1) →
        χ.LFunction s =
          E s * DirichletCharacter.LFunction χ₁ s * DirichletCharacter.LFunction χ₂ s

/-! ### 3. Input 1.2 — Jaulent controlled real-abelian principalization -/

/-- Jaulent's controlled abelian principalization theorem for a totally real Galois number field `L`
(`math/PAPER-readable.md` Input 1.2; J.-F. Jaulent, *Capitulation abélienne des groupes de classes
de rayons*, §6, Theorem 5 and Lemma 6 / Proposition 4, pp. 7–8). -/
axiom jaulent_controlled_principalization
    (L : Type) [Field L] [NumberField L]
    (hreal : ∀ v : InfinitePlace L, v.IsReal)
    [IsGalois ℚ L]
    (S : Finset ℕ)
    (ideals : Finset (Ideal (𝓞 L)))
    (h_ne_bot : ∀ I ∈ ideals, I ≠ ⊥) :
    ∃ (M_ram : ℕ), 0 < M_ram ∧
      (∀ p ∈ S, ¬(p ∣ M_ram)) ∧
      ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : IsGalois ℚ L') (_ : Algebra L L'),
        (∀ w : InfinitePlace L', w.IsReal) ∧
        (∀ σ τ : L' ≃ₐ[L] L', σ * τ = τ * σ) ∧
        (∀ p : ℕ, p.Prime → ¬(p ∣ (NumberField.discr L).natAbs * M_ram) →
          ¬(p ∣ (NumberField.discr L').natAbs)) ∧
        (∀ p ∈ S, ∀ P : Ideal (𝓞 L), P.IsPrime → (p : 𝓞 L) ∈ P →
          ∀ Q : Ideal (𝓞 L'), Q.IsPrime → Ideal.comap (algebraMap (𝓞 L) (𝓞 L')) Q = P →
            Ideal.ramificationIdx' P Q = 1) ∧
        ∀ I ∈ ideals, ∃ α : 𝓞 L', α ≠ 0 ∧
          Ideal.map (algebraMap (𝓞 L) (𝓞 L')) I = Ideal.span {α}

/-! ### 4. Input 1.3 — Montgomery–Vaughan conditional prime-sum explicit formula -/

/-- Conditional prime-sum explicit formula for Dirichlet characters (H. L. Montgomery and R. C.
Vaughan, *Multiplicative Number Theory I*, Ch. 13, Theorem 13.7, eqs. (13.19)–(13.20), p. 425;
`math/PAPER-readable.md` Input 1.3). -/
axiom montgomery_vaughan_explicit_formula
    (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (u : ℝ), 2 ≤ u →
        ‖(∑ p ∈ (Finset.Icc 1 ⌊u⌋₊).filter Nat.Prime, χ p * (Real.log p : ℂ)) -
            (if χ = 1 then (u : ℂ) else 0)‖ ≤
          C * Real.sqrt u * (Real.log (2 * (Q : ℝ) * u)) ^ 2

/-! ### 7. Input 1.9 — Heath-Brown's quadratic large sieve -/

/-- Heath-Brown's quadratic large sieve for real Jacobi-symbol sums
(D. R. Heath-Brown, *A mean value estimate for real character sums*, Acta Arith. **72** (1995),
no. 3, 235–275, Theorem 1, p. 237; `math/PAPER-readable.md` Input 1.9, eq. (1.9)). -/
axiom heath_brown_quadratic_large_sieve
    (η : ℝ) (hη : 0 < η) :
    ∃ C_HB : ℝ, 0 < C_HB ∧
      ∀ (M N : ℕ), 1 ≤ M → 1 ≤ N → ∀ (u : ℕ → ℂ),
        (∑ m ∈ (Finset.Icc 1 M).filter (fun m ↦ Odd m ∧ Squarefree m),
          ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ Odd n ∧ Squarefree n),
              u n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2) ≤
          C_HB * ((M : ℝ) * (N : ℝ)) ^ η * ((M : ℝ) + (N : ℝ)) *
            ∑ n ∈ Finset.Icc 1 N, ‖u n‖ ^ 2

end Imported
end RealQuadraticHecke
