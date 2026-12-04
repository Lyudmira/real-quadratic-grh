import K.ClassField.Artin
import K.ClassField.QuadDecomp

/-!
# Frobenius over `ℚ` and the von Mangoldt coefficients of an Artin–Hecke character

`frobRat F p` is a Frobenius element of `Gal(F/ℚ)` at a chosen prime above `p`. For a real
quadratic `K ⊆ F` with `F / K` abelian and a Hecke character `χ` of `K` attached to a character
`ξ` of `A = Gal(F/K)` by the Artin map, `vonMangoldt_eq_trace` computes
`Λ_χ(p^e) = tr(Ind ξ)(Frob_p^e) log p` at every prime `p` unramified in `K` and prime to the modulus.
-/

noncomputable section

open NumberField
open scoped Pointwise

universe u v

namespace RealQuadraticHecke.ClassField

section frobRat

variable (F : Type v) [Field F] [NumberField F] [IsGalois ℚ F]

lemma exists_maximal_natCast_mem {p : ℕ} (hp : p.Prime) :
    ∃ Q : Ideal (𝓞 F), Q.IsMaximal ∧ (p : 𝓞 F) ∈ Q := by
  have hne : Ideal.span {(p : 𝓞 F)} ≠ ⊤ := by
    intro h
    have h1 := congrArg Ideal.absNorm h
    have hc : ((p : 𝓞 F)) = algebraMap ℤ (𝓞 F) (p : ℤ) := by simp
    rw [Ideal.absNorm_top, Ideal.absNorm_span_singleton, hc, Algebra.norm_algebraMap] at h1
    have hpos : 0 < Module.finrank ℤ (𝓞 F) := Module.finrank_pos
    have : 1 < p ^ Module.finrank ℤ (𝓞 F) := Nat.one_lt_pow hpos.ne' hp.one_lt
    simp only [Int.natAbs_pow, Int.natAbs_natCast] at h1
    omega
  obtain ⟨Q, hQm, hQ⟩ := Ideal.exists_le_maximal _ hne
  exact ⟨Q, hQm, hQ (Ideal.mem_span_singleton_self _)⟩

lemma exists_frobRat_data {p : ℕ} (hp : p.Prime) :
    ∃ g : F ≃ₐ[ℚ] F, ∃ Q : Ideal (𝓞 F), Q.IsMaximal ∧ (p : 𝓞 F) ∈ Q ∧ IsFrobAt g Q p := by
  obtain ⟨Q, hQm, hpQ⟩ := exists_maximal_natCast_mem F hp
  obtain ⟨g, hg, -⟩ := exists_isFrobAt_rat Q hp hpQ
  exact ⟨g, Q, hQm, hpQ, hg⟩

open Classical in
/-- A Frobenius element of `Gal(F/ℚ)` at a chosen prime above `p` (`1` if `p` is not prime). -/
def frobRat (p : ℕ) : F ≃ₐ[ℚ] F :=
  if hp : p.Prime then (exists_frobRat_data F hp).choose else 1

lemma frobRat_spec {p : ℕ} (hp : p.Prime) :
    ∃ Q : Ideal (𝓞 F), Q.IsMaximal ∧ (p : 𝓞 F) ∈ Q ∧ IsFrobAt (frobRat F p) Q p := by
  classical
  rw [frobRat, dif_pos hp]
  exact (exists_frobRat_data F hp).choose_spec

end frobRat

/-- A Frobenius element stabilizes its prime. -/
lemma IsFrobAt.smul_eq {G : Type*} {S : Type*} [CommRing S] [Group G] [MulSemiringAction G S]
    {g : G} {P : Ideal S} [hP : P.IsMaximal] {q : ℕ} (h : IsFrobAt g P q) (hq : q ≠ 0) :
    g • P = P := by
  have hle : P ≤ g⁻¹ • P := by
    intro x hx
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
    have : g • x = (g • x - x ^ q) + x ^ q := by ring
    rw [this]
    exact P.add_mem (h x) (P.pow_mem_of_mem hx q (Nat.pos_of_ne_zero hq))
  have hmax : (g⁻¹ • P).IsMaximal := by
    rw [Ideal.pointwise_smul_def]
    exact Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv _ S g⁻¹)
  have heq : P = g⁻¹ • P := hP.eq_of_le hmax.ne_top hle
  calc g • P = g • (g⁻¹ • P) := by rw [← heq]
    _ = P := by rw [smul_smul, mul_inv_cancel, one_smul]

section trace

variable {K : Type u} [Field K] [NumberField K] (hK : IsRealQuadraticField K)
variable {F : Type v} [Field F] [NumberField F] [IsGalois ℚ F] [Algebra K F]
  [IsScalarTower ℚ K F]

include hK in
lemma mem_fixK_iff_restrictNormal (g : F ≃ₐ[ℚ] F) :
    haveI := isGalois_of_quadratic hK
    g ∈ fixK K F ↔ g.restrictNormal K = 1 := by
  haveI := isGalois_of_quadratic hK
  constructor
  · intro hg
    ext k
    apply (algebraMap K F).injective
    rw [AlgEquiv.restrictNormal_commutes, hg k, AlgEquiv.one_apply]
  · intro hg k
    rw [← AlgEquiv.restrictNormal_commutes, hg, AlgEquiv.one_apply]

lemma algebraMap_mem_comap_iff {Q : Ideal (𝓞 F)} (x : 𝓞 K) :
    x ∈ Q.comap (algebraMap (𝓞 K) (𝓞 F)) ↔ algebraMap (𝓞 K) (𝓞 F) x ∈ Q := Iff.rfl

omit [IsGalois ℚ F] [IsScalarTower ℚ K F] in
/-- The von Mangoldt coefficient as a finite sum over the primes that can contribute. -/
lemma heckeVonMangoldt_eq_sum (χ : FiniteOrderHeckeCharacter K) {n : ℕ} (hn : 2 ≤ n)
    (s : Finset {P : Ideal (𝓞 K) // P ≠ ⊥ ∧ P.IsPrime})
    (hs : ∀ P : {P : Ideal (𝓞 K) // P ≠ ⊥ ∧ P.IsPrime},
      (∃ e ∈ Finset.Icc 1 n, P.1.absNorm ^ e = n) → P ∈ s) :
    heckeVonMangoldt χ n = ∑ P ∈ s, ∑ e ∈ (Finset.Icc 1 n).filter (fun e ↦ P.1.absNorm ^ e = n),
      (χ.coeff P.1) ^ e * (Real.log (P.1.absNorm : ℝ) : ℂ) := by
  classical
  unfold heckeVonMangoldt
  rw [if_neg (by omega)]
  refine tsum_eq_sum fun P hP ↦ ?_
  refine Finset.sum_eq_zero fun e he ↦ ?_
  exfalso
  exact hP (hs P ⟨e, (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩)

include hK in
/-- A prime whose norm divides a power of `p` contains `p`. -/
lemma natCast_mem_of_absNorm_pow_eq {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 K)} (hP : P.IsPrime)
    {e' n : ℕ} (he' : 1 ≤ e') (h : P.absNorm ^ e' = p ^ n) : (p : 𝓞 K) ∈ P := by
  have hdvd : P.absNorm ∣ p ^ n := ⟨P.absNorm ^ (e' - 1), by
    rw [← h, ← pow_succ']; congr 1; omega⟩
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hi0 : i ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hi
    exact hP.ne_top (Ideal.absNorm_eq_one_iff.mp hi)
  have hmem : ((p ^ i : ℕ) : 𝓞 K) ∈ P := by rw [← hi]; exact Ideal.absNorm_mem P
  rw [Nat.cast_pow] at hmem
  exact hP.mem_of_pow_mem i hmem

variable [IsGalois K F]

include hK in
lemma isCoprime_of_natCast_mem (D : ArtinData K F) {p : ℕ} (hp : p.Prime)
    (hpm : ¬ p ∣ Ideal.absNorm D.𝔪) {P : Ideal (𝓞 K)} [hPm : P.IsMaximal] (hpP : (p : 𝓞 K) ∈ P) :
    IsCoprime P D.𝔪 := by
  haveI := isGalois_of_quadratic hK
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra hne
  have hle : D.𝔪 ≤ P := le_sup_right.trans (hPm.eq_of_le hne le_sup_left).symm.le
  apply hpm
  have h1 : Ideal.absNorm P ∣ Ideal.absNorm D.𝔪 := Ideal.absNorm_dvd_absNorm_of_le hle
  have h2 : p ∣ Ideal.absNorm P := by
    have hmem : (((Ideal.absNorm P : ℕ) : ℤ) : 𝓞 K) ∈ P := by simpa using Ideal.absNorm_mem P
    exact_mod_cast (intCast_mem_iff hp hpP _).mp hmem
  exact h2.trans h1

lemma coe_smul_fixKEquiv (g : fixK K F) (x : 𝓞 F) :
    ((fixKEquiv K F g • x : 𝓞 F) : F) = ((g.1 • x : 𝓞 F) : F) := rfl

lemma isFrobAt_fixKEquiv {g : fixK K F} {Q : Ideal (𝓞 F)} {q : ℕ} (h : IsFrobAt g.1 Q q) :
    IsFrobAt (fixKEquiv K F g) Q q := by
  intro x
  have : fixKEquiv K F g • x = g.1 • x := RingOfIntegers.ext (coe_smul_fixKEquiv g x)
  rw [this]; exact h x

variable [Normal ℚ K]

/-- The value of an Artin–Hecke character at a prime is `ξ` of a Frobenius element. -/
lemma coeff_eq_of_isFrobAt (D : ArtinData K F) (ξ : fixK K F →* ℂˣ)
    (χ : FiniteOrderHeckeCharacter K)
    (hχ : ∀ P : Ideal (𝓞 K), P.IsPrime → P ≠ ⊥ → IsCoprime P D.𝔪 →
      χ.coeff P = ξ ((fixKEquiv K F).symm (D.Art P)))
    {Q : Ideal (𝓞 F)} [Q.IsMaximal] (hP0 : Q.comap (algebraMap (𝓞 K) (𝓞 F)) ≠ ⊥)
    (hPc : IsCoprime (Q.comap (algebraMap (𝓞 K) (𝓞 F))) D.𝔪) {g : F ≃ₐ[ℚ] F}
    (hg : g ∈ fixK K F)
    (hfr : IsFrobAt g Q (Ideal.absNorm (Q.comap (algebraMap (𝓞 K) (𝓞 F))))) :
    χ.coeff (Q.comap (algebraMap (𝓞 K) (𝓞 F))) = ξ ⟨g, hg⟩ := by
  have hprime : (Q.comap (algebraMap (𝓞 K) (𝓞 F))).IsPrime := Ideal.comap_isPrime _ Q
  rw [hχ _ hprime hP0 hPc]
  have := D.eq_art hprime hP0 hPc rfl (isFrobAt_fixKEquiv (g := ⟨g, hg⟩) hfr)
  rw [← this, MulEquiv.symm_apply_apply]

include hK in
/-- `Λ_χ(p^e) = tr(Ind ξ)(Frob_p^e) log p` at a prime `p` unramified in `K` and prime to the
modulus of the Artin map. -/
theorem vonMangoldt_eq_trace (D : ArtinData K F) {s₀ : F ≃ₐ[ℚ] F}
    (hs₀K : ∀ k : K, s₀ (algebraMap K F k) = algebraMap K F (conjK hK k))
    (hab : ∀ x y : fixK K F, x * y = y * x)
    (hcov : ∀ g : F ≃ₐ[ℚ] F, g ∈ fixK K F ∨ s₀⁻¹ * g ∈ fixK K F)
    (ξ : fixK K F →* ℂˣ) (χ : FiniteOrderHeckeCharacter K)
    (hχ : ∀ P : Ideal (𝓞 K), P.IsPrime → P ≠ ⊥ → IsCoprime P D.𝔪 →
      χ.coeff P = ξ ((fixKEquiv K F).symm (D.Art P)))
    {p : ℕ} (hp : p.Prime) (hdisc : ¬ (p : ℤ) ∣ discr K) (hpm : ¬ p ∣ Ideal.absNorm D.𝔪)
    {e : ℕ} (he : 1 ≤ e) :
    heckeVonMangoldt χ (p ^ e) =
      (if hg : frobRat F p ^ e ∈ fixK K F then
        ((ξ ⟨frobRat F p ^ e, hg⟩ : ℂˣ) : ℂ) +
          ((ξ ⟨s₀ * (frobRat F p ^ e) * s₀⁻¹, (fixK_normal K F).conj_mem _ hg s₀⟩ : ℂˣ) : ℂ)
      else 0) * (Real.log (p : ℝ) : ℂ) := by
  classical
  haveI := isGalois_of_quadratic hK
  obtain ⟨Q, hQm, hpQ, hfrob⟩ := frobRat_spec F hp
  set g := frobRat F p with hgdef
  set P₀ := Q.comap (algebraMap (𝓞 K) (𝓞 F)) with hP₀
  haveI hP₀m : P₀.IsMaximal := Ideal.IsMaximal.under (𝓞 K) Q
  have hpP₀ : (p : 𝓞 K) ∈ P₀ := by
    rw [hP₀, Ideal.mem_comap, map_natCast]; exact hpQ
  have hp0 : (p : 𝓞 K) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hP₀0 : P₀ ≠ ⊥ := fun h ↦ hp0 (by rw [h] at hpP₀; exact (Submodule.mem_bot _).mp hpP₀)
  have hn2 : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hrest : IsFrobAt (g.restrictNormal K) P₀ p := IsFrobAt.restrictNormal hfrob
  -- `s₀⁻¹` acts on `K` as `σ`
  have hs₀inv : ∀ k : K, s₀⁻¹ (algebraMap K F k) = algebraMap K F (conjK hK k) := by
    intro k
    have := hs₀K (conjK hK k)
    rw [← AlgEquiv.mul_apply, conjK_mul_self, AlgEquiv.one_apply] at this
    rw [← this]
    exact s₀.symm_apply_apply _
  -- `s₀ Q` lies over `σ P₀`
  have hcomap : (s₀ • Q).comap (algebraMap (𝓞 K) (𝓞 F)) = conjK hK • P₀ := by
    ext x
    rw [Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem,
      Ideal.mem_pointwise_smul_iff_inv_smul_mem, conjK_inv, hP₀, Ideal.mem_comap]
    have : s₀⁻¹ • algebraMap (𝓞 K) (𝓞 F) x = algebraMap (𝓞 K) (𝓞 F) (conjK hK • x) := by
      apply RingOfIntegers.ext
      exact hs₀inv (x : K)
    rw [this]
  haveI hQ'm : (s₀ • Q).IsMaximal := by
    rw [Ideal.pointwise_smul_def]
    exact Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv _ (𝓞 F) s₀)
  have hfrob' : IsFrobAt (s₀ * g * s₀⁻¹) (s₀ • Q) p := by
    have h1 : s₀ • Q = Q.comap (MulSemiringAction.toRingHom _ (𝓞 F) s₀⁻¹) := by
      ext x; rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_comap]; rfl
    rw [h1]; exact hfrob.conj s₀
  have hcopP : ∀ P : Ideal (𝓞 K), P.IsMaximal → (p : 𝓞 K) ∈ P → IsCoprime P D.𝔪 :=
    fun P hPm hpP ↦ isCoprime_of_natCast_mem hK D hp hpm hpP
  by_cases hs : conjK hK • P₀ = P₀
  · -- inert
    obtain ⟨hspan, hN, -⟩ := quad_inert hK hp hdisc hpP₀ hs
    have hg1 : g.restrictNormal K ≠ 1 := by
      intro h
      rw [h] at hrest
      have := absNorm_eq_of_isFrobAt_one hK hp hpP₀ hrest
      rw [hN] at this
      nlinarith [hp.one_lt]
    have hgK : g.restrictNormal K = conjK hK := (eq_one_or_conjK hK _).resolve_left hg1
    have hgA : g ∉ fixK K F := fun h ↦ hg1 ((mem_fixK_iff_restrictNormal hK g).mp h)
    have hg2A : g ^ 2 ∈ fixK K F := by
      rw [mem_fixK_iff_restrictNormal hK]
      show AlgEquiv.restrictNormalHom K (g ^ 2) = 1
      rw [map_pow]
      show (g.restrictNormal K) ^ 2 = 1
      rw [hgK, sq, conjK_mul_self]
    have hχP₀ : χ.coeff P₀ = ξ ⟨g ^ 2, hg2A⟩ := by
      have hfr2 := hfrob.pow 2
      rw [← hN] at hfr2
      exact coeff_eq_of_isFrobAt D ξ χ hχ hP₀0 (hcopP P₀ hP₀m hpP₀) hg2A hfr2
    have hsum := heckeVonMangoldt_eq_sum χ hn2 {⟨P₀, hP₀0, hP₀m.isPrime⟩} (fun P hP ↦ by
      obtain ⟨e', he', hNe⟩ := hP
      have hPm : P.1.IsMaximal := P.2.2.isMaximal P.2.1
      have hpP := natCast_mem_of_absNorm_pow_eq hK hp P.2.2 (Finset.mem_Icc.mp he').1 hNe
      rcases eq_or_eq_conj_of_mem hK hp hpP₀ hpP with h | h
      · exact Finset.mem_singleton.mpr (Subtype.ext h)
      · exact Finset.mem_singleton.mpr (Subtype.ext (h.trans hs)))
    rw [hsum, Finset.sum_singleton]
    dsimp only
    rw [hN]
    -- conjugation by `s₀` fixes the elements of `A` commuting with `g`
    obtain ⟨b, hb⟩ : ∃ b : fixK K F, s₀⁻¹ * g = b.1 := ⟨⟨_, (hcov g).resolve_left hgA⟩, rfl⟩
    have hs₀ : s₀ = g * b.1⁻¹ := by
      have h : g = s₀ * b.1 := by rw [← hb]; group
      rw [h]; group
    have hsconj : ∀ x : F ≃ₐ[ℚ] F, x ∈ fixK K F → g * x = x * g → s₀ * x * s₀⁻¹ = x := by
      intro x hx hgx
      have hbx : b.1⁻¹ * x = x * b.1⁻¹ :=
        congrArg Subtype.val (hab b⁻¹ ⟨x, hx⟩)
      rw [hs₀]
      calc g * b.1⁻¹ * x * (g * b.1⁻¹)⁻¹ = g * (b.1⁻¹ * x) * b.1 * g⁻¹ := by group
        _ = g * (x * b.1⁻¹) * b.1 * g⁻¹ := by rw [hbx]
        _ = g * x * g⁻¹ := by group
        _ = x := by rw [hgx]; group
    rcases Nat.even_or_odd e with ⟨m, hm⟩ | ⟨m, hm⟩
    · -- `e = 2 m`
      have hm1 : 1 ≤ m := by omega
      have hge : g ^ e = (g ^ 2) ^ m := by rw [← pow_mul, hm]; ring_nf
      have hgeA : g ^ e ∈ fixK K F := hge ▸ (fixK K F).pow_mem hg2A m
      have hfilt : (Finset.Icc 1 (p ^ e)).filter (fun e' ↦ (p ^ 2) ^ e' = p ^ e) = {m} := by
        ext e'
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
        constructor
        · rintro ⟨-, h⟩
          rw [← pow_mul] at h
          have := Nat.pow_right_injective hp.two_le h
          omega
        · rintro rfl
          refine ⟨⟨hm1, ?_⟩, by rw [← pow_mul, hm]; ring_nf⟩
          calc e' ≤ e := by omega
            _ ≤ p ^ e := (Nat.lt_pow_self hp.one_lt).le
      rw [hfilt, Finset.sum_singleton, hχP₀, dif_pos hgeA]
      have hval : ((ξ ⟨g ^ 2, hg2A⟩ : ℂˣ) : ℂ) ^ m = ((ξ ⟨g ^ e, hgeA⟩ : ℂˣ) : ℂ) := by
        rw [← Units.val_pow_eq_pow_val, ← map_pow]
        congr 2
        exact Subtype.ext (by simp [hge])
      have hconj : (⟨s₀ * g ^ e * s₀⁻¹, (fixK_normal K F).conj_mem _ hgeA s₀⟩ : fixK K F) =
          ⟨g ^ e, hgeA⟩ := Subtype.ext (hsconj _ hgeA (by rw [← pow_succ', pow_succ]))
      rw [hval, hconj, Nat.cast_pow, Real.log_pow]
      push_cast
      ring
    · -- `e` odd
      have hgeA : g ^ e ∉ fixK K F := by
        intro h
        apply hgA
        have : g = g ^ e * ((g ^ 2) ^ m)⁻¹ := by
          rw [hm, ← pow_mul, pow_succ', mul_inv_cancel_right]
        rw [this]
        exact (fixK K F).mul_mem h ((fixK K F).inv_mem ((fixK K F).pow_mem hg2A m))
      have hfilt : (Finset.Icc 1 (p ^ e)).filter (fun e' ↦ (p ^ 2) ^ e' = p ^ e) = ∅ := by
        ext e'
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ h
        rw [← pow_mul] at h
        have := Nat.pow_right_injective hp.two_le h
        omega
      rw [hfilt, Finset.sum_empty, dif_neg hgeA, zero_mul]
  · -- split
    obtain ⟨hN, -, hall⟩ := quad_split hK hp hdisc hpP₀ hs
    haveI := isMaximal_smul (conjK hK) P₀
    have hgK : g.restrictNormal K = 1 := by
      rcases eq_one_or_conjK hK (g.restrictNormal K) with h | h
      · exact h
      · exfalso
        apply hs
        have := hrest.smul_eq hp.ne_zero
        rwa [h] at this
    have hgA : g ∈ fixK K F := (mem_fixK_iff_restrictNormal hK g).mpr hgK
    have hg'A : s₀ * g * s₀⁻¹ ∈ fixK K F := (fixK_normal K F).conj_mem _ hgA s₀
    have hN' : Ideal.absNorm (conjK hK • P₀) = p := by rw [absNorm_conj, hN]
    have hχP₀ : χ.coeff P₀ = ξ ⟨g, hgA⟩ := by
      rw [← hN] at hfrob
      exact coeff_eq_of_isFrobAt D ξ χ hχ hP₀0 (hcopP P₀ hP₀m hpP₀) hgA hfrob
    have hP₁0 : conjK hK • P₀ ≠ ⊥ := by
      intro h
      have := natCast_mem_smul (conjK hK) hpP₀
      rw [h] at this
      exact hp0 ((Submodule.mem_bot _).mp this)
    have hχP₁ : χ.coeff (conjK hK • P₀) = ξ ⟨s₀ * g * s₀⁻¹, hg'A⟩ := by
      rw [← hN', ← hcomap] at hfrob'
      have h := coeff_eq_of_isFrobAt D ξ χ hχ (Q := s₀ • Q) (by rw [hcomap]; exact hP₁0)
        (by rw [hcomap]; exact hcopP _ inferInstance (natCast_mem_smul _ hpP₀)) hg'A hfrob'
      rwa [hcomap] at h
    have hne : (⟨P₀, hP₀0, hP₀m.isPrime⟩ : {P : Ideal (𝓞 K) // P ≠ ⊥ ∧ P.IsPrime}) ≠
        ⟨conjK hK • P₀, hP₁0, (isMaximal_smul (conjK hK) P₀).isPrime⟩ :=
      fun h ↦ hs (congrArg Subtype.val h).symm
    have hsum := heckeVonMangoldt_eq_sum χ hn2
      {⟨P₀, hP₀0, hP₀m.isPrime⟩, ⟨conjK hK • P₀, hP₁0, (isMaximal_smul (conjK hK) P₀).isPrime⟩}
      (fun P hP ↦ by
        obtain ⟨e', he', hNe⟩ := hP
        have hPm : P.1.IsMaximal := P.2.2.isMaximal P.2.1
        have hpP := natCast_mem_of_absNorm_pow_eq hK hp P.2.2 (Finset.mem_Icc.mp he').1 hNe
        rcases hall P.1 hPm hpP with h | h
        · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext h))
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Subtype.ext h))))
    have hfilt : (Finset.Icc 1 (p ^ e)).filter (fun e' ↦ p ^ e' = p ^ e) = {e} := by
      ext e'
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨-, h⟩; exact Nat.pow_right_injective hp.two_le h
      · rintro rfl; exact ⟨⟨he, (Nat.lt_pow_self hp.one_lt).le⟩, rfl⟩
    rw [hsum, Finset.sum_pair hne]
    dsimp only
    rw [hN, hN', hfilt, Finset.sum_singleton, Finset.sum_singleton, hχP₀, hχP₁,
      dif_pos ((fixK K F).pow_mem hgA e)]
    have h1 : ((ξ ⟨g, hgA⟩ : ℂˣ) : ℂ) ^ e = ((ξ ⟨g ^ e, (fixK K F).pow_mem hgA e⟩ : ℂˣ) : ℂ) := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow]
      congr 2
    have h2 : ((ξ ⟨s₀ * g * s₀⁻¹, hg'A⟩ : ℂˣ) : ℂ) ^ e =
        ((ξ ⟨s₀ * g ^ e * s₀⁻¹, (fixK_normal K F).conj_mem _ ((fixK K F).pow_mem hgA e) s₀⟩ :
          ℂˣ) : ℂ) := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow]
      congr 2
      exact Subtype.ext (by simp [conj_pow])
    rw [h1, h2]
    ring

end trace

end RealQuadraticHecke.ClassField
