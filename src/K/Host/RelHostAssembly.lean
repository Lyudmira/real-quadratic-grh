import K.Host.RelHostFrobH

/-!
# The host `KHost P S c A` of the level `(S, c, A)` (readable §5.3–5.6, §10.4, §12.1)

`KFixedField.host`: for the fixed field `L = M₀' K` (`KFixedField`) and an admissible set of
auxiliary primes, the host `E = L ℚ(ζ_n)`, `n = q^S rt^c A`, with every field of `KHost`
(`K/Data/RelData.lean`): the cyclotomic and `G₀`-components of `Gal(E/K) ≅ C × G₀`, the roots of
unity, the different generators `ϖ = θ_n γ₀ √-d` and `γ = θ_n γ₀` with their sizes, the half
selector `c_N`, the restriction to `M`, and the designated Frobenius `frobH` with the partners
`T_j` of readable (10.13), (10.15).
-/

noncomputable section

open NumberField IntermediateField Polynomial

namespace RealQuadraticHecke

namespace KFixedField

variable {P : KParams} (X : KFixedField P)

section Frob

variable {n : ℕ} [NeZero n]

/-- `√-d` of `E` is the image of `√-d ∈ K`. -/
lemma sE_eq : (X.sE (n := n) : X.Eint n) =
    algebraMap (QuadField P.d) (X.Eint n) (QuadField.sqrtNegD P.d) := X.inclusion_sL n

lemma sE_sq : (X.sE (n := n) : X.Eint n) ^ 2 = -(P.d : X.Eint n) := by
  apply Subtype.val_injective
  change ((X.sL : X.L) : ℂ) ^ 2 = -(P.d : ℂ)
  rw [X.coe_sL]; exact Host.sqrt_mul_I_sq _

lemma galQ_sE (g : X.Eint n ≃ₐ[ℚ] X.Eint n) :
    g (X.sE (n := n) : X.Eint n) = (X.sE (n := n) : X.Eint n) ∨
      g (X.sE (n := n) : X.Eint n) = -(X.sE (n := n) : X.Eint n) := by
  have h : (g (X.sE (n := n) : X.Eint n)) ^ 2 = (X.sE (n := n) : X.Eint n) ^ 2 := by
    rw [← map_pow, X.sE_sq, map_neg, map_natCast]
  exact sq_eq_sq_iff_eq_or_eq_neg.1 h

lemma σc_sE : X.σc n (X.sE (n := n) : X.Eint n) = -(X.sE (n := n) : X.Eint n) := by
  apply Subtype.val_injective
  rw [coe_σc]
  change starRingEnd ℂ ((X.sL : X.L) : ℂ) = -((X.sL : X.L) : ℂ)
  rw [X.coe_sL, Host.conj_sqrt_mul_I]

lemma σc_smul_star (x : 𝓞 (X.Eint n)) : X.σc n • star x = x := by
  apply RingOfIntegers.ext; apply Subtype.val_injective
  change ((X.σc n ((star x : 𝓞 (X.Eint n)) : X.Eint n) : X.Eint n) : ℂ) = _
  rw [coe_σc, coe_star_E, Complex.conj_conj]

omit [NeZero n] in
lemma pow_apply_of_apply_neg_aux {m : ℕ} [NeZero m] (g : X.Eint m ≃ₐ[ℚ] X.Eint m) {a : X.Eint m}
    (h : g a = -a) (j : ℕ) : (g ^ j) a = (-1) ^ j * a := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, AlgEquiv.mul_apply, h, map_neg, ih, pow_succ]; ring

lemma pow_apply_of_apply_neg (g : X.Eint n ≃ₐ[ℚ] X.Eint n) {a : X.Eint n} (h : g a = -a) (j : ℕ) :
    (g ^ j) a = (-1) ^ j * a := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, AlgEquiv.mul_apply, h, map_neg, ih, pow_succ]; ring

/-- A Frobenius of `E/ℚ` at a place above an inert prime moves `√-d`: otherwise it fixes `K` and the
residue field of `K` at `p` would be `𝔽_p`. -/
lemma frob_sE_ne {p : ℕ} [hp : Fact p.Prime] (hχ : chiK P.d p = -1) (w : FinPlace (X.Eint n))
    (hw : (p : 𝓞 (X.Eint n)) ∈ w.1) (F : X.Eint n ≃ₐ[ℚ] X.Eint n)
    (hF : ∀ x : 𝓞 (X.Eint n), F • x - x ^ p ∈ w.1) :
    F (X.sE (n := n) : X.Eint n) ≠ (X.sE (n := n) : X.Eint n) := by
  intro hfix
  rw [X.sE_eq] at hfix
  set Q := w.1.comap (algebraMap (𝓞 (QuadField P.d)) (𝓞 (X.Eint n))) with hQdef
  have hQp : Q.IsPrime := Ideal.comap_isPrime _ _
  have hpQ : (p : 𝓞 (QuadField P.d)) ∈ Q := by rw [hQdef, Ideal.mem_comap, map_natCast]; exact hw
  have hQ0 : Q ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hpQ
    exact (Nat.cast_ne_zero.2 hp.out.ne_zero) hpQ
  let w' : FinPlace (QuadField P.d) := ⟨Q, hQp, hQ0⟩
  have hw' : (p : 𝓞 (QuadField P.d)) ∈ w'.1 := hpQ
  have hfr : ∀ x : 𝓞 (QuadField P.d),
      Ideal.Quotient.mk w'.1 x ^ p ^ 1 = Ideal.Quotient.mk w'.1 x := by
    intro x
    rw [pow_one, ← map_pow, Ideal.Quotient.eq]
    change algebraMap (𝓞 (QuadField P.d)) (𝓞 (X.Eint n)) (x ^ p - x) ∈ w.1
    have hFx : F • algebraMap (𝓞 (QuadField P.d)) (𝓞 (X.Eint n)) x =
        algebraMap (𝓞 (QuadField P.d)) (𝓞 (X.Eint n)) x := by
      apply RingOfIntegers.ext
      exact Host.fix_quad_of_fix_sqrt F hfix (x : QuadField P.d)
    have h1 := hF (algebraMap (𝓞 (QuadField P.d)) (𝓞 (X.Eint n)) x)
    rw [hFx] at h1
    have h2 := w.1.neg_mem h1
    rw [map_sub, map_pow]
    rwa [neg_sub] at h2
  obtain ⟨f, hq, hf⟩ := w'.exists_q_eq_pow hw'
  have hf1 : f ∣ 1 := (hf 1).2 hfr
  have hq' : w'.q = p := by rw [hq, Nat.dvd_one.1 hf1, pow_one]
  exact (QuadField.q_eq_iff_legendreSym_ne_neg_one w' hw').1 hq' hχ

end Frob

section Host

variable {S c : ℕ} {aux : Finset ℕ} [NeZero (∏ q ∈ aux, q)]

local notation "nA" => P.nNew S c (∏ q ∈ aux, q)
local notation "AA" => ∏ q ∈ aux, q

lemma resM_σc : X.resM S c aux (X.σc nA) = P.cM S c AA := by
  rw [← complexConj_eq]; exact X.resM_complexConj

lemma resM_ιE (hA : P.AuxAdmissible aux) : X.resM S c aux (X.ιE (P.coprime_nNew hA)) = 1 := by
  simp only [resM, MonoidHom.prod_apply, MonoidHom.comp_apply, MonoidHom.coe_snd,
    MonoidHom.coe_fst, X.ρ_ιE, map_one, X.res_jL, Prod.mk_one_one]

omit [NeZero (∏ q ∈ aux, q)] in
lemma cM_comm (x : P.C S c AA × P.G₀) : P.cM S c AA * x = x * P.cM S c AA := by
  obtain ⟨a, b⟩ := x
  simp only [KParams.cM, Prod.mk_mul_mk, Prod.mk.injEq]
  exact ⟨mul_comm _ _, P.c₀_comm b⟩

/-- **The partners at the designated place** (readable (10.13), (10.15), (12.3)–(12.4)): for
`p ∤ N₀ A` with `χ_K(p) ≠ 1`, a place `w ∣ p` and an arithmetic Frobenius `F ∈ Gal(E/ℚ)` at `w`
(fixing `K` when `p = d`) such that for every live `j` the element `T_j = c_M F^j` of `Gal(E/K)`
satisfies `T_j(x̄) ≡ x^{p^j}` modulo `w`. -/
lemma exists_frob_data (hA : P.AuxAdmissible aux) {p : ℕ} (hp : p.Prime)
    (hχ : chiK P.d p ≠ 1) (hpN : ¬p ∣ P.N₀ * AA) :
    ∃ (w : FinPlace (X.Eint nA)) (F : X.Eint nA ≃ₐ[ℚ] X.Eint nA), (p : 𝓞 (X.Eint nA)) ∈ w.1 ∧
      (∀ x : 𝓞 (X.Eint nA), F • x - x ^ p ∈ w.1) ∧
      ∀ j : ℕ, (Odd j ∨ p = P.d) → ∃ ρ : X.Eint nA ≃ₐ[QuadField P.d] X.Eint nA,
        (∀ x : 𝓞 (X.Eint nA), ρ • star x - x ^ p ^ j ∈ w.1) ∧
        X.galEquiv hA ρ = P.cM S c AA * (X.resM S c aux F) ^ j := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨w, hw⟩ := FinPlace.exists_natCast_mem (X.Eint nA) p
  have hmax : w.1.IsMaximal := w.isMaximal
  by_cases hpd : p = P.d
  · -- `p = d`: a Frobenius over `K` and the inertia involution
    obtain ⟨σ, hσ⟩ := ClassField.exists_isFrobAt (K := QuadField P.d) (L := X.Eint nA) w.1
    -- the exponent is `N(√-d) = d`
    set Q := w.1.comap (algebraMap (𝓞 (QuadField P.d)) (𝓞 (X.Eint nA))) with hQdef
    have hQp : Q.IsPrime := Ideal.comap_isPrime _ _
    have hpQ : (p : 𝓞 (QuadField P.d)) ∈ Q := by rw [hQdef, Ideal.mem_comap, map_natCast]; exact hw
    have hQ0 : Q ≠ ⊥ := by
      intro h
      rw [h, Ideal.mem_bot] at hpQ
      exact (Nat.cast_ne_zero.2 hp.ne_zero) hpQ
    let w' : FinPlace (QuadField P.d) := ⟨Q, hQp, hQ0⟩
    have hχ0 : chiK P.d p ≠ -1 := by
      rcases chiK_cases P.d p with h | h
      · rw [h.2]; decide
      · exact absurd hpd h.1
    have hq : w'.q = p := (QuadField.q_eq_iff_legendreSym_ne_neg_one w' hpQ).2 hχ0
    have hnorm : Ideal.absNorm Q = p := hq
    rw [hnorm] at hσ
    set F : X.Eint nA ≃ₐ[ℚ] X.Eint nA := σ.restrictScalars ℚ with hFdef
    have hFsm : ∀ x : 𝓞 (X.Eint nA), F • x = σ • x := fun x ↦ RingOfIntegers.ext rfl
    have hF : ∀ x : 𝓞 (X.Eint nA), F • x - x ^ p ∈ w.1 := fun x ↦ by rw [hFsm]; exact hσ x
    refine ⟨w, F, hw, hF, fun j _ ↦ ?_⟩
    have hn := P.coprime_nNew hA (S := S) (c := c)
    have hFs : F (X.sE (n := nA) : X.Eint nA) = (X.sE (n := nA) : X.Eint nA) := by
      rw [X.sE_eq, hFdef, AlgEquiv.restrictScalars_apply, AlgEquiv.commutes]
    have hFjs' : ∀ m : ℕ, (F ^ m) (X.sE (n := nA) : X.Eint nA) = (X.sE (n := nA) : X.Eint nA) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [pow_succ, AlgEquiv.mul_apply, hFs, ih]
    have hFjs := hFjs' j
    set ρ₀ := X.ιE hn * F ^ j * X.σc nA with hρ₀
    have hρs : ρ₀ (algebraMap (QuadField P.d) (X.Eint nA) (QuadField.sqrtNegD P.d)) =
        algebraMap (QuadField P.d) (X.Eint nA) (QuadField.sqrtNegD P.d) := by
      rw [← X.sE_eq, hρ₀, AlgEquiv.mul_apply, AlgEquiv.mul_apply, X.σc_sE, map_neg, map_neg,
        hFjs, X.ιE_sE, neg_neg]
    refine ⟨Host.toGalK ρ₀ hρs, fun x ↦ ?_, ?_⟩
    · have hsm : Host.toGalK ρ₀ hρs • star x = X.ιE hn • (F ^ j • x) := by
        apply RingOfIntegers.ext
        change ρ₀ ((star x : 𝓞 (X.Eint nA)) : X.Eint nA) = _
        rw [hρ₀, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
        have h := congrArg (fun y : 𝓞 (X.Eint nA) ↦ (y : X.Eint nA)) (X.σc_smul_star (n := nA) x)
        change (X.σc nA) ((star x : 𝓞 (X.Eint nA)) : X.Eint nA) = (x : X.Eint nA) at h
        rw [h]
        rfl
      rw [hsm]
      have h1 := X.ιE_inertia hn w.1 (by rw [← hpd]; exact hw) (F ^ j • x)
      have h2 := (ClassField.IsFrobAt.pow hF j) x
      have : X.ιE hn • (F ^ j • x) - x ^ p ^ j =
          (X.ιE hn • (F ^ j • x) - F ^ j • x) + (F ^ j • x - x ^ p ^ j) := by ring
      rw [this]
      exact w.1.add_mem h1 h2
    · rw [galEquiv_apply, Host.toGalK_restrictScalars, hρ₀, map_mul, map_mul, map_pow,
        X.resM_ιE hA, X.resM_σc, one_mul, ← cM_comm]
  · -- `p` inert: a Frobenius over `ℚ` and complex conjugation
    have hχ' : chiK P.d p = -1 := by
      rcases chiK_cases P.d p with h | h
      · exact absurd h.1 hpd
      · exact h.2.resolve_left hχ
    obtain ⟨F, hF, -⟩ := ClassField.exists_isFrobAt_rat w.1 hp hw
    refine ⟨w, F, hw, hF, fun j hj ↦ ?_⟩
    have hj' : Odd j := hj.resolve_right hpd
    have hFs : F (X.sE (n := nA) : X.Eint nA) = -(X.sE (n := nA) : X.Eint nA) :=
      (X.galQ_sE F).resolve_left (X.frob_sE_ne hχ' w hw F hF)
    set ρ₀ := F ^ j * X.σc nA with hρ₀
    have hρs : ρ₀ (algebraMap (QuadField P.d) (X.Eint nA) (QuadField.sqrtNegD P.d)) =
        algebraMap (QuadField P.d) (X.Eint nA) (QuadField.sqrtNegD P.d) := by
      rw [← X.sE_eq, hρ₀, AlgEquiv.mul_apply, X.σc_sE, map_neg,
        X.pow_apply_of_apply_neg F hFs, hj'.neg_one_pow]
      ring
    refine ⟨Host.toGalK ρ₀ hρs, fun x ↦ ?_, ?_⟩
    · have hsm : Host.toGalK ρ₀ hρs • star x = F ^ j • x := by
        apply RingOfIntegers.ext
        change ρ₀ ((star x : 𝓞 (X.Eint nA)) : X.Eint nA) = _
        rw [hρ₀, AlgEquiv.mul_apply]
        have h := congrArg (fun y : 𝓞 (X.Eint nA) ↦ (y : X.Eint nA)) (X.σc_smul_star (n := nA) x)
        change (X.σc nA) ((star x : 𝓞 (X.Eint nA)) : X.Eint nA) = (x : X.Eint nA) at h
        rw [h]
        rfl
      rw [hsm]
      exact (ClassField.IsFrobAt.pow hF j) x
    · rw [galEquiv_apply, Host.toGalK_restrictScalars, hρ₀, map_mul, map_pow, X.resM_σc,
        ← cM_comm]

/-! ### Sizes of `ϖ` and of the root discriminant (readable (5.18), (5.20)) -/

omit [NeZero (∏ q ∈ aux, q)] in
lemma nA_le_Ns : (nA : ℝ) ≤ P.Ns S c AA := by
  rw [P.Ns_eq, Nat.cast_mul]
  have h1 : (1 : ℝ) ≤ P.Npr := by exact_mod_cast P.Npr_pos
  have h2 : (0 : ℝ) ≤ nA := Nat.cast_nonneg _
  nlinarith

lemma norm_γ₀_le (g : X.Eint nA ≃ₐ[ℚ] X.Eint nA) :
    ‖(((X.ρ nA g).1 (X.γ₀ : X.L) : X.L) : ℂ)‖ * √(P.d : ℝ) ≤ P.Crd :=
  X.γ₀_le (((X.L).val : X.L →+* ℂ).comp ((X.ρ nA g).1 : X.L →+* X.L))

lemma le_norm_γ₀ (g : X.Eint nA ≃ₐ[ℚ] X.Eint nA) :
    2 ≤ P.Crd * (‖(((X.ρ nA g).1 (X.γ₀ : X.L) : X.L) : ℂ)‖ * √(P.d : ℝ)) :=
  X.le_γ₀ (((X.L).val : X.L →+* ℂ).comp ((X.ρ nA g).1 : X.L →+* X.L))

/-- `|ϖ|_v ≤ C_rd N²` (field `KHost.varpi_le`). -/
lemma varpi_le' (v : InfinitePlace (X.Eint nA)) :
    v ((X.ϖE (n := nA) : 𝓞 (X.Eint nA)) : X.Eint nA) ≤ P.Crd * (P.Ns S c AA : ℝ) ^ 2 := by
  obtain ⟨g, hg⟩ := Host.exists_galQ_of_embedding (X.Eint nA) v.embedding
  rw [← v.norm_embedding_eq, hg, X.norm_galQ_ϖE]
  obtain ⟨-, hθ⟩ := X.norm_galQ_θE g
  have hγ := X.norm_γ₀_le g
  have hn := nA_le_Ns (P := P) (S := S) (c := c) (aux := aux)
  have hCrd : (0 : ℝ) ≤ P.Crd := le_trans zero_le_one P.one_le_Crd
  calc ‖((g (X.θE (n := nA) : X.Eint nA) : X.Eint nA) : ℂ)‖ *
        (‖(((X.ρ nA g).1 (X.γ₀ : X.L) : X.L) : ℂ)‖ * √(P.d : ℝ)) ≤ (nA : ℝ) ^ 2 * P.Crd :=
        mul_le_mul hθ hγ (by positivity) (by positivity)
    _ ≤ (P.Ns S c AA : ℝ) ^ 2 * P.Crd := by gcongr
    _ = P.Crd * (P.Ns S c AA : ℝ) ^ 2 := mul_comm _ _

/-- `q^S ≤ C_rd |ϖ|_v` (field `KHost.le_varpi`). -/
lemma le_varpi' (v : InfinitePlace (X.Eint nA)) :
    (P.q : ℝ) ^ S ≤ P.Crd * v ((X.ϖE (n := nA) : 𝓞 (X.Eint nA)) : X.Eint nA) := by
  obtain ⟨g, hg⟩ := Host.exists_galQ_of_embedding (X.Eint nA) v.embedding
  rw [← v.norm_embedding_eq, hg, X.norm_galQ_ϖE]
  obtain ⟨hθ, -⟩ := X.norm_galQ_θE g
  have hγ := X.le_norm_γ₀ g
  have hqS : P.q ^ S * 2 ^ (nA).primeFactors.card ≤ 2 * nA :=
    Host.pow_mul_two_pow_card_le P.q_prime (NeZero.ne _) (P.q_pow_dvd_nNew S c AA)
  have hqS' : (P.q : ℝ) ^ S ≤ 2 * ((nA : ℝ) / 2 ^ (nA).primeFactors.card) := by
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    exact_mod_cast hqS
  set θ := ‖((g (X.θE (n := nA) : X.Eint nA) : X.Eint nA) : ℂ)‖
  set γ := ‖(((X.ρ nA g).1 (X.γ₀ : X.L) : X.L) : ℂ)‖ * √(P.d : ℝ)
  have hθ0 : 0 ≤ (nA : ℝ) / 2 ^ (nA).primeFactors.card := by positivity
  calc (P.q : ℝ) ^ S ≤ 2 * ((nA : ℝ) / 2 ^ (nA).primeFactors.card) := hqS'
    _ ≤ (P.Crd * γ) * θ := by nlinarith
    _ = P.Crd * (θ * γ) := by ring

/-- `rd(E) = rd(L) rd(ℚ(ζ_n)) ≤ C_rd N_pr n` (readable (5.20)). -/
lemma rootDiscr_Eint_le (hA : P.AuxAdmissible aux) :
    rootDiscr (X.Eint nA) ≤ P.Crd * P.Ns S c AA := by
  have hn := P.coprime_nNew hA (S := S) (c := c)
  have hdisc := Host.natAbs_discr_sup (X.isCoprime_discr hn)
  have hdeg := X.finrank_Eint hn
  set l := Module.finrank ℚ X.L with hl
  set m := (nA).totient with hm
  have hl0 : 0 < l := Module.finrank_pos
  have hm0 : 0 < m := Nat.totient_pos.2 (NeZero.pos _)
  set a := (discr (Host.cycloC nA)).natAbs with ha
  set b := (discr X.L).natAbs with hb
  have hBm : Module.finrank ℚ (Host.cycloC nA) = m := Host.finrank_cycloC _
  rw [hBm] at hdisc
  have ha0 : (0 : ℝ) < a := by
    have := discr_ne_zero (Host.cycloC nA); positivity
  have hb0 : (0 : ℝ) < b := by
    have := discr_ne_zero X.L; positivity
  -- `rd(ℚ(ζ_n)) ≤ n`
  have haB : (a : ℝ) ^ (m : ℝ)⁻¹ ≤ nA := by
    have hdvd := Host.natAbs_discr_cycloC_dvd nA
    have hle : (a : ℝ) ≤ (nA : ℝ) ^ m := by
      exact_mod_cast Nat.le_of_dvd (pow_pos (NeZero.pos _) _) hdvd
    calc (a : ℝ) ^ (m : ℝ)⁻¹ ≤ ((nA : ℝ) ^ m) ^ (m : ℝ)⁻¹ :=
          Real.rpow_le_rpow ha0.le hle (by positivity)
      _ = nA := Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) hm0.ne'
  -- `rd(L) ≤ C_rd N_pr`
  have hbL : (b : ℝ) ^ (l : ℝ)⁻¹ ≤ P.Crd * P.Npr := by
    have h := X.rootDiscr_le
    rw [rootDiscr_def] at h
    rwa [hb, Nat.cast_natAbs]
  rw [rootDiscr_def, hdeg, ← Nat.cast_natAbs, hdisc]
  have e : ((a ^ l * b ^ m : ℕ) : ℝ) ^ ((l * m : ℕ) : ℝ)⁻¹ =
      (a : ℝ) ^ (m : ℝ)⁻¹ * (b : ℝ) ^ (l : ℝ)⁻¹ := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul ha0.le, ← Real.rpow_natCast (b : ℝ),
      ← Real.rpow_mul hb0.le, Nat.cast_mul]
    congr 2
    · field_simp
    · field_simp
  rw [e, P.Ns_eq, Nat.cast_mul]
  have hCrd : (0 : ℝ) ≤ P.Crd := le_trans zero_le_one P.one_le_Crd
  calc (a : ℝ) ^ (m : ℝ)⁻¹ * (b : ℝ) ^ (l : ℝ)⁻¹ ≤ nA * (P.Crd * P.Npr) :=
        mul_le_mul haB hbL (by positivity) (Nat.cast_nonneg _)
    _ = P.Crd * (P.Npr * nA) := by ring

lemma nA_odd (hA : P.AuxAdmissible aux) : ∀ p ∈ (nA).primeFactors, p ≠ 2 := by
  intro p hp h2
  subst h2
  have h2n : 2 ∣ nA := Nat.dvd_of_mem_primeFactors hp
  unfold KParams.nNew at h2n
  rcases (Nat.Prime.dvd_mul Nat.prime_two).1 h2n with h | h
  · rcases (Nat.Prime.dvd_mul Nat.prime_two).1 h with h' | h'
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two P.q_prime).1
        (Nat.prime_two.dvd_of_dvd_pow h')
      have hq := P.q_odd; rw [← this] at hq; exact (Nat.not_even_iff_odd.2 hq) even_two
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two P.rt_prime).1
        (Nat.prime_two.dvd_of_dvd_pow h')
      have hq := P.rt_odd; rw [← this] at hq; exact (Nat.not_even_iff_odd.2 hq) even_two
  · obtain ⟨q, hq, h2q⟩ := (Prime.dvd_finset_prod_iff Nat.prime_two.prime _).1 h
    obtain ⟨hqp, hq1⟩ := hA q hq
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hqp).1 h2q
    have h2 : 2 ∣ P.N₀ * P.d := dvd_mul_of_dvd_left ((by norm_num : 2 ∣ 18480).trans P.dvd_N₀) _
    have := hq1.of_dvd h2
    rw [← ‹2 = q›] at this
    exact absurd this (by decide)

end Host

end KFixedField

end RealQuadraticHecke
