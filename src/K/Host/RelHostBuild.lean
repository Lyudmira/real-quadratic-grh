import K.Host.RelHostDiff
import K.Host.RelHostFrob
import K.Host.RelHostTorsion
import K.Host.RelHalf

/-!
# The host of level `(S, c, A)` built from the fixed field (readable §5.3–5.6)

For the fixed field `L = M₀' K` (`KFixedField`) and an admissible set of auxiliary primes, the
host `E = L ℚ(ζ_n)`, `n = q^S rt^c A`, carries the data of `KHost` (`K/Data/RelData.lean`):
* the roots of unity are the powers of `ζ_N` (`KFixedField.exists_pow_eq'`, readable (5.14));
* an automorphism with trivial `G₀`-component fixes `ζ_{N_pr} = ζ_N^{N/N_pr} ∈ L`
  (`KFixedField.galEquiv_snd`);
* `θ_n ∣ n` and `γ = θ_n γ₀ ∣ n M₀` (`KFixedField.γE_dvd`, readable (5.15), (5.17));
* the size of the different generator `ϖ = θ_n γ₀ √-d` at every place (`KFixedField.varpi_bounds`,
  readable (5.18)) and of the root discriminant `rd(E) = rd(L) rd(ℚ(ζ_n)) ≤ C_rd N`
  (`KFixedField.rootDiscr_Eint_le`, readable (5.20)).
-/

noncomputable section

open NumberField IntermediateField Polynomial

namespace RealQuadraticHecke

namespace Host

lemma prod_one_sub_zetaC_ne_zero (n : ℕ) : ∏ p ∈ n.primeFactors, (1 - zetaC p) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  have : NeZero p := ⟨hp'.ne_zero⟩
  exact sub_ne_zero.2 (Ne.symm ((isPrimitiveRoot_zetaC p).ne_one hp'.one_lt))

lemma gC_mul_prod (n : ℕ) : gC n * ∏ p ∈ n.primeFactors, (1 - zetaC p) = n := by
  unfold gC
  exact div_mul_cancel₀ _ (prod_one_sub_zetaC_ne_zero n)

lemma isIntegral_prod_one_sub_zetaC (n : ℕ) :
    IsIntegral ℤ (∏ p ∈ n.primeFactors, (1 - zetaC p)) := by
  refine (integralClosure ℤ ℂ).prod_mem fun p hp ↦ ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  have : NeZero p := ⟨hp'.ne_zero⟩
  exact isIntegral_one.sub ((isPrimitiveRoot_zetaC p).isIntegral hp'.pos)

/-- Every complex embedding of a subfield of `ℂ` normal over `ℚ` is an automorphism followed by
the inclusion. -/
lemma exists_galQ_of_embedding (F : IntermediateField ℚ ℂ) [Normal ℚ F] (φ : F →+* ℂ) :
    ∃ g : F ≃ₐ[ℚ] F, ∀ x : F, φ x = ((g x : F) : ℂ) := by
  refine ⟨Normal.algHomEquivAut ℚ ℂ F φ.toRatAlgHom, fun x ↦ ?_⟩
  have h := (Normal.algHomEquivAut ℚ ℂ F).symm_apply_apply φ.toRatAlgHom
  have hx := congrArg (fun f : F →ₐ[ℚ] ℂ ↦ f x) h
  simp only [Normal.algHomEquivAut_symm_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    IsScalarTower.coe_toAlgHom', RingHom.toRatAlgHom_apply] at hx
  rw [← hx]
  rfl

/-- `n / 2^{ω(n)} ≥ q^S / 2` when `q^S ∣ n`. -/
lemma pow_mul_two_pow_card_le {q S n : ℕ} (hq : q.Prime) (hn : n ≠ 0) (h : q ^ S ∣ n) :
    q ^ S * 2 ^ n.primeFactors.card ≤ 2 * n := by
  obtain ⟨m, rfl⟩ := h
  have hm : m ≠ 0 := by rintro rfl; simp at hn
  have hsub : (q ^ S * m).primeFactors ⊆ insert q m.primeFactors := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    rcases (Nat.Prime.dvd_mul hp.1).1 hp.2.1 with h1 | h1
    · rw [Finset.mem_insert]; left
      exact (Nat.prime_dvd_prime_iff_eq hp.1 hq).1 (hp.1.dvd_of_dvd_pow h1)
    · exact Finset.mem_insert_of_mem (Nat.mem_primeFactors.2 ⟨hp.1, h1, hm⟩)
  have hcard : (q ^ S * m).primeFactors.card ≤ m.primeFactors.card + 1 :=
    (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have h2 : 2 ^ m.primeFactors.card ≤ m := two_pow_card_primeFactors_le m hm
  calc q ^ S * 2 ^ (q ^ S * m).primeFactors.card ≤ q ^ S * 2 ^ (m.primeFactors.card + 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hcard)
    _ = 2 * (q ^ S * 2 ^ m.primeFactors.card) := by ring
    _ ≤ 2 * (q ^ S * m) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)

end Host

namespace KFixedField

variable {P : KParams} (X : KFixedField P)

section Level

variable {n : ℕ} [NeZero n]

/-- `∏_{p ∣ n} (1 − ζ_p)` as an integer of `E_n`. -/
def prodE (n : ℕ) [NeZero n] : 𝓞 (X.Eint n) :=
  Host.intOf (∏ p ∈ n.primeFactors, (1 - Host.zetaC p))
    (prod_mem fun _ hp ↦ sub_mem (one_mem _) (X.cyclo_le n (Host.zetaC_prime_mem hp)))
    (Host.isIntegral_prod_one_sub_zetaC n)

lemma coe_prodE : ((X.prodE n : X.Eint n) : ℂ) = ∏ p ∈ n.primeFactors, (1 - Host.zetaC p) :=
  Host.coe_intOf _ _ _

lemma val_ext {x y : 𝓞 (X.Eint n)} (h : ((x : X.Eint n) : ℂ) = ((y : X.Eint n) : ℂ)) : x = y :=
  RingOfIntegers.ext (Subtype.val_injective h)

/-- `θ_n ∣ n` (readable (5.15): `n / g_n = ∏ (1 − ζ_p)` is integral). -/
lemma θE_dvd : X.θE (n := n) ∣ (n : 𝓞 (X.Eint n)) := by
  have hδ : Host.intIncl (X.cyclo_le n) (δB n) * X.prodE n = (n : 𝓞 (X.Eint n)) := by
    apply X.val_ext
    rw [X.coe_eq_valE, X.coe_eq_valE, map_mul, map_natCast, ← X.coe_eq_valE, ← X.coe_eq_valE,
      Host.coe_intIncl, coe_δB, X.coe_prodE, Host.gC_mul_prod]
  refine ⟨(((X.isUnit_uE (n := n)).unit⁻¹ : (𝓞 (X.Eint n))ˣ) : 𝓞 (X.Eint n)) * X.prodE n, ?_⟩
  rw [θE, ← hδ]
  have hu : X.uE (n := n) * (((X.isUnit_uE (n := n)).unit⁻¹ : (𝓞 (X.Eint n))ˣ) :
      𝓞 (X.Eint n)) = 1 := (X.isUnit_uE (n := n)).mul_val_inv
  linear_combination -(Host.intIncl (X.cyclo_le n) (δB n) * X.prodE n) * hu

/-- `γ = θ_n γ₀ ∣ n M₀`. -/
lemma γE_dvd : X.γE (n := n) ∣ ((n * X.M₀ : ℕ) : 𝓞 (X.Eint n)) := by
  rw [Nat.cast_mul]
  have h2 : X.γ₀E (n := n) ∣ (X.M₀ : 𝓞 (X.Eint n)) := by
    have := map_dvd (Host.intIncl (X.L_le n)) X.γ₀_dvd_M₀
    rwa [map_natCast] at this
  exact mul_dvd_mul X.θE_dvd h2

/-! ### Sizes (readable (5.18), (5.20)) -/

lemma coe_ζB_pow_div {p : ℕ} (hp : p ∈ n.primeFactors) :
    ((ζB n : Host.cycloC n) : ℂ) ^ (n / p) = Host.zetaC p := by
  have : NeZero p := ⟨(Nat.prime_of_mem_primeFactors hp).ne_zero⟩
  have : NeZero (n / p) := ⟨by
    have := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) (Nat.dvd_of_mem_primeFactors hp))
      (Nat.prime_of_mem_primeFactors hp).pos
    omega⟩
  change Host.zetaC n ^ (n / p) = Host.zetaC p
  have h := Host.zetaC_mul_pow (n / p) p
  rwa [Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp)] at h

/-- `g_n ∏_{p ∣ n} (1 − ζ_p) = n` in `ℚ(ζ_n)`. -/
lemma δB_mul_prod : ((δB n : Host.cycloC n) : Host.cycloC n) *
    ∏ p ∈ n.primeFactors, (1 - ζB n ^ (n / p)) = n := by
  apply Subtype.val_injective
  push_cast
  rw [coe_δB, ← Host.gC_mul_prod n]
  congr 1
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  rw [coe_ζB_pow_div hp]

/-- For `g ∈ Gal(E/ℚ)`, `n / 2^{ω(n)} ≤ ‖g θ_n‖ ≤ n²` (readable (5.18)). -/
lemma norm_galQ_θE (g : X.Eint n ≃ₐ[ℚ] X.Eint n) :
    (n : ℝ) / 2 ^ n.primeFactors.card ≤ ‖((g (X.θE (n := n) : X.Eint n) : X.Eint n) : ℂ)‖ ∧
      ‖((g (X.θE (n := n) : X.Eint n) : X.Eint n) : ℂ)‖ ≤ (n : ℝ) ^ 2 := by
  set gB := (X.ρ n g).2 with hgB
  -- `g u` is a root of unity
  have hu : ‖((g (X.uE (n := n) : X.Eint n) : X.Eint n) : ℂ)‖ = 1 := by
    have h1 : (((g (X.uE (n := n) : X.Eint n) : X.Eint n) : ℂ)) ^ (4 * n) = 1 := by
      have : (X.uE (n := n) : X.Eint n) ^ (4 * n) = 1 := by
        apply Subtype.val_injective
        rw [IntermediateField.coe_pow, X.coe_uE, Host.uC_pow, IntermediateField.coe_one]
      rw [← IntermediateField.coe_pow, ← map_pow, this, map_one, IntermediateField.coe_one]
    have h2 := congrArg (‖·‖) h1
    simp only [norm_pow, norm_one] at h2
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by have := NeZero.pos n; omega)).1 h2
  -- `g δ = gB δ`
  have hδ : ((g (Host.intIncl (X.cyclo_le n) (δB n) : X.Eint n) : X.Eint n) : ℂ) =
      ((gB (δB n : Host.cycloC n) : Host.cycloC n) : ℂ) := (X.ρ_snd_apply n g _).symm
  have hθ : ((g (X.θE (n := n) : X.Eint n) : X.Eint n) : ℂ) =
      ((g (X.uE (n := n) : X.Eint n) : X.Eint n) : ℂ) *
        ((gB (δB n : Host.cycloC n) : Host.cycloC n) : ℂ) := by
    rw [← hδ, θE]
    have e : ((X.uE (n := n) * Host.intIncl (X.cyclo_le n) (δB n) : 𝓞 (X.Eint n)) : X.Eint n) =
        (X.uE (n := n) : X.Eint n) * (Host.intIncl (X.cyclo_le n) (δB n) : X.Eint n) := rfl
    rw [e, map_mul, IntermediateField.coe_mul]
  -- the relation `gB(δ) ∏ (1 − gB(ζ)^{n/p}) = n`
  set ω : ℂ := ((gB (ζB n) : Host.cycloC n) : ℂ) with hω
  have hωprim : IsPrimitiveRoot ω n :=
    IsPrimitiveRoot.coe_submonoidClass_iff.2
      ((isPrimitiveRoot_ζB n).map_of_injective gB.injective)
  have hrel : ((gB (δB n : Host.cycloC n) : Host.cycloC n) : ℂ) *
      ∏ p ∈ n.primeFactors, (1 - ω ^ (n / p)) = n * 1 := by
    have h := congrArg (fun x : Host.cycloC n ↦ ((gB x : Host.cycloC n) : ℂ)) (δB_mul_prod (n := n))
    simp only [map_mul, map_prod, map_sub, map_one, map_pow, map_natCast] at h
    push_cast at h
    rw [mul_one]
    exact h
  have hprim : ∀ p ∈ n.primeFactors, IsPrimitiveRoot (ω ^ (n / p)) p := fun p hp ↦
    hωprim.pow (NeZero.pos n) (Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp)).symm
  have hb := Host.norm_bounds_of_mul_prod (NeZero.ne n) (u := 1) norm_one hprim hrel
  rw [hθ, norm_mul, hu, one_mul]
  exact hb

/-- `‖g ϖ‖ = ‖g θ_n‖ ‖gL γ₀‖ √d` for `g ∈ Gal(E/ℚ)`, `gL` its restriction to `L`. -/
lemma norm_galQ_ϖE (g : X.Eint n ≃ₐ[ℚ] X.Eint n) :
    ‖((g (X.ϖE (n := n) : X.Eint n) : X.Eint n) : ℂ)‖ =
      ‖((g (X.θE (n := n) : X.Eint n) : X.Eint n) : ℂ)‖ *
        (‖(((X.ρ n g).1 (X.γ₀ : X.L) : X.L) : ℂ)‖ * √(P.d : ℝ)) := by
  have hγ : ((g (X.γ₀E (n := n) : X.Eint n) : X.Eint n) : ℂ) =
      (((X.ρ n g).1 (X.γ₀ : X.L) : X.L) : ℂ) := (X.ρ_fst_apply n g _).symm
  have hs : ‖((g (X.sE (n := n) : X.Eint n) : X.Eint n) : ℂ)‖ = √(P.d : ℝ) := by
    have h1 : ((g (X.sE (n := n) : X.Eint n) : X.Eint n) : ℂ) =
        (((X.ρ n g).1 (X.sL : X.L) : X.L) : ℂ) := (X.ρ_fst_apply n g _).symm
    have hsq : ‖(((X.sL : X.L) : X.L) : ℂ)‖ = √(P.d : ℝ) := by
      rw [X.coe_sL, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [h1]
    rcases X.apply_sL (X.ρ n g).1 with h | h
    · rw [h, hsq]
    · rw [h, IntermediateField.coe_neg, norm_neg, hsq]
  have : (X.ϖE (n := n) : X.Eint n) = (X.θE (n := n) : X.Eint n) * (X.γ₀E (n := n) : X.Eint n) *
      (X.sE (n := n) : X.Eint n) := by
    rw [ϖE]; push_cast; rfl
  rw [this, map_mul, map_mul, IntermediateField.coe_mul, IntermediateField.coe_mul, norm_mul,
    norm_mul, hγ, hs, mul_assoc]

end Level

section Build

variable {S c : ℕ} {aux : Finset ℕ} [NeZero (∏ q ∈ aux, q)]

local notation "nA" => P.nNew S c (∏ q ∈ aux, q)
local notation "AA" => ∏ q ∈ aux, q

omit [NeZero (∏ q ∈ aux, q)] in
lemma Ns_div_Npr : P.Ns S c AA / P.Npr = nA := by
  rw [P.Ns_eq]; exact Nat.mul_div_cancel_left _ P.Npr_pos

/-- `ζ_N^{n} = ζ_{N_pr} ∈ L`. -/
lemma ζN_pow_nA (hA : P.AuxAdmissible aux) :
    X.ζN hA ^ nA = inclusion (X.L_le nA) ⟨Host.zetaC P.Npr, X.zeta_mem⟩ := by
  apply Subtype.val_injective
  change Host.zetaC (P.Ns S c AA) ^ nA = Host.zetaC P.Npr
  rw [P.Ns_eq, mul_comm]
  exact Host.zetaC_mul_pow _ _

/-- An automorphism of `E/K` with trivial `G₀`-component fixes `ζ_{N_pr}` (field
`KHost.galEquiv_snd`). -/
lemma galEquiv_snd (hA : P.AuxAdmissible aux) (g : X.Eint nA ≃ₐ[QuadField P.d] X.Eint nA)
    (hg : (X.galEquiv hA g).2 = 1) :
    g (X.ζN hA ^ (P.Ns S c AA / P.Npr)) = X.ζN hA ^ (P.Ns S c AA / P.Npr) := by
  rw [Ns_div_Npr, X.ζN_pow_nA hA]
  have h1 : (X.ρ nA (g.restrictScalars ℚ)).1 = 1 :=
    X.res_injOn _ hg (X.ρ_fst_sL nA g)
  apply Subtype.val_injective
  rw [← AlgEquiv.restrictScalars_apply ℚ g, ← X.ρ_fst_apply nA, h1]
  rfl

/-- Every root of unity of `E` is a power of `ζ_N` (readable (5.14)). -/
lemma exists_pow_eq' (hA : P.AuxAdmissible aux) (y : X.Eint nA) (hy : IsOfFinOrder y) :
    ∃ k < P.Ns S c AA, X.ζN hA ^ k = y := by
  have h1 : y ^ P.Ns S c AA = 1 := by
    rw [P.Ns_eq]; exact X.pow_eq_one_of_isOfFinOrder (P.coprime_nNew hA) hy
  exact (X.isPrimitiveRoot_ζN hA).eq_pow_of_pow_eq_one h1

omit [NeZero (∏ q ∈ aux, q)] in
lemma Ns_coprime_d (hA : P.AuxAdmissible aux) : (P.Ns S c AA).Coprime P.d := by
  rw [P.Ns_eq]
  exact Nat.Coprime.mul_left (Nat.Coprime.coprime_dvd_left P.Npr_dvd_N₀ P.coprime_N₀_d)
    (Nat.Coprime.coprime_dvd_right (dvd_mul_left _ _) (P.coprime_nNew hA))

omit [NeZero (∏ q ∈ aux, q)] in
lemma nA_primes {p : ℕ} (hp : p.Prime) (h : p ∣ nA * X.M₀) : p ∣ P.N₀ * AA := by
  rcases (Nat.Prime.dvd_mul hp).1 h with h1 | h1
  · unfold KParams.nNew at h1
    rcases (Nat.Prime.dvd_mul hp).1 h1 with h2 | h2
    · rcases (Nat.Prime.dvd_mul hp).1 h2 with h3 | h3
      · exact dvd_mul_of_dvd_left ((hp.dvd_of_dvd_pow h3).trans P.q_dvd_N₀) _
      · exact dvd_mul_of_dvd_left ((hp.dvd_of_dvd_pow h3).trans P.rt_dvd_N₀) _
    · exact dvd_mul_of_dvd_right h2 _
  · exact dvd_mul_of_dvd_left ((X.M₀_prime p hp h1).trans P.Npr_dvd_N₀) _

omit [NeZero (∏ q ∈ aux, q)] in
lemma nA_mul_M₀_le : ((nA * X.M₀ : ℕ) : ℝ) ≤ P.Crd * P.Ns S c AA := by
  rw [P.Ns_eq, Nat.cast_mul, Nat.cast_mul]
  have h1 : (1 : ℝ) ≤ P.Npr := by exact_mod_cast P.Npr_pos
  have h2 : (0 : ℝ) ≤ nA := Nat.cast_nonneg _
  have h4 : (0 : ℝ) ≤ P.Crd := le_trans zero_le_one P.one_le_Crd
  calc (nA : ℝ) * X.M₀ ≤ nA * P.Crd := mul_le_mul_of_nonneg_left X.M₀_le h2
    _ = P.Crd * (1 * nA) := by ring
    _ ≤ P.Crd * (P.Npr * nA) := by gcongr

end Build

end KFixedField

end RealQuadraticHecke
