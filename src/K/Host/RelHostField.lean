import K.Host.RelFixed

/-!
# The host field `E_n = L · ℚ(ζ_n)` (readable (5.6), §5.4)

For the fixed field `L` (`KFixedField`) and `n` prime to `N_pr d`, `E_n = L ⊔ ℚ(ζ_n) ⊆ ℂ`:
`L` and `ℚ(ζ_n)` have coprime discriminants, so they are linearly disjoint, `[E_n : ℚ] = [L:ℚ] φ(n)`
and `Gal(E_n/ℚ) ≅ Gal(L/ℚ) × Gal(ℚ(ζ_n)/ℚ)` by restriction.
-/

noncomputable section

open NumberField IntermediateField

namespace RealQuadraticHecke

namespace KFixedField

variable {P : KParams} (X : KFixedField P)

section Level

variable (n : ℕ) [NeZero n]

/-- The compositum `E_n = L · ℚ(ζ_n) ⊆ ℂ`. -/
abbrev Eint : IntermediateField ℚ ℂ := X.L ⊔ Host.cycloC n

instance : NumberField (X.Eint n) := Host.numberField_of_fd _

instance : IsGalois ℚ (X.Eint n) := ⟨⟩

lemma L_le : X.L ≤ X.Eint n := le_sup_left

lemma cyclo_le : Host.cycloC n ≤ X.Eint n := le_sup_right

lemma K_le_E : QuadField P.d ≤ X.Eint n := X.K_le.trans (X.L_le n)

/-- The restriction `Gal(E_n/ℚ) → Gal(L/ℚ) × Gal(ℚ(ζ_n)/ℚ)`. -/
def ρ : (X.Eint n ≃ₐ[ℚ] X.Eint n) →* (X.L ≃ₐ[ℚ] X.L) × (Host.cycloC n ≃ₐ[ℚ] Host.cycloC n) :=
  restrictNormalHomSupProd X.L (Host.cycloC n)

lemma ρ_injective : Function.Injective (X.ρ n) := restrictNormalHomSupProd_injective _ _

lemma ρ_fst_apply (g : X.Eint n ≃ₐ[ℚ] X.Eint n) (x : X.L) :
    (((X.ρ n g).1 x : X.L) : ℂ) = ((g (inclusion (X.L_le n) x) : X.Eint n) : ℂ) := by
  letI : Algebra X.L (X.Eint n) := (inclusion (X.L_le n)).toAlgebra
  have := AlgEquiv.restrictNormal_commutes g X.L x
  exact congrArg Subtype.val this

lemma ρ_snd_apply (g : X.Eint n ≃ₐ[ℚ] X.Eint n) (x : Host.cycloC n) :
    (((X.ρ n g).2 x : Host.cycloC n) : ℂ) =
      ((g (inclusion (X.cyclo_le n) x) : X.Eint n) : ℂ) := by
  letI : Algebra (Host.cycloC n) (X.Eint n) := (inclusion (X.cyclo_le n)).toAlgebra
  have h := AlgEquiv.restrictNormal_commutes g (Host.cycloC n) x
  simp only [ρ, restrictNormalHomSupProd_apply, AlgEquiv.restrictNormalHom_apply]
  exact congrArg Subtype.val h

variable {n}

lemma isCoprime_discr (hn : n.Coprime (P.Npr * P.d)) :
    IsCoprime (@discr X.L _ (Host.numberField_of_fd X.L))
      (@discr (Host.cycloC n) _ (Host.numberField_of_fd _)) :=
  Host.isCoprime_of_prime_dvd hn.symm X.prime_dvd_of_dvd_discr
    (fun _ hp h ↦ Host.prime_dvd_of_dvd_discr_cycloC n hp h)

lemma finrank_Eint (hn : n.Coprime (P.Npr * P.d)) :
    Module.finrank ℚ (X.Eint n) = Module.finrank ℚ X.L * n.totient := by
  exact (Host.finrank_sup_of_isCoprime_discr X.L (Host.cycloC n) (X.isCoprime_discr hn)).trans
    (by rw [Host.finrank_cycloC])

lemma ρ_bijective (hn : n.Coprime (P.Npr * P.d)) : Function.Bijective (X.ρ n) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨X.ρ_injective n, ?_⟩
  rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank,
    IsGalois.card_aut_eq_finrank, X.finrank_Eint hn, Host.finrank_cycloC]

end Level

/-! ### The cyclotomic factor and its character -/

section Cyclo

variable (n : ℕ) [NeZero n]

/-- `ζ_n` as an element of `ℚ(ζ_n)`. -/
def ζB : Host.cycloC n := ⟨Host.zetaC n, Host.zetaC_mem_cycloC n⟩

lemma isPrimitiveRoot_ζB : IsPrimitiveRoot (ζB n) n :=
  IsPrimitiveRoot.coe_submonoidClass_iff.1 (Host.isPrimitiveRoot_zetaC n)

/-- The cyclotomic character `Gal(ℚ(ζ_n)/ℚ) → (ℤ/n)ˣ`. -/
def χ : (Host.cycloC n ≃ₐ[ℚ] Host.cycloC n) →* (ZMod n)ˣ := (isPrimitiveRoot_ζB n).autToPow ℚ

lemma χ_spec (σ : Host.cycloC n ≃ₐ[ℚ] Host.cycloC n) :
    σ (ζB n) = ζB n ^ ((χ n σ : ZMod n).val) :=
  ((isPrimitiveRoot_ζB n).autToPow_spec ℚ σ).symm

lemma χ_eq_of_apply (σ : Host.cycloC n ≃ₐ[ℚ] Host.cycloC n) (k : ℕ) (h : σ (ζB n) = ζB n ^ k) :
    (χ n σ : ZMod n) = k := by
  rw [χ_spec] at h
  have h' : Host.zetaC n ^ ((χ n σ : ZMod n).val) = Host.zetaC n ^ k := by
    have := congrArg (fun x : Host.cycloC n ↦ (x : ℂ)) h
    simpa [ζB] using this
  have := ((Host.isPrimitiveRoot_zetaC n).isOfFinOrder (NeZero.ne n)).pow_inj_mod.1 h'
  rw [← (Host.isPrimitiveRoot_zetaC n).eq_orderOf] at this
  rw [← ZMod.natCast_zmod_val (χ n σ : ZMod n)]
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 this

lemma eq_of_apply_ζB {σ τ : Host.cycloC n ≃ₐ[ℚ] Host.cycloC n} (h : σ (ζB n) = τ (ζB n)) :
    σ = τ := by
  have := AlgHom.ext_of_adjoin_eq_top
    (IsCyclotomicExtension.adjoin_primitive_root_eq_top (isPrimitiveRoot_ζB n))
    (φ₁ := (σ : Host.cycloC n →ₐ[ℚ] Host.cycloC n)) (φ₂ := (τ : Host.cycloC n →ₐ[ℚ] Host.cycloC n))
    (by intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx; exact h)
  exact AlgEquiv.coe_toAlgHom_injective this

lemma χ_injective : Function.Injective (χ n) := fun σ τ h ↦
  eq_of_apply_ζB n (by rw [χ_spec, χ_spec, h])

lemma gal_cyclo_comm (σ τ : Host.cycloC n ≃ₐ[ℚ] Host.cycloC n) : σ * τ = τ * σ :=
  χ_injective n (by rw [map_mul, map_mul, mul_comm])

/-- Complex conjugation on `ℚ(ζ_n)`. -/
def conjB : Host.cycloC n ≃ₐ[ℚ] Host.cycloC n := Host.conjQ.restrictNormal (Host.cycloC n)

lemma coe_conjB (x : Host.cycloC n) :
    ((conjB n x : Host.cycloC n) : ℂ) = starRingEnd ℂ (x : ℂ) :=
  AlgEquiv.restrictNormal_commutes Host.conjQ (Host.cycloC n) x

lemma χ_conjB : χ n (conjB n) = -1 := by
  have hζ := isPrimitiveRoot_ζB n
  have h : conjB n (ζB n) = ζB n ^ (n - 1) := by
    apply Subtype.val_injective
    rw [coe_conjB]
    change starRingEnd ℂ (Host.zetaC n) = ((ζB n ^ (n - 1) : Host.cycloC n) : ℂ)
    rw [Host.conj_zetaC, IntermediateField.coe_pow]
    change (Host.zetaC n)⁻¹ = Host.zetaC n ^ (n - 1)
    have h1 : Host.zetaC n ^ (n - 1) * Host.zetaC n = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel (NeZero.pos n), (Host.isPrimitiveRoot_zetaC n).pow_eq_one]
    exact (eq_inv_of_mul_eq_one_left h1).symm
  have := χ_eq_of_apply n _ _ h
  apply Units.ext
  rw [this, Units.val_neg, Units.val_one, Nat.cast_sub (NeZero.pos n), ZMod.natCast_self,
    Nat.cast_one, zero_sub]

end Cyclo

/-! ### Complex conjugation on `E_n` -/

section Conj

variable (n : ℕ) [NeZero n]

/-- Complex conjugation on `E_n`. -/
def σc : X.Eint n ≃ₐ[ℚ] X.Eint n := Host.conjQ.restrictNormal (X.Eint n)

lemma coe_σc (x : X.Eint n) : ((X.σc n x : X.Eint n) : ℂ) = starRingEnd ℂ (x : ℂ) :=
  AlgEquiv.restrictNormal_commutes Host.conjQ (X.Eint n) x

lemma ρ_σc : X.ρ n (X.σc n) = (X.conjL, conjB n) := by
  refine Prod.ext (AlgEquiv.ext fun x ↦ Subtype.val_injective ?_)
    (AlgEquiv.ext fun x ↦ Subtype.val_injective ?_)
  · rw [ρ_fst_apply, coe_σc, coe_conjL]
    rfl
  · rw [ρ_snd_apply, coe_σc, coe_conjB]
    rfl

lemma σc_comm (g : X.Eint n ≃ₐ[ℚ] X.Eint n) : X.σc n * g = g * X.σc n := by
  apply X.ρ_injective n
  rw [map_mul, map_mul, ρ_σc]
  refine Prod.ext ?_ ?_
  · exact X.conjL_comm _
  · exact gal_cyclo_comm n _ _

lemma isConj_val : NumberField.ComplexEmbedding.IsConj ((X.Eint n).val : X.Eint n →+* ℂ)
    (X.σc n) := by
  ext x
  simp only [NumberField.ComplexEmbedding.conjugate_coe_eq, RingHom.coe_comp,
    Function.comp_apply]
  exact (X.coe_σc n x).symm

lemma isCMField : IsCMField (X.Eint n) := by
  letI : Algebra (QuadField P.d) (X.Eint n) := (inclusion (X.K_le_E n)).toAlgebra
  have : Fact (P.d % 4 = 3) := ⟨by have := P.d_mod_eight; omega⟩
  have : IsTotallyComplex (X.Eint n) := isTotallyComplex_of_algebra (QuadField P.d) _
  refine IsCMField.of_forall_isConj (X.Eint n) (σ := X.σc n) fun φ ↦ ?_
  obtain ⟨ν, rfl⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ)
    ((X.Eint n).val : X.Eint n →+* ℂ) φ (by ext; simp)
  have h := (X.isConj_val n).comp ν.symm
  rwa [mul_assoc, X.σc_comm n ν.symm, inv_mul_cancel_left] at h

end Conj

/-! ### The root of unity `ζ_{N_pr n}` -/

section Zeta

variable {n : ℕ} [NeZero n]

instance : NeZero P.Npr := ⟨P.Npr_pos.ne'⟩

lemma zetaC_mem (hn : n.Coprime (P.Npr * P.d)) : Host.zetaC (P.Npr * n) ∈ X.Eint n := by
  have hc : IsCoprime (P.Npr : ℤ) (n : ℤ) :=
    Nat.isCoprime_iff_coprime.2 (Nat.Coprime.coprime_dvd_right (dvd_mul_right P.Npr P.d) hn).symm
  obtain ⟨u, v, huv⟩ := hc
  rw [Host.zetaC_mul_eq P.Npr n huv]
  exact mul_mem (zpow_mem (X.cyclo_le n (Host.zetaC_mem_cycloC n)) _)
    (zpow_mem (X.L_le n X.zeta_mem) _)

end Zeta

end KFixedField

end RealQuadraticHecke
