import K.ClassField.Frobenius

/-!
# The Galois closure over `ℚ` of an abelian extension of a Galois number field

For a number field `F` containing `K`, `fixK K F` is the subgroup of `Gal(F/ℚ)` fixing `K`, and
`fixKEquiv K F : fixK K F ≃* Gal(F/K)`. For an abelian extension `L / K` with `K / ℚ` Galois,
`galClosure L` is the normal closure of `L` over `ℚ` (inside an algebraic closure of `L`); it is
Galois over `ℚ`, contains `L`, and `fixK K (galClosure L)` is abelian (`fixK_comm`).
-/

noncomputable section

open NumberField

universe u v

namespace RealQuadraticHecke.ClassField

section fixK

variable (K : Type u) [Field K] [NumberField K] (F : Type v) [Field F] [NumberField F] [Algebra K F]

/-- The automorphisms of `F` over `ℚ` fixing `K`. -/
def fixK : Subgroup (F ≃ₐ[ℚ] F) where
  carrier := {g | ∀ k : K, g (algebraMap K F k) = algebraMap K F k}
  mul_mem' {a b} ha hb k := by
    show a (b (algebraMap K F k)) = _
    rw [hb k, ha k]
  one_mem' _ := rfl
  inv_mem' {g} hg k := by
    show g.symm (algebraMap K F k) = _
    rw [AlgEquiv.symm_apply_eq]
    exact (hg k).symm

lemma mem_fixK {g : F ≃ₐ[ℚ] F} : g ∈ fixK K F ↔ ∀ k : K, g (algebraMap K F k) = algebraMap K F k :=
  Iff.rfl

variable [IsScalarTower ℚ K F]

/-- `fixK K F` is the Galois group of `F / K`. -/
def fixKEquiv : fixK K F ≃* (F ≃ₐ[K] F) where
  toFun g := AlgEquiv.ofRingEquiv (f := (g.1 : F ≃ₐ[ℚ] F).toRingEquiv) g.2
  invFun σ := ⟨σ.restrictScalars ℚ, fun k ↦ σ.commutes k⟩
  left_inv g := by ext; rfl
  right_inv σ := by ext; rfl
  map_mul' a b := by ext; rfl

@[simp] lemma fixKEquiv_apply (g : fixK K F) (x : F) : fixKEquiv K F g x = g.1 x := rfl

@[simp] lemma fixKEquiv_symm_apply (σ : F ≃ₐ[K] F) (x : F) :
    ((fixKEquiv K F).symm σ).1 x = σ x := rfl

lemma apply_algebraMap_eq_restrictNormal [Normal ℚ K] (t : F ≃ₐ[ℚ] F) (k : K) :
    t (algebraMap K F k) = algebraMap K F (t.restrictNormal K k) :=
  (AlgEquiv.restrictNormal_commutes t K k).symm

instance fixK_normal [Normal ℚ K] : (fixK K F).Normal where
  conj_mem g hg s k := by
    show s (g (s.symm (algebraMap K F k))) = algebraMap K F k
    have h1 : s.symm (algebraMap K F k) = algebraMap K F (s.symm.restrictNormal K k) :=
      apply_algebraMap_eq_restrictNormal K F s.symm k
    rw [h1, hg, ← h1]
    exact s.apply_symm_apply _

end fixK

section closure

variable {K : Type u} [Field K] [NumberField K]
variable (L : Type v) [Field L] [NumberField L] [Algebra K L]

instance isAlgClosure_algebraicClosure : IsAlgClosure ℚ (AlgebraicClosure L) :=
  ⟨inferInstance, Algebra.IsAlgebraic.trans ℚ L (AlgebraicClosure L)⟩

/-- The normal closure of `L` over `ℚ`, as a subfield of an algebraic closure of `L`. -/
abbrev galClosureField : IntermediateField ℚ (AlgebraicClosure L) :=
  IntermediateField.normalClosure ℚ L (AlgebraicClosure L)

/-- The `ℚ`-embeddings of `L` into the normal closure. -/
abbrev toClosure (f : L →ₐ[ℚ] AlgebraicClosure L) : L →ₐ[ℚ] galClosureField L :=
  (normalClosure.algHomEquiv ℚ L (AlgebraicClosure L)).symm f

lemma toClosure_apply (f : L →ₐ[ℚ] AlgebraicClosure L) (z : L) :
    ((toClosure L f z : galClosureField L) : AlgebraicClosure L) = f z := rfl

/-- The normal closure of `L` over `ℚ`. -/
abbrev galClosure : Type v := galClosureField L

instance : NumberField (galClosure L) where

instance : IsGalois ℚ (galClosure L) := by
  rw [isGalois_iff]
  exact ⟨inferInstance, inferInstance⟩

instance : Algebra K (galClosure L) := ((algebraMap L (galClosure L)).comp (algebraMap K L)).toAlgebra

instance : IsScalarTower K L (galClosure L) := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)

instance : IsScalarTower ℚ K (galClosure L) :=
  IsScalarTower.of_algebraMap_eq (fun q ↦ by simp [map_ratCast])

variable [IsGalois K L]

instance : IsGalois K (galClosure L) := IsGalois.tower_top_of_isGalois ℚ K (galClosure L)

/-- The commutator of two automorphisms fixing `K` fixes `L`. -/
lemma commutator_fixes_L (hab : ∀ σ τ : L ≃ₐ[K] L, σ * τ = τ * σ)
    {a b : galClosure L ≃ₐ[ℚ] galClosure L} (ha : a ∈ fixK K (galClosure L))
    (hb : b ∈ fixK K (galClosure L)) (y : L) :
    (a * b * a⁻¹ * b⁻¹) (algebraMap L (galClosure L) y) = algebraMap L (galClosure L) y := by
  set e := fixKEquiv K (galClosure L)
  set a' : fixK K (galClosure L) := ⟨a, ha⟩
  set b' : fixK K (galClosure L) := ⟨b, hb⟩
  have hc : (a * b * a⁻¹ * b⁻¹ : galClosure L ≃ₐ[ℚ] galClosure L) = (a' * b' * a'⁻¹ * b'⁻¹ :
      fixK K (galClosure L)).1 := rfl
  rw [hc, ← fixKEquiv_apply, map_mul, map_mul, map_mul, map_inv, map_inv]
  set r := AlgEquiv.restrictNormalHom (F := K) (K₁ := galClosure L) L
  have hr : r (e a' * e b' * (e a')⁻¹ * (e b')⁻¹) = 1 := by
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, hab (r (e a')) (r (e b'))]
    group
  rw [← AlgEquiv.restrictNormal_commutes]
  have : (e a' * e b' * (e a')⁻¹ * (e b')⁻¹).restrictNormal L = 1 := hr
  rw [this]
  rfl

/-- The Galois group of the normal closure over `K` is abelian. -/
theorem fixK_comm [Normal ℚ K] (hab : ∀ σ τ : L ≃ₐ[K] L, σ * τ = τ * σ) (x y : fixK K (galClosure L)) :
    x * y = y * x := by
  set F := galClosure L
  set a : F ≃ₐ[ℚ] F := x.1
  set b : F ≃ₐ[ℚ] F := y.1
  set c : F ≃ₐ[ℚ] F := a * b * a⁻¹ * b⁻¹ with hc
  suffices hc1 : c = 1 by
    apply Subtype.ext
    show a * b = b * a
    have : a * b = c * (b * a) := by rw [hc]; group
    rw [this, hc1, one_mul]
  -- `c` fixes every conjugate of `L`
  have hfix : ∀ f : L →ₐ[ℚ] AlgebraicClosure L, ∀ z : L,
      c (toClosure L f z) = toClosure L f z := by
    intro f z
    set f' : L →ₐ[ℚ] F := toClosure L f
    set s₁ : F →ₐ[ℚ] F := f'.liftNormal F
    have hs₁ : ∀ w : L, s₁ (algebraMap L F w) = f' w := fun w ↦ AlgHom.liftNormal_commutes f' F w
    set s : F ≃ₐ[ℚ] F := AlgEquiv.ofBijective s₁ (Algebra.IsAlgebraic.algHom_bijective s₁)
    have hs : ∀ w : L, s (algebraMap L F w) = f' w := hs₁
    have hmem : ∀ t ∈ fixK K F, s⁻¹ * t * s ∈ fixK K F := by
      intro t ht
      have := (fixK_normal K F).conj_mem t ht s⁻¹
      simpa using this
    have h1 := commutator_fixes_L L hab (hmem a x.2) (hmem b y.2) z
    have h2 : s⁻¹ * a * s * (s⁻¹ * b * s) * (s⁻¹ * a * s)⁻¹ * (s⁻¹ * b * s)⁻¹ = s⁻¹ * c * s := by
      rw [hc]; group
    rw [h2] at h1
    rw [← hs z]
    have h3 := congrArg s h1
    simpa [AlgEquiv.mul_apply] using h3
  have hle : galClosureField L ≤
      (IntermediateField.fixedField (Subgroup.zpowers c)).map (galClosureField L).val := by
    rw [normalClosure_le_iff]
    rintro f _ ⟨z, rfl⟩
    refine ⟨toClosure L f z, ?_, rfl⟩
    rintro ⟨_, n, rfl⟩
    show (c ^ n) _ = _
    induction n using Int.induction_on with
    | zero => rfl
    | succ n ih => rw [zpow_add_one, AlgEquiv.mul_apply, hfix f z, ih]
    | pred n ih =>
      have hinv : c⁻¹ (toClosure L f z) = toClosure L f z := by
        conv_lhs => rw [← hfix f z]
        rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
      rw [zpow_sub_one, AlgEquiv.mul_apply, hinv, ih]
  refine AlgEquiv.ext fun w ↦ ?_
  obtain ⟨w', hw', hww'⟩ := hle w.2
  have hw : w' = w := Subtype.ext hww'
  rw [← hw]
  exact hw' ⟨c, Subgroup.mem_zpowers c⟩

end closure

end RealQuadraticHecke.ClassField
