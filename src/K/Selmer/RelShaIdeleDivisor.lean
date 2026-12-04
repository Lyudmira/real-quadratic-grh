import K.Selmer.RelShaDualComparison

/-! The finite-idelic realization of the divisor map with places in S and T
omitted. The congruence subgroup at T still maps onto the whole free divisor
group: uniformizers at the remaining places give a section. -/

noncomputable section
open NumberField WithZero Valued

namespace RealQuadraticHecke.RelSha

variable (L : Type) [Field L] [NumberField L]
variable (S T : Set (FinPlace L))

def ideleOrder : Additive ((𝔸f L)ˣ) →+ (OutsideST L S T → ℤ) where
  toFun x v := -(Valued.v (x.toMul.1 v.1)).log
  map_zero' := by ext v; simp
  map_add' x y := by
    ext v
    change -(Valued.v ((x.toMul * y.toMul).1 v.1)).log = _
    have hx : Valued.v (x.toMul.1 v.1) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact (ideleAt v.1 x.toMul).ne_zero
    have hy : Valued.v (y.toMul.1 v.1) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact (ideleAt v.1 y.toMul).ne_zero
    simp [map_mul, WithZero.log_mul hx hy, add_comm]

lemma ideleOrder_finite (x : Additive ((𝔸f L)ˣ)) :
    (ideleOrder L S T x).HasFiniteSupport := by
  apply (finite_idele_val_ne_one x.toMul).preimage Subtype.val_injective.injOn |>.subset
  intro v hv
  change Valued.v (x.toMul.1 v.1) ≠ 1
  intro h
  apply hv
  change -(Valued.v (x.toMul.1 v.1)).log = 0
  rw [h]
  simp

def ideleDivisor : Additive ((𝔸f L)ˣ) →+ (OutsideST L S T →₀ ℤ) where
  toFun x := Finsupp.ofSupportFinite (ideleOrder L S T x) (ideleOrder_finite L S T x)
  map_zero' := by ext v; simp
  map_add' x y := by
    ext v
    change ideleOrder L S T (x + y) v = ideleOrder L S T x v + ideleOrder L S T y v
    rw [map_add]
    rfl

@[simp] lemma ideleDivisor_apply (x : (𝔸f L)ˣ) (v : OutsideST L S T) :
    ideleDivisor L S T (Additive.ofMul x) v = -(Valued.v (x.1 v.1)).log := rfl

@[simp] lemma ideleDivisor_principal (x : Additive (fieldOneAt L T)) :
    ideleDivisor L S T (Additive.ofMul (principalIdele x.toMul.1)) =
      integralDivisor L S T x := by ext v; rfl

/-- Divisors outside S and T have representatives that are identically one
at T. In particular they satisfy the ray congruence at T. -/
theorem exists_ideleOneAt_divisor (d : OutsideST L S T →₀ ℤ) :
    ∃ x : (𝔸f L)ˣ, x ∈ idelesOneAt L T ∧
      ideleDivisor L S T (Additive.ofMul x) = d := by
  classical
  let f : FinPlace L → ℤ := fun w ↦ if h : w ∉ S ∪ T then d ⟨w, h⟩ else 0
  have hf : f.HasFiniteSupport := by
    apply ((d.support.finite_toSet).image Subtype.val).subset
    intro w hw
    have hw' : f w ≠ 0 := hw
    by_cases h : w ∉ S ∪ T
    · refine ⟨⟨w, h⟩, ?_, rfl⟩
      exact Finsupp.mem_support_iff.2 (by simpa only [f, dif_pos h] using hw')
    · exact (hw' (by simp only [f, dif_neg h])).elim
  obtain ⟨x, hx⟩ := exists_idele_eq_uniformizer_zpow (fun w ↦ -f w)
    (hf.subset (fun w hw ↦ by simpa only [Function.mem_support, neg_ne_zero] using hw))
  refine ⟨x, (mem_idelesOneAt L).2 (fun v hv ↦ ?_), ?_⟩
  · have h : ¬ v ∉ S ∪ T := fun h ↦ h (Or.inr hv)
    rw [hx, show f v = 0 by simp only [f, dif_neg h]]
    simp
  · ext v
    rw [ideleDivisor_apply, hx, Units.val_zpow_eq_zpow_val, map_zpow₀, WithZero.log_zpow]
    simp only [Units.val_inv_eq_inv_val, map_inv₀, WithZero.log_inv, v_uniformizer,
      WithZero.log_exp, neg_neg, f, dif_pos v.2, zsmul_eq_mul, mul_one]
    simp

/-- The integral dual cokernel is precisely the BKS divisor-dual cokernel:
every integral functional on the free divisor group is a family of integer
coefficients. -/
theorem dualRestrict_range_eq :
    (dualRestrict (integralDivisor L S T)).range = (divisorDual L S T).range := by
  apply le_antisymm
  · rintro u ⟨f, rfl⟩
    refine ⟨fun v ↦ f (Finsupp.single v 1), ?_⟩
    have hf : Finsupp.liftAddHom (fun v ↦ zmultiplesHom ℤ (f (Finsupp.single v 1))) = f := by
      classical
      apply Finsupp.liftAddHom.symm.injective
      funext v
      apply AddMonoidHom.ext
      intro k
      simp only [Finsupp.liftAddHom_symm_apply_apply, Finsupp.liftAddHom_apply,
        Finsupp.sum_single_index, map_zero]
      change k • f (Finsupp.single v 1) = f (Finsupp.single v k)
      rw [← map_zsmul]
      congr 1
      ext w
      by_cases hw : w = v <;> simp [hw, Finsupp.single_apply]
    change (Finsupp.liftAddHom _).comp _ = f.comp _
    rw [hf]
  · rintro u ⟨a, rfl⟩
    exact ⟨Finsupp.liftAddHom (fun v ↦ zmultiplesHom ℤ (a v)), rfl⟩

/-- A character of the arithmetic divisor cokernel maps to the actual
integral Selmer group, with no assumption about the coefficient prime. -/
def connectingSelmer : (DivisorCoker (integralDivisor L S T) →+ QZ) →+
    IntegralSelmer L S T :=
  (QuotientAddGroup.map _ _ (AddMonoidHom.id _) (by
    rw [dualRestrict_range_eq]; exact le_rfl)).comp
      (connecting (integralDivisor L S T))

theorem connectingSelmer_injective
    (ht : IsAddTorsion (DivisorCoker (integralDivisor L S T))) :
    Function.Injective (connectingSelmer L S T) := by
  unfold connectingSelmer
  have he := dualRestrict_range_eq L S T
  have hi : Function.Injective (QuotientAddGroup.map
      (dualRestrict (integralDivisor L S T)).range (divisorDual L S T).range
      (AddMonoidHom.id _) (by rw [he]; exact le_rfl)) := by
    apply (injective_iff_map_eq_zero _).2
    intro x hx
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
    apply (QuotientAddGroup.eq_zero_iff u).2
    rw [he]
    exact (QuotientAddGroup.eq_zero_iff u).1 hx
  exact hi.comp (connecting_injective _ ht)

end RealQuadraticHecke.RelSha
