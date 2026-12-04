import K.Host.RelFixedPre

/-! The CM preliminary field is unramified over its real part at every finite prime. -/

noncomputable section

open NumberField IntermediateField

namespace RealQuadraticHecke.Host

variable (M : IntermediateField ℚ ℂ) [NumberField M] [IsGalois ℚ M]

lemma mem_realPart_of_conj_eq (x : M) (hx : conjQ.restrictNormal M x = x) :
    (x : ℂ) ∈ realPart M := by
  refine ⟨x, (IntermediateField.mem_fixedField_iff _ _).2 ?_, rfl⟩
  intro g hg
  exact smul_eq_self_of_mem_zpowers hg hx

/-- An element not fixed by conjugation generates the field over its real part. -/
lemma adjoin_nonreal_eq_top (z : M) (hz : conjQ.restrictNormal M z ≠ z) :
    letI : Algebra (realPart M) M := (inclusion (realPart_le M)).toAlgebra
    Algebra.adjoin (realPart M) {z} = ⊤ := by
  letI : Algebra (realPart M) M := (inclusion (realPart_le M)).toAlgebra
  let c := conjQ.restrictNormal M
  have hc (x : M) : c (c x) = x := by
    exact DFunLike.congr_fun (conjQ_sq M) x
  have hden : z - c z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  apply Algebra.eq_top_iff.2
  intro x
  let b := (x - c x) / (z - c z)
  let a := x - b * z
  have hb : c b = b := by
    simp only [b, map_div₀, map_sub, hc]
    rw [← neg_sub x (c x), ← neg_sub z (c z), neg_div_neg_eq]
  have hab : b * (z - c z) = x - c x := div_mul_cancel₀ _ hden
  have ha : c a = a := by
    simp only [a, map_sub, map_mul, hb]
    rw [mul_sub] at hab
    linear_combination hab
  let a' : realPart M := ⟨(a : ℂ), mem_realPart_of_conj_eq M a ha⟩
  let b' : realPart M := ⟨(b : ℂ), mem_realPart_of_conj_eq M b hb⟩
  have ha' : algebraMap (realPart M) M a' = a := rfl
  have hb' : algebraMap (realPart M) M b' = b := rfl
  have hs : z ∈ Algebra.adjoin (realPart M) {z} := Algebra.subset_adjoin (Set.mem_singleton _)
  have he : x = a + b * z := by dsimp [a]; ring
  rw [he, ← ha', ← hb']
  exact add_mem (Subalgebra.algebraMap_mem _ _) (mul_mem (Subalgebra.algebraMap_mem _ _) hs)

lemma nat_mem_realPart_different {m : ℕ} [NeZero m] (hm : 2 < m)
    (hmem : cycloC m ≤ M) :
    letI : Algebra (realPart M) M := (inclusion (realPart_le M)).toAlgebra
    (m : 𝓞 M) ∈ differentIdeal (𝓞 (realPart M)) (𝓞 M) := by
  letI : Algebra (realPart M) M := (inclusion (realPart_le M)).toAlgebra
  letI : IsScalarTower ℚ (realPart M) M := IsScalarTower.of_algebraMap_eq' rfl
  let z : M := ⟨zetaC m, hmem (zetaC_mem_cycloC m)⟩
  have hz : z ^ m = 1 := Subtype.ext (isPrimitiveRoot_zetaC m).pow_eq_one
  have hn : conjQ.restrictNormal M z ≠ z := by
    intro h
    have he := (AlgEquiv.restrictNormal_commutes conjQ M z).symm.trans
      (congrArg Subtype.val h)
    change starRingEnd ℂ (zetaC m) = zetaC m at he
    rw [conj_zetaC] at he
    have h2 : zetaC m ^ 2 = 1 := by
      rw [pow_two]
      nth_rewrite 1 [← he]
      exact inv_mul_cancel₀ ((isPrimitiveRoot_zetaC m).ne_zero (NeZero.ne m))
    have hd := ((isPrimitiveRoot_zetaC m).pow_eq_one_iff_dvd 2).1 h2
    exact (not_le_of_gt hm) (Nat.le_of_dvd (by decide) hd)
  exact natCast_mem_differentIdeal_of_pow_eq_one (NeZero.pos m) hz (adjoin_nonreal_eq_top M z hn)

/-- The relative different is the unit ideal, since it contains both 3 and 5. -/
theorem realPart_different_top (h3 : cycloC 3 ≤ M) (h5 : cycloC 5 ≤ M) :
    letI : Algebra (realPart M) M := (inclusion (realPart_le M)).toAlgebra
    differentIdeal (𝓞 (realPart M)) (𝓞 M) = ⊤ := by
  letI : Algebra (realPart M) M := (inclusion (realPart_le M)).toAlgebra
  have h3' := nat_mem_realPart_different M (by decide : 2 < 3) h3
  have h5' := nat_mem_realPart_different M (by decide : 2 < 5) h5
  apply (Ideal.eq_top_iff_one _).2
  have h := (differentIdeal (𝓞 (realPart M)) (𝓞 M)).sub_mem
    ((differentIdeal (𝓞 (realPart M)) (𝓞 M)).add_mem h3' h3') h5'
  norm_num at h ⊢
  exact h

end RealQuadraticHecke.Host
