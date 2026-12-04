import K.Host.RelFixedQuad
import K.Host.RelHostTorsion

/-! A quadratic extension at a fresh prime introduces no roots of unity. -/

noncomputable section

open NumberField IntermediateField

namespace RealQuadraticHecke.Host

variable (M : IntermediateField ℚ ℂ) [NumberField M] [IsGalois ℚ M]
variable (d : ℕ) [PrimeSevenModEight d]

theorem fixedQuad_torsion_mem (hdlt : 3 < d) (hu : ¬ (d : ℤ) ∣ discr M)
    {x : ℂ} (hx : x ∈ fixedQuad d M) (hfin : IsOfFinOrder x) : x ∈ M := by
  have hd : d.Prime := Fact.out
  have hc : IsCoprime (discr M) (discr (QuadField d)) := by
    apply isCoprime_of_prime_dvd (m := (discr M).natAbs) (n := d)
    · exact (hd.coprime_iff_not_dvd.mpr (fun h ↦ hu (Int.natCast_dvd.2 h))).symm
    · exact fun _ _ h ↦ Int.natCast_dvd.1 h
    · exact fun _ hp h ↦ prime_dvd_discr_quad d hp h
  have hdeg := finrank_sup_of_isCoprime_discr M (QuadField d) hc
  rw [QuadField.finrank_K] at hdeg
  have hm : 0 < orderOf x := hfin.orderOf_pos
  have hprim : IsPrimitiveRoot x (orderOf x) := IsPrimitiveRoot.orderOf x
  have hnd : ¬ d ∣ orderOf x := by
    intro hdiv
    letI : NeZero d := ⟨hd.ne_zero⟩
    have hdiv' : orderOf x / d ∣ orderOf x := Nat.div_dvd_of_dvd hdiv
    have hpos : orderOf x / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hm hdiv) hd.pos).ne'
    have hp := hprim.pow_of_dvd hpos hdiv'
    rw [Nat.div_div_self hdiv hm.ne'] at hp
    obtain ⟨i, _, hi⟩ := hp.eq_pow_of_pow_eq_one (isPrimitiveRoot_zetaC d).pow_eq_one
    have hz : zetaC d ∈ fixedQuad d M := hi ▸ pow_mem (pow_mem hx _) i
    have hsub : M ⊔ cycloC d ≤ fixedQuad d M := sup_le le_sup_left (adjoin_simple_le_iff.2 hz)
    have hcop : IsCoprime (discr M) (discr (cycloC d)) := by
      apply isCoprime_of_prime_dvd (m := (discr M).natAbs) (n := d)
      · exact (hd.coprime_iff_not_dvd.mpr (fun h ↦ hu (Int.natCast_dvd.2 h))).symm
      · exact fun _ _ h ↦ Int.natCast_dvd.1 h
      · exact fun _ hp h ↦ prime_dvd_of_dvd_discr_cycloC d hp h
    have hle := IntermediateField.finrank_le_of_le_right hsub
    rw [finrank_sup_of_isCoprime_discr M (cycloC d) hcop, finrank_cycloC,
      Nat.totient_prime hd, hdeg] at hle
    have hle' := Nat.le_of_mul_le_mul_left hle (Module.finrank_pos (R := ℚ) (M := M))
    omega
  let T := adjoinOver M x
  haveI : FiniteDimensional ℚ T := finiteDimensional_adjoinOver M x hm hprim.pow_eq_one
  haveI : NumberField T := numberField_of_fd T
  have hT : T ≤ fixedQuad d M := adjoinOver_le M x le_sup_left hx
  have hTc : IsCoprime (discr T) (discr (QuadField d)) := by
    apply isCoprime_of_prime_dvd (m := orderOf x * (discr M).natAbs) (n := d)
    · apply (hd.coprime_iff_not_dvd.mpr _).symm
      intro h
      rcases hd.dvd_mul.mp h with h | h
      · exact hnd h
      · exact hu (Int.natCast_dvd.2 h)
    · intro p hp h
      rcases prime_dvd_discr_adjoinOver M x hm hprim.pow_eq_one hp h with h | h
      · exact dvd_mul_of_dvd_left h _
      · exact dvd_mul_of_dvd_right (Int.natCast_dvd.1 h) _
    · exact fun _ hp h ↦ prime_dvd_discr_quad d hp h
  have hle := IntermediateField.finrank_le_of_le_right (sup_le hT (le_sup_right : QuadField d ≤ fixedQuad d M))
  rw [finrank_sup_of_isCoprime_discr T (QuadField d) hTc, QuadField.finrank_K, hdeg] at hle
  have heq : M = T := IntermediateField.eq_of_le_of_finrank_le (le_adjoinOver M x)
    (Nat.le_of_mul_le_mul_right hle (by decide : 0 < 2))
  exact heq ▸ mem_adjoinOver M x

/-- If the cyclotomic factor already contains the maximal abelian subfield of F,
then every abelian subfield of the compositum is contained in that factor. -/
theorem abelian_subfield_le_cyclo (F : IntermediateField ℚ ℂ) [NumberField F]
    [IsGalois ℚ F] (n : ℕ) [NeZero n]
    (h : (IntermediateField.fixedField (commutator (F ≃ₐ[ℚ] F))).map F.val ≤ cycloC n)
    (A : IntermediateField ℚ ℂ) [NumberField A] [IsAbelianGalois ℚ A]
    (hA : A ≤ fixedCyclo F n) : A ≤ cycloC n := by
  classical
  let E := fixedCyclo F n
  let B : IntermediateField ℚ E := restrict (le_sup_right : cycloC n ≤ E)
  letI : Algebra F E := (inclusion (le_sup_left : F ≤ E)).toAlgebra
  letI : IsScalarTower ℚ F E := IsScalarTower.of_algebraMap_eq' rfl
  letI : Algebra (cycloC n) E := (inclusion (le_sup_right : cycloC n ≤ E)).toAlgebra
  letI : IsScalarTower ℚ (cycloC n) E := IsScalarTower.of_algebraMap_eq' rfl
  letI : Algebra A E := (inclusion hA).toAlgebra
  letI : IsScalarTower ℚ A E := IsScalarTower.of_algebraMap_eq' rfl
  let f : (E ≃ₐ[ℚ] E) →* (F ≃ₐ[ℚ] F) := AlgEquiv.restrictNormalHom F
  let b : (E ≃ₐ[ℚ] E) →* (cycloC n ≃ₐ[ℚ] cycloC n) := AlgEquiv.restrictNormalHom (cycloC n)
  let a : (E ≃ₐ[ℚ] E) →* (A ≃ₐ[ℚ] A) := AlgEquiv.restrictNormalHom A
  haveI := IsCyclotomicExtension.isAbelianGalois {n} ℚ (cycloC n)
  have hc : commutator (E ≃ₐ[ℚ] E) ≤ b.ker := by
    rw [← Subgroup.map_eq_bot_iff, map_commutator_of_surjective (AlgEquiv.restrictNormalHom_surjective E)]
    exact (commutator_eq_bot_iff _).2 inferInstance
  have ha : commutator (E ≃ₐ[ℚ] E) ≤ a.ker := by
    rw [← Subgroup.map_eq_bot_iff, map_commutator_of_surjective (AlgEquiv.restrictNormalHom_surjective E)]
    exact (commutator_eq_bot_iff _).2 inferInstance
  have hker : b.ker ≤ commutator (E ≃ₐ[ℚ] E) := by
    intro g hg
    have hfg : f g ∈ commutator (F ≃ₐ[ℚ] F) := by
      rw [← IntermediateField.fixingSubgroup_fixedField (commutator (F ≃ₐ[ℚ] F)),
        IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have hxB : (x : ℂ) ∈ cycloC n := h ⟨x, hx, rfl⟩
      have hb : b g = 1 := hg
      apply Subtype.val_injective
      have he : (algebraMap F E x) = algebraMap (cycloC n) E ⟨x, hxB⟩ := rfl
      have hf := AlgEquiv.restrictNormal_commutes g F x
      have hb' := AlgEquiv.restrictNormal_commutes g (cycloC n) ⟨x, hxB⟩
      rw [← he] at hb'
      rw [← hf] at hb'
      change algebraMap (cycloC n) E (b g ⟨x, hxB⟩) = _ at hb'
      rw [hb, AlgEquiv.one_apply] at hb'
      exact congrArg Subtype.val ((RingHom.injective (algebraMap F E)) (hb'.symm.trans he.symm))
    rw [← map_commutator_of_surjective (f := f) (AlgEquiv.restrictNormalHom_surjective E)] at hfg
    obtain ⟨g', hg', he⟩ := hfg
    have hb' : b g' = 1 := hc hg'
    have hb'' : b g = 1 := hg
    have hgg : g' = g := by
      apply restrictNormalHomSupProd_injective F (cycloC n)
      exact Prod.ext he (hb'.trans hb''.symm)
    exact hgg ▸ hg'
  intro x hx
  let y : E := ⟨x, hA hx⟩
  have hy : y ∈ B := by
    rw [← IsGalois.fixedField_fixingSubgroup B, IntermediateField.mem_fixedField_iff]
    intro g hg
    have hg' : g ∈ b.ker := by
      rw [IntermediateField.mem_fixingSubgroup_iff] at hg
      show b g = 1
      ext z
      have hz := hg (algebraMap (cycloC n) E z) (by
        change algebraMap (cycloC n) E z ∈ restrict (le_sup_right : cycloC n ≤ E)
        rw [mem_restrict]; exact z.2)
      exact congrArg Subtype.val ((RingHom.injective (algebraMap (cycloC n) E))
        ((AlgEquiv.restrictNormal_commutes g (cycloC n) z).trans hz))
    have hh : a g = 1 := ha (hker hg')
    have hh' := AlgEquiv.restrictNormal_commutes g A (⟨x, hx⟩ : A)
    change algebraMap A E (a g ⟨x, hx⟩) = g y at hh'
    rw [hh, AlgEquiv.one_apply] at hh'
    exact hh'.symm
  exact (mem_restrict (le_sup_right : cycloC n ≤ E) y).1 hy

/-- Saturating the maximal abelian subfield makes the cyclotomic conductor
the exact exponent of the torsion group. -/
theorem fixedCyclo_torsion (F : IntermediateField ℚ ℂ) [NumberField F]
    [IsGalois ℚ F] (n : ℕ) [NeZero n] (hn : Even n)
    (h : (IntermediateField.fixedField (commutator (F ≃ₐ[ℚ] F))).map F.val ≤ cycloC n)
    (x : ℂ) (hx : x ∈ fixedCyclo F n) (hfin : IsOfFinOrder x) : x ^ n = 1 := by
  let m := orderOf x
  have hm : 0 < m := hfin.orderOf_pos
  letI : NeZero m := ⟨hm.ne'⟩
  have hp : IsPrimitiveRoot x m := IsPrimitiveRoot.orderOf x
  obtain ⟨i, _, hi⟩ := hp.eq_pow_of_pow_eq_one (isPrimitiveRoot_zetaC m).pow_eq_one
  have hz : zetaC m ∈ fixedCyclo F n := hi ▸ pow_mem hx i
  haveI := IsCyclotomicExtension.isAbelianGalois {m} ℚ (cycloC m)
  have hle := abelian_subfield_le_cyclo F n h (cycloC m) (adjoin_simple_le_iff.2 hz)
  have hz' : zetaC m ∈ cycloC n := hle (zetaC_mem_cycloC m)
  have hp' : IsPrimitiveRoot (⟨zetaC m, hz'⟩ : cycloC n) m := by
    exact IsPrimitiveRoot.of_map_of_injective (f := (cycloC n).val)
      (isPrimitiveRoot_zetaC m) (cycloC n).val.injective
  have hd := NumberField.Units.dvd_torsionOrder_of_isPrimitiveRoot hp'
  rw [IsCyclotomicExtension.Rat.torsionOrder_eq (n := n), if_pos hn] at hd
  exact (hp.pow_eq_one_iff_dvd n).2 hd

end RealQuadraticHecke.Host
