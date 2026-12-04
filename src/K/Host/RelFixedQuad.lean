import K.Host.RelFixedCyclo

/-! The quadratic compositum of the principalized fixed quotient. -/

noncomputable section

open NumberField IntermediateField

namespace RealQuadraticHecke.Host

variable (d : ℕ) [PrimeSevenModEight d]

lemma natAbs_discr_quad : (discr (QuadField d)).natAbs = d := by
  rw [← absNorm_differentIdeal (QuadField d) (𝓞 (QuadField d)), (QuadField.different_eq_span_and_adjoin_c₀ d).1]
  have h : (Ideal.span {QuadField.sqrtNegDInt d} : Ideal (𝓞 (QuadField d))) ^ 2 =
      Ideal.span {-(d : 𝓞 (QuadField d))} := by
    rw [Ideal.span_singleton_pow, QuadField.sqrtNegDInt_sq]
  have hnorm := congrArg Ideal.absNorm h
  rw [map_pow] at hnorm
  have hnorm' : Ideal.absNorm (Ideal.span {-(d : 𝓞 (QuadField d))}) = d ^ 2 := by
    apply Nat.cast_injective (R := 𝓞 (QuadField d))
    rw [QuadField.absNorm_span_eq_mul_star]
    push_cast
    simp [pow_two]
  rw [hnorm'] at hnorm
  exact Nat.pow_left_injective (by decide : 2 ≠ 0) hnorm

lemma prime_dvd_discr_quad {p : ℕ} (_hp : p.Prime) (h : (p : ℤ) ∣ discr (QuadField d)) : p ∣ d := by
  rw [← natAbs_discr_quad d]
  exact Int.natCast_dvd.1 h

variable (M : IntermediateField ℚ ℂ) [NumberField M] [IsGalois ℚ M]

abbrev fixedQuad : IntermediateField ℚ ℂ := M ⊔ QuadField d

instance : NumberField (fixedQuad d M) := numberField_of_fd _
instance : IsGalois ℚ (fixedQuad d M) := ⟨⟩

def quadRes : (fixedQuad d M ≃ₐ[ℚ] fixedQuad d M) →*
    (M ≃ₐ[ℚ] M) × (QuadField d ≃ₐ[ℚ] QuadField d) :=
  restrictNormalHomSupProd M (QuadField d)

lemma quadRes_injective : Function.Injective (quadRes d M) := restrictNormalHomSupProd_injective _ _

lemma quadRes_bijective (hc : IsCoprime (discr M) (discr (QuadField d))) :
    Function.Bijective (quadRes d M) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨quadRes_injective d M, ?_⟩
  rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank,
    IsGalois.card_aut_eq_finrank, finrank_sup_of_isCoprime_discr M (QuadField d) hc]

lemma quadRes_fst_apply (g : fixedQuad d M ≃ₐ[ℚ] fixedQuad d M) (x : M) :
    (((quadRes d M g).1 x : M) : ℂ) = ((g (inclusion le_sup_left x) : fixedQuad d M) : ℂ) := by
  letI : Algebra M (fixedQuad d M) := (inclusion le_sup_left).toAlgebra
  exact congrArg Subtype.val (AlgEquiv.restrictNormal_commutes g M x)

set_option maxHeartbeats 4000000 in
lemma quadRes_snd_apply (g : fixedQuad d M ≃ₐ[ℚ] fixedQuad d M) (x : QuadField d) :
    (((quadRes d M g).2 x : QuadField d) : ℂ) = ((g (inclusion le_sup_right x) : fixedQuad d M) : ℂ) := by
  letI : Algebra (QuadField d) (fixedQuad d M) := (inclusion le_sup_right).toAlgebra
  have h := AlgEquiv.restrictNormal_commutes g (QuadField d) x
  simp only [quadRes, restrictNormalHomSupProd_apply, AlgEquiv.restrictNormalHom_apply]
  exact congrArg Subtype.val h

def fixedQuad_s : 𝓞 (fixedQuad d M) := intIncl le_sup_right (QuadField.sqrtNegDInt d)

lemma fixedQuad_s_coe : ((fixedQuad_s d M : fixedQuad d M) : ℂ) =
    Complex.I * √(d : ℝ) := by
  rw [fixedQuad_s, coe_intIncl]
  change (((2 * QuadField.c₀ d - 1 : 𝓞 (QuadField d)) : QuadField d) : ℂ) = _
  have h : ((QuadField.sqrtNegDInt d : 𝓞 (QuadField d)) : QuadField d) = QuadField.sqrtNegD d := by
    simp only [QuadField.sqrtNegDInt, map_sub, map_mul, map_one, map_ofNat, QuadField.coe_c₀]
    ring
  exact congrArg Subtype.val h

lemma fixedQuad_different (hc : IsCoprime (discr M) (discr (QuadField d)))
    {γ : 𝓞 M} (hγ : differentIdeal ℤ (𝓞 M) = Ideal.span {γ}) :
    differentIdeal ℤ (𝓞 (fixedQuad d M)) = Ideal.span {intIncl le_sup_left γ * fixedQuad_s d M} :=
  differentIdeal_sup hc hγ (QuadField.different_eq_span_and_adjoin_c₀ d).1

lemma fixedQuad_res_conj : (quadRes d M (conjQ.restrictNormal (fixedQuad d M))).1 =
    conjQ.restrictNormal M := by
  ext x
  rw [quadRes_fst_apply]
  exact (AlgEquiv.restrictNormal_commutes conjQ (fixedQuad d M) (inclusion le_sup_left x)).trans
    (AlgEquiv.restrictNormal_commutes conjQ M x).symm

lemma fixedQuad_res_injOn (g : fixedQuad d M ≃ₐ[ℚ] fixedQuad d M)
    (hg : (quadRes d M g).1 = 1) (hs : g (fixedQuad_s d M : fixedQuad d M) = fixedQuad_s d M) : g = 1 := by
  apply quadRes_injective d M
  rw [map_one]
  refine Prod.ext hg ?_
  have he : (quadRes d M g).2 (QuadField.sqrtNegD d) = QuadField.sqrtNegD d := by
    apply Subtype.val_injective
    rw [quadRes_snd_apply]
    have hs' : inclusion (le_sup_right : QuadField d ≤ fixedQuad d M) (QuadField.sqrtNegD d) =
        (fixedQuad_s d M : fixedQuad d M) := Subtype.ext ((fixedQuad_s_coe d M).symm)
    rw [hs', hs, fixedQuad_s_coe, QuadField.sqrtNegD_coe]
  apply AlgEquiv.coe_toAlgHom_injective
  change ((quadRes d M g).2 : QuadField d →ₐ[ℚ] QuadField d) = (1 : QuadField d ≃ₐ[ℚ] QuadField d).toAlgHom
  have hgen : Algebra.adjoin ℚ {QuadField.sqrtNegD d} = ⊤ := by
    change Algebra.adjoin ℚ {AdjoinSimple.gen ℚ (Complex.I * √(d : ℝ))} = ⊤
    rw [← adjoin_simple_eq_top_iff_of_isAlgebraic
      ((AdjoinSimple.isIntegral_gen ℚ _).2 (QuadField.isIntegral_sqrtNegD d)).isAlgebraic]
    apply lift_injective
    rw [lift_adjoin_simple, lift_top]
    rfl
  exact AlgHom.ext_of_adjoin_eq_top hgen (fun x hx ↦ by
    rw [Set.mem_singleton_iff] at hx; subst x; exact he)

lemma fixedQuad_res_frob {p : ℕ} (hp : p.Prime) (hu : ¬(p : ℤ) ∣ discr M)
    (Q : Ideal (𝓞 (fixedQuad d M))) [Q.IsPrime] (hpQ : (p : 𝓞 (fixedQuad d M)) ∈ Q)
    (g : fixedQuad d M ≃ₐ[ℚ] fixedQuad d M) (hg : ClassField.IsFrobAt g Q p) :
    ∃ τ : M ≃ₐ[ℚ] M, (quadRes d M g).1 = τ * ClassField.frobRat M p * τ⁻¹ := by
  letI : Algebra M (fixedQuad d M) := (inclusion le_sup_left).toAlgebra
  haveI : IsScalarTower ℚ M (fixedQuad d M) := IsScalarTower.of_algebraMap_eq' rfl
  exact frobRat_conj_of_isFrobAt M hp hu (Q.comap (algebraMap (𝓞 M) (𝓞 (fixedQuad d M))))
    (by rw [Ideal.mem_comap, map_natCast]; exact hpQ) _ (ClassField.IsFrobAt.restrictNormal hg)

/-- The nontrivial automorphism of the quadratic factor belongs to inertia above `d`. -/
theorem exists_fixedQuad_inertia (hc : IsCoprime (discr M) (discr (QuadField d))) :
    ∃ j : fixedQuad d M ≃ₐ[ℚ] fixedQuad d M,
      (quadRes d M j).1 = 1 ∧ j (fixedQuad_s d M : fixedQuad d M) = -(fixedQuad_s d M : fixedQuad d M) ∧
      ∀ Q : Ideal (𝓞 (fixedQuad d M)), Q.IsPrime → (d : 𝓞 (fixedQuad d M)) ∈ Q →
        ∀ x : 𝓞 (fixedQuad d M), j • x - x ∈ Q := by
  classical
  obtain ⟨j, hj⟩ := (quadRes_bijective d M hc).2 (1, conjQ.restrictNormal (QuadField d))
  have hj₁ := congrArg Prod.fst hj
  have hj₂ := congrArg Prod.snd hj
  have hs : j (fixedQuad_s d M : fixedQuad d M) = -(fixedQuad_s d M : fixedQuad d M) := by
    apply Subtype.val_injective
    have hx : inclusion (le_sup_right : QuadField d ≤ fixedQuad d M) (QuadField.sqrtNegD d) =
        (fixedQuad_s d M : fixedQuad d M) := Subtype.ext ((fixedQuad_s_coe d M).symm)
    rw [← hx, ← quadRes_snd_apply, hj₂]
    have h := AlgEquiv.restrictNormal_commutes conjQ (QuadField d) (QuadField.sqrtNegD d)
    change (((conjQ.restrictNormal (QuadField d)) (QuadField.sqrtNegD d) : QuadField d) : ℂ) = _
    exact h.trans (by rw [conjQ_apply]; change starRingEnd ℂ (Complex.I * √(d : ℝ)) = -(Complex.I * √(d : ℝ)); exact conj_sqrt_mul_I d)
  refine ⟨j, hj₁, hs, fun Q hQ hdQ x ↦ ?_⟩
  letI : Q.IsPrime := hQ
  letI : IsGaloisGroup (fixedQuad d M ≃ₐ[ℚ] fixedQuad d M) ℤ (𝓞 (fixedQuad d M)) :=
    IsGaloisGroup.of_isFractionRing _ ℤ (𝓞 (fixedQuad d M)) ℚ (fixedQuad d M)
  let p : Ideal ℤ := Q.under ℤ
  have hd : d.Prime := Fact.out
  letI : Q.IsMaximal := hQ.isMaximal (by intro h; rw [h, Ideal.mem_bot] at hdQ; exact hd.ne_zero (by exact_mod_cast hdQ))
  have hp : p = Ideal.span {(d : ℤ)} := ClassField.under_eq_span_of_mem hd hdQ
  letI : Q.LiesOver p := ⟨rfl⟩
  letI : p.IsPrime := Ideal.comap_isPrime _ Q
  have hram : ¬ Algebra.IsUnramifiedAt ℤ Q := by
    intro h
    letI := h
    have hnd := (NumberField.not_dvd_discr_iff_forall_mem (fixedQuad d M) (𝓞 (fixedQuad d M))
      (Nat.prime_iff_prime_int.1 hd))
    have hh : (d : ℤ) ∣ discr (fixedQuad d M) := by
      apply Int.natCast_dvd.2
      rw [natAbs_discr_sup hc, natAbs_discr_quad d]
      exact dvd_mul_of_dvd_left (dvd_pow_self _ Module.finrank_pos.ne') _
    have : ¬ (d : ℤ) ∣ discr (fixedQuad d M) := hnd.2 fun R hR hdR ↦ by
      letI : R.IsPrime := hR
      letI : R.IsMaximal := hR.isMaximal (by intro h; rw [h, Ideal.mem_bot] at hdR; exact hd.ne_zero (by exact_mod_cast hdR))
      have hR' : R.under ℤ = p := (ClassField.under_eq_span_of_mem hd (by simpa using hdR)).trans hp.symm
      letI : R.LiesOver p := ⟨hR'.symm⟩
      letI : Q.LiesOver p := ⟨rfl⟩
      rw [← Ideal.ramificationIdx_eq_one_iff, ← Ideal.ramificationIdxIn_eq_ramificationIdx p R
        (fixedQuad d M ≃ₐ[ℚ] fixedQuad d M), Ideal.ramificationIdxIn_eq_ramificationIdx p Q
        (fixedQuad d M ≃ₐ[ℚ] fixedQuad d M)]
      exact Ideal.ramificationIdx_eq_one Q ℤ
    exact this hh
  have hcard : 1 < Nat.card (Q.inertia (fixedQuad d M ≃ₐ[ℚ] fixedQuad d M)) := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn p Q,
      Ideal.ramificationIdxIn_eq_ramificationIdx p Q (fixedQuad d M ≃ₐ[ℚ] fixedQuad d M)]
    have hpos := Q.ramificationIdx_pos ℤ
    have hne : Q.ramificationIdx ℤ ≠ 1 := fun h ↦ hram (Ideal.ramificationIdx_eq_one_iff.mp h)
    omega
  obtain ⟨g, hg, hg1⟩ : ∃ g : fixedQuad d M ≃ₐ[ℚ] fixedQuad d M,
      g ∈ Q.inertia _ ∧ g ≠ 1 := by
    by_contra! h
    have he : Q.inertia (fixedQuad d M ≃ₐ[ℚ] fixedQuad d M) = ⊥ := by
      ext g; exact ⟨h g, fun hg ↦ by rw [Subgroup.mem_bot.mp hg]; exact Subgroup.one_mem _⟩
    exact (not_le_of_gt hcard) ((Q.inertia (fixedQuad d M ≃ₐ[ℚ] fixedQuad d M)).card_le_one_iff_eq_bot.mpr he)
  letI : Algebra M (fixedQuad d M) := (inclusion le_sup_left).toAlgebra
  haveI : IsScalarTower ℚ M (fixedQuad d M) := IsScalarTower.of_algebraMap_eq' rfl
  let R := Q.comap (algebraMap (𝓞 M) (𝓞 (fixedQuad d M)))
  have hRd : (d : 𝓞 M) ∈ R := by rw [Ideal.mem_comap, map_natCast]; exact hdQ
  have hu : ¬(d : ℤ) ∣ discr M := by
    intro h
    have h' : (d : ℤ) ∣ discr (QuadField d) := Int.natCast_dvd.2 (by rw [natAbs_discr_quad])
    obtain ⟨a, b, hab⟩ := hc
    exact (Nat.prime_iff_prime_int.1 hd).not_unit (isUnit_of_dvd_one (hab ▸ dvd_add (dvd_mul_of_dvd_right h a) (dvd_mul_of_dvd_right h' b)))
  have hgu : (quadRes d M g).1 = 1 := by
    haveI : R.IsPrime := Ideal.comap_isPrime _ Q
    letI : Algebra.IsUnramifiedAt ℤ R := (NumberField.not_dvd_discr_iff_forall_mem M (𝓞 M)
      (Nat.prime_iff_prime_int.1 hd)).1 hu R inferInstance (by simpa using hRd)
    have hres (y : 𝓞 M) : (quadRes d M g).1 • y - y ∈ R := by
      rw [Ideal.mem_comap, map_sub]
      have hmap : algebraMap (𝓞 M) (𝓞 (fixedQuad d M)) ((quadRes d M g).1 • y) =
          g • algebraMap (𝓞 M) (𝓞 (fixedQuad d M)) y := by
        apply RingOfIntegers.ext
        exact AlgEquiv.restrictNormal_commutes g M (y : M)
      rw [hmap]
      exact hg _
    letI : R.IsMaximal := (inferInstance : R.IsPrime).isMaximal (by intro h; rw [h, Ideal.mem_bot] at hRd; exact hd.ne_zero (by exact_mod_cast hRd))
    obtain ⟨f, hf, -⟩ := ClassField.exists_isFrobAt_rat R hd hRd
    have hgf : ClassField.IsFrobAt ((quadRes d M g).1 * f) R d := fun y ↦ by
      rw [mul_smul, ← sub_add_sub_cancel (((quadRes d M g).1) • (f • y)) (f • y) (y ^ d)]
      exact R.add_mem (hres _) (hf _)
    have hbase : Nat.card (ℤ ⧸ R.under ℤ) = d := by
      rw [ClassField.under_eq_span_of_mem hd hRd, Int.card_ideal_quot]
    have hA : (MulSemiringAction.toAlgHom ℤ (𝓞 M) ((quadRes d M g).1 * f)).IsArithFrobAt R :=
      fun y ↦ by rw [hbase]; exact hgf y
    have hB : (MulSemiringAction.toAlgHom ℤ (𝓞 M) f).IsArithFrobAt R := fun y ↦ by rw [hbase]; exact hf y
    have he := hA.eq_of_isUnramifiedAt hB R.primeCompl_le_nonZeroDivisors
    have he' : (quadRes d M g).1 * f = f := by
      apply (galRestrict ℤ ℚ M (𝓞 M)).injective
      ext y
      have hy := congrArg (fun a : 𝓞 M →ₐ[ℤ] 𝓞 M ↦ a y) he
      simp only [MulSemiringAction.toAlgHom_apply] at hy
      rw [← ClassField.smul_eq_galRestrict_int, ← ClassField.smul_eq_galRestrict_int]
      exact congrArg (fun z : 𝓞 M ↦ ((z : M) : ℂ)) hy
    exact mul_right_cancel (he'.trans (one_mul f).symm)
  have hgs : g (fixedQuad_s d M : fixedQuad d M) = -(fixedQuad_s d M : fixedQuad d M) := by
    have hsq : (fixedQuad_s d M : fixedQuad d M) ^ 2 = -(d : fixedQuad d M) := by
      apply Subtype.val_injective
      change ((fixedQuad_s d M : fixedQuad d M) : ℂ) ^ 2 = -(d : ℂ)
      rw [fixedQuad_s_coe, sqrt_mul_I_sq]
    have hsq' : (g (fixedQuad_s d M : fixedQuad d M)) ^ 2 = (fixedQuad_s d M : fixedQuad d M) ^ 2 := by
      rw [← map_pow, hsq, map_neg, map_natCast]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with h | h
    · exact (hg1 (fixedQuad_res_injOn d M g hgu h)).elim
    · exact h
  have hgj : g = j := by
    have h₁ : (quadRes d M (j⁻¹ * g)).1 = 1 := by rw [map_mul, map_inv]; simp [hj₁, hgu]
    have h₂ : (j⁻¹ * g) (fixedQuad_s d M : fixedQuad d M) = (fixedQuad_s d M : fixedQuad d M) := by
      rw [AlgEquiv.mul_apply, hgs, ← hs]; exact j.symm_apply_apply _
    exact (inv_mul_eq_one.mp (fixedQuad_res_injOn d M _ h₁ h₂)).symm
  exact hgj ▸ hg x

end RealQuadraticHecke.Host
