import K.Host.RelFrameComplete

noncomputable section
open Algebra Finset NumberField ComplexConjugate

namespace RealQuadraticHecke.Host

variable {L : Type} [Field L] [NumberField L]

/-- Keep one designated copy of each prescribed vector; the extras consist of
more copies and integral vectors. This form permits subsequent replacement of
the designated dual pairs by their sums. -/
lemma exists_integral_completion {A : Type} [Fintype A] (r : A → L)
    (c : L ≃ₐ[ℚ] L) (hc : ∀ (σ : L →ₐ[ℚ] ℂ) x, σ (c x) = conj (σ x)) :
    ∃ (Q : ℕ) (J : Type) (_ : Fintype J) (v : J → L),
      1 < Q ∧ (∀ j, IsIntegral ℤ (v j) ∨ ∃ a, v j = r a) ∧
      ∀ σ τ : L →ₐ[ℚ] ℂ,
        (∑ a, σ (r a) * conj (τ (r a))) + (∑ j, σ (v j) * conj (τ (v j))) =
          if σ = τ then (Q : ℂ) else 0 := by
  classical
  obtain ⟨b,w,hw,hg⟩ := exists_weighted_basis c hc
  obtain ⟨T,v,k,hT,hk,hv⟩ := exists_weighted_completion r b w hw hg
  let I := (A × Fin (Module.finrank ℚ L) × Fin (Module.finrank ℚ L)) ⊕ Fin (Module.finrank ℚ L)
  haveI : Algebra.IsAlgebraic ℤ L := ⟨fun x ↦ (IsFractionRing.isAlgebraic_iff ℤ ℚ L).mpr (.of_finite ℚ x)⟩
  obtain ⟨D,hD,hint⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (Finset.univ.image v)
  let z : I → L := fun i ↦ D • v i
  have hz (i : I) : IsIntegral ℤ (z i) := hint _ (mem_image_of_mem v (mem_univ i))
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast hD
  obtain ⟨B,hB,m,hm⟩ := exists_nat_multiplicities (fun i : I ↦ k i / (D : ℚ)^2)
    (fun i ↦ div_nonneg (hk i) (sq_nonneg _))
  let J := (A × Fin (2 * B - 1)) ⊕ (Σ i : I, Fin (m i))
  let u : J → L := Sum.elim (fun a ↦ r a.1) (fun i ↦ z i.1)
  refine ⟨B*T,J,inferInstance,u,by nlinarith,?_,?_⟩
  · rintro (i | i)
    · exact Or.inr ⟨i.1,rfl⟩
    · exact Or.inl (hz i.1)
  · intro σ τ
    have hmul (i : I) : (m i : ℂ) * (σ (z i) * conj (τ (z i))) =
        (B : ℂ) * ((k i : ℂ) * σ (v i) * conj (τ (v i))) := by
      have hh := congrArg (fun q : ℚ ↦ (q : ℂ)) (hm i)
      push_cast at hh
      simp only [z, map_zsmul, map_intCast, zsmul_eq_mul, map_mul]
      rw [hh]; field_simp <;> ring
    change _ + (∑ i : (A × Fin (2 * B - 1)) ⊕ (Σ i : I, Fin (m i)), σ (u i) * conj (τ (u i))) = _
    simp only [u,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.sum_prod_type,
      Fintype.sum_sigma,Finset.sum_const,Fintype.card_fin,Finset.card_univ,nsmul_eq_mul]
    simp only [← Finset.mul_sum]
    rw [show (↑(2 * B - 1) : ℂ) = 2 * (B : ℂ) - 1 by
      rw [Nat.cast_sub (by omega),Nat.cast_mul]; norm_num]
    rw [show (∑ i : I, (m i : ℂ) * (σ (z i) * conj (τ (z i)))) =
        (B : ℂ) * ∑ i : I, (k i : ℂ) * σ (v i) * conj (τ (v i)) by
      rw [Finset.mul_sum]; exact sum_congr rfl fun i _ ↦ hmul i]
    have h := hv σ τ
    split_ifs at h ⊢ <;> push_cast <;> linear_combination (B : ℂ) * h

end RealQuadraticHecke.Host
