import K.Host.RelFrameTraceDual

/-! Elementary identities for completing a prescribed finite family to a rational
weighted frame, and converting the weights to multiplicities. -/

noncomputable section
open Finset ComplexConjugate

namespace RealQuadraticHecke.Host

lemma sum_pair_differences {I : Type} [Fintype I] (a b : I → ℂ) :
    2 * (∑ i, a i) * (∑ j, b j) +
      ∑ i, ∑ j, (a i - a j) * (b i - b j) =
    2 * (Fintype.card I : ℂ) * ∑ i, a i * b i := by
  classical
  have h : (∑ i, ∑ j, (a i - a j) * (b i - b j)) =
      ∑ i, ((Fintype.card I : ℂ) * (a i * b i) - a i * (∑ j, b j) -
        (∑ j, a j) * b i + ∑ j, a j * b j) := by
    apply sum_congr rfl
    intro i _
    simp only [sub_mul, mul_sub, sum_sub_distrib, sum_add_distrib, sum_const,
      card_univ, nsmul_eq_mul, mul_sum, sum_mul]
    ring
  rw [h]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_const,
    card_univ, nsmul_eq_mul]
  ring

/-- Nonnegative rational weights have a common positive integral multiplier. -/
lemma exists_nat_multiplicities {I : Type} [Fintype I] (w : I → ℚ)
    (hw : ∀ i, 0 ≤ w i) :
    ∃ D : ℕ, 0 < D ∧ ∃ m : I → ℕ, ∀ i, (m i : ℚ) = D * w i := by
  classical
  let D : ℕ := ∏ i, (w i).den
  have hD : 0 < D := Finset.prod_pos fun i _ ↦ (w i).pos
  have hd (i : I) : (w i).den ∣ D := Finset.dvd_prod_of_mem _ (mem_univ i)
  refine ⟨D,hD,fun i ↦ D / (w i).den * (w i).num.natAbs,fun i ↦ ?_⟩
  have hnum : 0 ≤ (w i).num := Rat.num_nonneg.mpr (hw i)
  have hcast : ((w i).num.natAbs : ℚ) = (w i).num := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum]
  have hmul : (D / (w i).den : ℕ) * (w i).den = D := Nat.div_mul_cancel (hd i)
  have hmul' : ((D / (w i).den : ℕ) : ℚ) * (w i).den = D := by exact_mod_cast hmul
  rw [Nat.cast_mul,hcast]
  have hn : ((w i).den : ℚ) ≠ 0 := by exact_mod_cast (w i).den_nz
  calc
    _ = (D : ℚ) * ((w i).num / (w i).den) := by
      field_simp
      linear_combination ((w i).num : ℚ) * hmul'
    _ = _ := by rw [Rat.num_div_den]

end RealQuadraticHecke.Host
