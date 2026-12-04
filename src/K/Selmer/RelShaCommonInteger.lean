import K.Selmer.RelShaZero
import K.Selmer.RelShaClassNumber

/-!
# Combining positive-weight length bounds with the class number

The factors can be chosen separately for each weight, but must not depend
on the coefficient prime or the depth. This lemma isolates the purely
algebraic and logarithmic part of that construction.
-/

noncomputable section

open NumberField IsDiscreteValuationRing Finset

namespace RealQuadraticHecke.RelSha

theorem exists_common_integer_of_positive_weights (E : Type) [Field E] [NumberField E]
    [IsCMField E] [Algebra E Ω] (t : ℕ) (B : ℕ → ℝ)
    (h : ∀ e ∈ Ioo 0 t, ∃ X : ℕ, X ≠ 0 ∧ Real.log (X : ℝ) ≤ B e ∧
      ∀ l [ThePrime l] O [CommRing O] [PadicIntegerRing O l] n,
        Module.length O (shaOdd l E O e n) ≤ addVal O (X : O)) :
    ∃ X : ℕ, X ≠ 0 ∧ Real.log (X : ℝ) ≤
      4 * Module.finrank ℚ E + Real.log |(discr E : ℝ)| + ∑ e ∈ Ioo 0 t, B e ∧
      ∀ l [ThePrime l] O [CommRing O] [PadicIntegerRing O l] e, e < t → ∀ n,
        Module.length O (shaOdd l E O e n) ≤ addVal O (X : O) := by
  classical
  choose Y hY0 hYlog hY using h
  let Z (e : ℕ) : ℕ := if he : e ∈ Ioo 0 t then Y e he else 1
  have hZ0 (e : ℕ) : Z e ≠ 0 := by
    dsimp [Z]
    split
    · exact hY0 _ _
    · decide
  let X : ℕ := classNumber E * ∏ e ∈ Ioo 0 t, Z e
  have hprod : (∏ e ∈ Ioo 0 t, Z e) ≠ 0 := prod_ne_zero_iff.2 fun e _ ↦ hZ0 e
  refine ⟨X, mul_ne_zero (classNumber_ne_zero E) hprod, ?_, ?_⟩
  · dsimp [X]
    push_cast
    rw [Real.log_mul (by exact_mod_cast classNumber_ne_zero E)
      (prod_ne_zero_iff.2 fun e _ ↦ by exact_mod_cast hZ0 e),
      Real.log_prod (fun e _ ↦ by exact_mod_cast hZ0 e)]
    exact add_le_add (log_classNumber_le E) (sum_le_sum fun e he ↦ by
      change Real.log ((Z e : ℕ) : ℝ) ≤ B e
      rw [show Z e = Y e he from dif_pos he]
      exact hYlog e he)
  · intro l _ O _ _ e he n
    obtain rfl | he0 := eq_or_ne e 0
    · exact (length_shaOdd_zero_le_classNumber E l O n).trans
        (addVal_le_iff_dvd.2 (dvd_mul_right (classNumber E) _).natCast)
    · have hm : e ∈ Ioo 0 t := mem_Ioo.2 ⟨Nat.pos_of_ne_zero he0, he⟩
      have hlen : Module.length O (shaOdd l E O e n) ≤ addVal O (Z e : O) := by
        rw [show Z e = Y e hm from dif_pos hm]
        exact hY e hm l O n
      exact hlen.trans (addVal_le_iff_dvd.2 ((dvd_prod_of_mem Z hm).trans
        (dvd_mul_left (∏ e ∈ Ioo 0 t, Z e) (classNumber E))).natCast)

end RealQuadraticHecke.RelSha
