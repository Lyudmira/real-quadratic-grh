import K.Host.RelFrameOrthogonal

/-! Completion of any prescribed finite family to a rational weighted frame. -/

noncomputable section
open Algebra Finset ComplexConjugate

namespace RealQuadraticHecke.Host

variable {L : Type} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]

lemma exists_weighted_completion {A I : Type} [Fintype A] [Fintype I]
    (r : A → L) (b : Module.Basis I ℚ L) (w : I → ℚ) (hw : ∀ i, 0 < w i)
    (hg : ∀ σ τ : L →ₐ[ℚ] ℂ,
      ∑ i, (w i : ℂ) * σ (b i) * conj (τ (b i)) = if σ = τ then 1 else 0) :
    ∃ (T : ℕ) (v : (A × I × I) ⊕ I → L) (k : (A × I × I) ⊕ I → ℚ),
      1 < T ∧ (∀ i, 0 ≤ k i) ∧ ∀ σ τ : L →ₐ[ℚ] ℂ,
      2 * (∑ a, σ (r a) * conj (τ (r a))) +
        ∑ i, (k i : ℂ) * σ (v i) * conj (τ (v i)) = if σ = τ then (T : ℂ) else 0 := by
  classical
  let c : A → I → ℚ := fun a i ↦ b.repr (r a) i
  let x : A → I → L := fun a i ↦ c a i • b i
  let d : I → ℚ := fun i ↦ 2 * Fintype.card I * ∑ a, c a i ^ 2
  obtain ⟨T,hT⟩ := exists_nat_gt (2 + ∑ i, d i / w i)
  have hd (i : I) : 0 ≤ d i := by positivity
  have hT1 : 1 < T := by
    have hsum : 0 ≤ ∑ i, d i / w i := sum_nonneg fun i _ ↦ div_nonneg (hd i) (hw i).le
    exact_mod_cast (show (1 : ℚ) < T by linarith)
  have hTW (i : I) : d i ≤ (T : ℚ) * w i := by
    apply (div_le_iff₀ (hw i)).1
    have hle : d i / w i ≤ ∑ j, d j / w j := single_le_sum (fun j _ ↦ div_nonneg (hd j) (hw j).le) (mem_univ i)
    linarith
  let v : (A × I × I) ⊕ I → L := Sum.elim (fun a ↦ x a.1 a.2.1 - x a.1 a.2.2) b
  let k : (A × I × I) ⊕ I → ℚ := Sum.elim (fun _ ↦ 1) (fun i ↦ T * w i - d i)
  refine ⟨T,v,k,hT1,?_ ,fun σ τ ↦ ?_⟩
  · rintro (i | i)
    · exact zero_le_one
    · exact sub_nonneg.mpr (hTW i)
  have hx (a : A) : ∑ i, x a i = r a := b.sum_repr _
  have hpair (a : A) :
      2 * (σ (r a) * conj (τ (r a))) +
        ∑ i, ∑ j, σ (x a i - x a j) * conj (τ (x a i - x a j)) =
      2 * Fintype.card I * ∑ i, σ (x a i) * conj (τ (x a i)) := by
    have h := sum_pair_differences (fun i ↦ σ (x a i)) (fun i ↦ conj (τ (x a i)))
    simp only [← map_sum, hx, ← map_sub] at h
    linear_combination h
  have hxx (a : A) (i : I) : σ (x a i) * conj (τ (x a i)) =
      (c a i : ℂ) ^ 2 * σ (b i) * conj (τ (b i)) := by
    simp [x,Algebra.smul_def]; ring
  have hsum : 2 * (∑ a, σ (r a) * conj (τ (r a))) +
      ∑ a, ∑ i, ∑ j, σ (x a i - x a j) * conj (τ (x a i - x a j)) =
      ∑ i, (d i : ℂ) * σ (b i) * conj (τ (b i)) := by
    calc
      _ = ∑ a, (2 * (σ (r a) * conj (τ (r a))) +
        ∑ i, ∑ j, σ (x a i - x a j) * conj (τ (x a i - x a j))) := by rw [sum_add_distrib, mul_sum]
      _ = ∑ a, 2 * Fintype.card I * ∑ i, σ (x a i) * conj (τ (x a i)) := sum_congr rfl fun a _ ↦ hpair a
      _ = ∑ i, (d i : ℂ) * σ (b i) * conj (τ (b i)) := by
        simp only [hxx, mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        simp only [d, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_sum, Rat.cast_pow]
        simp only [mul_sum,sum_mul]
        apply sum_congr rfl; intro a _; ring
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, v, k, Sum.elim_inl, Sum.elim_inr, Rat.cast_one, one_mul]
  rw [← add_assoc, hsum, ← sum_add_distrib]
  calc
    _ = (T : ℂ) * ∑ i, (w i : ℂ) * σ (b i) * conj (τ (b i)) := by
      rw [mul_sum]
      apply sum_congr rfl; intro i _; push_cast; ring
    _ = _ := by rw [hg]; split <;> simp_all

end RealQuadraticHecke.Host
