import K.ClassField.RayClass

/-!
# Signs at the real places of a real quadratic field and the infinity type

* `ClassField.exists_sign_element`: for a nonzero ideal `𝔣` and a place `v` there is `a ≡ 1 mod 𝔣`
  negative at `v` and positive at the other place.
* `ClassField.exists_hasInfinityType`: every finite-order Hecke character of a real quadratic field
  has an infinity type `e : InfinitePlace K → {0, 1}`.
-/

noncomputable section

open NumberField

universe u

namespace RealQuadraticHecke.ClassField

open FiniteOrderHeckeCharacter

variable {K : Type u} [Field K] [NumberField K]

lemma card_infinitePlace_eq_two (hK : IsRealQuadraticField K) :
    Fintype.card (InfinitePlace K) = 2 := by
  have h1 := NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces (K := K)
  have h2 := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank (K := K)
  have hc : NumberField.InfinitePlace.nrComplexPlaces K = 0 :=
    Fintype.card_eq_zero_iff.mpr ⟨fun ⟨v, hv⟩ ↦
      (NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr hv) (hK.2 v)⟩
  have h3 := hK.1
  omega

lemma exists_other_place (hK : IsRealQuadraticField K) (v : InfinitePlace K) :
    ∃ w : InfinitePlace K, w ≠ v ∧ ∀ u : InfinitePlace K, u = v ∨ u = w := by
  classical
  have hcard := card_infinitePlace_eq_two hK
  obtain ⟨w, hwv⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
  refine ⟨w, hwv, fun u ↦ ?_⟩
  by_contra h
  push_neg at h
  obtain ⟨huv, huw⟩ := h
  have h3 : ({u, v, w} : Finset (InfinitePlace K)).card = 3 :=
    Finset.card_eq_three.mpr ⟨u, v, w, huv, huw, hwv.symm, rfl⟩
  have := Finset.card_le_univ ({u, v, w} : Finset (InfinitePlace K))
  rw [h3, hcard] at this
  omega

/-- The value of `x` at the real place `v`. -/
def rv (hK : IsRealQuadraticField K) (v : InfinitePlace K) : K →+* ℝ :=
  InfinitePlace.embedding_of_isReal (hK.2 v)

lemma re_embedding_eq_rv (hK : IsRealQuadraticField K) (v : InfinitePlace K) (x : K) :
    (v.embedding x).re = rv hK v x := by
  rw [rv, ← InfinitePlace.embedding_of_isReal_apply (hK.2 v), Complex.ofReal_re]

lemma rv_ne_zero (hK : IsRealQuadraticField K) (v : InfinitePlace K) {x : K} (hx : x ≠ 0) :
    rv hK v x ≠ 0 :=
  (map_ne_zero (rv hK v)).mpr hx

lemma exists_rv_ne (hK : IsRealQuadraticField K) {v w : InfinitePlace K} (hvw : w ≠ v) :
    ∃ θ : 𝓞 K, rv hK v (θ : K) ≠ rv hK w (θ : K) := by
  have hemb : v.embedding ≠ w.embedding := fun h ↦ hvw (by
    rw [← InfinitePlace.mk_embedding v, ← InfinitePlace.mk_embedding w, h])
  have hrv : rv hK v ≠ rv hK w := fun h ↦ hemb (by
    ext x
    rw [← InfinitePlace.embedding_of_isReal_apply (hK.2 v),
      ← InfinitePlace.embedding_of_isReal_apply (hK.2 w)]
    exact congrArg (fun f : K →+* ℝ ↦ ((f x : ℝ) : ℂ)) h)
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hrv
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  by_contra hall
  push_neg at hall
  apply hx
  rw [map_div₀, map_div₀]
  have ha := hall a
  have hb' := hall b
  simp only [RingOfIntegers.coe_eq_algebraMap] at ha hb'
  rw [ha, hb']

/-- An element `≡ 1 mod 𝔣`, negative at `v` and positive at the other real place. -/
lemma exists_sign_element (hK : IsRealQuadraticField K) {𝔣 : Ideal (𝓞 K)} (h𝔣 : 𝔣 ≠ ⊥)
    (v : InfinitePlace K) :
    ∃ a : 𝓞 K, a - 1 ∈ 𝔣 ∧ rv hK v (a : K) < 0 ∧ ∀ u : InfinitePlace K, u ≠ v →
      0 < rv hK u (a : K) := by
  obtain ⟨w, hwv, hall⟩ := exists_other_place hK v
  obtain ⟨θ₀, hθ₀⟩ := exists_rv_ne hK hwv
  -- choose `θ` with `rv w θ > rv v θ`
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝓞 K, rv hK v (θ : K) < rv hK w (θ : K) := by
    rcases lt_or_gt_of_ne hθ₀ with h | h
    · exact ⟨θ₀, h⟩
    · refine ⟨-θ₀, ?_⟩
      show rv hK v (-(θ₀ : K)) < rv hK w (-(θ₀ : K))
      simp only [map_neg]
      linarith
  set δ : ℝ := rv hK w (θ : K) - rv hK v (θ : K) with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  set m : ℤ := ⌈2 / δ⌉ with hm
  have hmδ : 2 ≤ (m : ℝ) * δ := by
    have : 2 / δ ≤ (m : ℝ) := Int.le_ceil _
    calc (2 : ℝ) = 2 / δ * δ := by field_simp
      _ ≤ (m : ℝ) * δ := mul_le_mul_of_nonneg_right this hδpos.le
  set k : ℤ := ⌈-(m : ℝ) * rv hK w (θ : K)⌉ with hk
  have hk1 : -(m : ℝ) * rv hK w (θ : K) ≤ k := Int.le_ceil _
  have hk2 : (k : ℝ) < -(m : ℝ) * rv hK w (θ : K) + 1 := Int.ceil_lt_add_one _
  set n : ℕ := Ideal.absNorm 𝔣 with hn
  have hnpos : (1 : ℝ) ≤ n := by exact_mod_cast absNorm_pos_of_ne_bot h𝔣
  refine ⟨1 + (n : 𝓞 K) * ((k : 𝓞 K) + (m : 𝓞 K) * θ), ?_, ?_, ?_⟩
  · have : (1 + (n : 𝓞 K) * ((k : 𝓞 K) + (m : 𝓞 K) * θ)) - 1 =
        (n : 𝓞 K) * ((k : 𝓞 K) + (m : 𝓞 K) * θ) := by ring
    rw [this]
    exact 𝔣.mul_mem_right _ (Ideal.absNorm_mem 𝔣)
  · have hval : rv hK v ((1 + (n : 𝓞 K) * ((k : 𝓞 K) + (m : 𝓞 K) * θ) : 𝓞 K) : K) =
        1 + n * (k + m * rv hK v (θ : K)) := by
      push_cast; simp
    rw [hval]
    have h1 : (k : ℝ) + m * rv hK v (θ : K) < -1 := by nlinarith
    nlinarith
  · intro u hu
    rcases hall u with rfl | rfl
    · exact absurd rfl hu
    · have hval : rv hK u ((1 + (n : 𝓞 K) * ((k : 𝓞 K) + (m : 𝓞 K) * θ) : 𝓞 K) : K) =
          1 + n * (k + m * rv hK u (θ : K)) := by
        push_cast; simp
      rw [hval]
      have h1 : 0 ≤ (k : ℝ) + m * rv hK u (θ : K) := by linarith
      positivity

lemma coeff_prod (ψ : FiniteOrderHeckeCharacter K) {ι : Type*} (s : Finset ι)
    (I : ι → Ideal (𝓞 K)) : ψ.coeff (∏ i ∈ s, I i) = ∏ i ∈ s, ψ.coeff (I i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ψ.coeff_top, Ideal.one_eq_top]
  | insert i s his ih => rw [Finset.prod_insert his, Finset.prod_insert his, ψ.coeff_mul, ih]

/-- Every finite-order Hecke character of a real quadratic field has an infinity type. -/
theorem exists_hasInfinityType (hK : IsRealQuadraticField K) (ψ : FiniteOrderHeckeCharacter K) :
    ∃ e : InfinitePlace K → ℕ, (∀ v, e v < 2) ∧ ψ.HasInfinityType e := by
  classical
  choose a ha1 haneg hapos using fun v ↦ exists_sign_element hK ψ.conductor_ne_bot v
  have hane : ∀ v, a v ≠ 0 := fun v h ↦ by
    have := haneg v; rw [h] at this; simp at this
  -- the values at the sign elements are `± 1`
  have hsq : ∀ v, ψ.coeff (Ideal.span {a v}) ^ 2 = 1 := by
    intro v
    rw [sq, ← ψ.coeff_mul, Ideal.span_singleton_mul_span_singleton]
    refine ψ.principal_trivial _ (mul_ne_zero (hane v) (hane v)) ?_ (fun u _ ↦ ?_)
    · have : a v * a v - 1 = (a v - 1) * a v + (a v - 1) := by ring
      rw [this]; exact ψ.conductor.add_mem (ψ.conductor.mul_mem_right _ (ha1 v)) (ha1 v)
    · show 0 < (u.embedding ((a v : K) * (a v : K))).re
      rw [re_embedding_eq_rv hK, map_mul]
      exact mul_self_pos.mpr (rv_ne_zero hK u (by exact_mod_cast hane v))
  have hpm : ∀ v, ψ.coeff (Ideal.span {a v}) = 1 ∨ ψ.coeff (Ideal.span {a v}) = -1 :=
    fun v ↦ mul_self_eq_one_iff.mp (by rw [← sq]; exact hsq v)
  let e : InfinitePlace K → ℕ := fun v ↦ if ψ.coeff (Ideal.span {a v}) = 1 then 0 else 1
  have hev : ∀ v, ((-1 : ℂ)) ^ (e v) = ψ.coeff (Ideal.span {a v}) := by
    intro v
    rcases hpm v with h | h
    · simp only [e, if_pos h, pow_zero, h]
    · have hne : ψ.coeff (Ideal.span {a v}) ≠ 1 := by
        rw [h]; norm_num
      simp only [e, if_neg hne, pow_one, h]
  refine ⟨e, fun v ↦ by simp only [e]; split_ifs <;> norm_num, ?_⟩
  intro x hx hmod
  set N : Finset (InfinitePlace K) := Finset.univ.filter (fun v ↦ ¬ 0 < rv hK v (x : K)) with hN
  set b : 𝓞 K := x * ∏ v ∈ N, a v with hb
  have hrvb : ∀ u, rv hK u (b : K) = rv hK u (x : K) * ∏ v ∈ N, rv hK u (a v : K) := by
    intro u
    rw [hb]
    push_cast
    rw [map_mul, map_prod]
  have hbpos : ∀ u, 0 < rv hK u (b : K) := by
    intro u
    rw [hrvb]
    by_cases hu : u ∈ N
    · have hxu : rv hK u (x : K) < 0 := by
        have h1 := (Finset.mem_filter.mp hu).2
        have h2 := rv_ne_zero hK u (show (x : K) ≠ 0 by exact_mod_cast hx)
        push_neg at h1
        exact lt_of_le_of_ne h1 h2
      rw [← Finset.mul_prod_erase N _ hu]
      have hrest : 0 < ∏ v ∈ N.erase u, rv hK u (a v : K) :=
        Finset.prod_pos fun v hv ↦ hapos v u (Finset.ne_of_mem_erase hv).symm
      nlinarith [haneg u, mul_pos_of_neg_of_neg hxu (haneg u)]
    · have hxu : 0 < rv hK u (x : K) := by
        by_contra h
        exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      refine mul_pos hxu (Finset.prod_pos fun v hv ↦ hapos v u ?_)
      rintro rfl
      exact hu hv
  have hb1 : b - 1 ∈ ψ.conductor := by
    have key : ∀ s : Finset (InfinitePlace K), (∏ v ∈ s, a v) - 1 ∈ ψ.conductor := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s his ih =>
        rw [Finset.prod_insert his]
        have : a i * ∏ v ∈ s, a v - 1 = a i * ((∏ v ∈ s, a v) - 1) + (a i - 1) := by ring
        rw [this]
        exact ψ.conductor.add_mem (ψ.conductor.mul_mem_left _ ih) (ha1 i)
    have : b - 1 = x * ((∏ v ∈ N, a v) - 1) + (x - 1) := by rw [hb]; ring
    rw [this]
    exact ψ.conductor.add_mem (ψ.conductor.mul_mem_left _ (key N)) hmod
  have hbne : b ≠ 0 := by
    obtain ⟨u⟩ := (inferInstance : Nonempty (InfinitePlace K))
    intro h0
    have := hbpos u
    rw [h0] at this
    simp at this
  have hψb : ψ.coeff (Ideal.span {b}) = 1 :=
    ψ.principal_trivial b hbne hb1 (fun u _ ↦ by rw [re_embedding_eq_rv hK]; exact hbpos u)
  rw [hb, ← Ideal.span_singleton_mul_span_singleton, ← Ideal.prod_span_singleton,
    ψ.coeff_mul, coeff_prod] at hψb
  set c : ℂ := ∏ v ∈ N, ψ.coeff (Ideal.span {a v}) with hc
  have hcc : c * c = 1 := by
    rw [hc, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun v _ ↦ by rw [← sq]; exact hsq v
  have hψx : ψ.coeff (Ideal.span {x}) = c := by
    calc ψ.coeff (Ideal.span {x}) = ψ.coeff (Ideal.span {x}) * (c * c) := by rw [hcc, mul_one]
      _ = (ψ.coeff (Ideal.span {x}) * c) * c := by ring
      _ = c := by rw [hψb, one_mul]
  rw [hψx]
  simp_rw [re_embedding_eq_rv hK]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v ↦ 0 < rv hK v (x : K))]
  rw [Finset.prod_eq_one (fun v hv ↦ by rw [if_pos (Finset.mem_filter.mp hv).2, one_pow]),
    one_mul, hc]
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  rw [if_neg (Finset.mem_filter.mp hv).2, hev v]

end RealQuadraticHecke.ClassField
