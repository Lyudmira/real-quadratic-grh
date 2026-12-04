import K.Curve.RelTightFrameExists

/-!
# Tools for the tight frames of the constructed hosts (readable §10.1–10.2)

* `frameGram w m σ τ = ∑ᵢ mᵢ Φ_σ(wᵢ) conj Φ_τ(wᵢ)`, the sum of `IsTightFrame`; it is multiplicative
  for products of families (`frameGram_prod`: the frames of readable §10.2 are tensor products of a
  relative frame with cyclotomic frames), additive for disjoint unions (`frameGram_sum`) and
  homogeneous in the multiplicities (`frameGram_mul_left`).
* `Nat.exists_mul_add_mul_eq_of_coprime`: every `m ≥ s₁ s₂ + (s₁ + s₂) T` is `s₁ X + s₂ Y` with
  `X, Y ≥ T` (the coprime-scalar identity of Fact B.31, readable (10.6)).
* `KHost.mem_Ô_of`: membership in the half-codifferent lattice `E ∩ αÔ` from `γ x ∈ 𝓞_E` and local
  integrality of `x` at the places not dividing the half selector `c_N` (readable (5.21)).
* `KHost.norm_iota_periodFactor_mul`: `|ι(s₁ · conj Φ_τ(v))|_p` is `|ι_τ(γ v)|_p` at a selected
  place and `|ι_τ(v)|_p` otherwise (readable (10.11)); the selection does not depend on `τ`.
-/

noncomputable section

open NumberField ComplexConjugate IsDedekindDomain

namespace RealQuadraticHecke

/-! ### Weighted Gram matrices -/

section Gram

variable {E : Type} [Field E] [CMType E]

/-- The weighted Gram matrix `∑ m_i Φ_σ(w_i) conj Φ_τ(w_i)` of a family `w` (the sum in
`IsTightFrame`). -/
def frameGram {I : Type} [Fintype I] (w : I → E) (m : I → ℕ) (σ τ : InfinitePlace E) : ℂ :=
  ∑ i, (m i : ℂ) * (Φ σ (w i) * conj (Φ τ (w i)))

lemma frameGram_prod {I I' : Type} [Fintype I] [Fintype I'] (w : I → E) (m : I → ℕ)
    (w' : I' → E) (m' : I' → ℕ) (σ τ : InfinitePlace E) :
    frameGram (fun x : I × I' ↦ w x.1 * w' x.2) (fun x ↦ m x.1 * m' x.2) σ τ =
      frameGram w m σ τ * frameGram w' m' σ τ := by
  simp only [frameGram, Fintype.sum_prod_type, map_mul, Nat.cast_mul, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

lemma frameGram_sum {I I' : Type} [Fintype I] [Fintype I'] (w : I → E) (m : I → ℕ)
    (w' : I' → E) (m' : I' → ℕ) (σ τ : InfinitePlace E) :
    frameGram (Sum.elim w w') (Sum.elim m m') σ τ = frameGram w m σ τ + frameGram w' m' σ τ := by
  simp [frameGram, Fintype.sum_sum_type]

lemma frameGram_mul_left {I : Type} [Fintype I] (w : I → E) (m : I → ℕ) (k : ℕ)
    (σ τ : InfinitePlace E) : frameGram w (fun i ↦ k * m i) σ τ = k * frameGram w m σ τ := by
  simp only [frameGram, Nat.cast_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

variable [WeilData E]

lemma isTightFrame_iff {I : Type} [Fintype I] (w : I → E) (m : I → ℕ) (M : ℕ) :
    IsTightFrame w m M ↔ (∀ i, finiteImage w i ∈ Ô E) ∧
      ∀ σ τ, frameGram w m σ τ = if σ = τ then (M : ℂ) else 0 := Iff.rfl

end Gram

/-- **Coprime scalars** (Fact B.31, readable (10.6)): every `m ≥ s₁ s₂ + (s₁ + s₂) T` is
`s₁ X + s₂ Y` with `X, Y ≥ T`. -/
lemma Nat.exists_mul_add_mul_eq_of_coprime {s₁ s₂ T m : ℕ} (h : s₁.Coprime s₂)
    (hm : s₁ * s₂ + (s₁ + s₂) * T ≤ m) :
    ∃ X Y : ℕ, T ≤ X ∧ T ≤ Y ∧ s₁ * X + s₂ * Y = m := by
  have hK : (s₁ + s₂) * T ≤ m := le_trans (Nat.le_add_left _ _) hm
  have hle : s₁.pred * s₂.pred ≤ m - (s₁ + s₂) * T := by
    apply le_tsub_of_add_le_right
    have : s₁.pred * s₂.pred ≤ s₁ * s₂ := Nat.mul_le_mul (Nat.pred_le _) (Nat.pred_le _)
    omega
  obtain ⟨a, b, hab⟩ := Nat.exists_add_mul_eq_of_gcd_dvd_of_mul_pred_le s₁ s₂
    (m - (s₁ + s₂) * T) (by rw [h.gcd_eq_one]; exact one_dvd _) hle
  refine ⟨a + T, b + T, Nat.le_add_left _ _, Nat.le_add_left _ _, ?_⟩
  calc s₁ * (a + T) + s₂ * (b + T) = (a * s₁ + b * s₂) + (s₁ + s₂) * T := by ring
    _ = m := by rw [hab, Nat.sub_add_cancel hK]

lemma valuation_le_one_of_isIntegral {E : Type*} [Field E] [NumberField E] (w : FinPlace E)
    {x : E} (hx : IsIntegral ℤ x) : w.valuation E x ≤ 1 := by
  obtain ⟨y, rfl⟩ : ∃ y : 𝓞 E, (y : E) = x := ⟨⟨x, hx⟩, rfl⟩
  rw [RingOfIntegers.coe_eq_algebraMap, w.valuation_of_algebraMap]
  exact w.intValuation_le_one _

namespace KHost

variable {P : KParams} {S c A : ℕ} [NeZero A] (H : KHost P S c A)

/-- **Membership in the half-codifferent lattice** `E ∩ αÔ` (readable (5.21)): `γ x` is integral,
and at every place not dividing the half selector `c_N` some integer `c ∉ w` makes `c x` integral. -/
lemma mem_Ô_of {x : H.E} (hγ : IsIntegral ℤ ((H.γ : H.E) * x))
    (hw : ∀ w : FinPlace H.E, H.cNInE ∉ w.1 →
      ∃ c : 𝓞 H.E, c ∉ w.1 ∧ IsIntegral ℤ ((c : H.E) * x)) :
    finiteImage (E := H.E) id x ∈ Ô H.E := by
  rw [mem_Ô]
  intro w
  rw [H.finiteImage_apply, finAdele_mul_apply, map_mul, H.v_algebraMap_apply]
  have hαinv : Valued.v ((H.α⁻¹).1 w) * Valued.v (H.α.1 w) = 1 := by
    rw [← map_mul, ← finAdele_mul_apply, Units.inv_mul, finAdele_one_apply, map_one]
  rw [H.v_α_apply] at hαinv
  by_cases hc : H.cNInE ∈ w.1
  · rw [if_pos hc, mul_inv_eq_one₀ (H.intValuation_γ_ne_zero w)] at hαinv
    rw [hαinv, ← w.valuation_of_algebraMap (K := H.E), ← map_mul]
    exact valuation_le_one_of_isIntegral w hγ
  · rw [if_neg hc, mul_one] at hαinv
    rw [hαinv, one_mul]
    obtain ⟨c', hc', hint⟩ := hw w hc
    have h1 : w.valuation H.E ((c' : H.E) * x) ≤ 1 := valuation_le_one_of_isIntegral w hint
    have h2 : w.valuation H.E (c' : H.E) = 1 := by
      rw [RingOfIntegers.coe_eq_algebraMap, w.valuation_of_algebraMap]
      exact w.intValuation_eq_one_iff.2 hc'
    rwa [map_mul, h2, one_mul] at h1

/-- An integer of `𝓞_E` lies in the half-codifferent lattice. -/
lemma mem_Ô_of_isIntegral {x : H.E} (hx : IsIntegral ℤ x) :
    finiteImage (E := H.E) id x ∈ Ô H.E :=
  H.mem_Ô_of ((RingOfIntegers.isIntegral_coe H.γ).mul hx) fun w _ ↦
    ⟨1, fun h ↦ w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h), by simpa using hx⟩

variable {p : ℕ} [Fact p.Prime]

omit [NeZero A] in
/-- The selection of the half by `c_N` does not depend on the place `τ` (readable (10.11)). -/
lemma cNInE_mem_placeOfEmb_iff (ι : ℂ →+* ℂ_[p]) (τ : H.Φ) :
    H.cNInE ∈ (placeOfEmb (weightEmbedding ι τ)).1 ↔
      H.cNInE ∈ (placeOfEmb (weightEmbedding ι 1)).1 := by
  rw [mem_placeOfEmb, mem_placeOfEmb, H.weightEmbedding_galOfPlace ι τ, H.galOfPlace_cNInE]

omit [NeZero A] in
/-- An integer outside the place of an embedding has norm one there. -/
lemma norm_eq_one_of_notMem (φ : H.E →+* ℂ_[p]) {y : 𝓞 H.E} (h : y ∉ (placeOfEmb φ).1) :
    ‖φ (y : H.E)‖ = 1 :=
  le_antisymm (norm_ringOfIntegers_le _ y) (not_lt.1 ((mem_placeOfEmb _ y).not.1 h))

variable [PadicPlace p]

/-- `|ι(s₁ · conj Φ_τ(v))|_p` is `|ι_τ(γ v)|_p` if the place of `ι_τ` divides `c_N`, and `|ι_τ(v)|_p`
otherwise, `ι_τ = weightEmbedding ι τ` (readable (10.11), `KHost.norm_iota_periodFactor`). -/
lemma norm_iota_periodFactor_mul (τ : H.Φ) (v : H.E) :
    ‖ιₚ (H.periodFactor * conj (Φ τ v))‖ =
      if H.cNInE ∈ (placeOfEmb (weightEmbedding (ιₚ : ℂ →+* ℂ_[p]) τ)).1 then
        ‖weightEmbedding (ιₚ : ℂ →+* ℂ_[p]) τ ((H.γ : H.E) * v)‖
      else ‖weightEmbedding (ιₚ : ℂ →+* ℂ_[p]) τ v‖ := by
  rw [map_mul, norm_mul, H.norm_iota_periodFactor τ, H.adeleExtension_α,
    ← H.weightEmbedding_apply]
  split_ifs with h
  · rw [norm_inv, inv_inv, map_mul, norm_mul]
  · simp

end KHost

end RealQuadraticHecke
