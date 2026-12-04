import K.Imported.Selmer

/-! Deligne–Ribet Kummer congruences in the involuted convention.

The smoothed functional is linear in the test function. We use Theorem
(0.4) with two weights, rather than treating a statement about the
weight-specialized Selmer determinant as an imported theorem.
-/

noncomputable section
open NumberField Finset

namespace RealQuadraticHecke.RelSha

section Algebra

variable {G : Type} [CommGroup G] [Fintype G]
variable (p : ℕ) [Fact p.Prime]

/-- The difference functional at weight `k+1`, with the value of the norm
character at the smoothing element denoted by `q`. The Artin symbol is
`c`; translation is by `c`, not by `c⁻¹`. -/
def drDelta (a : ℕ → G → ℚ) (q : ℚ_[p]) (c : G) (k : ℕ)
    (f : G → ℚ_[p]) : ℚ_[p] :=
  ∑ g : G, (a k g : ℚ_[p]) * (f g - q ^ (k + 1) * f (c * g))

@[simp] lemma drDelta_zero (a : ℕ → G → ℚ) (q : ℚ_[p]) (c : G) (k : ℕ) :
    drDelta p a q c k 0 = 0 := by
  simp [drDelta]

lemma drDelta_sub (a : ℕ → G → ℚ) (q : ℚ_[p]) (c : G) (k : ℕ)
    (f g : G → ℚ_[p]) :
    drDelta p a q c k (f - g) = drDelta p a q c k f - drDelta p a q c k g := by
  rw [drDelta, drDelta, drDelta, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Pi.sub_apply]
  ring

lemma drDelta_div (a : ℕ → G → ℚ) (q : ℚ_[p]) (c : G) (k : ℕ)
    (f : G → ℚ_[p]) (b : ℚ_[p]) :
    drDelta p a q c k (fun g ↦ f g / b) = drDelta p a q c k f / b := by
  rw [drDelta, drDelta, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  simp only [div_eq_mul_inv]
  ring

end Algebra

section Kummer

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [Algebra F Ω] [Algebra H Ω] [IsScalarTower F H Ω] [Normal F H]
  (G : Type) [CommGroup G] [Fintype G] (j : G ≃* Gal(H/F))
  (S : Finset (FinPlace F)) (p : ℕ) [Fact p.Prime]

/-- The actual generalized Kummer integrality property of the rational
partial zeta values furnished by Deligne–Ribet. -/
def DRKummer (a : ℕ → G → ℚ) : Prop :=
  ∀ (m : ℕ) (ε : Fin m → G → ℚ_[p]),
    (∀ I : Ideal (𝓞 F), IdealPrimeTo F S I →
      ∃ z : ℤ_[p], (z : ℚ_[p]) =
        ∑ k, ε k (artinSymbol F H G j I) * (Ideal.absNorm I : ℚ_[p]) ^ k.val) →
    ∀ c : Gal(Ω/F), ∃ z : ℤ_[p], (z : ℚ_[p]) =
      ∑ k : Fin m, drDelta p a ((cycChar Ω p c : ℤ_[p]) : ℚ_[p])
        (resG F H G j c) k.val (ε k)

/-- The published input supplies rational values and the Kummer condition. -/
theorem exists_drKummer [IsTotallyReal F] (hF : 1 < Module.finrank ℚ F)
    (hS : ∀ v ∉ S, IsUnramifiedIn F H v)
    (hpS : ∀ v ∈ placesDividing F p, v ∈ S) :
    ∃ Z : G → ℂ → ℂ, ∃ a : ℕ → G → ℚ,
      (∀ g, DifferentiableOn ℂ (Z g) ({1} : Set ℂ)ᶜ ∧
        ∀ s : ℂ, 1 < s.re → Z g s = partialZeta F H G j S g s) ∧
      (∀ k g, (a k g : ℂ) = Z g (-(k : ℂ))) ∧ DRKummer F H G j S p a := by
  obtain ⟨Z, a, hZ, ha, hk⟩ :=
    Imported.deligne_ribet_kummer F H G j hF S hS p hpS
  exact ⟨Z, a, hZ, ha, hk⟩

variable {a : ℕ → G → ℚ} (hK : DRKummer F H G j S p a)

include hK

/-- A single integral-valued test function gives an integral smoothed
value, at every nonnegative exponent. -/
theorem drDelta_integral (e : ℕ) (f : G → ℤ_[p]) (c : Gal(Ω/F)) :
    ∃ z : ℤ_[p], (z : ℚ_[p]) =
      drDelta p a ((cycChar Ω p c : ℤ_[p]) : ℚ_[p]) (resG F H G j c) e
        (fun g ↦ (f g : ℚ_[p])) := by
  classical
  let i : Fin (e + 1) := ⟨e, Nat.lt_succ_self e⟩
  let ε : Fin (e + 1) → G → ℚ_[p] := fun k g ↦ if k = i then f g else 0
  have hε : ∀ I : Ideal (𝓞 F), IdealPrimeTo F S I →
      ∃ z : ℤ_[p], (z : ℚ_[p]) =
        ∑ k, ε k (artinSymbol F H G j I) * (Ideal.absNorm I : ℚ_[p]) ^ k.val := by
    intro I _
    refine ⟨f (artinSymbol F H G j I) * (Ideal.absNorm I : ℤ_[p]) ^ e, ?_⟩
    rw [Finset.sum_eq_single i]
    · simp [ε, i]
    · intro k _ hk
      simp [ε, hk]
    · simp
  obtain ⟨z, hz⟩ := hK (e + 1) ε hε c
  refine ⟨z, ?_⟩
  rw [hz, Finset.sum_eq_single i]
  · simp [ε, i]
  · intro k _ hk
    simp [ε, hk, drDelta]
  · simp

/-- The two-weight congruence, directly from Theorem (0.4): if the test
function `f₀` on ideals is congruent to `Norm^e * f₁` modulo `p^M`, then
the weight-one and weight-`e+1` smoothed values have the same congruence.
The integrality condition is imposed on ideals prime to the entire `S`,
including the coefficient prime. -/
theorem drDelta_weight_congr (e M : ℕ) (he : e ≠ 0) (f₀ f₁ : G → ℤ_[p])
    (h : ∀ I : Ideal (𝓞 F), IdealPrimeTo F S I → ∃ z : ℤ_[p],
      (f₁ (artinSymbol F H G j I) : ℚ_[p]) * (Ideal.absNorm I : ℚ_[p]) ^ e -
        (f₀ (artinSymbol F H G j I) : ℚ_[p]) = (p : ℚ_[p]) ^ M * (z : ℚ_[p]))
    (c : Gal(Ω/F)) : ∃ z : ℤ_[p],
      drDelta p a ((cycChar Ω p c : ℤ_[p]) : ℚ_[p]) (resG F H G j c) e
          (fun g ↦ (f₁ g : ℚ_[p])) -
        drDelta p a ((cycChar Ω p c : ℤ_[p]) : ℚ_[p]) (resG F H G j c) 0
          (fun g ↦ (f₀ g : ℚ_[p])) = (p : ℚ_[p]) ^ M * (z : ℚ_[p]) := by
  classical
  let i : Fin (e + 1) := ⟨e, Nat.lt_succ_self e⟩
  let b : ℚ_[p] := (p : ℚ_[p]) ^ M
  have hb : b ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  let u : Fin (e + 1) → G → ℚ_[p] := fun k g ↦ if k = i then (f₁ g : ℚ_[p]) / b else 0
  let v : Fin (e + 1) → G → ℚ_[p] := fun k g ↦ if k = 0 then (f₀ g : ℚ_[p]) / b else 0
  let ε : Fin (e + 1) → G → ℚ_[p] := fun k ↦ u k - v k
  have hε : ∀ I : Ideal (𝓞 F), IdealPrimeTo F S I →
      ∃ z : ℤ_[p], (z : ℚ_[p]) =
        ∑ k, ε k (artinSymbol F H G j I) * (Ideal.absNorm I : ℚ_[p]) ^ k.val := by
    intro I hI
    obtain ⟨z, hz⟩ := h I hI
    refine ⟨z, ?_⟩
    simp only [ε, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    have hu : (∑ k, u k (artinSymbol F H G j I) * (Ideal.absNorm I : ℚ_[p]) ^ k.val) =
        (f₁ (artinSymbol F H G j I) : ℚ_[p]) / b * (Ideal.absNorm I : ℚ_[p]) ^ e := by
      rw [Finset.sum_eq_single i]
      · simp [u, i]
      · intro k _ hk
        simp [u, hk]
      · simp
    have hv : (∑ k, v k (artinSymbol F H G j I) * (Ideal.absNorm I : ℚ_[p]) ^ k.val) =
        (f₀ (artinSymbol F H G j I) : ℚ_[p]) / b := by
      rw [Finset.sum_eq_single 0]
      · simp [v]
      · intro k _ hk
        simp [v, hk]
      · simp
    rw [hu, hv]
    rw [show (f₁ (artinSymbol F H G j I) : ℚ_[p]) / b * (Ideal.absNorm I : ℚ_[p]) ^ e -
        (f₀ (artinSymbol F H G j I) : ℚ_[p]) / b =
        ((f₁ (artinSymbol F H G j I) : ℚ_[p]) * (Ideal.absNorm I : ℚ_[p]) ^ e -
          (f₀ (artinSymbol F H G j I) : ℚ_[p])) / b from by ring]
    rw [hz, show (p : ℚ_[p]) ^ M = b from rfl, mul_div_cancel_left₀ _ hb]
  obtain ⟨z, hz⟩ := hK (e + 1) ε hε c
  let q : ℚ_[p] := ((cycChar Ω p c : ℤ_[p]) : ℚ_[p])
  let d := resG F H G j c
  change (z : ℚ_[p]) = ∑ k : Fin (e + 1), drDelta p a q d k.val (u k - v k) at hz
  simp only [drDelta_sub, Finset.sum_sub_distrib] at hz
  have hu : (∑ k : Fin (e + 1), drDelta p a q d k.val (u k)) =
      drDelta p a q d e (fun g ↦ (f₁ g : ℚ_[p])) / b := by
    rw [Finset.sum_eq_single i]
    · change drDelta p a q d e (fun g ↦ if i = i then (f₁ g : ℚ_[p]) / b else 0) = _
      simp only [if_pos rfl]
      exact drDelta_div p a q d e _ b
    · intro k _ hk
      simp [u, hk, drDelta]
    · simp
  have hv : (∑ k : Fin (e + 1), drDelta p a q d k.val (v k)) =
      drDelta p a q d 0 (fun g ↦ (f₀ g : ℚ_[p])) / b := by
    rw [Finset.sum_eq_single 0]
    · change drDelta p a q d 0 (fun g ↦ if (0 : Fin (e + 1)) = 0 then (f₀ g : ℚ_[p]) / b else 0) = _
      simp only [if_pos rfl]
      exact drDelta_div p a q d 0 _ b
    · intro k _ hk
      simp [v, hk, drDelta]
    · simp
  rw [hu, hv, ← sub_div] at hz
  refine ⟨z, ?_⟩
  change drDelta p a q d e _ - drDelta p a q d 0 _ = b * (z : ℚ_[p])
  exact ((eq_div_iff hb).1 hz).symm.trans (mul_comm _ _)

end Kummer

end RealQuadraticHecke.RelSha
