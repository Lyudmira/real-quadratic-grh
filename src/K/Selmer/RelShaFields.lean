import K.Selmer.RelShaDefs

/-!
# The fields of the relative bound: `E⁺`, `L_M = E(μ_{ℓ^M})`, their Galois groups

For a CM field `E` embedded in `Ω`: its maximal real subfield `E⁺` (embedded through `E`), the
subgroup `G_E` of `Gal(Ω/E⁺)`, the quadratic character of `E/E⁺`, the twist character
`ψ = χ_ℓ^{-e} η^{e+1}`, the open normal subgroup `U_M = G_E ∩ ker(χ mod ℓ^M)` and its fixed field
`L_M = E(μ_{ℓ^M})`.
-/

noncomputable section

open NumberField IsDedekindDomain

namespace RealQuadraticHecke

namespace RelSha

section Fields

variable (E : Type) [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]

/-- The maximal real subfield `E⁺` of `E` (embedded in `Ω` through `E`). -/
abbrev Ep : Type := ↥(maximalRealSubfield E)

/-- `E` as an intermediate field of `Ω/E⁺`. -/
abbrev Eint : IntermediateField (Ep E) Ω := (IsScalarTower.toAlgHom (Ep E) E Ω).fieldRange

instance : FiniteDimensional (Ep E) (Eint E) :=
  (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom (Ep E) E Ω)).toLinearEquiv.finiteDimensional

/-- `G_E ⊆ Gal(Ω/E⁺)`: the elements fixing `E`. -/
abbrev GE : Subgroup Gal(Ω/Ep E) := (Eint E).fixingSubgroup

lemma mem_GE_iff (σ : Gal(Ω/Ep E)) :
    σ ∈ GE E ↔ ∀ x : E, σ (algebraMap E Ω x) = algebraMap E Ω x := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h x
    exact h _ (AlgHom.mem_fieldRange.2 ⟨x, rfl⟩)
  · intro h y hy
    obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hy
    exact h x

/-- An element of `G_E` as an element of `Gal(Ω/E)`. -/
def toE (σ : Gal(Ω/Ep E)) (h : σ ∈ GE E) : Gal(Ω/E) :=
  { σ.toRingEquiv with commutes' := (mem_GE_iff E σ).1 h }

@[simp] lemma toE_apply (σ : Gal(Ω/Ep E)) (h : σ ∈ GE E) (x : Ω) : toE E σ h x = σ x := rfl

/-- `Gal(Ω/E) → Gal(Ω/E⁺)`. -/
def ofE : Gal(Ω/E) →* Gal(Ω/Ep E) where
  toFun σ := σ.restrictScalars (Ep E)
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] lemma ofE_apply (σ : Gal(Ω/E)) (x : Ω) : ofE E σ x = σ x := by
  change AlgEquiv.restrictScalars (Ep E) σ x = σ x
  simp

lemma ofE_mem_GE (σ : Gal(Ω/E)) : ofE E σ ∈ GE E :=
  (mem_GE_iff E _).2 fun x ↦ by rw [ofE_apply]; exact σ.commutes x

@[simp] lemma toE_ofE (σ : Gal(Ω/E)) : toE E (ofE E σ) (ofE_mem_GE E σ) = σ := by
  ext; simp

@[simp] lemma ofE_toE (σ : Gal(Ω/Ep E)) (h : σ ∈ GE E) : ofE E (toE E σ h) = σ := by
  ext; simp

lemma toE_mul (σ τ : Gal(Ω/Ep E)) (hσ : σ ∈ GE E) (hτ : τ ∈ GE E) :
    toE E (σ * τ) (mul_mem hσ hτ) = toE E σ hσ * toE E τ hτ := by
  ext; rfl

/-- The chosen complex conjugation `cmConj` of `Ω`, as an element of `Gal(Ω/E⁺)`. -/
def cF : Gal(Ω/Ep E) :=
  { cmConj.toRingEquiv with
    commutes' := fun x ↦ by
      change cmConj (algebraMap E Ω (algebraMap (Ep E) E x)) =
        algebraMap E Ω (algebraMap (Ep E) E x)
      rw [cmConj_algebraMap]
      congr 1
      exact (IsCMField.complexConj_eq_self_iff E _).2 x.2 }

@[simp] lemma cF_apply (x : Ω) : cF E x = cmConj x := rfl

lemma cF_mul_self : cF E * cF E = 1 := by
  ext x; simp [AlgEquiv.mul_apply]

lemma cF_not_mem_GE : cF E ∉ GE E := by
  intro h
  obtain ⟨x, hx⟩ : ∃ x : E, star x ≠ x := by
    by_contra! H
    exact IsCMField.complexConj_ne_one E (AlgEquiv.ext fun x ↦ H x)
  apply hx
  apply (algebraMap E Ω).injective
  rw [← cmConj_algebraMap]
  exact (mem_GE_iff E _).1 h x

/-- `toE (c σ c) = conjGal (toE σ)`. -/
lemma toE_conj (σ : Gal(Ω/Ep E)) (h : σ ∈ GE E) (h' : cF E * σ * cF E ∈ GE E) :
    toE E (cF E * σ * cF E) h' = conjGal (toE E σ h) := by
  ext; rfl

lemma isComplexConj_cF : IsComplexConj (cF E) := isComplexConj_cmConj

end Fields

section Sign

variable (E : Type) [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]

/-- Restriction `Gal(Ω/E⁺) → Gal(E/E⁺)`. -/
abbrev resE : Gal(Ω/Ep E) →* Gal(E/Ep E) := AlgEquiv.restrictNormalHom E

lemma algebraMap_resE (σ : Gal(Ω/Ep E)) (x : E) :
    algebraMap E Ω (resE E σ x) = σ (algebraMap E Ω x) :=
  AlgEquiv.restrictNormal_commutes σ E x

lemma mem_GE_iff_resE (σ : Gal(Ω/Ep E)) : σ ∈ GE E ↔ resE E σ = 1 := by
  rw [mem_GE_iff]
  constructor
  · intro h
    ext x
    apply (algebraMap E Ω).injective
    rw [algebraMap_resE, h, AlgEquiv.one_apply]
  · intro h x
    rw [← algebraMap_resE, h, AlgEquiv.one_apply]

lemma resE_cF : resE E (cF E) = IsCMField.complexConj E := by
  ext x
  apply (algebraMap E Ω).injective
  rw [algebraMap_resE, cF_apply, cmConj_algebraMap]
  rfl

lemma gal_eq_one_or_complexConj (τ : Gal(E/Ep E)) : τ = 1 ∨ τ = IsCMField.complexConj E := by
  have hcard : Nat.card Gal(E/Ep E) = 2 :=
    (Algebra.IsQuadraticExtension.finrank_eq_two (Ep E) E) ▸ IsGalois.card_aut_eq_finrank (Ep E) E
  rw [Nat.card_eq_two_iff' 1] at hcard
  by_cases h : τ = 1
  · exact .inl h
  · exact .inr (hcard.unique h (IsCMField.complexConj_ne_one E))

lemma complexConj_mul_self : IsCMField.complexConj E * IsCMField.complexConj E = 1 := by
  ext x; exact IsCMField.complexConj_apply_apply E x

lemma cF_mul_mem_GE {σ : Gal(Ω/Ep E)} (h : σ ∉ GE E) : cF E * σ ∈ GE E := by
  rw [mem_GE_iff_resE] at h ⊢
  rw [map_mul, resE_cF]
  rcases gal_eq_one_or_complexConj E (resE E σ) with h' | h'
  · exact absurd h' h
  · rw [h', complexConj_mul_self]

lemma mul_mem_GE_iff (σ τ : Gal(Ω/Ep E)) : σ * τ ∈ GE E ↔ (σ ∈ GE E ↔ τ ∈ GE E) := by
  simp only [mem_GE_iff_resE, map_mul]
  have hne := IsCMField.complexConj_ne_one E
  rcases gal_eq_one_or_complexConj E (resE E σ) with h | h <;>
    rcases gal_eq_one_or_complexConj E (resE E τ) with h' | h' <;>
    simp only [h, h', one_mul, mul_one, complexConj_mul_self, hne, iff_true, true_iff,
      iff_false, false_iff, not_true_eq_false, not_false_eq_true]

lemma cF_mul_cF_mul (σ : Gal(Ω/Ep E)) : cF E * (cF E * σ) = σ := by
  rw [← mul_assoc, cF_mul_self, one_mul]

open Classical in
/-- The quadratic character of `E/E⁺` on `Gal(Ω/E⁺)`. -/
def sgnE : Gal(Ω/Ep E) →* ℤˣ where
  toFun σ := if σ ∈ GE E then 1 else -1
  map_one' := by simp
  map_mul' σ τ := by
    have h := mul_mem_GE_iff E σ τ
    show (if σ * τ ∈ GE E then (1 : ℤˣ) else -1) =
      (if σ ∈ GE E then 1 else -1) * (if τ ∈ GE E then 1 else -1)
    by_cases hσ : σ ∈ GE E <;> by_cases hτ : τ ∈ GE E
    · rw [if_pos (h.2 (iff_of_true hσ hτ)), if_pos hσ, if_pos hτ, one_mul]
    · rw [if_neg (fun h' ↦ hτ ((h.1 h').1 hσ)), if_pos hσ, if_neg hτ, one_mul]
    · rw [if_neg (fun h' ↦ hσ ((h.1 h').2 hτ)), if_neg hσ, if_pos hτ, mul_one]
    · rw [if_pos (h.2 (iff_of_false hσ hτ)), if_neg hσ, if_neg hτ, neg_mul_neg, one_mul]

lemma sgnE_of_mem {σ : Gal(Ω/Ep E)} (h : σ ∈ GE E) : sgnE E σ = 1 := if_pos h

lemma sgnE_cF : sgnE E (cF E) = -1 := if_neg (cF_not_mem_GE E)

end Sign

section Twist

variable (E : Type) [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]
  (ℓ : ℕ) [Fact ℓ.Prime] (O : Type) [CommRing O] [Algebra ℤ_[ℓ] O] (e : ℕ)

/-- The character `ψ = χ_ℓ^{-e} · η^{e+1}` of `Gal(Ω/E⁺)` (`η` the quadratic character of `E/E⁺`):
on `G_E` it is the Tate twist `χ_ℓ^{-e}`, and `ψ(c) = -1`. -/
def twistChar : Gal(Ω/Ep E) →* Oˣ :=
  (cycCharIn (Γ := Gal(Ω/Ep E)) O Ω ℓ)⁻¹ ^ e *
    ((Units.map (Int.castRingHom O).toMonoidHom).comp (sgnE E)) ^ (e + 1)

lemma cycChar_toE (σ : Gal(Ω/Ep E)) (h : σ ∈ GE E) :
    cycChar Ω ℓ (toE E σ h) = cycChar Ω ℓ σ :=
  cycChar_eq_of_equivariant (j := RingHom.id Ω) ℓ (fun _ ↦ rfl)

lemma twistChar_of_mem {σ : Gal(Ω/Ep E)} (h : σ ∈ GE E) :
    (twistChar E ℓ O e σ : O) = cycInv ℓ E O (toE E σ h) ^ e := by
  simp only [twistChar, MonoidHom.mul_apply, MonoidHom.pow_apply, MonoidHom.inv_apply,
    MonoidHom.comp_apply, sgnE_of_mem E h, map_one, one_pow, mul_one, Units.val_pow_eq_pow_val,
    cycInv, MonoidHom.coe_comp, Function.comp_apply, Units.coeHom_apply, cycCharIn,
    cycChar_toE]

lemma twistChar_cF : (twistChar E ℓ O e (cF E) : O) = -1 := by
  have h1 : cycChar Ω ℓ (cF E) = -1 := (isComplexConj_cF E).cycChar_eq_neg_one ℓ
  simp only [twistChar, MonoidHom.mul_apply, MonoidHom.pow_apply, MonoidHom.inv_apply,
    MonoidHom.comp_apply, sgnE_cF, cycCharIn, h1]
  simp [Units.val_pow_eq_pow_val, pow_succ, ← mul_pow]

end Twist

section Tower

variable (E : Type) [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]
  (ℓ : ℕ) [Fact ℓ.Prime] (M : ℕ)

instance : NeZero (ℓ ^ M) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩

/-- `U_M = G_E ∩ ker(χ mod ℓ^M) ⊆ Gal(Ω/E⁺)`, the subgroup fixing `E(μ_{ℓ^M})`. -/
def UM : Subgroup Gal(Ω/Ep E) := GE E ⊓ (cycCharMod (Γ := Gal(Ω/Ep E)) Ω (ℓ ^ M)).ker

lemma mem_UM_iff (σ : Gal(Ω/Ep E)) : σ ∈ UM E ℓ M ↔
    σ ∈ GE E ∧ cycCharMod (Γ := Gal(Ω/Ep E)) Ω (ℓ ^ M) σ = 1 := Iff.rfl

instance UM_isOpen : Fact (@IsOpen Gal(Ω/Ep E) _ (UM E ℓ M)) :=
  ⟨IsOpen.inter (IntermediateField.fixingSubgroup_isOpen (Eint E))
    (isOpen_ker_cycCharMod (Γ := Gal(Ω/Ep E)) (K := Ep E) (N := ℓ ^ M)).out⟩

/-- `L_M = E(μ_{ℓ^M})`, the fixed field of `U_M`. -/
abbrev LM : IntermediateField (Ep E) Ω := fixedFieldOf (UM E ℓ M)

lemma fixingSubgroup_LM :
    fixingSubgroup Gal(Ω/Ep E) (SetLike.coe (LM E ℓ M)) = UM E ℓ M :=
  fixingSubgroup_fixedFieldOf (UM E ℓ M)

end Tower

end RelSha

end RealQuadraticHecke
