import K.Host.RelFixedPreDifferent
import K.Host.RelCompDiff
import K.Host.RelCycloDiff

/-! Readable Lemma 5.1: after enlarging the cyclotomic conductor, the different of the fixed
cyclotomic compositum has a real generator. This file collects the field-theoretic steps. -/

noncomputable section

open NumberField IntermediateField

namespace RealQuadraticHecke.Host

/-- The real numbers, as a subfield of `ℂ`. -/
def realC : IntermediateField ℚ ℂ where
  carrier := {x | starRingEnd ℂ x = x}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_mul, ha, hb]
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_add, ha, hb]
  zero_mem' := by simp
  algebraMap_mem' r := conjQ.commutes r
  inv_mem' x hx := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_inv₀, hx]

@[simp] lemma mem_realC {x : ℂ} : x ∈ realC ↔ starRingEnd ℂ x = x := Iff.rfl

section CM

variable (M : IntermediateField ℚ ℂ) [NumberField M] [IsGalois ℚ M]

lemma conj_mem {x : ℂ} (hx : x ∈ M) : starRingEnd ℂ x ∈ M := by
  have h : ((conjQ.restrictNormal M ⟨x, hx⟩ : M) : ℂ) = starRingEnd ℂ x :=
    AlgEquiv.restrictNormal_commutes conjQ M ⟨x, hx⟩
  rw [← h]
  exact (conjQ.restrictNormal M ⟨x, hx⟩).2

lemma mem_realPart_of_real {x : ℂ} (hx : x ∈ M) (hr : starRingEnd ℂ x = x) :
    x ∈ realPart M := by
  apply mem_realPart_of_conj_eq M ⟨x, hx⟩
  apply Subtype.ext
  exact (AlgEquiv.restrictNormal_commutes conjQ M ⟨x, hx⟩).trans hr

lemma realPart_le_realC : realPart M ≤ realC := fun _ hx ↦ realPart_real M hx

/-- The real elements of `M ⊔ W` lie in `realPart M ⊔ W`, when `i ∈ M` and `W` is real. -/
lemma mem_realPart_sup_of_real (hI : Complex.I ∈ M) (W : IntermediateField ℚ ℂ)
    (hW : W ≤ realC) {x : ℂ} (hx : x ∈ M ⊔ W) (hr : starRingEnd ℂ x = x) :
    x ∈ realPart M ⊔ W := by
  set W' := realPart M ⊔ W with hW'def
  have hW'r : ∀ y ∈ W', starRingEnd ℂ y = y := fun y hy ↦
    (sup_le (realPart_le_realC M) hW : W' ≤ realC) hy
  let V : IntermediateField ℚ ℂ :=
    { carrier := {y | ∃ a ∈ W', ∃ b ∈ W', y = a + b * Complex.I}
      mul_mem' := by
        rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
        refine ⟨a * c - b * d, sub_mem (mul_mem ha hc) (mul_mem hb hd),
          a * d + b * c, add_mem (mul_mem ha hd) (mul_mem hb hc), ?_⟩
        linear_combination (b * d) * Complex.I_sq
      one_mem' := ⟨1, one_mem _, 0, zero_mem _, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
        exact ⟨a + c, add_mem ha hc, b + d, add_mem hb hd, by ring⟩
      zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
      algebraMap_mem' r := ⟨algebraMap ℚ ℂ r, IntermediateField.algebraMap_mem _ r, 0, zero_mem _, by simp⟩
      inv_mem' := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        by_cases h0 : a + b * Complex.I = 0
        · rw [h0, inv_zero]; exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
        have hn : a * a + b * b ≠ 0 := by
          intro hn
          have hc : starRingEnd ℂ (a + b * Complex.I) = a - b * Complex.I := by
            rw [map_add, map_mul, hW'r a ha, hW'r b hb, Complex.conj_I]; ring
          have hp : (a + b * Complex.I) * starRingEnd ℂ (a + b * Complex.I) = 0 := by
            rw [hc]; linear_combination hn - (b * b) * Complex.I_sq
          rcases mul_eq_zero.1 hp with h | h
          · exact h0 h
          · exact h0 ((map_eq_zero _).1 h)
        have hnm : a * a + b * b ∈ W' := add_mem (mul_mem ha ha) (mul_mem hb hb)
        refine ⟨a / (a * a + b * b), div_mem ha hnm, -b / (a * a + b * b),
          div_mem (neg_mem hb) hnm, ?_⟩
        apply inv_eq_of_mul_eq_one_right
        have hprod : (a + b * Complex.I) * (a / (a * a + b * b) + -b / (a * a + b * b) *
            Complex.I) = (a * a + b * b - b * b * (Complex.I ^ 2 + 1)) / (a * a + b * b) := by
          ring
        rw [hprod, Complex.I_sq, neg_add_cancel, mul_zero, sub_zero, div_self hn] }
  have h2 : (2 : ℂ) ∈ M := by simpa using natCast_mem M 2
  have hMV : M ≤ V := by
    intro m hm
    have hc := conj_mem M hm
    refine ⟨(m + starRingEnd ℂ m) / 2, ?_, (m - starRingEnd ℂ m) * (-Complex.I) / 2, ?_, ?_⟩
    · apply (le_sup_left : realPart M ≤ W')
      apply mem_realPart_of_real M (div_mem (add_mem hm hc) h2)
      rw [map_div₀, map_add, Complex.conj_conj, map_ofNat, add_comm]
    · apply (le_sup_left : realPart M ≤ W')
      apply mem_realPart_of_real M (div_mem (mul_mem (sub_mem hm hc) (neg_mem hI)) h2)
      rw [map_div₀, map_mul, map_sub, Complex.conj_conj, map_neg, Complex.conj_I, map_ofNat]
      ring
    · linear_combination ((m - starRingEnd ℂ m) / 2) * Complex.I_sq
  have hWV : W ≤ V := fun w hw ↦
    ⟨w, (le_sup_right : W ≤ W') hw, 0, zero_mem _, by simp⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := (sup_le hMV hWV) hx
  have hb0 : b = 0 := by
    have h1 := hr
    rw [map_add, map_mul, hW'r a ha, hW'r b hb, Complex.conj_I] at h1
    have h3 : b * (2 * Complex.I) = 0 := by linear_combination -h1
    rcases mul_eq_zero.1 h3 with h | h
    · exact h
    · exact absurd h (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  rw [hb0, zero_mul, add_zero]
  exact ha

end CM

section Cyclo

lemma zetaC_one : zetaC 1 = 1 := IsPrimitiveRoot.one_right_iff.1 (isPrimitiveRoot_zetaC 1)

/-- `ζ_{lcm(a,b)} = ζ_b^A ζ_a^B` for Bézout coefficients `a A + b B = gcd(a, b)`. -/
lemma zetaC_lcm (a b : ℕ) [NeZero a] [NeZero b] :
    zetaC (Nat.lcm a b) = zetaC b ^ Nat.gcdA a b * zetaC a ^ Nat.gcdB a b := by
  have ha : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne a)
  have hb : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne b)
  have hL : (Nat.lcm a b : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.lcm_ne_zero (NeZero.ne a) (NeZero.ne b))
  have hg : (Nat.gcd a b : ℂ) = a * (Nat.gcdA a b : ℂ) + b * Nat.gcdB a b := by
    exact_mod_cast Nat.gcd_eq_gcd_ab a b
  have hl : (Nat.gcd a b : ℂ) * (Nat.lcm a b : ℂ) = (a : ℂ) * b := by
    exact_mod_cast Nat.gcd_mul_lcm a b
  have h1 : (1 : ℂ) / (Nat.lcm a b : ℂ) = (Nat.gcdA a b : ℂ) / b + (Nat.gcdB a b : ℂ) / a := by
    rw [eq_comm, div_add_div _ _ hb ha, div_eq_div_iff (mul_ne_zero hb ha) hL]
    linear_combination (-(Nat.lcm a b : ℂ)) * hg + hl
  unfold zetaC
  rw [← Complex.exp_int_mul, ← Complex.exp_int_mul, ← Complex.exp_add]
  congr 1
  calc 2 * (Real.pi : ℂ) * Complex.I / (Nat.lcm a b : ℂ)
      = 2 * Real.pi * Complex.I * (1 / (Nat.lcm a b : ℂ)) := by ring
    _ = _ := by rw [h1]; ring

lemma cycloC_lcm_le (a b : ℕ) [NeZero a] [NeZero b] :
    cycloC (Nat.lcm a b) ≤ cycloC a ⊔ cycloC b := by
  show ℚ⟮zetaC (Nat.lcm a b)⟯ ≤ cycloC a ⊔ cycloC b
  rw [adjoin_simple_le_iff, zetaC_lcm a b]
  exact mul_mem (zpow_mem (le_sup_right (a := cycloC a) (zetaC_mem_cycloC b)) _)
    (zpow_mem (le_sup_left (b := cycloC b) (zetaC_mem_cycloC a)) _)

lemma cycloC_finset_lcm_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) : cycloC (s.lcm f) ≤ s.sup fun i ↦ cycloC (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.lcm_empty, Finset.sup_empty]
    show ℚ⟮zetaC 1⟯ ≤ ⊥
    rw [adjoin_simple_le_iff, zetaC_one]
    exact one_mem _
  | insert i s hi ih =>
    rw [Finset.lcm_insert, Finset.sup_insert]
    have h1 : f i ≠ 0 := hf i (Finset.mem_insert_self i s)
    have h2 : s.lcm f ≠ 0 := by
      rw [Ne, Finset.lcm_eq_zero_iff]
      exact fun ⟨j, hj, hj0⟩ ↦ hf j (Finset.mem_insert_of_mem hj) hj0
    haveI : NeZero (f i) := ⟨h1⟩
    haveI : NeZero (s.lcm f) := ⟨h2⟩
    exact (cycloC_lcm_le (f i) (s.lcm f)).trans
      (sup_le_sup_left (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) _)

/-- For a real subfield `W` of degree `ℓ^a` of `ℚ(ζ_{ℓ^k})` (`k = a + 1` for odd `ℓ`,
`k = a + 2` for `ℓ = 2`): `ℚ(ζ_{ℓ^k}) = ℚ(ζ_ℓ) W`, resp. `ℚ(i) W`. -/
lemma cycloC_primePow_le {ℓ a : ℕ} (hℓ : ℓ.Prime) (W : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ W] (hWle : W ≤ cycloC (ℓ ^ (a + if ℓ = 2 then 2 else 1)))
    (hdeg : Module.finrank ℚ W = ℓ ^ a) (hW : W ≤ realC) :
    cycloC (ℓ ^ (a + if ℓ = 2 then 2 else 1)) ≤ cycloC (if ℓ = 2 then 4 else ℓ) ⊔ W := by
  haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩
  by_cases h2 : ℓ = 2
  · subst h2
    rw [if_pos rfl] at hWle ⊢
    rw [if_pos rfl]
    haveI : NeZero (2 ^ (a + 2)) := ⟨pow_ne_zero _ two_ne_zero⟩
    have hle : cycloC 4 ⊔ W ≤ cycloC (2 ^ (a + 2)) :=
      sup_le (cycloC_le_of_dvd ⟨2 ^ a, by ring⟩) hWle
    refine (eq_of_le_of_finrank_le hle ?_).ge
    rw [finrank_cycloC, Nat.totient_prime_pow Nat.prime_two (by omega)]
    obtain ⟨t, ht⟩ : 2 ^ a ∣ Module.finrank ℚ ↥(cycloC 4 ⊔ W) :=
      hdeg ▸ finrank_dvd_of_le_right le_sup_right
    have hpos : 0 < Module.finrank ℚ ↥(cycloC 4 ⊔ W) := Module.finrank_pos
    have ht1 : t ≠ 1 := by
      rintro rfl
      have hEq : W = cycloC 4 ⊔ W :=
        eq_of_le_of_finrank_le le_sup_right (by rw [ht, hdeg, mul_one])
      have hI : Complex.I ∈ W := by
        rw [hEq]
        apply (le_sup_left : cycloC 4 ≤ cycloC 4 ⊔ W)
        rw [← zetaC_pow_quarter (m := 4) (dvd_refl 4)]
        exact pow_mem (zetaC_mem_cycloC 4) _
      have h := hW hI
      rw [mem_realC, Complex.conj_I] at h
      exact Complex.I_ne_zero (by linear_combination (-1 / 2 : ℂ) * h)
    have ht0 : t ≠ 0 := by rintro rfl; rw [mul_zero] at ht; omega
    rw [ht]
    have h2t : 2 ≤ t := by omega
    calc 2 ^ (a + 2 - 1) * (2 - 1) = 2 ^ a * 2 := by
          rw [show a + 2 - 1 = a + 1 by omega, show (2:ℕ) - 1 = 1 from rfl, mul_one, pow_succ]
      _ ≤ 2 ^ a * t := Nat.mul_le_mul_left _ h2t
  · rw [if_neg h2] at hWle ⊢
    rw [if_neg h2]
    haveI : NeZero (ℓ ^ (a + 1)) := ⟨pow_ne_zero _ hℓ.ne_zero⟩
    have hle : cycloC ℓ ⊔ W ≤ cycloC (ℓ ^ (a + 1)) :=
      sup_le (cycloC_le_of_dvd (dvd_pow_self ℓ (by omega))) hWle
    refine (eq_of_le_of_finrank_le hle ?_).ge
    rw [finrank_cycloC, Nat.totient_prime_pow hℓ (by omega), Nat.add_sub_cancel]
    have h1 : ℓ ^ a ∣ Module.finrank ℚ ↥(cycloC ℓ ⊔ W) :=
      hdeg ▸ finrank_dvd_of_le_right le_sup_right
    have h2' : ℓ - 1 ∣ Module.finrank ℚ ↥(cycloC ℓ ⊔ W) := by
      have := finrank_dvd_of_le_right (le_sup_left : cycloC ℓ ≤ cycloC ℓ ⊔ W)
      rwa [finrank_cycloC, Nat.totient_prime hℓ] at this
    have hcop : Nat.Coprime (ℓ ^ a) (ℓ - 1) := by
      apply Nat.Coprime.pow_left
      exact (Nat.Prime.coprime_iff_not_dvd hℓ).2 (Nat.not_dvd_of_pos_of_lt
        (by have := hℓ.two_le; omega) (by have := hℓ.pos; omega))
    exact Nat.le_of_dvd Module.finrank_pos (hcop.mul_dvd_of_dvd_of_dvd h1 h2')

end Cyclo

section Different

variable {A B C : Type*} [Field A] [NumberField A] [Field B] [NumberField B] [Field C]
  [NumberField C]

/-- An extension unramified at every nonzero prime has trivial different. -/
lemma differentIdeal_eq_top_of_isUnramifiedIn [Algebra A B]
    (hu : ∀ P : Ideal (𝓞 A), P.IsPrime → P ≠ ⊥ → Algebra.IsUnramifiedIn (𝓞 B) P) :
    differentIdeal (𝓞 A) (𝓞 B) = ⊤ := by
  by_contra hne
  obtain ⟨Q, hQ, hle⟩ := Ideal.exists_le_maximal _ hne
  haveI : Q.IsPrime := hQ.isPrime
  have hQne : Q ≠ ⊥ := by
    rintro rfl
    exact differentIdeal_ne_bot (le_bot_iff.1 hle)
  have hPne : Q.under (𝓞 A) ≠ ⊥ := mt Ideal.eq_bot_of_under_eq_bot hQne
  have hun := hu (Q.under (𝓞 A)) inferInstance hPne Q inferInstance ⟨rfl⟩
  exact (not_dvd_differentIdeal_iff.2 hun) (Ideal.dvd_iff_le.2 hle)

/-- A subextension of an extension with trivial different has trivial different. -/
lemma differentIdeal_eq_top_of_tower [Algebra A B] [Algebra B C] [Algebra A C]
    [IsScalarTower A B C] (htop : differentIdeal (𝓞 A) (𝓞 C) = ⊤) :
    differentIdeal (𝓞 A) (𝓞 B) = ⊤ := by
  have ht := differentIdeal_eq_differentIdeal_mul_differentIdeal (𝓞 A) (𝓞 B) (𝓞 C)
  rw [htop] at ht
  have hmap : (differentIdeal (𝓞 A) (𝓞 B)).map (algebraMap (𝓞 B) (𝓞 C)) = ⊤ :=
    eq_top_iff.2 (ht.le.trans (Ideal.mul_le.2 fun x _ y hy ↦ Ideal.mul_mem_left _ x hy))
  exact (Ideal.map_eq_top_iff _ (FaithfulSMul.algebraMap_injective _ _)
    (fun x ↦ Algebra.IsIntegral.isIntegral x)).1 hmap

/-- Over a subextension with trivial relative different, the absolute different is extended. -/
lemma differentIdeal_eq_map_of_top [Algebra B C] (htop : differentIdeal (𝓞 B) (𝓞 C) = ⊤) :
    differentIdeal ℤ (𝓞 C) = (differentIdeal ℤ (𝓞 B)).map (algebraMap (𝓞 B) (𝓞 C)) := by
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 B) (𝓞 C), htop, Ideal.top_mul]

end Different

lemma intIncl_comp {A B C : IntermediateField ℚ ℂ} (h₁ : A ≤ B) (h₂ : B ≤ C) :
    (intIncl h₂).comp (intIncl h₁) = intIncl (h₁.trans h₂) := RingHom.ext fun _ ↦ rfl

lemma algebraMap_eq_intIncl {A B : IntermediateField ℚ ℂ} (h : A ≤ B) :
    letI : Algebra A B := (inclusion h).toAlgebra
    algebraMap (𝓞 A) (𝓞 B) = intIncl h := by
  letI : Algebra A B := (inclusion h).toAlgebra
  exact RingHom.ext fun _ ↦ rfl

section Sup

variable {F₁ F₂ : IntermediateField ℚ ℂ} [NumberField F₁] [NumberField F₂] [IsGalois ℚ F₂]

/-- `𝔇(F₁ ⊔ F₂) = 𝔇(F₁) 𝔇(F₂)` (extended ideals) for coprime discriminants. -/
theorem differentIdeal_sup_eq_map_mul_map (hc : IsCoprime (discr F₁) (discr F₂)) :
    differentIdeal ℤ (𝓞 ↥(F₁ ⊔ F₂)) =
      (differentIdeal ℤ (𝓞 F₁)).map (intIncl le_sup_left) *
        (differentIdeal ℤ (𝓞 F₂)).map (intIncl le_sup_right) := by
  have hR₁ := differentIdeal_eq_map_of_algEquiv (restrictAlgEquiv (le_sup_left : F₁ ≤ F₁ ⊔ F₂))
  have hR₂ := differentIdeal_eq_map_of_algEquiv (restrictAlgEquiv (le_sup_right : F₂ ≤ F₁ ⊔ F₂))
  rw [IsDedekindDomain.differentIdeal_eq_differentIdeal_mul_differentIdeal_of_isCoprime ℤ
    (𝓞 ↥(F₁ ⊔ F₂)) (𝓞 (R₁ F₁ F₂)) (𝓞 (R₂ F₁ F₂)) (linearDisjoint_R₂_R₁ hc).symm
    (R₁_sup_R₂ F₁ F₂) (isCoprime_differentIdeal_R hc).symm,
    IsDedekindDomain.differentIdeal_eq_map_differentIdeal ℤ (𝓞 ↥(F₁ ⊔ F₂)) (𝓞 (R₁ F₁ F₂))
      (𝓞 (R₂ F₁ F₂)) (linearDisjoint_R₂_R₁ hc).symm (R₁_sup_R₂ F₁ F₂)
      (isCoprime_differentIdeal_R hc).symm,
    IsDedekindDomain.differentIdeal_eq_map_differentIdeal ℤ (𝓞 ↥(F₁ ⊔ F₂)) (𝓞 (R₂ F₁ F₂))
      (𝓞 (R₁ F₁ F₂)) (linearDisjoint_R₂_R₁ hc) (R₂_sup_R₁ F₁ F₂) (isCoprime_differentIdeal_R hc),
    hR₁, hR₂, Ideal.map_map, Ideal.map_map, mul_comm]
  rfl

end Sup

section Generic

variable {A R C : IntermediateField ℚ ℂ} [NumberField A] [NumberField R] [NumberField C]

lemma differentIdeal_eq_top_of_isUnramifiedIn' (h : A ≤ C)
    (hu : letI : Algebra A C := (inclusion h).toAlgebra
      ∀ P : Ideal (𝓞 A), P.IsPrime → P ≠ ⊥ → Algebra.IsUnramifiedIn (𝓞 C) P) :
    letI : Algebra A C := (inclusion h).toAlgebra
    differentIdeal (𝓞 A) (𝓞 C) = ⊤ := by
  letI : Algebra A C := (inclusion h).toAlgebra
  exact differentIdeal_eq_top_of_isUnramifiedIn hu

lemma differentIdeal_top_of_le_of_top (h₁ : A ≤ R) (h₂ : R ≤ C) (h₃ : A ≤ C)
    (h : letI : Algebra A C := (inclusion h₃).toAlgebra
      differentIdeal (𝓞 A) (𝓞 C) = ⊤) :
    letI : Algebra A R := (inclusion h₁).toAlgebra
    differentIdeal (𝓞 A) (𝓞 R) = ⊤ := by
  letI : Algebra A C := (inclusion h₃).toAlgebra
  letI : Algebra R C := (inclusion h₂).toAlgebra
  letI : Algebra A R := (inclusion h₁).toAlgebra
  haveI : IsScalarTower A R C := IsScalarTower.of_algebraMap_eq' rfl
  exact differentIdeal_eq_top_of_tower (C := C) h

lemma differentIdeal_int_eq_map_of_top (h₁ : A ≤ R) (h₂ : R ≤ C)
    (hRA : letI : Algebra A R := (inclusion h₁).toAlgebra
      differentIdeal (𝓞 A) (𝓞 R) = ⊤)
    (hCR : letI : Algebra R C := (inclusion h₂).toAlgebra
      differentIdeal (𝓞 R) (𝓞 C) = ⊤) :
    differentIdeal ℤ (𝓞 C) = (differentIdeal ℤ (𝓞 A)).map (intIncl (h₁.trans h₂)) := by
  letI : Algebra A R := (inclusion h₁).toAlgebra
  letI : Algebra R C := (inclusion h₂).toAlgebra
  have hcomp : (algebraMap (𝓞 R) (𝓞 C)).comp (algebraMap (𝓞 A) (𝓞 R)) =
      intIncl (h₁.trans h₂) := RingHom.ext fun _ ↦ rfl
  rw [differentIdeal_eq_map_of_top hCR, differentIdeal_eq_map_of_top hRA, Ideal.map_map, hcomp]

end Generic

/-! Separate the conductor arithmetic from the number-field arguments. In particular,
the witnesses below are eliminated as existential variables, not reducible definitions
of the large field expressions. -/

private theorem exists_principalization_conductors (n₀ n₁ : ℕ) (hn₀ : n₀ ≠ 0)
    (hn₁ : 0 < n₁) (U : Finset ℕ) (a : ℕ → ℕ)
    (hUp : ∀ ℓ ∈ U, ℓ.Prime) (hT : ∀ p ∈ n₀.primeFactors, ¬p ∣ n₁) :
    ∃ P NS m' : ℕ,
      P = (U.filter (· ∣ n₀)).lcm (fun ℓ ↦ ℓ ^ (a ℓ + if ℓ = 2 then 2 else 1)) ∧
      NS = Nat.lcm n₀ P ∧
      m' = n₁ * (∏ ℓ ∈ U.filter (fun ℓ ↦ ¬ℓ ∣ n₀),
        ℓ ^ (a ℓ + if ℓ = 2 then 2 else 1)) ∧
      P ≠ 0 ∧ NS ≠ 0 ∧ m' ≠ 0 ∧ n₀ ∣ NS ∧ P ∣ NS ∧
      (∀ p, p.Prime → p ∣ NS → p ∣ n₀) ∧
      (∀ p, p.Prime → p ∣ m' → ¬p ∣ n₀) ∧ Nat.Coprime NS m' := by
  classical
  have hpow0 : ∀ ℓ ∈ U, ℓ ^ (a ℓ + if ℓ = 2 then 2 else 1) ≠ 0 :=
    fun ℓ hℓ ↦ pow_ne_zero _ (hUp ℓ hℓ).ne_zero
  obtain ⟨P, hP⟩ : ∃ P, P = (U.filter (· ∣ n₀)).lcm
      fun ℓ ↦ ℓ ^ (a ℓ + if ℓ = 2 then 2 else 1) := ⟨_, rfl⟩
  have hP0 : P ≠ 0 := by
    rw [hP, Ne, Finset.lcm_eq_zero_iff]
    rintro ⟨ℓ, hℓ, h0⟩
    exact hpow0 ℓ (Finset.mem_filter.1 hℓ).1 h0
  obtain ⟨NS, hNS⟩ : ∃ NS, NS = Nat.lcm n₀ P := ⟨_, rfl⟩
  obtain ⟨m', hm'⟩ : ∃ m', m' = n₁ * ∏ ℓ ∈ U.filter (fun ℓ ↦ ¬ℓ ∣ n₀),
      ℓ ^ (a ℓ + if ℓ = 2 then 2 else 1) := ⟨_, rfl⟩
  have hNS0 : NS ≠ 0 := by rw [hNS]; exact Nat.lcm_ne_zero hn₀ hP0
  have hm'0 : m' ≠ 0 := by
    rw [hm']
    exact mul_ne_zero hn₁.ne'
      (Finset.prod_ne_zero_iff.2 fun ℓ hℓ ↦ hpow0 ℓ (Finset.mem_filter.1 hℓ).1)
  have hn₀NS : n₀ ∣ NS := by rw [hNS]; exact Nat.dvd_lcm_left n₀ P
  have hPNS : P ∣ NS := by rw [hNS]; exact Nat.dvd_lcm_right n₀ P
  have hNSsupp : ∀ p, p.Prime → p ∣ NS → p ∣ n₀ := by
    intro p hp hpN
    rw [hNS] at hpN
    rcases (Nat.Prime.dvd_mul hp).1
        (hpN.trans (Nat.lcm_dvd (dvd_mul_right n₀ P) (dvd_mul_left P n₀))) with h | h
    · exact h
    · rw [hP] at h
      obtain ⟨ℓ, hℓ, hpℓ⟩ :=
        (Prime.dvd_finset_prod_iff hp.prime _).1 (h.trans (Finset.lcm_dvd_prod _ _))
      have hℓ' := Finset.mem_filter.1 hℓ
      rw [(Nat.prime_dvd_prime_iff_eq hp (hUp ℓ hℓ'.1)).1 (hp.dvd_of_dvd_pow hpℓ)]
      exact hℓ'.2
  have hm'supp : ∀ p, p.Prime → p ∣ m' → ¬p ∣ n₀ := by
    intro p hp hpm hpn
    rw [hm'] at hpm
    rcases (Nat.Prime.dvd_mul hp).1 hpm with h | h
    · exact hT p (Nat.mem_primeFactors.2 ⟨hp, hpn, hn₀⟩) h
    · obtain ⟨ℓ, hℓ, hpℓ⟩ := (Prime.dvd_finset_prod_iff hp.prime _).1 h
      have hℓ' := Finset.mem_filter.1 hℓ
      rw [(Nat.prime_dvd_prime_iff_eq hp (hUp ℓ hℓ'.1)).1 (hp.dvd_of_dvd_pow hpℓ)] at hpn
      exact hℓ'.2 hpn
  exact ⟨P, NS, m', hP, hNS, hm', hP0, hNS0, hm'0, hn₀NS, hPNS, hNSsupp, hm'supp,
    Nat.coprime_of_dvd fun p hp h1 h2 ↦ hm'supp p hp h2 (hNSsupp p hp h1)⟩

section Generator

variable {A M E V : IntermediateField ℚ ℂ} [NumberField A] [NumberField M]

/-- Extend a principalization along either path of a diagram of subfields. The
inclusions and different are checked here for abstract fields. -/
private theorem map_different_eq_span_of_common (hAM : A ≤ M) (hMV : M ≤ V)
    (hAE : A ≤ E) (hEV : E ≤ V)
    (hDM : differentIdeal ℤ (𝓞 M) = (differentIdeal ℤ (𝓞 A)).map (intIncl hAM))
    (z : 𝓞 E) (hz : (differentIdeal ℤ (𝓞 A)).map (intIncl hAE) = Ideal.span {z}) :
    (differentIdeal ℤ (𝓞 M)).map (intIncl hMV) = Ideal.span {intIncl hEV z} := by
  have hcomp : (intIncl hMV).comp (intIncl hAM) = (intIncl hEV).comp (intIncl hAE) := by
    rw [intIncl_comp, intIncl_comp]
  rw [hDM, Ideal.map_map, hcomp, ← Ideal.map_map, hz, Ideal.map_span, Set.image_singleton]

/-- Check the value of the balanced generator with abstract subfields and
complex factors. In particular, do not normalize the cyclotomic product. -/
private theorem coe_balanced_generator {V W : IntermediateField ℚ ℂ}
    (hWV : W ≤ V) (z : 𝓞 V) (δ : 𝓞 W) (v : ℂ) (hv : v ∈ V)
    (hint : IsIntegral ℤ v) (g : ℂ) (hδ : ((δ : W) : ℂ) = g) :
    (((z * intIncl hWV δ * intOf v hv hint : 𝓞 V) : V) : ℂ) =
      ((z : V) : ℂ) * (v * g) := by
  change ((z : V) : ℂ) * ((δ : W) : ℂ) * v = _
  rw [hδ, mul_assoc, mul_comm g v]

set_option maxHeartbeats 1600000 in
/-- Combine the real generator of the extended first different with the
cyclotomic different, using the balancing root of unity. -/
private theorem exists_real_different_sup_cyclo (m : ℕ) [NeZero m]
    (hcd : IsCoprime (discr M) (discr (cycloC m))) (hI : Complex.I ∈ M)
    (hodd : ∀ p ∈ m.primeFactors, p ≠ 2)
    (z : 𝓞 ↥(M ⊔ cycloC m))
    (hmapM : (differentIdeal ℤ (𝓞 M)).map
      (intIncl (le_sup_left : M ≤ M ⊔ cycloC m)) = Ideal.span {z})
    (hzr : starRingEnd ℂ ((z : ↥(M ⊔ cycloC m)) : ℂ) = ((z : ↥(M ⊔ cycloC m)) : ℂ)) :
    ∃ γ : 𝓞 ↥(M ⊔ cycloC m),
      starRingEnd ℂ ((γ : ↥(M ⊔ cycloC m)) : ℂ) = ((γ : ↥(M ⊔ cycloC m)) : ℂ) ∧
      differentIdeal ℤ (𝓞 ↥(M ⊔ cycloC m)) = Ideal.span {γ} := by
  classical
  obtain ⟨δ, hδ, hδv⟩ := differentIdeal_cycloC m
  have hmapC : (differentIdeal ℤ (𝓞 (cycloC m))).map
      (intIncl (le_sup_right : cycloC m ≤ M ⊔ cycloC m)) = Ideal.span {intIncl le_sup_right δ} := by
    rw [hδ, Ideal.map_span, Set.image_singleton]
  have hD := differentIdeal_sup_eq_map_mul_map (F₁ := M) (F₂ := cycloC m) hcd
  have hIK : Complex.I ∈ M ⊔ cycloC m := (le_sup_left : M ≤ M ⊔ cycloC m) hI
  have huK : uC m ∈ M ⊔ cycloC m := by
    unfold uC
    refine prod_mem fun p hp ↦ mul_mem hIK (pow_mem ?_ _)
    exact (le_sup_right : cycloC m ≤ M ⊔ cycloC m) (zetaC_prime_mem hp)
  have h4m : 0 < 4 * m := by have := NeZero.pos m; omega
  let u : 𝓞 ↥(M ⊔ cycloC m) := intOf (uC m) huK (isIntegral_of_pow_eq_one' h4m (uC_pow m))
  have hu : IsUnit u := by
    apply IsUnit.of_pow_eq_one (n := 4 * m) _ h4m.ne'
    apply RingOfIntegers.ext; apply Subtype.val_injective
    exact uC_pow m
  let γK : 𝓞 ↥(M ⊔ cycloC m) := z * intIncl le_sup_right δ * u
  have hγK : differentIdeal ℤ (𝓞 ↥(M ⊔ cycloC m)) = Ideal.span {γK} := by
    rw [hD, hmapM, hmapC, Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_mul_right_unit hu]
  refine ⟨γK, ?_, hγK⟩
  have hv : ((γK : ↥(M ⊔ cycloC m)) : ℂ) = ((z : ↥(M ⊔ cycloC m)) : ℂ) *
      ((∏ p ∈ m.primeFactors, Complex.I * zetaC p ^ ((p + 1) / 2)) * gC m) :=
    coe_balanced_generator (le_sup_right : cycloC m ≤ M ⊔ cycloC m) z δ
      (uC m) huK (isIntegral_of_pow_eq_one' h4m (uC_pow m)) (gC m) hδv
  rw [hv, map_mul, hzr, conj_prod_tC_mul m hodd]

/-- Assemble the real generator after principalization over a common real
subfield. Keeping all three fields abstract avoids reducing the real-part and
finite-compositum definitions while checking the ideal maps and integrality. -/
private theorem exists_real_different_sup_cyclo_of_common (m : ℕ) [NeZero m]
    (hcd : IsCoprime (discr M) (discr (cycloC m))) (hI : Complex.I ∈ M)
    (hodd : ∀ p ∈ m.primeFactors, p ≠ 2)
    (hAM : A ≤ M) (hAE : A ≤ E) (hEV : E ≤ M ⊔ cycloC m)
    (hDM : differentIdeal ℤ (𝓞 M) = (differentIdeal ℤ (𝓞 A)).map (intIncl hAM))
    (z : 𝓞 E) (hz : (differentIdeal ℤ (𝓞 A)).map (intIncl hAE) = Ideal.span {z})
    (hEr : E ≤ realC) :
    ∃ γ : 𝓞 ↥(M ⊔ cycloC m),
      starRingEnd ℂ ((γ : ↥(M ⊔ cycloC m)) : ℂ) = ((γ : ↥(M ⊔ cycloC m)) : ℂ) ∧
      differentIdeal ℤ (𝓞 ↥(M ⊔ cycloC m)) = Ideal.span {γ} := by
  have hmap := map_different_eq_span_of_common hAM
    (le_sup_left : M ≤ M ⊔ cycloC m) hAE hEV hDM z hz
  have hzr : starRingEnd ℂ ((z : E) : ℂ) = ((z : E) : ℂ) :=
    mem_realC.mp (hEr (z : E).2)
  have hzr' : starRingEnd ℂ ((intIncl hEV z : ↥(M ⊔ cycloC m)) : ℂ) =
      ((intIncl hEV z : ↥(M ⊔ cycloC m)) : ℂ) := by
    simpa only [coe_intIncl] using hzr
  exact exists_real_different_sup_cyclo m hcd hI hodd (intIncl hEV z) hmap hzr'

end Generator

/-- Transport a real generator across equality of embedded fields. The equality
eliminator is checked with abstract fields, not concrete compositum expressions. -/
private theorem real_different_of_eq {V W : IntermediateField ℚ ℂ}
    [NumberField V] [NumberField W] (h : V = W)
    (γ : 𝓞 W) (hr : starRingEnd ℂ ((γ : W) : ℂ) = ((γ : W) : ℂ))
    (hD : differentIdeal ℤ (𝓞 W) = Ideal.span {γ}) :
    ∃ δ : 𝓞 V, starRingEnd ℂ ((δ : V) : ℂ) = ((δ : V) : ℂ) ∧
      differentIdeal ℤ (𝓞 V) = Ideal.span {δ} := by
  subst W
  exact ⟨γ, hr, hD⟩

section Main

variable (F : IntermediateField ℚ ℂ) [NumberField F] [IsGalois ℚ F]

/-- If the real part of `F ℚ(ζ_{N})` lies in an extension `E` of the real part of
`F ℚ(ζ_{n₀})` with trivial relative different, then the different of `F ℚ(ζ_N)` is
extended from the real part of `F ℚ(ζ_{n₀})`. -/
lemma differentIdeal_fixedCyclo_eq_map (n₀ NS : ℕ) [NeZero n₀] [NeZero NS] (hdvd : n₀ ∣ NS)
    (h15 : 15 ∣ n₀)
    (E : IntermediateField ℚ ℂ) [NumberField E] (hLE : realPart (fixedCyclo F n₀) ≤ E)
    (hE : letI : Algebra (realPart (fixedCyclo F n₀)) E := (inclusion hLE).toAlgebra
      differentIdeal (𝓞 (realPart (fixedCyclo F n₀))) (𝓞 E) = ⊤)
    (hRE : realPart (fixedCyclo F NS) ≤ E) :
    ∃ h : realPart (fixedCyclo F n₀) ≤ fixedCyclo F NS,
      differentIdeal ℤ (𝓞 (fixedCyclo F NS)) =
        (differentIdeal ℤ (𝓞 (realPart (fixedCyclo F n₀)))).map (intIncl h) := by
  have hM : fixedCyclo F n₀ ≤ fixedCyclo F NS := sup_le_sup_left (cycloC_le_of_dvd hdvd) F
  have hLR : realPart (fixedCyclo F n₀) ≤ realPart (fixedCyclo F NS) := fun x hx ↦
    mem_realPart_of_real _ (hM (realPart_le _ hx)) (realPart_real _ hx)
  refine ⟨hLR.trans (realPart_le _), ?_⟩
  have h3 : cycloC 3 ≤ fixedCyclo F NS :=
    (cycloC_le_of_dvd (((by norm_num : 3 ∣ 15).trans h15).trans hdvd)).trans le_sup_right
  have h5 : cycloC 5 ≤ fixedCyclo F NS :=
    (cycloC_le_of_dvd (((by norm_num : 5 ∣ 15).trans h15).trans hdvd)).trans le_sup_right
  exact differentIdeal_int_eq_map_of_top hLR (realPart_le _)
    (differentIdeal_top_of_le_of_top hLR hRE hLE hE) (realPart_different_top _ h3 h5)

lemma finiteDimensional_finset_sup {ι : Type*} (s : Finset ι) (f : ι → IntermediateField ℚ ℂ)
    (hf : ∀ i ∈ s, FiniteDimensional ℚ (f i)) : FiniteDimensional ℚ ↥(s.sup f) := by
  rw [Finset.sup_eq_iSup]
  exact finiteDimensional_iSup_of_finset' hf

set_option maxHeartbeats 1600000 in
/-- The part of the cyclotomic enlargement supported on the old conductor
adds only the prescribed real layers to the real part. -/
private theorem fixedCyclo_realPart_le_layers (n₀ P NS : ℕ)
    [NeZero n₀] [NeZero P] [NeZero NS] (h4 : 4 ∣ n₀)
    (U : Finset ℕ) (a : ℕ → ℕ) (layer : ℕ → IntermediateField ℚ ℂ)
    (hlay : ∀ ℓ ∈ U, ℓ.Prime ∧
      layer ℓ ≤ cycloC (ℓ ^ (a ℓ + if ℓ = 2 then 2 else 1)) ∧
      Module.finrank ℚ (layer ℓ) = ℓ ^ a ℓ ∧
      (∀ x ∈ layer ℓ, starRingEnd ℂ x = x))
    (hP : P = (U.filter (· ∣ n₀)).lcm fun ℓ ↦ ℓ ^ (a ℓ + if ℓ = 2 then 2 else 1))
    (hNS : NS = Nat.lcm n₀ P) :
    realPart (fixedCyclo F NS) ≤ realPart (fixedCyclo F n₀) ⊔ U.sup layer := by
  classical
  have hUp : ∀ ℓ ∈ U, ℓ.Prime := fun ℓ hℓ ↦ (hlay ℓ hℓ).1
  have hpow0 : ∀ ℓ ∈ U, ℓ ^ (a ℓ + if ℓ = 2 then 2 else 1) ≠ 0 :=
    fun ℓ hℓ ↦ pow_ne_zero _ (hUp ℓ hℓ).ne_zero
  have hI₀ : Complex.I ∈ fixedCyclo F n₀ := by
    apply (le_sup_right : cycloC n₀ ≤ fixedCyclo F n₀)
    rw [← zetaC_pow_quarter h4]
    exact pow_mem (zetaC_mem_cycloC n₀) _
  have hlayFD : ∀ ℓ ∈ U, FiniteDimensional ℚ (layer ℓ) := fun ℓ hℓ ↦
    Module.finite_of_finrank_pos (by rw [(hlay ℓ hℓ).2.2.1]; exact pow_pos (hUp ℓ hℓ).pos _)
  have hlayR : ∀ ℓ ∈ U, layer ℓ ≤ realC := fun ℓ hℓ x hx ↦ (hlay ℓ hℓ).2.2.2 x hx
  have hA1 : fixedCyclo F NS ≤ fixedCyclo F n₀ ⊔ (U.filter (· ∣ n₀)).sup layer := by
    apply sup_le (le_sup_left.trans le_sup_left)
    have h1 : cycloC NS ≤ cycloC n₀ ⊔ cycloC P := by rw [hNS]; exact cycloC_lcm_le n₀ P
    have h2 : cycloC P ≤ (U.filter (· ∣ n₀)).sup
        fun ℓ ↦ cycloC (ℓ ^ (a ℓ + if ℓ = 2 then 2 else 1)) := by
      rw [hP]
      exact cycloC_finset_lcm_le _ _ fun ℓ hℓ ↦ hpow0 ℓ (Finset.mem_filter.1 hℓ).1
    have h3 : ((U.filter (· ∣ n₀)).sup fun ℓ ↦ cycloC (ℓ ^ (a ℓ + if ℓ = 2 then 2 else 1))) ≤
        fixedCyclo F n₀ ⊔ (U.filter (· ∣ n₀)).sup layer := by
      apply Finset.sup_le
      intro ℓ hℓ
      have hℓ' := Finset.mem_filter.1 hℓ
      haveI := hlayFD ℓ hℓ'.1
      have hcy : cycloC (if ℓ = 2 then 4 else ℓ) ≤ fixedCyclo F n₀ := by
        by_cases h2 : ℓ = 2
        · rw [if_pos h2]; exact (cycloC_le_of_dvd h4).trans le_sup_right
        · rw [if_neg h2]
          haveI : NeZero ℓ := ⟨(hUp ℓ hℓ'.1).ne_zero⟩
          exact (cycloC_le_of_dvd hℓ'.2).trans le_sup_right
      exact (cycloC_primePow_le (hUp ℓ hℓ'.1) (layer ℓ) (hlay ℓ hℓ'.1).2.1
        (hlay ℓ hℓ'.1).2.2.1 (hlayR ℓ hℓ'.1)).trans
        (sup_le_sup hcy (Finset.le_sup (f := layer) hℓ))
    exact h1.trans (sup_le (le_sup_right.trans le_sup_left) (h2.trans h3))
  have hRE : realPart (fixedCyclo F NS) ≤ realPart (fixedCyclo F n₀) ⊔ U.sup layer := by
    intro x hx
    have h := mem_realPart_sup_of_real (fixedCyclo F n₀) hI₀ ((U.filter (· ∣ n₀)).sup layer)
      (Finset.sup_le fun ℓ hℓ ↦ hlayR ℓ (Finset.mem_filter.1 hℓ).1)
      (hA1 (realPart_le _ hx)) (realPart_real _ hx)
    exact (sup_le_sup_left (Finset.sup_mono (Finset.filter_subset (· ∣ n₀) U) :
      (U.filter (· ∣ n₀)).sup layer ≤ U.sup layer) (realPart (fixedCyclo F n₀))) h
  exact hRE

set_option maxHeartbeats 1600000 in
/-- All principalizing layers and the auxiliary real cyclotomic field embed
in the two conductor factors' compositum. -/
private theorem principalizing_sup_le (n₀ P NS m' n₁ : ℕ)
    [NeZero n₀] [NeZero NS] [NeZero m'] (hn₁ : 0 < n₁)
    (U : Finset ℕ) (a : ℕ → ℕ) (layer : ℕ → IntermediateField ℚ ℂ)
    (hlay : ∀ ℓ ∈ U, ℓ.Prime ∧
      layer ℓ ≤ cycloC (ℓ ^ (a ℓ + if ℓ = 2 then 2 else 1)) ∧
      Module.finrank ℚ (layer ℓ) = ℓ ^ a ℓ ∧
      (∀ x ∈ layer ℓ, starRingEnd ℂ x = x))
    (C₁ : IntermediateField ℚ ℂ) (hC₁ : C₁ ≤ cycloC n₁)
    (hP : P = (U.filter (· ∣ n₀)).lcm fun ℓ ↦ ℓ ^ (a ℓ + if ℓ = 2 then 2 else 1))
    (hm' : m' = n₁ * ∏ ℓ ∈ U.filter (fun ℓ ↦ ¬ℓ ∣ n₀),
      ℓ ^ (a ℓ + if ℓ = 2 then 2 else 1))
    (hn₀NS : n₀ ∣ NS) (hPNS : P ∣ NS) :
    (realPart (fixedCyclo F n₀) ⊔ U.sup layer) ⊔ C₁ ≤
      fixedCyclo F NS ⊔ cycloC m' := by
  classical
  have hUp : ∀ ℓ ∈ U, ℓ.Prime := fun ℓ hℓ ↦ (hlay ℓ hℓ).1
  have hpow0 : ∀ ℓ ∈ U, ℓ ^ (a ℓ + if ℓ = 2 then 2 else 1) ≠ 0 :=
    fun ℓ hℓ ↦ pow_ne_zero _ (hUp ℓ hℓ).ne_zero
  have hM : fixedCyclo F n₀ ≤ fixedCyclo F NS := sup_le_sup_left (cycloC_le_of_dvd hn₀NS) F
  have hE₁K : (realPart (fixedCyclo F n₀) ⊔ U.sup layer) ⊔ C₁ ≤
      fixedCyclo F NS ⊔ cycloC m' := by
    refine sup_le (sup_le ((realPart_le _).trans (hM.trans le_sup_left))
      (Finset.sup_le fun ℓ hℓ ↦ ?_)) ?_
    · have hl := (hlay ℓ hℓ).2.1
      haveI : NeZero (ℓ ^ (a ℓ + if ℓ = 2 then 2 else 1)) := ⟨hpow0 ℓ hℓ⟩
      by_cases hd : ℓ ∣ n₀
      · have hdv : ℓ ^ (a ℓ + if ℓ = 2 then 2 else 1) ∣ NS := by
          refine Dvd.dvd.trans ?_ hPNS
          rw [hP]
          exact Finset.dvd_lcm (Finset.mem_filter.2 ⟨hℓ, hd⟩)
        exact hl.trans ((cycloC_le_of_dvd hdv).trans (le_sup_right.trans le_sup_left))
      · have hdv : ℓ ^ (a ℓ + if ℓ = 2 then 2 else 1) ∣ m' := by
          rw [hm']
          exact (Finset.dvd_prod_of_mem (fun ℓ ↦ ℓ ^ (a ℓ + if ℓ = 2 then 2 else 1))
            (Finset.mem_filter.2 ⟨hℓ, hd⟩)).trans (dvd_mul_left _ n₁)
        exact hl.trans ((cycloC_le_of_dvd hdv).trans le_sup_right)
    · haveI : NeZero n₁ := ⟨hn₁.ne'⟩
      have hdv : n₁ ∣ m' := by rw [hm']; exact dvd_mul_right _ _
      exact hC₁.trans ((cycloC_le_of_dvd hdv).trans le_sup_right)
  exact hE₁K

set_option maxHeartbeats 1600000 in
/-- Principalization and unramifiedness are now used only through the data
of the real layers, independently of the theorem supplying those data. -/
private theorem exists_real_different_of_layers (n₀ : ℕ) [NeZero n₀]
    (h55 : 55440 ∣ n₀) (hdisc : (discr F).natAbs ∣ n₀)
    (U : Finset ℕ) (a : ℕ → ℕ) (layer : ℕ → IntermediateField ℚ ℂ)
    (hlay : ∀ ℓ ∈ U, ℓ.Prime ∧
      layer ℓ ≤ cycloC (ℓ ^ (a ℓ + if ℓ = 2 then 2 else 1)) ∧
      Module.finrank ℚ (layer ℓ) = ℓ ^ a ℓ ∧
      (∀ x ∈ layer ℓ, starRingEnd ℂ x = x))
    (n₁ : ℕ) (C₁ : IntermediateField ℚ ℂ) (hn₁ : 0 < n₁)
    (hT : ∀ p ∈ n₀.primeFactors, ¬p ∣ n₁)
    (hC₁ : C₁ ≤ cycloC n₁) (hC₁r : ∀ x ∈ C₁, starRingEnd ℂ x = x)
    (hunr : let E := realPart (fixedCyclo F n₀) ⊔ U.sup layer
      letI : Algebra (realPart (fixedCyclo F n₀)) E := (inclusion le_sup_left).toAlgebra
      ∀ P : Ideal (𝓞 (realPart (fixedCyclo F n₀))), P.IsPrime → P ≠ ⊥ →
        Algebra.IsUnramifiedIn (𝓞 E) P)
    (z : 𝓞 ↥((realPart (fixedCyclo F n₀) ⊔ U.sup layer) ⊔ C₁))
    (hz : (differentIdeal ℤ (𝓞 (realPart (fixedCyclo F n₀)))).map
      (intIncl (le_sup_left.trans le_sup_left : realPart (fixedCyclo F n₀) ≤
        (realPart (fixedCyclo F n₀) ⊔ U.sup layer) ⊔ C₁)) = Ideal.span {z}) :
    ∃ N : ℕ, ∃ _ : NeZero N, n₀ ∣ N ∧
      ∃ γ : 𝓞 (fixedCyclo F N),
        starRingEnd ℂ ((γ : fixedCyclo F N) : ℂ) = ((γ : fixedCyclo F N) : ℂ) ∧
        differentIdeal ℤ (𝓞 (fixedCyclo F N)) = Ideal.span {γ} := by
  classical
  have h4 : 4 ∣ n₀ := (by norm_num : 4 ∣ 55440).trans h55
  have hUp : ∀ ℓ ∈ U, ℓ.Prime := fun ℓ hℓ ↦ (hlay ℓ hℓ).1
  obtain ⟨P, NS, m', hP, hNS, hm', hP0, hNS0, hm'0, hn₀NS, hPNS, hNSsupp, hm'supp, hcop⟩ :=
    exists_principalization_conductors n₀ n₁ (NeZero.ne n₀) hn₁ U a hUp hT
  haveI : NeZero P := ⟨hP0⟩
  haveI : NeZero NS := ⟨hNS0⟩
  haveI : NeZero m' := ⟨hm'0⟩
  haveI : NeZero (NS * m') := ⟨mul_ne_zero hNS0 hm'0⟩
  have hKeq : fixedCyclo F (NS * m') = fixedCyclo F NS ⊔ cycloC m' := by
    show F ⊔ cycloC (NS * m') = (F ⊔ cycloC NS) ⊔ cycloC m'
    rw [← cycloC_mul NS m' hcop, sup_assoc]
  have hcd : IsCoprime (discr (fixedCyclo F NS)) (discr (cycloC m')) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs]
    refine Nat.coprime_of_dvd fun p hp h1 h2 ↦ ?_
    exact hm'supp p hp (prime_dvd_of_dvd_discr_cycloC m' hp (Int.natCast_dvd.2 h2))
      (hNSsupp p hp (fixedCyclo_discr_support F NS (hdisc.trans hn₀NS) p hp
        (Int.natCast_dvd.2 h1)))
  have hM : fixedCyclo F n₀ ≤ fixedCyclo F NS := sup_le_sup_left (cycloC_le_of_dvd hn₀NS) F
  have hI₀ : Complex.I ∈ fixedCyclo F n₀ := by
    apply (le_sup_right : cycloC n₀ ≤ fixedCyclo F n₀)
    rw [← zetaC_pow_quarter h4]
    exact pow_mem (zetaC_mem_cycloC n₀) _
  have hlayFD : ∀ ℓ ∈ U, FiniteDimensional ℚ (layer ℓ) := fun ℓ hℓ ↦
    Module.finite_of_finrank_pos (by rw [(hlay ℓ hℓ).2.2.1]; exact pow_pos (hUp ℓ hℓ).pos _)
  have hlayR : ∀ ℓ ∈ U, layer ℓ ≤ realC := fun ℓ hℓ x hx ↦ (hlay ℓ hℓ).2.2.2 x hx
  have hRE := fixedCyclo_realPart_le_layers F n₀ P NS h4 U a layer hlay hP hNS
  haveI : FiniteDimensional ℚ ↥(U.sup layer) := finiteDimensional_finset_sup U layer hlayFD
  haveI : NumberField ↥(realPart (fixedCyclo F n₀) ⊔ U.sup layer) := numberField_of_fd _
  have hLE : realPart (fixedCyclo F n₀) ≤ realPart (fixedCyclo F n₀) ⊔ U.sup layer :=
    le_sup_left
  obtain ⟨hLM, hDM⟩ := differentIdeal_fixedCyclo_eq_map F n₀ NS hn₀NS
    ((by norm_num : 15 ∣ 55440).trans h55) (realPart (fixedCyclo F n₀) ⊔ U.sup layer) hLE
    (differentIdeal_eq_top_of_isUnramifiedIn' hLE hunr) hRE
  have hE₁K := principalizing_sup_le F n₀ P NS m' n₁ hn₁ U a layer hlay C₁ hC₁
    hP hm' hn₀NS hPNS
  have hE₁r : (realPart (fixedCyclo F n₀) ⊔ U.sup layer) ⊔ C₁ ≤ realC :=
    sup_le (sup_le (realPart_le_realC _) (Finset.sup_le fun ℓ hℓ ↦ hlayR ℓ hℓ))
      fun x hx ↦ hC₁r x hx
  have hodd : ∀ p ∈ m'.primeFactors, p ≠ 2 := by
    intro p hp h2
    apply hm'supp p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    rw [h2]
    exact (by norm_num : 2 ∣ 55440).trans h55
  obtain ⟨γK, hγr, hγK⟩ := exists_real_different_sup_cyclo_of_common m' hcd (hM hI₀) hodd
    hLM (le_sup_left.trans le_sup_left : realPart (fixedCyclo F n₀) ≤
      (realPart (fixedCyclo F n₀) ⊔ U.sup layer) ⊔ C₁) hE₁K hDM z hz hE₁r
  refine ⟨NS * m', inferInstance, hn₀NS.trans (dvd_mul_right _ _), ?_⟩
  exact real_different_of_eq hKeq γK hγr hγK

set_option maxHeartbeats 1600000 in
/-- Apply Jaulent at a fixed preliminary conductor. -/
private theorem exists_real_different_enlarge
    (hcentral : ∀ g : F ≃ₐ[ℚ] F, conjQ.restrictNormal F * g = g * conjQ.restrictNormal F)
    (n₀ : ℕ) [NeZero n₀] (h55 : 55440 ∣ n₀) (hdisc : (discr F).natAbs ∣ n₀) :
    ∃ N : ℕ, ∃ _ : NeZero N, n₀ ∣ N ∧
      ∃ γ : 𝓞 (fixedCyclo F N),
        starRingEnd ℂ ((γ : fixedCyclo F N) : ℂ) = ((γ : fixedCyclo F N) : ℂ) ∧
        differentIdeal ℤ (𝓞 (fixedCyclo F N)) = Ideal.span {γ} := by
  classical
  have hc₀ := fixedCyclo_central F n₀ hcentral
  haveI : IsGalois ℚ (realPart (fixedCyclo F n₀)) := realPart_isGalois _ hc₀
  haveI : IsTotallyReal (realPart (fixedCyclo F n₀)) := realPart_totallyReal _ hc₀
  obtain ⟨U, a, layer, n₁, C₁, hlay, hn₁, -, hT, hC₁, hC₁r, hunr, hprin⟩ :=
    Imported.jaulent_real_cyclotomic_principalization (realPart (fixedCyclo F n₀))
      n₀.primeFactors (fun p hp ↦ Nat.prime_of_mem_primeFactors hp)
      {differentIdeal ℤ (𝓞 (realPart (fixedCyclo F n₀)))}
      (fun I hI ↦ by rw [Finset.mem_singleton.1 hI]; exact differentIdeal_ne_bot)
  obtain ⟨z, hz⟩ := hprin _ (Finset.mem_singleton_self _)
  exact exists_real_different_of_layers F n₀ h55 hdisc U a layer hlay n₁ C₁ hn₁
    hT hC₁ hC₁r hunr z hz

set_option maxHeartbeats 1600000 in
/-- **Readable Lemma 5.1.** For a suitable conductor `N` (a multiple of the preliminary one),
the different of `F ℚ(ζ_N)` is generated by a real algebraic integer. -/
theorem exists_real_different
    (hcentral : ∀ g : F ≃ₐ[ℚ] F, conjQ.restrictNormal F * g = g * conjQ.restrictNormal F)
    (m₀ : ℕ) (hm₀ : 0 < m₀) :
    ∃ N : ℕ, ∃ _ : NeZero N, m₀ ∣ N ∧ 55440 ∣ N ∧ (discr F).natAbs ∣ N ∧
      abelianPart F ≤ cycloC N ∧
      ∃ γ : 𝓞 (fixedCyclo F N),
        starRingEnd ℂ ((γ : fixedCyclo F N) : ℂ) = ((γ : fixedCyclo F N) : ℂ) ∧
        differentIdeal ℤ (𝓞 (fixedCyclo F N)) = Ideal.span {γ} := by
  classical
  obtain ⟨n₀', hn₀', h55', hdisc', hab'⟩ := exists_preconductor F
  haveI : NeZero n₀' := ⟨hn₀'.ne'⟩
  obtain ⟨n₀, hn₀def⟩ : ∃ n, n = n₀' * m₀ := ⟨_, rfl⟩
  have hn₀ : 0 < n₀ := by rw [hn₀def]; exact Nat.mul_pos hn₀' hm₀
  haveI : NeZero n₀ := ⟨hn₀.ne'⟩
  have hn₀'dvd : n₀' ∣ n₀ := by rw [hn₀def]; exact dvd_mul_right n₀' m₀
  have hm₀dvd : m₀ ∣ n₀ := by rw [hn₀def]; exact dvd_mul_left m₀ n₀'
  have h55 : 55440 ∣ n₀ := h55'.trans hn₀'dvd
  have hdisc : (discr F).natAbs ∣ n₀ := hdisc'.trans hn₀'dvd
  have hab : abelianPart F ≤ cycloC n₀ := hab'.trans (cycloC_le_of_dvd hn₀'dvd)
  obtain ⟨N, hNZ, hn₀N, γ, hγr, hγD⟩ :=
    exists_real_different_enlarge F hcentral n₀ h55 hdisc
  haveI := hNZ
  exact ⟨N, hNZ, hm₀dvd.trans hn₀N, h55.trans hn₀N, hdisc.trans hn₀N,
    hab.trans (cycloC_le_of_dvd hn₀N), γ, hγr, hγD⟩

end Main

end RealQuadraticHecke.Host
