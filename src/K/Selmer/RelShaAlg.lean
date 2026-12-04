import Mathlib

/-!
# Two standalone auxiliary lemmas

* `eq_zero_of_forall_char`, `eq_of_forall_odd_char`: unit-valued characters of a finite abelian
  group separate functions (plain version, and the version with only the characters that are `-1`
  on a fixed involution `c`).
* `torsion_unit_eq_one`: a root of unity in the ring of integers of a number field that is `≡ 1`
  modulo two prime ideals of different residue characteristics is `1`.
-/

namespace RealQuadraticHecke.RelSha

open Finset

/-- Characters `G →* ℂˣ` of a finite abelian group separate functions: if `∑ σ, x σ * χ σ = 0`
for every character, then `x = 0`. -/
theorem eq_zero_of_forall_char {G : Type} [CommGroup G] [Fintype G] (x : G → ℂ)
    (h : ∀ χ : G →* ℂˣ, ∑ σ, x σ * (χ σ : ℂ) = 0) : x = 0 := by
  classical
  -- every additive character of `Additive G` gives a unit-valued character of `G`
  have h' : ∀ ψ : AddChar (Additive G) ℂ, ∑ σ : G, x σ * ψ (Additive.ofMul σ) = 0 := by
    intro ψ
    let f : G →* ℂ :=
      { toFun := fun g => ψ (Additive.ofMul g)
        map_one' := by simp
        map_mul' := fun a b => by simp [AddChar.map_add_eq_mul] }
    have := h f.toHomUnits
    simp only [MonoidHom.coe_toHomUnits] at this
    exact this
  funext τ
  have hinner : ∀ σ : G, ∑ ψ : AddChar (Additive G) ℂ,
      ψ (Additive.ofMul τ⁻¹) * (x σ * ψ (Additive.ofMul σ)) =
      x σ * ∑ ψ : AddChar (Additive G) ℂ, ψ (Additive.ofMul (σ * τ⁻¹)) := by
    intro σ
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [ofMul_mul, AddChar.map_add_eq_mul]
    ring
  have key : ∑ ψ : AddChar (Additive G) ℂ,
      ψ (Additive.ofMul τ⁻¹) * ∑ σ : G, x σ * ψ (Additive.ofMul σ) =
      x τ * (Fintype.card (Additive G) : ℂ) := by
    calc ∑ ψ : AddChar (Additive G) ℂ,
          ψ (Additive.ofMul τ⁻¹) * ∑ σ : G, x σ * ψ (Additive.ofMul σ)
        = ∑ σ : G, ∑ ψ : AddChar (Additive G) ℂ,
            ψ (Additive.ofMul τ⁻¹) * (x σ * ψ (Additive.ofMul σ)) := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
      _ = ∑ σ : G, x σ * ∑ ψ : AddChar (Additive G) ℂ, ψ (Additive.ofMul (σ * τ⁻¹)) :=
          Finset.sum_congr rfl fun σ _ => hinner σ
      _ = x τ * (Fintype.card (Additive G) : ℂ) := by
          simp_rw [AddChar.sum_apply_eq_ite]
          rw [Finset.sum_eq_single τ]
          · simp
          · intro σ _ hσ
            rw [ite_eq_right, mul_zero]
            rw [ofMul_eq_zero, mul_inv_eq_one]
            exact hσ
          · intro hτ
            exact absurd (Finset.mem_univ τ) hτ
  have h0 : x τ * (Fintype.card (Additive G) : ℂ) = 0 := by
    rw [← key]
    exact Finset.sum_eq_zero fun ψ _ => by rw [h' ψ, mul_zero]
  exact (mul_eq_zero.mp h0).resolve_right (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- If `c` is an involution of the finite abelian group `G` and `∑ σ, x σ * χ σ = 0` for every
character with `χ c = -1`, then `x` is invariant under translation by `c`. -/
theorem eq_of_forall_odd_char {G : Type} [CommGroup G] [Fintype G] (c : G) (hc : c * c = 1)
    (x : G → ℂ) (h : ∀ χ : G →* ℂˣ, (χ c : ℂ) = -1 → ∑ σ, x σ * (χ σ : ℂ) = 0) :
    ∀ σ, x σ = x (c * σ) := by
  have hy : (fun σ => x σ - x (c * σ)) = 0 := by
    apply eq_zero_of_forall_char
    intro χ
    have hχc : (χ c : ℂ) * (χ c : ℂ) = 1 := by
      rw [← Units.val_mul, ← map_mul, hc, map_one, Units.val_one]
    have hshift : ∑ σ, x (c * σ) * (χ σ : ℂ) = (χ c : ℂ) * ∑ σ, x σ * (χ σ : ℂ) := by
      rw [Finset.mul_sum]
      have h2 : ∀ σ, x (c * σ) * (χ σ : ℂ) = (χ c : ℂ) * (x (c * σ) * (χ (c * σ) : ℂ)) := by
        intro σ
        have hσ : (χ σ : ℂ) = (χ c : ℂ) * (χ (c * σ) : ℂ) := by
          rw [← Units.val_mul, ← map_mul, ← mul_assoc, hc, one_mul]
        rw [hσ]
        ring
      rw [Finset.sum_congr rfl fun σ _ => h2 σ]
      exact Equiv.sum_comp (Equiv.mulLeft c) (fun σ => (χ c : ℂ) * (x σ * (χ σ : ℂ)))
    simp only [sub_mul, Finset.sum_sub_distrib, hshift]
    rcases mul_self_eq_one_iff.mp hχc with h1 | h1
    · rw [h1]
      ring
    · rw [h χ h1]
      ring
  intro σ
  have := congrFun hy σ
  simp only [Pi.zero_apply] at this
  exact sub_eq_zero.mp this

/-- A primitive `p`-th root of unity (`1 < p`) that is `≡ 1` modulo an ideal `P` forces
`p ∈ P`, because `∑_{i < p} ξ ^ i = 0`. -/
theorem natCast_mem_of_isPrimitiveRoot {R : Type*} [CommRing R] [IsDomain R] {ξ : R} {p : ℕ}
    (hξ : IsPrimitiveRoot ξ p) (hp : 1 < p) (P : Ideal R) (hP : ξ - 1 ∈ P) : (p : R) ∈ P := by
  have hmk : Ideal.Quotient.mk P ξ = 1 := (Ideal.Quotient.mk_eq_one_iff_sub_mem ξ).mpr hP
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have h := congrArg (Ideal.Quotient.mk P) (hξ.geom_sum_eq_zero hp)
  simpa [map_sum, map_pow, hmk] using h

/-- A root of unity in `𝓞 H` that is `≡ 1` modulo a prime above `r₁` and modulo a prime above
`r₂ ≠ r₁` is trivial. -/
theorem torsion_unit_eq_one {H : Type} [Field H] [NumberField H]
    (ζ : (NumberField.RingOfIntegers H)ˣ) (hζ : IsOfFinOrder ζ)
    (P₁ P₂ : Ideal (NumberField.RingOfIntegers H)) [P₁.IsPrime] [P₂.IsPrime] {r₁ r₂ : ℕ}
    (hr : r₁ ≠ r₂) (hr₁ : r₁.Prime) (hr₂ : r₂.Prime)
    (h₁ : (r₁ : NumberField.RingOfIntegers H) ∈ P₁)
    (h₂ : (r₂ : NumberField.RingOfIntegers H) ∈ P₂)
    (hζ₁ : (ζ : NumberField.RingOfIntegers H) - 1 ∈ P₁)
    (hζ₂ : (ζ : NumberField.RingOfIntegers H) - 1 ∈ P₂) : ζ = 1 := by
  by_contra hne
  have hn0 : orderOf ζ ≠ 0 := hζ.orderOf_pos.ne'
  have hn1 : orderOf ζ ≠ 1 := fun h => hne (orderOf_eq_one_iff.mp h)
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
  -- `ζ ^ (orderOf ζ / p)` is a primitive `p`-th root of unity
  have hprim : IsPrimitiveRoot (((ζ ^ (orderOf ζ / p) : (NumberField.RingOfIntegers H)ˣ)) :
      NumberField.RingOfIntegers H) p := by
    rw [IsPrimitiveRoot.coe_units_iff]
    have hord := orderOf_pow_orderOf_div hn0 hpn
    have := IsPrimitiveRoot.orderOf (ζ ^ (orderOf ζ / p))
    rwa [hord] at this
  have hmem : ∀ P : Ideal (NumberField.RingOfIntegers H),
      (ζ : NumberField.RingOfIntegers H) - 1 ∈ P → (p : NumberField.RingOfIntegers H) ∈ P := by
    intro P hP
    refine natCast_mem_of_isPrimitiveRoot hprim hp.one_lt P ?_
    have hdvd : (ζ : NumberField.RingOfIntegers H) - 1 ∣
        (((ζ ^ (orderOf ζ / p) : (NumberField.RingOfIntegers H)ˣ)) :
          NumberField.RingOfIntegers H) - 1 := by
      simpa [Units.val_pow_eq_pow_val] using
        sub_dvd_pow_sub_pow (ζ : NumberField.RingOfIntegers H) 1 (orderOf ζ / p)
    obtain ⟨d, hd⟩ := hdvd
    rw [hd]
    exact P.mul_mem_right d hP
  -- a prime ideal cannot contain two distinct rational primes
  have key : ∀ P : Ideal (NumberField.RingOfIntegers H), P.IsPrime → ∀ r : ℕ, r.Prime →
      (r : NumberField.RingOfIntegers H) ∈ P → (p : NumberField.RingOfIntegers H) ∈ P →
      p = r := by
    intro P hP r hr hrP hpP
    by_contra hpr
    obtain ⟨u, v, huv⟩ :=
      Nat.Coprime.cast (R := NumberField.RingOfIntegers H) ((Nat.coprime_primes hp hr).mpr hpr)
    apply hP.ne_top
    rw [Ideal.eq_top_iff_one, ← huv]
    exact P.add_mem (P.mul_mem_left u hpP) (P.mul_mem_left v hrP)
  exact hr ((key P₁ inferInstance r₁ hr₁ h₁ (hmem P₁ hζ₁)).symm.trans
    (key P₂ inferInstance r₂ hr₂ h₂ (hmem P₂ hζ₂)))

end RealQuadraticHecke.RelSha
