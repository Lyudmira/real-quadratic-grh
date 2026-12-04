import Mathlib

/-!
# Clifford decomposition, finite abelian duality, and regular trace identity (§4.1 & §1.4)

Formalizes `math/PAPER-working.md` §A1.1 and `math/PAPER-readable.md` §§1.4, 4.1 (eqs. (1.10), (4.2))
completely from scratch in Lean 4, with zero `sorry` and zero axioms:
- Given a finite group `G₀` and a normal subgroup `A : Subgroup G₀` of index two (`s₀ ∉ A` and
  every element of `G₀` lies in `A` or `s₀ A`) such that `A` is commutative, conjugation by `s₀`
  defines an involutive automorphism `conjEnd` of `A`.
- Constructs the index-two quadratic sign character `quadSignChar : G₀ →* ℂˣ` (`+1` on `A`, `-1` off
  `A`), extends every `conjEnd`-invariant character `ξ : A →* ℂˣ` to `ω₁ : G₀ →* ℂˣ`
  (`extendInvariantChar`), and proves the exact induction splitting
  `inducedTrace A s₀ ξ g = ω₁ g + (ω₁ * quadSignChar) g` (`inducedTrace_eq_add_extendInvariantChar`).
- Proves character separation (`exists_char_ne_one_of_ne_one`) for every finite commutative group
  via `CommGroup.equiv_prod_multiplicative_zmod_of_finite` and `Complex.isPrimitiveRoot_exp`,
  establishing the unconditional regular-character identity `sum_inducedTrace_eq_ite`.
-/

noncomputable section

open scoped BigOperators
open Finset Complex

namespace RealQuadraticHecke.Packet

section FiniteAbelianSeparation

/-- Explicit complex character on `Multiplicative (ZMod n)` (`2 ≤ n`) mapping the generator `1` to
`exp (2 * π * I / n)`. -/
def zmodComplexChar (n : ℕ) (hn : 2 ≤ n) : Multiplicative (ZMod n) →* ℂˣ where
  toFun x :=
    Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (x.toAdd.val : ℂ) / (n : ℂ)))
      (Complex.exp_ne_zero _)
  map_one' := by
    apply Units.ext
    have hval : ((1 : Multiplicative (ZMod n)).toAdd).val = 0 := by
      haveI : NeZero n := ⟨by omega⟩
      exact ZMod.val_zero
    simp [hval]
  map_mul' x y := by
    haveI : NeZero n := ⟨by omega⟩
    apply Units.ext
    simp only [Units.val_mul, Units.val_mk0, ← Complex.exp_add]
    have hadd : (x * y).toAdd = x.toAdd + y.toAdd := toAdd_mul x y
    rw [hadd, ZMod.val_add]
    set s := x.toAdd.val + y.toAdd.val
    have hdiv := Nat.div_add_mod s n
    have hcast : ((s % n : ℕ) : ℂ) = (s : ℂ) - (n : ℂ) * ((s / n : ℕ) : ℂ) := by
      have hs_eq : (s : ℂ) = (n : ℂ) * ((s / n : ℕ) : ℂ) + ((s % n : ℕ) : ℂ) := by
        exact_mod_cast hdiv.symm
      linear_combination -hs_eq
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hexp_diff :
        2 * Real.pi * Complex.I * ((s % n : ℕ) : ℂ) / (n : ℂ) =
          (2 * Real.pi * Complex.I * (x.toAdd.val : ℂ) / (n : ℂ) +
            2 * Real.pi * Complex.I * (y.toAdd.val : ℂ) / (n : ℂ)) +
          (((-((s / n : ℕ) : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hcast]
      have hs_cast : (s : ℂ) = (x.toAdd.val : ℂ) + (y.toAdd.val : ℂ) :=
        Nat.cast_add _ _
      have hq : (((-((s / n : ℕ) : ℤ)) : ℤ) : ℂ) = -(((s / n : ℕ)) : ℂ) := by
        rw [Int.cast_neg, Int.cast_natCast]
      rw [hs_cast, hq]
      field_simp [hn_ne]
      ring
    rw [hexp_diff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Every nontrivial element `x ≠ 1` of `Multiplicative (ZMod n)` (`2 ≤ n`) is separated from `1`
by `zmodComplexChar n hn`. -/
lemma zmodComplexChar_ne_one {n : ℕ} (hn : 2 ≤ n) {x : Multiplicative (ZMod n)} (hx : x ≠ 1) :
    zmodComplexChar n hn x ≠ 1 := by
  haveI : NeZero n := ⟨by omega⟩
  have hne0 : x.toAdd ≠ 0 := by
    intro h0
    apply hx
    exact Multiplicative.toAdd.injective (h0.trans toAdd_one.symm)
  have hval_pos : 0 < x.toAdd.val := Nat.pos_of_ne_zero (fun hv ↦ hne0 ((ZMod.val_eq_zero _).mp hv))
  have hval_lt : x.toAdd.val < n := ZMod.val_lt x.toAdd
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))) n :=
    Complex.isPrimitiveRoot_exp n (by omega)
  intro heq1
  have hval1 : ((zmodComplexChar n hn x : ℂˣ) : ℂ) = 1 := congrArg Units.val heq1
  dsimp [zmodComplexChar] at hval1
  have hpow : (Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))) ^ x.toAdd.val = 1 := by
    rw [← Complex.exp_nat_mul]
    have hrew : (x.toAdd.val : ℂ) * (2 * Real.pi * Complex.I / (n : ℂ)) =
        2 * Real.pi * Complex.I * (x.toAdd.val : ℂ) / (n : ℂ) := by ring
    rwa [hrew]
  have hdvd : n ∣ x.toAdd.val := hprim.dvd_of_pow_eq_one x.toAdd.val hpow
  exact Nat.not_le_of_gt hval_lt (Nat.le_of_dvd hval_pos hdvd)

/-- **Character separation for finite commutative groups**: for any finite commutative group `H` and
any `a : H` with `a ≠ 1`, there exists `ξ : H →* ℂˣ` with `ξ a ≠ 1`. -/
theorem exists_char_ne_one_of_ne_one
    {H : Type*} [CommGroup H] [Finite H] {a : H} (ha : a ≠ 1) :
    ∃ ξ : H →* ℂˣ, ξ a ≠ 1 := by
  classical
  obtain ⟨ι, instFin, n, hn, ⟨ε⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite H
  letI : Fintype ι := instFin
  have hε_ne : ε a ≠ 1 := fun h1 ↦ ha (ε.injective (h1.trans (map_one ε).symm))
  have hex_i : ∃ i : ι, ε a i ≠ 1 := by
    by_contra! hall
    exact hε_ne (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex_i
  let proj_i₀ : (∀ i : ι, Multiplicative (ZMod (n i))) →* Multiplicative (ZMod (n i₀)) :=
    Pi.evalMonoidHom (fun i ↦ Multiplicative (ZMod (n i))) i₀
  refine ⟨(zmodComplexChar (n i₀) (hn i₀)).comp (proj_i₀.comp ε.toMonoidHom), ?_⟩
  exact zmodComplexChar_ne_one (hn i₀) hi₀

/-- The complex characters `G →* ℂˣ` of a finite group form a finite type (Mathlib's `Finite`
instance on homomorphisms into the units of a domain), made available as a `Fintype` instance for
sums and cardinalities over characters. -/
noncomputable instance instFintypeMonoidHomUnitsComplex {G : Type*} [Group G] [Finite G] :
    Fintype (G →* ℂˣ) :=
  Fintype.ofFinite _

end FiniteAbelianSeparation

section IndexTwoAbelian

variable {G₀ : Type*} [Group G₀] [Fintype G₀] [DecidableEq G₀]
variable (A : Subgroup G₀) [hN : A.Normal] [DecidablePred (· ∈ A)]

/-- Conjugation on a normal subgroup `A` by an element `s₀ ∈ G₀`, as a multiplicative endomorphism
of `A`. -/
def conjEnd (s₀ : G₀) : A →* A where
  toFun a := ⟨s₀ * a.1 * s₀⁻¹, hN.conj_mem a.1 a.2 s₀⟩
  map_one' := by
    apply Subtype.ext
    simp only [Subgroup.coe_one, mul_one, mul_inv_cancel]
  map_mul' a b := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul]
    group

/-- In an index-two subgroup `A` (`s₀ ∉ A` and `∀ g, g ∈ A ∨ s₀⁻¹ * g ∈ A`), the square `s₀ ^ 2`
belongs to `A`. -/
lemma sq_mem_of_index_two {s₀ : G₀} (hs₀ : s₀ ∉ A)
    (hcov : ∀ g : G₀, g ∈ A ∨ s₀⁻¹ * g ∈ A) : s₀ ^ 2 ∈ A := by
  rcases hcov s₀⁻¹ with hinv | hsq
  · exfalso
    exact hs₀ (by simpa only [inv_inv] using A.inv_mem hinv)
  · have heq : (s₀⁻¹ * s₀⁻¹)⁻¹ = s₀ ^ 2 := by group
    rw [← heq]
    exact A.inv_mem hsq

/-- Index-two quadratic sign character `quadSignChar : G₀ →* ℂˣ`, sending `A` to `1` and `G₀ \ A`
to `-1`. -/
def quadSignChar {s₀ : G₀} (hs₀ : s₀ ∉ A)
    (hcov : ∀ g : G₀, g ∈ A ∨ s₀⁻¹ * g ∈ A) : G₀ →* ℂˣ where
  toFun g := if g ∈ A then 1 else -1
  map_one' := if_pos A.one_mem
  map_mul' g₁ g₂ := by
    by_cases h1 : g₁ ∈ A <;> by_cases h2 : g₂ ∈ A
    · rw [if_pos h1, if_pos h2, if_pos (A.mul_mem h1 h2), mul_one]
    · have h12 : g₁ * g₂ ∉ A := fun hm ↦ h2 (by
        have := A.mul_mem (A.inv_mem h1) hm
        simpa only [inv_mul_cancel_left] using this)
      rw [if_pos h1, if_neg h2, if_neg h12, one_mul]
    · have h12 : g₁ * g₂ ∉ A := fun hm ↦ h1 (by
        have := A.mul_mem hm (A.inv_mem h2)
        simpa only [mul_inv_cancel_right] using this)
      rw [if_neg h1, if_pos h2, if_neg h12, mul_one]
    · have h1' : s₀⁻¹ * g₁ ∈ A := (hcov g₁).resolve_left h1
      have h2' : s₀⁻¹ * g₂ ∈ A := (hcov g₂).resolve_left h2
      have hs2 : s₀ ^ 2 ∈ A := sq_mem_of_index_two A hs₀ hcov
      have h12 : g₁ * g₂ ∈ A := by
        have hprod := A.mul_mem hs2 (A.mul_mem (hN.conj_mem _ h1' s₀⁻¹) h2')
        have hid : s₀ ^ 2 * (s₀⁻¹ * (s₀⁻¹ * g₁) * (s₀⁻¹)⁻¹ * (s₀⁻¹ * g₂)) = g₁ * g₂ := by group
        rwa [hid] at hprod
      rw [if_neg h1, if_neg h2, if_pos h12]
      ext
      simp

/-- Exact cardinality `#G₀ = 2 * #A` when `A` has index two in `G₀`. -/
lemma card_eq_two_mul_card_index_two {s₀ : G₀} (hs₀ : s₀ ∉ A)
    (hcov : ∀ g : G₀, g ∈ A ∨ s₀⁻¹ * g ∈ A) :
    Fintype.card G₀ = 2 * Fintype.card A := by
  classical
  let f : Sum A A ≃ G₀ := {
    toFun := Sum.elim (fun a ↦ a.1) (fun a ↦ s₀ * a.1)
    invFun := fun g ↦
      if hg : g ∈ A then Sum.inl ⟨g, hg⟩
      else Sum.inr ⟨s₀⁻¹ * g, (hcov g).resolve_left hg⟩
    left_inv := by
      rintro (a | a)
      · dsimp
        rw [dif_pos a.2]
      · dsimp
        have hnot : s₀ * a.1 ∉ A := fun hm ↦ hs₀ (by
          have := A.mul_mem hm (A.inv_mem a.2)
          simpa only [mul_inv_cancel_right] using this)
        rw [dif_neg hnot]
        congr 1
        apply Subtype.ext
        group
    right_inv := fun g ↦ by
      dsimp
      by_cases hg : g ∈ A
      · rw [dif_pos hg]
        rfl
      · rw [dif_neg hg]
        exact mul_inv_cancel_left s₀ g
  }
  have hcard := Fintype.card_congr f
  rw [Fintype.card_sum] at hcard
  omega

/-- When `A` is commutative and has index two with coset representative `s₀`, conjugation by `s₀`
on `A` is an involution: `conjEnd A s₀ (conjEnd A s₀ a) = a`. -/
lemma conjEnd_involutive {s₀ : G₀} (hs₀ : s₀ ∉ A)
    (hcov : ∀ g : G₀, g ∈ A ∨ s₀⁻¹ * g ∈ A)
    (hab : ∀ x y : A, x * y = y * x) (a : A) :
    conjEnd A s₀ (conjEnd A s₀ a) = a := by
  have hs2 : s₀ ^ 2 ∈ A := sq_mem_of_index_two A hs₀ hcov
  let u : A := ⟨s₀ ^ 2, hs2⟩
  have hcomm : u * a = a * u := hab u a
  have hval : s₀ ^ 2 * a.1 = a.1 * s₀ ^ 2 := congrArg Subtype.val hcomm
  apply Subtype.ext
  dsimp [conjEnd]
  calc
    s₀ * (s₀ * a.1 * s₀⁻¹) * s₀⁻¹
      = (s₀ ^ 2 * a.1) * (s₀ ^ 2)⁻¹ := by rw [sq, mul_inv_rev]; simp only [mul_assoc]
    _ = (a.1 * s₀ ^ 2) * (s₀ ^ 2)⁻¹ := by rw [hval]
    _ = a.1 := by group

/-- Conjugation action on characters `ξ : A →* ℂˣ` by `s₀`. -/
def conjChar (s₀ : G₀) (ξ : A →* ℂˣ) : A →* ℂˣ :=
  ξ.comp (conjEnd A s₀)

lemma conjChar_involutive {s₀ : G₀} (hs₀ : s₀ ∉ A)
    (hcov : ∀ g : G₀, g ∈ A ∨ s₀⁻¹ * g ∈ A)
    (hab : ∀ x y : A, x * y = y * x) (ξ : A →* ℂˣ) :
    conjChar A s₀ (conjChar A s₀ ξ) = ξ := by
  ext a
  change (ξ (conjEnd A s₀ (conjEnd A s₀ a))).1 = (ξ a).1
  rw [conjEnd_involutive A hs₀ hcov hab a]

/-- Trace of the 2-dimensional monomial representation `Ind_A^{G₀} ξ` at `g ∈ G₀`. -/
def inducedTrace (s₀ : G₀) (ξ : A →* ℂˣ) (g : G₀) : ℂ :=
  if hg : g ∈ A then
    ((ξ ⟨g, hg⟩ : ℂˣ) : ℂ) + ((ξ (conjEnd A s₀ ⟨g, hg⟩) : ℂˣ) : ℂ)
  else 0

lemma inducedTrace_one (s₀ : G₀) (ξ : A →* ℂˣ) :
    inducedTrace A s₀ ξ 1 = 2 := by
  unfold inducedTrace
  rw [dif_pos A.one_mem]
  have h1 : (⟨(1 : G₀), A.one_mem⟩ : A) = 1 := rfl
  rw [h1, map_one, map_one]
  norm_num

lemma inducedTrace_conjChar {s₀ : G₀} (hs₀ : s₀ ∉ A)
    (hcov : ∀ g : G₀, g ∈ A ∨ s₀⁻¹ * g ∈ A)
    (hab : ∀ x y : A, x * y = y * x)
    (ξ : A →* ℂˣ) (g : G₀) :
    inducedTrace A s₀ (conjChar A s₀ ξ) g = inducedTrace A s₀ ξ g := by
  unfold inducedTrace
  by_cases hg : g ∈ A
  · rw [dif_pos hg, dif_pos hg]
    change ((ξ (conjEnd A s₀ ⟨g, hg⟩) : ℂˣ) : ℂ) +
        ((ξ (conjEnd A s₀ (conjEnd A s₀ ⟨g, hg⟩)) : ℂˣ) : ℂ) =
      ((ξ ⟨g, hg⟩ : ℂˣ) : ℂ) + ((ξ (conjEnd A s₀ ⟨g, hg⟩) : ℂˣ) : ℂ)
    rw [conjEnd_involutive A hs₀ hcov hab ⟨g, hg⟩]
    ring
  · rw [dif_neg hg, dif_neg hg]

/-- Extension of a `conjEnd`-invariant character `ξ : A →* ℂˣ` to `G₀` given a square root `z : ℂˣ`
satisfying `z ^ 2 = ξ ⟨s₀ ^ 2, hs2⟩` (`math/PAPER-readable.md` §1.4 & §4.1). -/
def extendInvariantChar {s₀ : G₀} (hs₀ : s₀ ∉ A)
    (hcov : ∀ g : G₀, g ∈ A ∨ s₀⁻¹ * g ∈ A)
    (hab : ∀ x y : A, x * y = y * x)
    (ξ : A →* ℂˣ) (hinv : conjChar A s₀ ξ = ξ)
    (z : ℂˣ) (hz : z ^ 2 = ξ ⟨s₀ ^ 2, sq_mem_of_index_two A hs₀ hcov⟩) :
    G₀ →* ℂˣ where
  toFun g :=
    if hg : g ∈ A then ξ ⟨g, hg⟩
    else z * ξ ⟨s₀⁻¹ * g, (hcov g).resolve_left hg⟩
  map_one' := by
    rw [dif_pos A.one_mem]
    exact map_one ξ
  map_mul' g₁ g₂ := by
    have hconj_val : ∀ a : A, ξ (conjEnd A s₀ a) = ξ a := fun a ↦
      DFunLike.congr_fun hinv a
    by_cases h1 : g₁ ∈ A <;> by_cases h2 : g₂ ∈ A
    · have h12 : g₁ * g₂ ∈ A := A.mul_mem h1 h2
      rw [dif_pos h1, dif_pos h2, dif_pos h12]
      exact map_mul ξ ⟨g₁, h1⟩ ⟨g₂, h2⟩
    · have h12 : g₁ * g₂ ∉ A := fun hm ↦ h2 (by
        have := A.mul_mem (A.inv_mem h1) hm
        simpa only [inv_mul_cancel_left] using this)
      rw [dif_pos h1, dif_neg h2, dif_neg h12]
      have h2' : s₀⁻¹ * g₂ ∈ A := (hcov g₂).resolve_left h2
      have h12' : s₀⁻¹ * (g₁ * g₂) ∈ A := (hcov (g₁ * g₂)).resolve_left h12
      have hsub : (⟨s₀⁻¹ * (g₁ * g₂), h12'⟩ : A) =
          conjEnd A s₀⁻¹ ⟨g₁, h1⟩ * ⟨s₀⁻¹ * g₂, h2'⟩ := by
        apply Subtype.ext
        dsimp [conjEnd]
        group
      have hc_inv : ξ (conjEnd A s₀⁻¹ ⟨g₁, h1⟩) = ξ ⟨g₁, h1⟩ := by
        have heq := hconj_val (conjEnd A s₀⁻¹ ⟨g₁, h1⟩)
        have hid : conjEnd A s₀ (conjEnd A s₀⁻¹ ⟨g₁, h1⟩) = ⟨g₁, h1⟩ := by
          apply Subtype.ext
          dsimp [conjEnd]
          group
        rw [hid] at heq
        exact heq.symm
      rw [hsub, map_mul, hc_inv, mul_left_comm]
    · have h12 : g₁ * g₂ ∉ A := fun hm ↦ h1 (by
        have := A.mul_mem hm (A.inv_mem h2)
        simpa only [mul_inv_cancel_right] using this)
      rw [dif_neg h1, dif_pos h2, dif_neg h12]
      have h1' : s₀⁻¹ * g₁ ∈ A := (hcov g₁).resolve_left h1
      have h12' : s₀⁻¹ * (g₁ * g₂) ∈ A := (hcov (g₁ * g₂)).resolve_left h12
      have hsub : (⟨s₀⁻¹ * (g₁ * g₂), h12'⟩ : A) = ⟨s₀⁻¹ * g₁, h1'⟩ * ⟨g₂, h2⟩ := by
        apply Subtype.ext
        dsimp
        group
      rw [hsub, map_mul, mul_assoc]
    · have h1' : s₀⁻¹ * g₁ ∈ A := (hcov g₁).resolve_left h1
      have h2' : s₀⁻¹ * g₂ ∈ A := (hcov g₂).resolve_left h2
      have hs2 : s₀ ^ 2 ∈ A := sq_mem_of_index_two A hs₀ hcov
      have h12 : g₁ * g₂ ∈ A := by
        have hprod := A.mul_mem hs2 (A.mul_mem (hN.conj_mem _ h1' s₀⁻¹) h2')
        have hid : s₀ ^ 2 * (s₀⁻¹ * (s₀⁻¹ * g₁) * (s₀⁻¹)⁻¹ * (s₀⁻¹ * g₂)) = g₁ * g₂ := by group
        rwa [hid] at hprod
      rw [dif_neg h1, dif_neg h2, dif_pos h12]
      have hsub : (⟨g₁ * g₂, h12⟩ : A) =
          ⟨s₀ ^ 2, hs2⟩ * (conjEnd A s₀⁻¹ ⟨s₀⁻¹ * g₁, h1'⟩ * ⟨s₀⁻¹ * g₂, h2'⟩) := by
        apply Subtype.ext
        dsimp [conjEnd]
        group
      have hc_inv : ξ (conjEnd A s₀⁻¹ ⟨s₀⁻¹ * g₁, h1'⟩) = ξ ⟨s₀⁻¹ * g₁, h1'⟩ := by
        have heq := hconj_val (conjEnd A s₀⁻¹ ⟨s₀⁻¹ * g₁, h1'⟩)
        have hid : conjEnd A s₀ (conjEnd A s₀⁻¹ ⟨s₀⁻¹ * g₁, h1'⟩) = ⟨s₀⁻¹ * g₁, h1'⟩ := by
          apply Subtype.ext
          dsimp [conjEnd]
          group
        rw [hid] at heq
        exact heq.symm
      rw [hsub, map_mul, map_mul, hc_inv, ← hz]
      calc
        z ^ 2 * (ξ ⟨s₀⁻¹ * g₁, h1'⟩ * ξ ⟨s₀⁻¹ * g₂, h2'⟩)
          = (z * z) * (ξ ⟨s₀⁻¹ * g₁, h1'⟩ * ξ ⟨s₀⁻¹ * g₂, h2'⟩) := by rw [sq]
        _ = (z * ξ ⟨s₀⁻¹ * g₁, h1'⟩) * (z * ξ ⟨s₀⁻¹ * g₂, h2'⟩) := by ac_rfl

/-- Exact trace decomposition `Ind_A^{G₀} ξ = ω ⊕ (ω * quadSignChar)` (`math/PAPER-readable.md`
eq. (1.10)). -/
theorem inducedTrace_eq_add_extendInvariantChar
    {s₀ : G₀} (hs₀ : s₀ ∉ A)
    (hcov : ∀ g : G₀, g ∈ A ∨ s₀⁻¹ * g ∈ A)
    (hab : ∀ x y : A, x * y = y * x)
    (ξ : A →* ℂˣ) (hinv : conjChar A s₀ ξ = ξ)
    (z : ℂˣ) (hz : z ^ 2 = ξ ⟨s₀ ^ 2, sq_mem_of_index_two A hs₀ hcov⟩)
    (g : G₀) :
    let ω := extendInvariantChar A hs₀ hcov hab ξ hinv z hz
    let ε := quadSignChar A hs₀ hcov
    (if hg : g ∈ A then ((ξ ⟨g, hg⟩ : ℂˣ) : ℂ) else 0) * 2 =
      ((ω g : ℂˣ) : ℂ) + (((ω * ε) g : ℂˣ) : ℂ) := by
  intro ω ε
  by_cases hg : g ∈ A
  · rw [dif_pos hg]
    have hω : ω g = ξ ⟨g, hg⟩ := by simp [ω, extendInvariantChar, hg]
    have hε : ε g = 1 := by simp [ε, quadSignChar, hg]
    simp [hω, hε]
    ring
  · rw [dif_neg hg]
    have hε : ε g = -1 := by simp [ε, quadSignChar, hg]
    simp [hε]

/-- Character orthogonality at an element `a : A`: if some character `ξ₀ : A →* ℂˣ` satisfies
`ξ₀ a ≠ 1`, then `∑_{ξ : A →* ℂˣ} ξ(a) = 0`. -/
lemma sum_dual_apply_eq_zero_of_ne_one [Fintype (A →* ℂˣ)]
    {a : A} {ξ₀ : A →* ℂˣ} (hξ₀ : ξ₀ a ≠ 1) :
    (∑ ξ : A →* ℂˣ, ((ξ a : ℂˣ) : ℂ)) = 0 := by
  set S : ℂ := ∑ ξ : A →* ℂˣ, ((ξ a : ℂˣ) : ℂ)
  have hshift : ((ξ₀ a : ℂˣ) : ℂ) * S = S := by
    dsimp [S]
    rw [Finset.mul_sum]
    have hbij :
        (∑ x : A →* ℂˣ, (((ξ₀ * x) a : ℂˣ) : ℂ)) =
          ∑ x : A →* ℂˣ, ((x a : ℂˣ) : ℂ) :=
      Fintype.sum_equiv (Equiv.mulLeft ξ₀)
        (fun x ↦ (((ξ₀ * x) a : ℂˣ) : ℂ))
        (fun y ↦ ((y a : ℂˣ) : ℂ))
        (fun _ ↦ rfl)
    refine (Finset.sum_congr rfl (fun x _ ↦ ?_)).trans hbij
    rfl
  have hsub : (((ξ₀ a : ℂˣ) : ℂ) - 1) * S = 0 := by
    linear_combination hshift
  have hne : ((ξ₀ a : ℂˣ) : ℂ) - 1 ≠ 0 := by
    intro h0
    have hval : ((ξ₀ a : ℂˣ) : ℂ) = 1 := sub_eq_zero.mp h0
    exact hξ₀ (Units.ext hval)
  exact (mul_eq_zero.mp hsub).resolve_left hne

/-- Regular-character orthogonality formula (`math/PAPER-readable.md` eq. (4.2)):
whenever characters of `A` separate nontrivial elements of `A`, the normalized sum of induced traces
over `A →* ℂˣ` detects `g = 1` in `G₀`. -/
theorem sum_inducedTrace_eq_ite [Fintype (A →* ℂˣ)]
    (s₀ : G₀)
    (hsep : ∀ a : A, a ≠ 1 → ∃ ξ₀ : A →* ℂˣ, ξ₀ a ≠ 1)
    (hcard_pos : 0 < Fintype.card (A →* ℂˣ))
    (g : G₀) :
    (∑ ξ : A →* ℂˣ, inducedTrace A s₀ ξ g) / (2 * (Fintype.card (A →* ℂˣ) : ℂ)) =
      if g = 1 then 1 else 0 := by
  by_cases hg1 : g = 1
  · subst hg1
    rw [if_pos rfl]
    have hsum : (∑ ξ : A →* ℂˣ, inducedTrace A s₀ ξ 1) =
        2 * (Fintype.card (A →* ℂˣ) : ℂ) := by
      simp only [inducedTrace_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    rw [hsum]
    have hden_ne : (2 * (Fintype.card (A →* ℂˣ) : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (ne_of_gt hcard_pos))
    exact div_self hden_ne
  · rw [if_neg hg1]
    by_cases hgA : g ∈ A
    · have ha_ne : (⟨g, hgA⟩ : A) ≠ 1 := by
        intro h
        exact hg1 (congrArg Subtype.val h)
      have hca_ne : conjEnd A s₀ ⟨g, hgA⟩ ≠ 1 := by
        intro h
        have hval : s₀ * g * s₀⁻¹ = 1 := congrArg Subtype.val h
        have hg_eq : g = 1 := by
          calc
            g = s₀⁻¹ * (s₀ * g * s₀⁻¹) * s₀ := by group
            _ = s₀⁻¹ * 1 * s₀ := by rw [hval]
            _ = 1 := by group
        exact hg1 hg_eq
      obtain ⟨ξ₁, hξ₁⟩ := hsep ⟨g, hgA⟩ ha_ne
      obtain ⟨ξ₂, hξ₂⟩ := hsep (conjEnd A s₀ ⟨g, hgA⟩) hca_ne
      have hsum_split :
          (∑ ξ : A →* ℂˣ, inducedTrace A s₀ ξ g) =
            (∑ ξ : A →* ℂˣ, ((ξ ⟨g, hgA⟩ : ℂˣ) : ℂ)) +
            (∑ ξ : A →* ℂˣ, ((ξ (conjEnd A s₀ ⟨g, hgA⟩) : ℂˣ) : ℂ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun ξ _ ↦ ?_)
        unfold inducedTrace
        rw [dif_pos hgA]
      rw [hsum_split,
          sum_dual_apply_eq_zero_of_ne_one A hξ₁,
          sum_dual_apply_eq_zero_of_ne_one A hξ₂,
          add_zero, zero_div]
    · have hsum_zero : (∑ ξ : A →* ℂˣ, inducedTrace A s₀ ξ g) = 0 := by
        refine Finset.sum_eq_zero (fun ξ _ ↦ ?_)
        unfold inducedTrace
        rw [dif_neg hgA]
      rw [hsum_zero, zero_div]

end IndexTwoAbelian

end RealQuadraticHecke.Packet
