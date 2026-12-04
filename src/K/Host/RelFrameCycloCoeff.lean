import K.Host.RelFrameHostKeys

/-! Arithmetic of the quadratic coefficient and coprime scalar in (10.3). -/

noncomputable section

open Finset NumberField

namespace RealQuadraticHecke.Host

/-- The nilpotence of `a` modulo `n` makes `z ↦ a z² + z` a permutation. -/
lemma exists_cycloCoeff {n a : ℕ} [NeZero n] (h : n ∣ a ^ n) :
    ∃ z < n, ∃ e : ℕ, a * z ^ 2 + z + 1 = n * e := by
  obtain ⟨z, hz⟩ := (@Finite.surjective_of_injective (ZMod n) _
    (fun y ↦ (a : ZMod n) * y ^ 2 + y) (fun x y hxy ↦
      (IsNilpotent.isUnit_add_one (r := (a : ZMod n) * (x + y))
        ⟨n, by rw [mul_pow, ← Nat.cast_pow, (ZMod.natCast_eq_zero_iff _ _).2 h, zero_mul]⟩
        ).mul_left_cancel (by linear_combination hxy))) (-1)
  refine ⟨z.val, z.val_lt, ?_⟩
  have hz' : ((↑(a * z.val ^ 2 + z.val + 1 : ℕ)) : ZMod n) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    change (a : ZMod n) * z ^ 2 + z = -1 at hz
    rw [hz]
    ring
  exact (ZMod.natCast_eq_zero_iff _ _).1 hz'

/-- The scalar contributed by one prime in (10.3). -/
def cycloScalarTerm (n a z e p M : ℕ) : ℕ := n + M * (1 + 2 * a * (z + p * M * e))

/-- Reduction modulo any prime of the conductor leaves exactly one nonzero term. -/
lemma coprime_cycloScalar {n a z e : ℕ} [NeZero n] (M : n.primeFactors → ℕ)
    (ha : ∀ p ∈ n.primeFactors, p ∣ a)
    (hM : ∀ l (p : n.primeFactors), (p : ℕ) ∣ M l ↔ p ≠ l) :
    n.Coprime (∑ l : n.primeFactors, cycloScalarTerm n a z e l (M l)) := by
  classical
  apply Nat.coprime_of_dvd
  intro p hp hpn hpC
  let l : n.primeFactors := ⟨p, Nat.mem_primeFactors.2 ⟨hp, hpn, NeZero.ne n⟩⟩
  have hzero := (ZMod.natCast_eq_zero_iff _ _).2 hpC
  have hn0 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hpn
  have ha0 : (a : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (ha p l.property)
  have hMl : (M l : ZMod p) ≠ 0 := by
    intro h
    exact ((hM l l).1 ((ZMod.natCast_eq_zero_iff _ _).1 h)) rfl
  apply hMl
  rw [Nat.cast_sum] at hzero
  have hs : (∑ j : n.primeFactors, (M j : ZMod p)) = 0 := by
    simpa [cycloScalarTerm, hn0, ha0] using hzero
  rw [Fintype.sum_eq_single l] at hs
  · exact hs
  · intro j hj
    exact (ZMod.natCast_eq_zero_iff _ _).2 ((hM j l).2 (Ne.symm hj))

end RealQuadraticHecke.Host

namespace RealQuadraticHecke.KFixedField

variable {P : KParams} (X : KFixedField P)
variable {S c : ℕ} {aux : Finset ℕ} [NeZero (∏ q ∈ aux, q)]
variable (hA : P.AuxAdmissible aux)

local notation "AA" => ∏ q ∈ aux, q
local notation "nA" => P.nNew S c AA
local notation "H" => X.host (S := S) (c := c) hA

/-- The actual selector used by the host retains the old residues and the norm bound. -/
lemma host_selector_spec : ∃ a : ℕ,
    (H).cN * star (H).cN = a ∧
    (∀ p : ℕ, p.Prime → p ∣ P.N₀ * AA → p ∣ a) ∧
    a ≤ P.d * (P.N₀ * AA) ^ 2 ∧
    ∀ p : ℕ, p.Prime → p ∣ P.N₀ → ∃ y : 𝓞 (QuadField P.d),
      (H).cN - QuadField.c₀ P.d = p * y := by
  exact (P.exists_cN aux hA).choose_spec.2

end RealQuadraticHecke.KFixedField
