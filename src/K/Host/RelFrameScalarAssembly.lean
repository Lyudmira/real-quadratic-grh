import K.Host.RelFrameVacuum

noncomputable section
open NumberField Finset ComplexConjugate

namespace RealQuadraticHecke.Host

lemma scalar_threshold {Q B n C D N R : ℕ} (hn : n ≤ N) (hN : 0 < N)
    (hC : C ≤ D * n ^ 10) :
    Q * B + (Q + B) * (n * C + (n + C) * R) ≤
      (Q * B + (Q + B) * (2 * D + 1)) * N ^ 18 * (R + 1) := by
  have hN1 : 1 ≤ N := hN
  have hn10 : n ^ 10 ≤ N ^ 10 := Nat.pow_le_pow_left hn _
  have h10 : N ^ 10 ≤ N ^ 18 := by gcongr <;> decide
  have h11 : N ^ 11 ≤ N ^ 18 := by gcongr <;> decide
  have h1 : N ≤ N ^ 18 := by simpa using (show N ^ 1 ≤ N ^ 18 by gcongr <;> decide)
  have h2 : 1 ≤ N ^ 18 := Nat.one_le_pow _ _ hN
  have hC' : C ≤ D * N ^ 10 := hC.trans (Nat.mul_le_mul_left _ hn10)
  have hnc : n * C ≤ D * N ^ 18 := by
    calc
      _ ≤ N * (D * N ^ 10) := Nat.mul_le_mul hn hC'
      _ = D * N ^ 11 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h11
  have hc : C ≤ D * N ^ 18 := hC'.trans (Nat.mul_le_mul_left _ h10)
  calc
    _ ≤ Q * B * N ^ 18 + (Q + B) * (D * N ^ 18 + (N ^ 18 + D * N ^ 18) * R) := by
      apply Nat.add_le_add
      · simpa using Nat.mul_le_mul_left (Q * B) h2
      · exact Nat.mul_le_mul_left _ (Nat.add_le_add hnc (Nat.mul_le_mul_right R (Nat.add_le_add (hn.trans h1) hc)))
    _ ≤ _ := by
      calc
        _ = (Q * B + (Q + B) * (D + (1 + D) * R)) * N ^ 18 := by ring
        _ ≤ ((Q * B + (Q + B) * (2 * D + 1)) * (R + 1)) * N ^ 18 := by
          apply Nat.mul_le_mul_right
          have h : D + (1 + D) * R ≤ (2 * D + 1) * (R + 1) := by nlinarith
          calc
            _ ≤ Q * B * (R + 1) + (Q + B) * ((2 * D + 1) * (R + 1)) := by
              exact Nat.add_le_add (by simpa using Nat.mul_le_mul_left (Q * B) (show 1 ≤ R + 1 by omega)) (Nat.mul_le_mul_left _ h)
            _ = _ := by ring
        _ = _ := by ring

end RealQuadraticHecke.Host

namespace RealQuadraticHecke.KFixedField

variable {P : KParams} (X : KFixedField P)
variable {S c : ℕ} {aux : Finset ℕ} [NeZero (∏ q ∈ aux, q)]
variable (hA : P.AuxAdmissible aux)

local notation "AA" => ∏ q ∈ aux, q
local notation "nA" => P.nNew S c AA
local notation "H" => X.host (S := S) (c := c) hA

/-- Assemble all four tensor products. The reserve property is deliberately separate:
the family retains every vector of both of the first relative-frame products. -/
lemma exists_frame_of_fixed (F : Host.FixedRelativeFrames P.d X.L X.K_le X.γ₀ X.M₀)
    (hC : F.constant P.N₀ ≤ P.Cfr) {m R : ℕ}
    (hm : P.Cfr * P.Ns S c AA ^ 18 * (R + 1) ≤ m) :
    ∃ (a z e : ℕ) (I : Type) (_ : Fintype I) (v : I → (H).E) (μ : I → ℕ),
      (H).cN * star (H).cN = a ∧ a * z ^ 2 + z + 1 = nA * e ∧
      IsTightFrame v μ m ∧ (∀ i, R ≤ μ i) ∧
      (∀ i j, ∃ t, v t = X.fixedVector hA (F.u i) * X.newRoot hA ^ (j : Fin nA).val) ∧
      (∀ i j, ∃ t, v t = X.fixedVector hA (F.u i) * X.cycloVector hA a z j) := by
  classical
  obtain ⟨a, z, e, ha, hale, hz, he, hpow, hcop⟩ := X.exists_cycloVector_data (S := S) (c := c) hA
  let C := ∑ l : (nA).primeFactors, Host.cycloScalarTerm nA a z e l (Host.framePrimeM nA l)
  let D := Host.cycloFrameBound P.d P.N₀
  have ha' : a ≤ (P.d * P.N₀ ^ 2) * nA ^ 2 := by
    calc
      _ ≤ P.d * (P.N₀ * AA) ^ 2 := hale
      _ = (P.d * P.N₀ ^ 2) * AA ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_dvd (NeZero.pos nA) (P.A_dvd_nNew S c AA)) _)
  have hCn : C ≤ D * nA ^ 10 := Host.cycloScalar_le ha' hz he
  have hnN : nA ≤ P.Ns S c AA := by
    rw [P.Ns_eq]; simpa using Nat.mul_le_mul_right nA P.Npr_pos
  have hth := Host.scalar_threshold (Q := F.Q) (B := F.R) (R := R) hnN (P.Ns_pos S c AA) hCn
  have hconst : F.Q * F.R + (F.Q + F.R) * (2 * D + 1) ≤ P.Cfr := by
    apply le_trans _ hC
    unfold Host.FixedRelativeFrames.constant
    dsimp [D]; omega
  obtain ⟨x,y,s,t,hx,hy,hs,ht,heq⟩ := exists_four_scalar_coefficients F.coprime hcop
    (hth.trans ((Nat.mul_le_mul_right (R+1) (Nat.mul_le_mul_right _ hconst)).trans hm))
  let u₁ : F.I × Fin nA → (H).E := fun ij ↦ X.fixedVector hA (F.u ij.1) * X.newRoot hA ^ ij.2.val
  let u₂ : F.I × cycloIndex nA → (H).E := fun ij ↦ X.fixedVector hA (F.u ij.1) * X.cycloVector hA a z ij.2
  let v₁ : F.J × Fin nA → (H).E := fun ij ↦ X.fixedVector hA (F.v ij.1) * X.newRoot hA ^ ij.2.val
  let v₂ : F.J × cycloIndex nA → (H).E := fun ij ↦ X.fixedVector hA (F.v ij.1) * X.cycloVector hA a z ij.2
  have hu₁ : IsTightFrame u₁ 1 (F.Q * nA) := X.tensor_root_frame hA F.u F.Q F.clearPower F.integral_u F.clear_u F.gram_u
  have hv₁ : IsTightFrame v₁ 1 (F.R * nA) := X.tensor_root_frame hA F.v F.R F.clearPower F.integral_v F.clear_v F.gram_v
  have hu₂ : IsTightFrame u₂ 1 (F.Q * C) := X.tensor_frame hA F.u _ F.Q C F.clearPower F.integral_u F.clear_u
    (X.cycloVector_delta_integral hA a z) (X.cycloVector_selector_integral hA a z e ha he hpow) F.gram_u (X.cycloVector_gram hA a z e ha he)
  have hv₂ : IsTightFrame v₂ 1 (F.R * C) := X.tensor_frame hA F.v _ F.R C F.clearPower F.integral_v F.clear_v
    (X.cycloVector_delta_integral hA a z) (X.cycloVector_selector_integral hA a z e ha he hpow) F.gram_v (X.cycloVector_gram hA a z e ha he)
  have hframe := isTightFrame_union (isTightFrame_union (isTightFrame_scale hu₁ x) (isTightFrame_scale hu₂ y))
    (isTightFrame_union (isTightFrame_scale hv₁ s) (isTightFrame_scale hv₂ t))
  rw [heq] at hframe
  refine ⟨a,z,e, _, inferInstance, _, _, ha, he, hframe, ?_, ?_, ?_⟩
  · rintro ((i | i) | (i | i))
    · simpa using hx
    · simpa using hy
    · simpa using hs
    · simpa using ht
  · intro i j; exact ⟨Sum.inl (Sum.inl (i,j)), rfl⟩
  · intro i j; exact ⟨Sum.inl (Sum.inr (i,j)), rfl⟩

end RealQuadraticHecke.KFixedField
