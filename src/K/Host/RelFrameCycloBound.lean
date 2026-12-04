import K.Host.RelFrameCycloChoose
import K.Host.RelFrameFixedData

noncomputable section
open Finset

namespace RealQuadraticHecke.Host

/-- A loose uniform bound for the second cyclotomic scalar. -/
lemma cycloScalar_le {n a z e D : ℕ} [NeZero n] (ha : a ≤ D * n ^ 2)
    (hz : z < n) (he : a * z ^ 2 + z + 1 = n * e) :
    (∑ l : n.primeFactors, cycloScalarTerm n a z e l (framePrimeM n l)) ≤
      4 * (D + 2) ^ 2 * n ^ 10 := by
  have hn := NeZero.pos n
  have hz' : z ≤ n := hz.le
  have he' : e ≤ (D + 2) * n ^ 3 := by
    have h1 : n * e ≤ n * ((D + 2) * n ^ 3) := by
      rw [← he]
      calc
        a * z ^ 2 + z + 1 ≤ (D * n ^ 2) * n ^ 2 + n + 1 := by gcongr
        _ ≤ n * ((D + 2) * n ^ 3) := by
          have h2 : n ≤ n ^ 4 := by nlinarith [Nat.one_le_pow 3 n hn]
          nlinarith
    exact Nat.le_of_mul_le_mul_left h1 hn
  have hc : Fintype.card n.primeFactors ≤ n := by
    rw [Fintype.card_coe]
    calc
      n.primeFactors.card ≤ (Finset.Icc 1 n).card := by
        apply Finset.card_le_card
        intro p hp
        exact Finset.mem_Icc.2 ⟨(Nat.prime_of_mem_primeFactors hp).pos,
          Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)⟩
      _ = n := by simp
  have hterm (l : n.primeFactors) : cycloScalarTerm n a z e l (framePrimeM n l) ≤
      4 * (D + 2) ^ 2 * n ^ 9 := by
    have hl : l.val ≤ n := Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors l.property)
    have hm := framePrimeM_le (NeZero.ne n) l
    unfold cycloScalarTerm
    calc
      _ ≤ n + n * (1 + 2 * (D * n ^ 2) * (n + n * n * ((D + 2) * n ^ 3))) := by gcongr
      _ ≤ 4 * (D + 2) ^ 2 * n ^ 9 := by
        have h1 : n ≤ n ^ 9 := by
          calc n = n * 1 := by ring
               _ ≤ n * n ^ 8 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hn)
               _ = _ := by ring
        have h2 : n ^ 4 ≤ n ^ 9 := by gcongr <;> decide
        have h3 : n ^ 8 ≤ n ^ 9 := by gcongr <;> decide
        calc
          _ = 2 * n + 2 * D * n ^ 4 + 2 * D * (D + 2) * n ^ 8 := by ring
          _ ≤ 2 * n ^ 9 + 2 * D * n ^ 9 + 2 * D * (D + 2) * n ^ 9 := by gcongr
          _ = (2 + 2 * D + 2 * D * (D + 2)) * n ^ 9 := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ (by nlinarith)
  calc
    _ ≤ ∑ _l : n.primeFactors, 4 * (D + 2) ^ 2 * n ^ 9 := Finset.sum_le_sum fun l _ ↦ hterm l
    _ ≤ n * (4 * (D + 2) ^ 2 * n ^ 9) := by simpa using hc
    _ = _ := by ring

end RealQuadraticHecke.Host
