import K.Host.RelFrameCycloBlockGram

/-! The cyclotomic partial frames at a host level. -/

noncomputable section

open Finset NumberField IntermediateField ComplexConjugate

namespace RealQuadraticHecke.KFixedField

variable {P : KParams} (X : KFixedField P)
variable {S c : ℕ} {aux : Finset ℕ} [NeZero (∏ q ∈ aux, q)]
variable (hA : P.AuxAdmissible aux)

local notation "AA" => ∏ q ∈ aux, q
local notation "nA" => P.nNew S c AA
local notation "H" => X.host (S := S) (c := c) hA

def cycloIndex (n : ℕ) := Σ l : n.primeFactors, Fin (n / l.val) × Fin l.val × Fin l.val

instance (n : ℕ) : Fintype (cycloIndex n) := by unfold cycloIndex; infer_instance

def cycloBeta (a z : ℕ) : (H).E := 1 - ((H).cNInE : (H).E) + (a : (H).E) * z

def cycloVector (a z : ℕ) (v : cycloIndex nA) : (H).E :=
  let l := v.1
  let j := v.2.1
  let k := v.2.2.1
  let i := v.2.2.2
  let ω := X.newRoot hA ^ (nA / l.val)
  X.newRoot hA ^ j.val * ((if k.val = 0 then ω ^ i.val else 0) +
    X.cycloBeta hA a z * (Host.framePrimeM nA l : (H).E) / (nA : (H).E) *
      (ω ^ i.val - ω ^ k.val))

lemma cycloBeta_image (a z : ℕ) (σ τ : (H).Φ) :
    Φ σ (X.cycloBeta hA a z) = Φ τ (X.cycloBeta hA a z) := by
  simp only [cycloBeta, map_add, map_sub, map_mul, map_one, map_natCast]
  have hk (v : (H).Φ) : Φ v ((H).cNInE : (H).E) = ((H).cN : QuadField P.d) :=
    (H).phi_algebraMap v ((H).cN : QuadField P.d)
  rw [hk σ, hk τ]

lemma cycloBeta_sum_prod (a z e : ℕ) (ha : (H).cN * star (H).cN = a)
    (he : a * z ^ 2 + z + 1 = nA * e) (σ τ : (H).Φ) :
    Φ σ (X.cycloBeta hA a z) + conj (Φ τ (X.cycloBeta hA a z)) = 1 + 2 * (a : ℂ) * z ∧
    Φ σ (X.cycloBeta hA a z) * conj (Φ τ (X.cycloBeta hA a z)) = (a : ℂ) * nA * e := by
  let u : ℂ := ((H).cN : QuadField P.d)
  have hu : u + conj u = 1 := by
    have h := congrArg (fun x : 𝓞 (QuadField P.d) ↦ ((x : QuadField P.d) : ℂ)) (H).cN_add_star
    simpa [u, QuadField.coe_star_eq_conj] using h
  have huv : u * conj u = a := by
    have h := congrArg (fun x : 𝓞 (QuadField P.d) ↦ ((x : QuadField P.d) : ℂ)) ha
    simpa [u, QuadField.coe_star_eq_conj] using h
  have hk (v : (H).Φ) : Φ v ((H).cNInE : (H).E) = u :=
    (H).phi_algebraMap v ((H).cN : QuadField P.d)
  simp only [cycloBeta, map_add, map_sub, map_mul, map_one, map_natCast, hk]
  have hi := Host.cyclo_beta_identities hu huv he
  have hu' : 1 - u = conj u := by linear_combination -hu
  have huv' : 1 - conj u = u := by linear_combination -hu
  rw [hu', huv']
  exact hi

/-- The actual vector block has the prescribed partial Gram scalar. -/
lemma cycloVector_gram (a z e : ℕ) (ha : (H).cN * star (H).cN = a)
    (he : a * z ^ 2 + z + 1 = nA * e) (σ τ : (H).Φ) :
    frameGram (X.cycloVector hA a z) 1 σ τ =
      if X.cycloKey hA σ = X.cycloKey hA τ then
        ((∑ l : (nA).primeFactors, Host.cycloScalarTerm nA a z e l (Host.framePrimeM nA l) : ℕ) : ℂ)
      else 0 := by
  classical
  let x := X.cycloKey hA σ
  let y := X.cycloKey hA τ
  let b := Φ σ (X.cycloBeta hA a z)
  let b' := conj (Φ τ (X.cycloBeta hA a z))
  have hx : IsPrimitiveRoot x nA := (X.isPrimitiveRoot_newRoot hA).map_of_injective (Φ σ : (H).E →+* ℂ).injective
  have hy : IsPrimitiveRoot y nA := (X.isPrimitiveRoot_newRoot hA).map_of_injective (Φ τ : (H).E →+* ℂ).injective
  have hb : b + b' = 1 + 2 * (a : ℂ) * z ∧ b * b' = (a : ℂ) * nA * e :=
    X.cycloBeta_sum_prod hA a z e ha he σ τ
  have hn : (nA : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne nA)
  have block (l : (nA).primeFactors) :
      ∑ j : Fin (nA / l.val), ∑ k : Fin l.val, ∑ i : Fin l.val,
        Φ σ (X.cycloVector hA a z ⟨l,j,k,i⟩) * conj (Φ τ (X.cycloVector hA a z ⟨l,j,k,i⟩)) =
        if x = y then (Host.cycloScalarTerm nA a z e l (Host.framePrimeM nA l) : ℂ) else 0 := by
    have hp := Nat.prime_of_mem_primeFactors l.property
    letI : NeZero l.val := ⟨hp.ne_zero⟩
    have hr : nA / l.val ≠ 0 := by
      exact (Nat.div_pos (Nat.le_of_dvd (NeZero.pos nA) (Nat.dvd_of_mem_primeFactors l.property)) hp.pos).ne'
    have hpr : l.val * (nA / l.val) = nA := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors l.property)
    let M : ℂ := Host.framePrimeM nA l
    have h := Host.cyclo_block_gram hp hr (hpr.symm ▸ hx) (hpr.symm ▸ hy)
      (b * M / nA) (b' * M / nA)
    have hmap (j : Fin (nA / l.val)) (k i : Fin l.val) :
        Φ σ (X.cycloVector hA a z ⟨l,j,k,i⟩) * conj (Φ τ (X.cycloVector hA a z ⟨l,j,k,i⟩)) =
        (x ^ j.val * ((if k = 0 then (x ^ (nA / l.val)) ^ i.val else 0) +
          b * M / nA * ((x ^ (nA / l.val)) ^ i.val - (x ^ (nA / l.val)) ^ k.val))) *
        (conj (y ^ j.val) * ((if k = 0 then conj ((y ^ (nA / l.val)) ^ i.val) else 0) +
          b' * M / nA * (conj ((y ^ (nA / l.val)) ^ i.val) - conj ((y ^ (nA / l.val)) ^ k.val)))) := by
      by_cases hk : k = 0 <;> simp [cycloVector, x, y, b, b', M, cycloKey, hk, map_div₀, Fin.ext_iff]
    simp_rw [hmap]
    rw [h, hpr]
    by_cases hxy : x = y
    · rw [if_pos hxy, if_pos hxy]
      have hbs : (1 + b * M / (nA : ℂ) + b' * M / (nA : ℂ) +
          2 * (l.val : ℂ) * (b * M / (nA : ℂ)) * (b' * M / (nA : ℂ))) * (nA : ℂ) =
          (nA : ℂ) + M * (1 + 2 * (a : ℂ) * ((z : ℂ) + (l.val : ℂ) * M * e)) := by
        field_simp [hn]
        linear_combination M * (nA : ℂ) * hb.1 + 2 * (l.val : ℂ) * M ^ 2 * hb.2
      rw [hbs]
      simp [Host.cycloScalarTerm, M]
    · simp [hxy]
  simp only [frameGram, Pi.one_apply, Nat.cast_one, one_mul]
  change (∑ v : Σ l : (nA).primeFactors, Fin (nA / l.val) × Fin l.val × Fin l.val,
    Φ σ (X.cycloVector hA a z v) * conj (Φ τ (X.cycloVector hA a z v))) = _
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, block]
  change (∑ l : (nA).primeFactors, if x = y then (Host.cycloScalarTerm nA a z e l (Host.framePrimeM nA l) : ℂ) else 0) = _
  by_cases h : x = y <;> simp [h, x, y, Nat.cast_sum]

end RealQuadraticHecke.KFixedField
