import K.Host.RelHostSplit
import K.Host.RelFrameCycloGram

/-! The two embedding keys of the host: restriction to `L` and the image of the
primitive new cyclotomic root. Joint equality is equality of places. -/

noncomputable section

open NumberField IntermediateField ComplexConjugate

namespace RealQuadraticHecke.KFixedField

variable {P : KParams} (X : KFixedField P)
variable {S c : ℕ} {aux : Finset ℕ} [NeZero (∏ q ∈ aux, q)]
variable (hA : P.AuxAdmissible aux)

local notation "AA" => ∏ q ∈ aux, q
local notation "nA" => P.nNew S c AA
local notation "H" => X.host (S := S) (c := c) hA

/-- The new primitive root as an element of the host. -/
def newRoot : (H).E := inclusion (X.cyclo_le nA) (ζB nA)

lemma isPrimitiveRoot_newRoot : IsPrimitiveRoot (X.newRoot (S := S) (c := c) hA) nA :=
  (isPrimitiveRoot_ζB nA).map_of_injective (inclusion (X.cyclo_le nA)).injective

/-- Restriction of a CM embedding to the fixed field. -/
def fixedKey (σ : (H).Φ) : X.L →+* ℂ :=
  (Φ σ).comp (inclusion (X.L_le nA)).toRingHom

/-- Image of the primitive new cyclotomic root at a CM embedding. -/
def cycloKey (σ : (H).Φ) : ℂ := Φ σ (X.newRoot hA)

lemma fixedKey_commutes (σ : (H).Φ) (x : QuadField P.d) :
    X.fixedKey hA σ (inclusion X.K_le x) = (x : ℂ) := by
  change Φ σ (inclusion (X.L_le nA) (inclusion X.K_le x)) = _
  exact (H).phi_algebraMap σ x

lemma keys_injective : Function.Injective
    (fun σ : (H).Φ ↦ (X.fixedKey hA σ, X.cycloKey hA σ)) := by
  intro σ τ he
  have hL := congrArg Prod.fst he
  have hB := congrArg Prod.snd he
  let φ : X.Eint nA →+* ℂ := (Φ σ : (H).E →+* ℂ)
  let ψ : X.Eint nA →+* ℂ := (Φ τ : (H).E →+* ℂ)
  obtain ⟨g, hg⟩ := Host.exists_galQ_of_embedding (X.Eint nA) φ
  obtain ⟨g', hg'⟩ := Host.exists_galQ_of_embedding (X.Eint nA) ψ
  have h1 : (X.ρ nA g).1 = (X.ρ nA g').1 := by
    apply AlgEquiv.ext
    intro x
    apply Subtype.val_injective
    rw [X.ρ_fst_apply, X.ρ_fst_apply, ← hg, ← hg']
    change X.fixedKey hA σ = X.fixedKey hA τ at hL
    exact DFunLike.congr_fun hL x
  have h2 : (X.ρ nA g).2 = (X.ρ nA g').2 := by
    apply eq_of_apply_ζB nA
    apply Subtype.val_injective
    rw [X.ρ_snd_apply, X.ρ_snd_apply, ← hg, ← hg']
    change X.cycloKey hA σ = X.cycloKey hA τ at hB
    exact hB
  have hgg := X.ρ_injective nA (Prod.ext h1 h2)
  have hemb : (Φ σ : (H).E →+* ℂ) = Φ τ := by
    ext x
    exact (hg x).trans ((congrArg (fun f : X.Eint nA ≃ₐ[ℚ] X.Eint nA ↦ ((f x : X.Eint nA) : ℂ)) hgg).trans (hg' x).symm)
  rw [← mk_Φ σ, ← mk_Φ τ, hemb]

/-- The powers of the new root form a partial frame of scalar `n`, diagonal on the
cyclotomic key. This also covers `n = 1`. -/
lemma newRoot_gram (σ τ : (H).Φ) :
    frameGram (fun j : Fin nA ↦ X.newRoot hA ^ j.val) 1 σ τ =
      if X.cycloKey hA σ = X.cycloKey hA τ then (nA : ℂ) else 0 := by
  classical
  simp only [frameGram, Pi.one_apply, Nat.cast_one, one_mul, map_pow]
  let x := X.cycloKey hA σ
  let y := X.cycloKey hA τ
  have hx : IsPrimitiveRoot x nA := (X.isPrimitiveRoot_newRoot hA).map_of_injective (Φ σ : (H).E →+* ℂ).injective
  have hy : IsPrimitiveRoot y nA := (X.isPrimitiveRoot_newRoot hA).map_of_injective (Φ τ : (H).E →+* ℂ).injective
  change (∑ j : Fin nA, x ^ j.val * conj y ^ j.val) = _
  simpa only [map_pow] using Host.root_gram (NeZero.ne nA) hx hy

lemma newRoot_pow_isIntegral (j : ℕ) : IsIntegral ℤ (X.newRoot (S := S) (c := c) hA ^ j) :=
  ((X.isPrimitiveRoot_newRoot hA).isIntegral (NeZero.pos nA)).pow j

lemma norm_newRoot_pow (σ : (H).Φ) (j : ℕ) : ‖Φ σ (X.newRoot hA ^ j)‖ = 1 := by
  rw [map_pow, norm_pow, ((X.isPrimitiveRoot_newRoot hA).map_of_injective
    (Φ σ).injective).norm'_eq_one (NeZero.ne nA), one_pow]

end RealQuadraticHecke.KFixedField
