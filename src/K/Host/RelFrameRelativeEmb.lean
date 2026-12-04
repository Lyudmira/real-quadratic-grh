import K.Host.RelFrameTraceOne
import K.Host.RelHostBuild

noncomputable section
open NumberField IntermediateField Algebra ComplexConjugate Finset

namespace RealQuadraticHecke.Host

variable (d : ℕ) [PrimeSevenModEight d]
variable (M : IntermediateField ℚ ℂ) [NumberField M] [IsGalois ℚ M]

local notation "L" => fixedQuad d M
local notation "f" => AlgHom.toRingHom (inclusion (le_sup_left : M ≤ L))
local notation "k" => AlgHom.toRingHom (inclusion (le_sup_right : QuadField d ≤ L))

lemma relative_restriction_injective {σ τ : L →+* ℂ}
    (hσ : ∀ x : QuadField d, σ (k x) = (x : ℂ))
    (hτ : ∀ x : QuadField d, τ (k x) = (x : ℂ))
    (h : σ.comp f = τ.comp f) : σ = τ := by
  obtain ⟨g,hg⟩ := exists_galQ_of_embedding L σ
  obtain ⟨j,hj⟩ := exists_galQ_of_embedding L τ
  have hgj : g = j := by
    apply quadRes_injective d M
    apply Prod.ext
    · ext x
      rw [quadRes_fst_apply,quadRes_fst_apply,← hg,← hj]
      exact DFunLike.congr_fun h x
    · ext x
      rw [quadRes_snd_apply,quadRes_snd_apply,← hg,← hj]
      exact (hσ x).trans (hτ x).symm
  ext x
  rw [hg,hj,hgj]

lemma embedding_conj_of_central (hcentral : ∀ g : M ≃ₐ[ℚ] M,
    conjQ.restrictNormal M * g = g * conjQ.restrictNormal M)
    (σ : M →ₐ[ℚ] ℂ) (x : M) :
    σ (conjQ.restrictNormal M x) = conj (σ x) := by
  obtain ⟨g,hg⟩ := exists_galQ_of_embedding M σ.toRingHom
  change σ.toRingHom _ = conj (σ.toRingHom x)
  rw [hg,hg]
  change _ = conjQ ((g x : M) : ℂ)
  calc
    _ = ((conjQ.restrictNormal M (g x) : M) : ℂ) :=
      congrArg (fun u : M ≃ₐ[ℚ] M ↦ ((u x : M) : ℂ)) (hcentral g).symm
    _ = _ := AlgEquiv.restrictNormal_commutes conjQ M (g x)

end RealQuadraticHecke.Host
