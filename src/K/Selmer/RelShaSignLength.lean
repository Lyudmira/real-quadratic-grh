import Lib.General.NumberTheory.StableLattice

/-!
# Finite-length sign and cyclic specialization estimates

For a finite-length module the kernel and cokernel of an endomorphism
have equal length. For an involution, the natural map from the minus
eigenspace to the minus quotient has kernel killed by two. These facts
allow an integral comparison at 2 without a parity idempotent.
-/

noncomputable section

open Module LinearMap

namespace RealQuadraticHecke.RelSha

variable {O M N : Type} [CommRing O] [AddCommGroup M] [Module O M]
  [AddCommGroup N] [Module O N]

theorem length_ker_eq_length_coker (u : M →ₗ[O] M)
    (hM : Module.length O M ≠ ⊤) :
    Module.length O u.ker = Module.length O (M ⧸ u.range) := by
  have h₁ := Module.length_eq_add_of_exact u.ker.subtype u.rangeRestrict
    (Submodule.subtype_injective _) (by rintro ⟨y, x, rfl⟩; exact ⟨x, rfl⟩)
    (by rw [LinearMap.exact_iff]; simp)
  have h₂ := Module.length_eq_add_of_exact u.range.subtype u.range.mkQ
    (Submodule.subtype_injective _) (Submodule.mkQ_surjective _)
    (LinearMap.exact_subtype_mkQ _)
  apply ENat.add_left_injective_of_ne_top
    (show Module.length O u.range ≠ ⊤ from
      ne_top_of_le_ne_top hM (Module.length_le_of_injective u.range.subtype
        (Submodule.subtype_injective _)))
  change Module.length O u.ker + Module.length O u.range =
    Module.length O (M ⧸ u.range) + Module.length O u.range
  rw [← h₁, add_comm, ← h₂]

/-- The canonical map from the minus eigenspace to the minus quotient. -/
def minusToQuot (c : M →ₗ[O] M) :
    (c + 1).ker →ₗ[O] M ⧸ (c + 1).range :=
  (c + 1).range.mkQ.comp (c + 1).ker.subtype

theorem two_nsmul_eq_zero_of_minusToQuot_ker (c : M →ₗ[O] M)
    (hc : ∀ x, c (c x) = x) (x : (minusToQuot c).ker) :
    (2 : ℕ) • x = 0 := by
  have hx : (c + 1) (x.1.1) = 0 := x.1.2
  have hy : x.1.1 ∈ (c + 1).range := by
    have h := x.2
    change (c + 1).range.mkQ x.1.1 = 0 at h
    exact (Submodule.Quotient.mk_eq_zero _).1 h
  obtain ⟨y, hy⟩ := hy
  have hcx : c x.1.1 = x.1.1 := by
    rw [← hy]
    simp [hc, add_comm]
  apply Subtype.ext
  apply Subtype.ext
  change (2 : ℕ) • x.1.1 = 0
  change c x.1.1 + x.1.1 = 0 at hx
  rw [hcx] at hx
  rwa [two_nsmul]

/-- Length is monotone after taking a cyclic sign quotient of a finite-length
module, even if the quotient map does not preserve injections. -/
theorem length_coker_le_of_equivariant_injective
    (u : M →ₗ[O] M) (v : N →ₗ[O] N) (j : M →ₗ[O] N)
    (hj : Function.Injective j) (h : ∀ x, j (u x) = v (j x))
    (hM : Module.length O M ≠ ⊤) (hN : Module.length O N ≠ ⊤) :
    Module.length O (M ⧸ u.range) ≤ Module.length O (N ⧸ v.range) := by
  rw [← length_ker_eq_length_coker u hM, ← length_ker_eq_length_coker v hN]
  let f : u.ker →ₗ[O] v.ker := (j.comp u.ker.subtype).codRestrict v.ker
    (fun x ↦ by change v (j x.1) = 0; rw [← h, x.2, map_zero])
  exact Module.length_le_of_injective f (fun x y hxy ↦
    Subtype.ext (hj (congrArg Subtype.val hxy)))

end RealQuadraticHecke.RelSha
