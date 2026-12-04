import K.Selmer.RelShaSignLength

/-! The cyclic specialization length inequality for a Noetherian module.
The module need not itself have finite length; only its cyclic quotient does.
This avoids taking coinvariants of an inclusion as if they were exact. -/

noncomputable section
open Module LinearMap Submodule

namespace RealQuadraticHecke.RelSha

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

theorem length_quotient_range_pow_ne_top (u : Module.End R M)
    (hu : Module.length R (M ⧸ u.range) ≠ ⊤) (n : ℕ) :
    Module.length R (M ⧸ (u ^ n).range) ≠ ⊤ := by
  induction n with
  | zero => rw [pow_zero, Module.End.one_eq_id, LinearMap.range_id]; simp
  | succ n ih =>
    have hle : (u ^ (n + 1)).range ≤ u.range := by
      rintro x ⟨y, rfl⟩
      exact ⟨(u ^ n) y, by rw [pow_succ', Module.End.mul_apply]⟩
    let g : M ⧸ (u ^ (n + 1)).range →ₗ[R] M ⧸ u.range :=
      Submodule.factor hle
    let f : M ⧸ (u ^ n).range →ₗ[R] M ⧸ (u ^ (n + 1)).range :=
      (u ^ n).range.mapQ (u ^ (n + 1)).range u (by
        rintro x ⟨y, rfl⟩
        exact ⟨y, by rw [pow_succ', Module.End.mul_apply]⟩)
    have he : f.range = g.ker := by
      ext x
      obtain ⟨y, rfl⟩ := (u ^ (n + 1)).range.mkQ_surjective x
      change _ ↔ (u.range.mkQ y) = 0
      change _ ↔ (Submodule.Quotient.mk y : M ⧸ u.range) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      constructor
      · rintro ⟨a, ha⟩
        obtain ⟨z, rfl⟩ := (u ^ n).range.mkQ_surjective a
        change (u ^ (n + 1)).range.mkQ (u z) = (u ^ (n + 1)).range.mkQ y at ha
        have h : u z - y ∈ (u ^ (n + 1)).range := by
          apply (Submodule.Quotient.mk_eq_zero _).1
          change (u ^ (n + 1)).range.mkQ (u z - y) = 0
          rw [map_sub, ha, sub_self]
        have h' := hle h
        have h'' : u z ∈ u.range := ⟨z, rfl⟩
        simpa using u.range.sub_mem h'' h'
      · rintro ⟨z, rfl⟩
        exact ⟨(u ^ n).range.mkQ z, rfl⟩
    have hl : Module.length R f.range ≠ ⊤ :=
      ne_top_of_le_ne_top ih (Module.length_le_of_surjective f.rangeRestrict (by rintro ⟨y, x, rfl⟩; exact ⟨x, rfl⟩))
    rw [Module.length_eq_add_of_exact f.range.subtype g (Submodule.subtype_injective _)
      (Submodule.factor_surjective hle) (LinearMap.exact_iff.2 (by simpa using he.symm))]
    simp [hl, hu]

/-- A cyclic relation on a Noetherian module with finite-length cokernel has
kernel length at most cokernel length. The proof uses the stable kernel of
the iterates, not a finiteness assumption on the ambient module. -/
theorem length_ker_le_length_coker_noetherian [IsNoetherian R M]
    (u : Module.End R M) (hu : Module.length R (M ⧸ u.range) ≠ ⊤) :
    Module.length R u.ker ≤ Module.length R (M ⧸ u.range) := by
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance u.iterateKer
  let K := (u ^ n).ker
  have hstable : ∀ m, n ≤ m → K = (u ^ m).ker := hn
  have hdis : Disjoint K (u ^ n).range := by
    rw [disjoint_iff, Submodule.eq_bot_iff]
    rintro x ⟨hx, y, rfl⟩
    have hy : y ∈ (u ^ (n + n)).ker := by
      rw [LinearMap.mem_ker, pow_add, Module.End.mul_apply]
      exact hx
    rw [← hstable _ (Nat.le_add_right _ _)] at hy
    exact hy
  let j : K →ₗ[R] M ⧸ (u ^ n).range := (u ^ n).range.mkQ.comp K.subtype
  have hj : Function.Injective j := by
    apply LinearMap.ker_eq_bot.1
    rw [LinearMap.ker_comp, Submodule.ker_mkQ, Submodule.eq_bot_iff]
    intro x hx
    apply Subtype.ext
    have h : x.1 ∈ K ⊓ (u ^ n).range := ⟨x.2, hx⟩
    rw [disjoint_iff.mp hdis] at h
    exact h
  have hK : Module.length R K ≠ ⊤ := ne_top_of_le_ne_top
    (length_quotient_range_pow_ne_top u hu n) (Module.length_le_of_injective j hj)
  let v : K →ₗ[R] K := (u.comp K.subtype).codRestrict K (fun x ↦ by
    change (u ^ n) (u x.1) = 0
    rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply]
    rw [show (u ^ n) x.1 = 0 from x.2, map_zero])
  have hku : u.ker ≤ K := by
    rw [hstable (n + 1) (Nat.le_succ n)]
    exact u.iterateKer.monotone (show 1 ≤ n + 1 by omega)
  let i : u.ker →ₗ[R] v.ker := ((Submodule.inclusion hku).codRestrict v.ker (fun x ↦ by
    apply Subtype.ext
    exact x.2))
  have hi : Function.Injective i := fun x y h ↦ Subtype.ext (congrArg (fun z : v.ker ↦ z.1.1) h)
  have hq : v.range ≤ (u.range.mkQ.comp K.subtype).ker := by
    rintro x ⟨y, rfl⟩
    change u.range.mkQ (u y.1) = 0
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨_, rfl⟩
  let q := v.range.liftQ (u.range.mkQ.comp K.subtype) hq
  have hqi : Function.Injective q := by
    apply LinearMap.ker_eq_bot.1
    rw [Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨y, rfl⟩ := v.range.mkQ_surjective x
    change u.range.mkQ y.1 = 0 at hx
    obtain ⟨z, hz⟩ := (Submodule.Quotient.mk_eq_zero _).1 hx
    have hzK : z ∈ K := by
      rw [hstable (n + 1) (Nat.le_succ n), LinearMap.mem_ker, pow_succ, Module.End.mul_apply, hz]
      exact y.2
    apply (Submodule.Quotient.mk_eq_zero _).2
    refine ⟨⟨z, hzK⟩, Subtype.ext hz⟩
  calc
    Module.length R u.ker ≤ Module.length R v.ker := Module.length_le_of_injective i hi
    _ = Module.length R (K ⧸ v.range) := length_ker_eq_length_coker v hK
    _ ≤ Module.length R (M ⧸ u.range) := Module.length_le_of_injective q hqi

end RealQuadraticHecke.RelSha
