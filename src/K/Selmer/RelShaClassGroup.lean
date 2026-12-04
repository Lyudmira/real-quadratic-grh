import Lib.ClassField.Global.Avatars

/-!
# S-class groups in idelic form

The quotient of the finite ideles by principal ideles and ideles that
are units outside S is the S-class group. The local conditions on
additive Galois characters imply factorization through this quotient.
-/

noncomputable section

open NumberField Subgroup QZChar QuotientGroup

namespace RealQuadraticHecke.RelSha

variable (K : Type) [Field K] [NumberField K] [Algebra K Ω]

/-- Idelic presentation of the ordinary S-class group (no modulus). -/
abbrev SClassGroup (S : Set (FinPlace K)) :=
  (𝔸f K)ˣ ⧸ (principalIdele.range ⊔ idelesUnitOff S)

variable [IsTotallyComplex K]
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [MulSemiringAction Γ Ω]
  [IsProGalois Γ K Ω]

/-- A continuous additive character with trivial action and the S-split
unramified local conditions factors through the S-class group via Artin
reciprocity. The Artin map here uses the compact library's convention. -/
theorem exists_SClassGroup_character (S : Set (FinPlace K)) (χ : QZChar Γ)
    (hS : ∀ v ∈ S, ∀ g ∈ decompGroup Γ (placeOver v), χ.1 g = 0)
    (hU : ∀ v ∉ S, ∀ g ∈ inertiaGroup Γ (placeOver v), χ.1 g = 0) :
    ∃ f : SClassGroup K S →* Multiplicative QZ,
      ∀ a : (𝔸f K)ˣ, f (QuotientGroup.mk a) = abelianLift χ (artinMap Γ a) := by
  have hk : principalIdele.range ⊔ idelesUnitOff S ≤
      ((abelianLift χ).comp (artinMap Γ)).ker := by
    have hh := QZChar.sup_le_ker_abelianLift_artinMap S 1 χ
      (fun {_} hc ↦ (hc.false_of_isTotallyComplex).elim)
      (by simpa using hS) hU
    have hp : idelesPowAt S 1 = ⊤ := by
      apply top_unique
      intro a _
      apply Subgroup.mem_iInf.2
      intro v
      exact ⟨ideleAt v.1 a, pow_one _⟩
    rw [hp, top_inf_eq] at hh
    exact hh
  exact ⟨QuotientGroup.lift _ _ hk, fun _ ↦ rfl⟩

/-- Factorization with arbitrary discrete additive coefficients. No division
by the order of the coefficients or the Galois group is used. -/
theorem exists_SClassGroup_hom (S : Set (FinPlace K)) {A : Type}
    [AddCommGroup A] (z : Γ → A) (hz : IsLocallyConstant z)
    (ha : ∀ g h, z (g * h) = z g + z h)
    (hS : ∀ v ∈ S, ∀ g ∈ decompGroup Γ (placeOver v), z g = 0)
    (hU : ∀ v ∉ S, ∀ g ∈ inertiaGroup Γ (placeOver v), z g = 0) :
    ∃ f : SClassGroup K S →* Multiplicative A,
      ∀ a : (𝔸f K)ˣ, ∀ g : Γ,
        artinMap Γ a = g → f (QuotientGroup.mk a) = Multiplicative.ofAdd (z g) := by
  let m : Γ →* Multiplicative A :=
    MonoidHom.mk' (fun g ↦ Multiplicative.ofAdd (z g)) ha
  have hm : m.ker.IsOpen := by
    change IsOpen {g | z g = 0}
    exact hz.isOpen_fiber 0
  let m' : TopologicalAbelianization Γ →* Multiplicative A :=
    QuotientGroup.lift _ m (closure_minimal (Abelianization.commutator_subset_ker m)
      (m.ker.isClosed_of_isOpen hm))
  have hk : principalIdele.range ⊔ idelesUnitOff S ≤
      (m'.comp (artinMap Γ)).ker := by
    intro a ha'
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (artinMap Γ a)
    change m' (artinMap Γ a) = 1
    rw [← hg]
    change z g = 0
    apply QZ.eq_zero_of_forall_hom_eq_zero
    intro u
    let χ : QZChar Γ :=
      ⟨fun g ↦ u (z g), (hz.comp u).continuous, by
        intro g h
        simp [ha]⟩
    obtain ⟨f, hf⟩ := exists_SClassGroup_character K S χ
      (by intro v hv g hg; change u (z g) = 0; rw [hS v hv g hg, map_zero])
      (by intro v hv g hg; change u (z g) = 0; rw [hU v hv g hg, map_zero])
    have hq : (QuotientGroup.mk a : SClassGroup K S) = 1 :=
      (QuotientGroup.eq_one_iff a).2 ha'
    have hval := hf a
    rw [hq, map_one, ← hg] at hval
    exact congrArg Multiplicative.toAdd hval.symm
  refine ⟨QuotientGroup.lift _ _ hk, fun a g hg ↦ ?_⟩
  change m' (artinMap Γ a) = Multiplicative.ofAdd (z g)
  rw [hg]
  rfl

end RealQuadraticHecke.RelSha
