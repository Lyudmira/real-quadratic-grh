import K.Selmer.RelShaSelmerExact
import K.Selmer.RelShaSignLength

/-! Reduction modulo an integer of a saturated subgroup. We also compare
the lengths after imposing a second cyclic relation: no assumption that
coinvariants preserve arbitrary injections is made. -/

noncomputable section

namespace RealQuadraticHecke.RelSha

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

def natMultiple (n : ℕ) (A : Type) [AddCommGroup A] : A →+ A :=
  AddMonoidHom.mk' (fun x ↦ n • x) (by intro x y; exact nsmul_add x y n)

abbrev ModNat (n : ℕ) (A : Type) [AddCommGroup A] := A ⧸ (natMultiple n A).range

def reduceMap (n : ℕ) (f : A →+ B) : ModNat n A →+ ModNat n B :=
  QuotientAddGroup.map _ _ f (by
    rintro y ⟨x, rfl⟩
    exact ⟨f x, (map_nsmul f n x).symm⟩)

@[simp] theorem reduceMap_mk (n : ℕ) (f : A →+ B) (x : A) :
    reduceMap n f (QuotientAddGroup.mk x) = QuotientAddGroup.mk (f x) := rfl

theorem reduceMap_injective (n : ℕ) (f : A →+ B) (hf : Function.Injective f)
    (hs : ∀ b : B, n • b ∈ f.range → b ∈ f.range) :
    Function.Injective (reduceMap n f) := by
  apply (injective_iff_map_eq_zero _).2
  intro a ha
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
  rw [reduceMap_mk] at ha
  obtain ⟨b, hb⟩ := (QuotientAddGroup.eq_zero_iff (f x)).1 ha
  have hbf : n • b ∈ f.range := ⟨x, hb.symm⟩
  obtain ⟨a, rfl⟩ := hs b hbf
  apply (QuotientAddGroup.eq_zero_iff x).2
  refine ⟨a, hf ?_⟩
  change f (n • a) = f x
  rw [map_nsmul]
  exact hb

theorem reduceMap_natural (n : ℕ) (f : A →+ B) (u : A →+ A) (v : B →+ B)
    (h : ∀ x, f (u x) = v (f x)) (x : ModNat n A) :
    reduceMap n f (reduceMap n u x) = reduceMap n v (reduceMap n f x) := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  simp only [reduceMap_mk, h]

open NumberField

variable {L : Type} [Field L] [NumberField L] (S T : Set (FinPlace L))

theorem rayDualToSelmer_mod_injective (hT : T.Finite) {n : ℕ} (hn : n ≠ 0) :
    Function.Injective (reduceMap n (rayDualToSelmer S T)) :=
  reduceMap_injective n _ (rayDualToSelmer_injective S T hT)
    (fun _ h ↦ mem_rayDualToSelmer_range_of_nsmul_mem S T hT hn h)

theorem rayDualToSelmer_mod_equivariant {G : Type} [Group G] (φ : G →* RingAut L)
    (hS : ∀ g w, w.comap (φ g).toRingHom ∈ S ↔ w ∈ S)
    (hT : ∀ g w, w.comap (φ g).toRingHom ∈ T ↔ w ∈ T) (n : ℕ) (g : G)
    (x : ModNat n (Additive (STClassGroup L S T) →+ QZ)) :
    reduceMap n (rayDualToSelmer S T)
      (reduceMap n (rayDualRepresentation S T φ hS hT g).toAddMonoidHom x) =
    reduceMap n (selmerRepresentation S T φ hS hT g).toAddMonoidHom
      (reduceMap n (rayDualToSelmer S T) x) :=
  reduceMap_natural n _ _ _ (fun a ↦ (rayDualToSelmer_equivariant S T φ hS hT g a).symm) x

end RealQuadraticHecke.RelSha
