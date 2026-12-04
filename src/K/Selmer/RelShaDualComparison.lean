import K.Selmer.RelShaIntegralSelmer

/-! The integral divisor-dual comparison. A character of the cokernel of a
divisor map is represented by a rational-valued functional on the free divisor
group. Its restriction to the principal divisors is integral. Different lifts
differ by an integral functional on the divisors, so the resulting class in the
dual cokernel is canonical. -/

noncomputable section

namespace RealQuadraticHecke.RelSha

variable {A : Type} [AddCommGroup A]

/-- A rational number with zero class in Q/Z is an integer. -/
lemma floor_cast_of_QZ_zero (q : ℚ) (h : QZ.mk q = 0) : (⌊q⌋ : ℚ) = q := by
  change (q : AddCircle (1 : ℚ)) = 0 at h
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℚ))).mp h
  simp only [zsmul_eq_mul, mul_one] at hn
  rw [← hn, Int.floor_intCast]

/-- Regard an integral-valued rational homomorphism as integer-valued. -/
def integralize (f : A →+ ℚ) (hf : ∀ x, QZ.mk (f x) = 0) : A →+ ℤ where
  toFun x := ⌊f x⌋
  map_zero' := by simp
  map_add' x y := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [floor_cast_of_QZ_zero _ (hf (x + y)), floor_cast_of_QZ_zero _ (hf x),
      floor_cast_of_QZ_zero _ (hf y), map_add]

@[simp] lemma cast_integralize (f : A →+ ℚ) (hf : ∀ x, QZ.mk (f x) = 0) (x : A) :
    (integralize f hf x : ℚ) = f x := floor_cast_of_QZ_zero _ (hf x)

variable {ι : Type}

/-- Lift a Q/Z-valued functional on a free divisor group to a rational one,
using the chosen representative of its value on each basis vector. -/
def liftDivChar (f : (ι →₀ ℤ) →+ QZ) : (ι →₀ ℤ) →+ ℚ :=
  Finsupp.liftAddHom (fun i ↦ zmultiplesHom ℚ ((f (Finsupp.single i 1)).fracRep))

lemma mk_liftDivChar (f : (ι →₀ ℤ) →+ QZ) : QZ.mk.comp (liftDivChar f) = f := by
  classical
  apply Finsupp.liftAddHom.symm.injective
  funext i
  apply AddMonoidHom.ext
  intro k
  simp only [Finsupp.liftAddHom_symm_apply_apply, AddMonoidHom.comp_apply, liftDivChar,
    Finsupp.liftAddHom_apply, Finsupp.sum_single_index, map_zero]
  change QZ.mk (k • (f (Finsupp.single i 1)).fracRep) = f (Finsupp.single i k)
  rw [map_zsmul, QZ.mk_fracRep, ← map_zsmul]
  congr 1
  ext j
  by_cases hj : j = i <;> simp [hj, Finsupp.single_apply]

variable (d : A →+ (ι →₀ ℤ))

/-- Integral functionals on the divisor group, restricted to the domain. -/
def dualRestrict : ((ι →₀ ℤ) →+ ℤ) →+ (A →+ ℤ) where
  toFun f := f.comp d
  map_zero' := rfl
  map_add' _ _ := rfl

abbrev DivisorCoker := (ι →₀ ℤ) ⧸ d.range
abbrev DualCoker := (A →+ ℤ) ⧸ (dualRestrict d).range

def divCharPull (f : DivisorCoker d →+ QZ) : (ι →₀ ℤ) →+ QZ :=
  f.comp (QuotientAddGroup.mk' d.range)

lemma divCharPull_zero (f : DivisorCoker d →+ QZ) (x : A) : divCharPull d f (d x) = 0 := by
  change f (QuotientAddGroup.mk (d x)) = 0
  have h : (QuotientAddGroup.mk (d x) : DivisorCoker d) = 0 :=
    (QuotientAddGroup.eq_zero_iff (d x)).2 (show d x ∈ d.range from ⟨x, rfl⟩)
  rw [h, map_zero]

/-- Integral functional obtained by restricting a rational lift. -/
def connectingRep (f : DivisorCoker d →+ QZ) : A →+ ℤ :=
  integralize ((liftDivChar (divCharPull d f)).comp d) (fun x ↦ by
    change (QZ.mk.comp (liftDivChar (divCharPull d f))) (d x) = 0
    rw [mk_liftDivChar, divCharPull_zero])

/-- Independence of the representative: any rational lift of the same character
gives the same element in the dual cokernel. -/
lemma connectingRep_eq_of_lift (f : DivisorCoker d →+ QZ) (g : (ι →₀ ℤ) →+ ℚ)
    (hg : QZ.mk.comp g = divCharPull d f) :
    ∀ (u : A →+ ℤ), (∀ x, (u x : ℚ) = g (d x)) →
      (QuotientAddGroup.mk u : DualCoker d) = QuotientAddGroup.mk (connectingRep d f) := by
  intro u hu
  rw [QuotientAddGroup.eq_iff_sub_mem]
  let v := integralize (g - liftDivChar (divCharPull d f)) (fun y ↦ by
    change QZ.mk (g y - liftDivChar (divCharPull d f) y) = 0
    rw [map_sub, show QZ.mk (g y) = divCharPull d f y from DFunLike.congr_fun hg y,
      show QZ.mk (liftDivChar (divCharPull d f) y) = divCharPull d f y from
        DFunLike.congr_fun (mk_liftDivChar _) y, sub_self])
  refine ⟨v, ?_⟩
  ext x
  apply Int.cast_injective (α := ℚ)
  change (v (d x) : ℚ) = ((u x - connectingRep d f x : ℤ) : ℚ)
  push_cast
  rw [hu, show (connectingRep d f x : ℚ) = liftDivChar (divCharPull d f) (d x) from
    cast_integralize ..]
  exact cast_integralize ..

/-- The connecting homomorphism from the dual of the divisor cokernel to the
integral dual cokernel. -/
def connecting : (DivisorCoker d →+ QZ) →+ DualCoker d where
  toFun f := QuotientAddGroup.mk (connectingRep d f)
  map_zero' := by
    symm
    exact connectingRep_eq_of_lift d 0 0 (by ext; rfl) 0 (by simp)
  map_add' f g := by
    symm
    exact connectingRep_eq_of_lift d (f + g)
      (liftDivChar (divCharPull d f) + liftDivChar (divCharPull d g))
      (by apply AddMonoidHom.ext; intro x; simp only [AddMonoidHom.comp_apply, AddMonoidHom.add_apply, map_add];
          exact congrArg₂ (· + ·) (DFunLike.congr_fun (mk_liftDivChar (divCharPull d f)) x)
            (DFunLike.congr_fun (mk_liftDivChar (divCharPull d g)) x))
      (connectingRep d f + connectingRep d g) (by intro x; simp [connectingRep])

/-- If the divisor cokernel is torsion, the connecting map is injective.
Indeed, a zero connecting class gives a rational functional annihilating
the principal divisors; it must vanish on the whole divisor group. -/
theorem connecting_injective (ht : IsAddTorsion (DivisorCoker d)) :
    Function.Injective (connecting d) := by
  apply (injective_iff_map_eq_zero (connecting d)).2
  intro f hf
  have hmem : connectingRep d f ∈ (dualRestrict d).range :=
    (QuotientAddGroup.eq_zero_iff (connectingRep d f)).1 hf
  obtain ⟨u, hu⟩ := hmem
  let v : (ι →₀ ℤ) →+ ℚ := liftDivChar (divCharPull d f) - (Int.castAddHom ℚ).comp u
  have hv (x : A) : v (d x) = 0 := by
    change liftDivChar (divCharPull d f) (d x) - (u (d x) : ℚ) = 0
    have hux : u (d x) = connectingRep d f x := DFunLike.congr_fun hu x
    rw [hux, show (connectingRep d f x : ℚ) = liftDivChar (divCharPull d f) (d x) from
      cast_integralize .., sub_self]
  have hv' (y : ι →₀ ℤ) : v y = 0 := by
    have ht' := ht (QuotientAddGroup.mk y : DivisorCoker d)
    obtain ⟨n, hn, hny⟩ := ht'.exists_nsmul_eq_zero
    have hmem' : n • y ∈ d.range := by
      apply (QuotientAddGroup.eq_zero_iff (n • y)).1
      change (QuotientAddGroup.mk' d.range) (n • y) = 0
      rw [map_nsmul]
      exact hny
    obtain ⟨x, hx⟩ := hmem'
    have h := hv x
    rw [hx, map_nsmul, nsmul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hn.ne')
  apply AddMonoidHom.ext
  intro q
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
  have h := hv' y
  change liftDivChar (divCharPull d f) y - (u y : ℚ) = 0 at h
  change divCharPull d f y = 0
  rw [← DFunLike.congr_fun (mk_liftDivChar (divCharPull d f)) y]
  change QZ.mk (liftDivChar (divCharPull d f) y) = 0
  rw [sub_eq_zero.mp h]
  change ((u y : ℚ) : AddCircle (1 : ℚ)) = 0
  exact (AddCircle.coe_eq_zero_iff (p := (1 : ℚ))).2 ⟨u y, by simp⟩

section Naturality

variable {B κ : Type} [AddCommGroup B]
variable (d' : B →+ (κ →₀ ℤ))
variable (a : A →+ B) (b : (ι →₀ ℤ) →+ (κ →₀ ℤ))
variable (h : ∀ x, d' (a x) = b (d x))

/-- The map on divisor cokernels of a commutative square of divisor maps. -/
def divisorCokerMap : DivisorCoker d →+ DivisorCoker d' :=
  QuotientAddGroup.map d.range d'.range b (by
    rintro y ⟨x, rfl⟩
    exact ⟨a x, h x⟩)

/-- Contravariance on the integral dual cokernels of the same square. -/
def dualCokerMap : DualCoker d' →+ DualCoker d :=
  QuotientAddGroup.map (dualRestrict d').range (dualRestrict d).range
    (AddMonoidHom.mk' (fun u : B →+ ℤ ↦ u.comp a) (by intros; rfl)) (by
      rintro y ⟨v, rfl⟩
      refine ⟨v.comp b, ?_⟩
      apply AddMonoidHom.ext
      intro x
      change v (b (d x)) = v (d' (a x))
      rw [h])

/-- The connecting map is natural, even for noninvertible maps of divisor
presentations. In particular, it commutes with contragredient group actions. -/
theorem connecting_natural (f : DivisorCoker d' →+ QZ) :
    dualCokerMap d d' a b h (connecting d' f) =
      connecting d (f.comp (divisorCokerMap d d' a b h)) := by
  change (QuotientAddGroup.mk ((connectingRep d' f).comp a) : DualCoker d) = _
  apply connectingRep_eq_of_lift d _ ((liftDivChar (divCharPull d' f)).comp b)
  · apply AddMonoidHom.ext
    intro y
    change QZ.mk (liftDivChar (divCharPull d' f) (b y)) = divCharPull d' f (b y)
    exact DFunLike.congr_fun (mk_liftDivChar (divCharPull d' f)) (b y)
  · intro x
    change (connectingRep d' f (a x) : ℚ) = liftDivChar (divCharPull d' f) (b (d x))
    rw [← h, show (connectingRep d' f (a x) : ℚ) =
      liftDivChar (divCharPull d' f) (d' (a x)) from cast_integralize ..]

end Naturality

end RealQuadraticHecke.RelSha
