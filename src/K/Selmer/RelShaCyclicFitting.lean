import K.Selmer.RelShaCyclicIntegral
import K.Selmer.RelShaFitting

/-! A cyclic presentation of the minus specialization. A character of
the integral cyclic cokernel is a genuine equivariant map from the
original integral module. Thus the existing Fitting estimate applies to
these characters without assuming exactness of the minus functor. -/

noncomputable section
open Function Subgroup Module IsDiscreteValuationRing

namespace RealQuadraticHecke.RelSha

section TwoGenerators

variable {G V : Type} [CommGroup G] [AddCommGroup V] [Module (MonoidAlgebra ℤ G) V]

def integralAct (g : G) : V →+ V :=
  AddMonoidHom.mk' (fun x ↦ MonoidAlgebra.of ℤ G g • x) (smul_add _)

@[simp] theorem integralAct_apply (g : G) (x : V) :
    integralAct g x = MonoidAlgebra.of ℤ G g • x := rfl

theorem integralAct_mul (g h : G) (x : V) :
    integralAct (g * h) x = integralAct g (integralAct h x) := by
  simp only [integralAct_apply, map_mul, mul_smul]

@[simp] theorem integralAct_one (x : V) : integralAct (1 : G) x = x := by
  rw [integralAct_apply, map_one, one_smul]

def signRelation (c : G) : V →+ V := integralAct c + AddMonoidHom.id V

abbrev SignQuot (c : G) := V ⧸ (signRelation (V := V) c).range

def signProj (c : G) : V →+ SignQuot (V := V) c := QuotientAddGroup.mk' _

def cyclicRelation (γ : G) (t : ℕ) : V →+ V := integralAct γ - natMultiple t V

theorem cyclicRelation_comm_sign (c γ : G) (t : ℕ) (x : V) :
    cyclicRelation γ t (signRelation c x) = signRelation c (cyclicRelation γ t x) := by
  change integralAct γ (integralAct c x + x) - t • (integralAct c x + x) =
    integralAct c (integralAct γ x - t • x) + (integralAct γ x - t • x)
  simp only [map_add, map_sub, map_nsmul, nsmul_add, ← integralAct_mul]
  rw [mul_comm γ c]
  abel

def cyclicOnSign (c γ : G) (t : ℕ) : SignQuot (V := V) c →+ SignQuot (V := V) c :=
  QuotientAddGroup.map _ _ (cyclicRelation γ t) (by
    rintro _ ⟨x, rfl⟩
    exact ⟨cyclicRelation γ t x, (cyclicRelation_comm_sign c γ t x).symm⟩)

abbrev SignCyclicCoker (c γ : G) (t : ℕ) :=
  SignQuot (V := V) c ⧸ (cyclicOnSign (V := V) c γ t).range

def signCyclicProj (c γ : G) (t : ℕ) : V →+ SignCyclicCoker (V := V) c γ t :=
  (QuotientAddGroup.mk' (cyclicOnSign (V := V) c γ t).range).comp (signProj c)

theorem signCyclicProj_surjective (c γ : G) (t : ℕ) :
    Surjective (signCyclicProj (V := V) c γ t) :=
  QuotientAddGroup.mk_surjective.comp QuotientAddGroup.mk_surjective

theorem signCyclicProj_sign (c γ : G) (t : ℕ) (x : V) :
    signCyclicProj c γ t (integralAct c x) = -signCyclicProj c γ t x := by
  have h : signProj c (integralAct c x + x) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2 ⟨x, rfl⟩
  have h' := congrArg (QuotientAddGroup.mk' (cyclicOnSign (V := V) c γ t).range) h
  change signCyclicProj c γ t (integralAct c x + x) = 0 at h'
  rw [map_add] at h'
  exact eq_neg_of_add_eq_zero_left h'

theorem signCyclicProj_cyclic (c γ : G) (t : ℕ) (x : V) :
    signCyclicProj c γ t (integralAct γ x) = t • signCyclicProj c γ t x := by
  have h : signCyclicProj c γ t (cyclicRelation γ t x) = 0 := by
    apply (QuotientAddGroup.eq_zero_iff _).2
    exact ⟨signProj c x, rfl⟩
  change signCyclicProj c γ t (integralAct γ x - t • x) = 0 at h
  rw [map_sub, map_nsmul] at h
  exact sub_eq_zero.mp h

variable {A : Type} [CommRing A]

/-- Equivariance need only be checked at the two generators, including
the sign generator. Negative exponents are handled by the subgroup of
elements on which the equivariance relation holds. -/
theorem equivariant_of_two_generators (c γ : G)
    (hgen : ∀ g : G, ∃ k : ℤ, g = γ ^ k ∨ g = γ ^ k * c)
    (ψ : G →* Aˣ) (f : V →+ A)
    (hc : ∀ x, f (integralAct c x) = (ψ c : A) * f x)
    (hγ : ∀ x, f (integralAct γ x) = (ψ γ : A) * f x) :
    ∀ g x, f (integralAct g x) = (ψ g : A) * f x := by
  let H : Subgroup G :=
    { carrier := {g | ∀ x, f (integralAct g x) = (ψ g : A) * f x}
      one_mem' := by intro x; rw [integralAct_one, map_one, Units.val_one, one_mul]
      mul_mem' := by
        intro g h hg hh x
        rw [integralAct_mul, hg, hh, map_mul, Units.val_mul, mul_assoc]
      inv_mem' := by
        intro g hg x
        have he := hg (integralAct g⁻¹ x)
        rw [← integralAct_mul, mul_inv_cancel, integralAct_one] at he
        rw [he, ← mul_assoc, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
          Units.val_one, one_mul] }
  intro g
  obtain ⟨k, hk | hk⟩ := hgen g
  · rw [hk]
    exact H.zpow_mem hγ k
  · rw [hk]
    exact H.mul_mem (H.zpow_mem hγ k) hc

def cokerHomToGHom (c γ : G) (t : ℕ)
    (hgen : ∀ g : G, ∃ k : ℤ, g = γ ^ k ∨ g = γ ^ k * c)
    (ψ : G →* Aˣ) (hc : (ψ c : A) = -1) (hγ : (ψ γ : A) = t)
    (f : SignCyclicCoker (V := V) c γ t →+ A) :
    @GHom G _ V _ _ A _ (charAction ψ) := by
  let q := signCyclicProj (V := V) c γ t
  refine ⟨f.comp q, equivariant_of_two_generators c γ hgen ψ (f.comp q) ?_ ?_⟩
  · intro x
    change f (q (integralAct c x)) = (ψ c : A) * f (q x)
    rw [hc, signCyclicProj_sign, map_neg, neg_one_mul]
  · intro x
    change f (q (integralAct γ x)) = (ψ γ : A) * f (q x)
    rw [hγ, signCyclicProj_cyclic, map_nsmul, nsmul_eq_mul]

theorem cokerHomToGHom_injective (c γ : G) (t : ℕ)
    (hgen : ∀ g : G, ∃ k : ℤ, g = γ ^ k ∨ g = γ ^ k * c)
    (ψ : G →* Aˣ) (hc : (ψ c : A) = -1) (hγ : (ψ γ : A) = t) :
    Injective (cokerHomToGHom (V := V) c γ t hgen ψ hc hγ) := by
  intro f g h
  ext x
  exact DFunLike.congr_fun (congrArg Subtype.val h) x

end TwoGenerators

section Padic

variable (p : ℕ) [ThePrime p]

def padicQuotEquiv (M : ℕ) : QuotSpan ((p : ℤ_[p]) ^ M) ≃+* ZMod (p ^ M) := by
  letI : NeZero (p ^ M) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  exact (Ideal.quotEquivOfEq (PadicInt.ker_toZModPow (p := p) M).symm).trans
    (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective (PadicInt.toZModPow M)))

instance padicIntDVR : DVR ℤ_[p] where
  isUnit_or_isUnit_of_add_one := fun h ↦ IsLocalRing.isUnit_or_isUnit_of_add_one h
  not_a_field' := IsDiscreteValuationRing.not_a_field ℤ_[p]

instance padicIntCoefficientRing : PadicIntegerRing ℤ_[p] p where
  finiteQuotient {I} hI := by
    obtain ⟨M, rfl⟩ := PadicInt.ideal_eq_span_pow_p hI
    letI : NeZero (p ^ M) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    exact Finite.of_equiv _ (padicQuotEquiv p M).symm.toEquiv

theorem card_padicQuot (M : ℕ) : Nat.card (QuotSpan ((p : ℤ_[p]) ^ M)) = p ^ M := by
  rw [Nat.card_congr (padicQuotEquiv p M).toEquiv, Nat.card_zmod]

section Bound

variable {G V X : Type} [CommGroup G] [Fintype G] [AddCommGroup V]
  [Module (MonoidAlgebra ℤ G) V] [Module.Finite ℤ V]
  [AddCommGroup X] [Finite X]

/-- A finite primary torsion subgroup in the integral cyclic kernel is
bounded by the specialized Fitting generator. The precision of that
generator is fixed independently of the deeper reduction used in the
integral kernel argument. -/
theorem card_le_of_integral_cyclic_kernel
    (c γ : G) (t n M : ℕ)
    (hgen : ∀ g : G, ∃ k : ℤ, g = γ ^ k ∨ g = γ ^ k * c)
    (ψ : G →* (QuotSpan ((p : ℤ_[p]) ^ M))ˣ)
    (hc : ψ c = -1) (hγ : (ψ γ : QuotSpan ((p : ℤ_[p]) ^ M)) = t)
    {ι : Type} [Fintype ι] [DecidableEq ι] (m : ι → V)
    (hspan : Submodule.span (MonoidAlgebra ℤ G) (Set.range m) = ⊤)
    (θ : minusRing G p c) (hfit : fittingIdeal (minusRelations G V p c m) = Ideal.span {θ})
    (τ : ℤ_[p]) (hτ : Ideal.Quotient.mk _ τ = specMinus p c M ψ hc θ)
    (hτM : addVal ℤ_[p] τ < addVal ℤ_[p] ((p : ℤ_[p]) ^ M))
    (j : X →+ SignQuot (V := V) c) (hj : Injective j)
    (hX : ∀ x : X, p ^ n • x = 0)
    (hu : ∀ x, cyclicOnSign (V := V) c γ t (j x) = 0) :
    Nat.card X ≤ Nat.card (SignCyclicCoker (V := V) c γ t →+ QuotSpan ((p : ℤ_[p]) ^ M)) ∧
      Module.length ℤ_[p] (SignCyclicCoker (V := V) c γ t →+ QuotSpan ((p : ℤ_[p]) ^ M)) ≤
        addVal ℤ_[p] τ := by
  let N := SignQuot (V := V) c
  let u := cyclicOnSign (V := V) c γ t
  let Q := SignCyclicCoker (V := V) c γ t
  let B := QuotSpan ((p : ℤ_[p]) ^ M)
  let Y := Q →+ B
  letI : NeZero (p ^ M) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  letI : NeZero ((p : ℤ_[p]) ^ M) := ⟨pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)⟩
  letI : Module.Finite ℤ N := Module.Finite.of_surjective (signProj (V := V) c).toIntLinearMap
    QuotientAddGroup.mk_surjective
  have hc' : (ψ c : B) = -1 := by rw [hc, Units.val_neg, Units.val_one]
  have hlen : Module.length ℤ_[p] Y ≤ addVal ℤ_[p] τ :=
    length_le_of_injective_GHom p c M ψ hc V m θ hfit τ hτ hτM
      (cokerHomToGHom c γ t hgen ψ hc' hγ)
      (cokerHomToGHom_injective c γ t hgen ψ hc' hγ) hspan
  have hsmall : Nat.card Y < p ^ M := by
    by_contra! h
    have hle : Nat.card B ≤ Nat.card Y := (card_padicQuot p M).trans_le h
    have hh : Module.length ℤ_[p] B ≤ Module.length ℤ_[p] Y :=
      length_le_of_card_dvd_or_le p (.inr ⟨hle, inferInstance⟩)
    rw [length_quot_span_eq_addVal] at hh
    exact (not_lt_of_ge (hh.trans hlen)) hτM
  let eqv : Y ≃ (Q →+ ZMod (p ^ M)) :=
    { toFun := fun f ↦ (padicQuotEquiv p M).toAddMonoidHom.comp f
      invFun := fun f ↦ (padicQuotEquiv p M).symm.toAddMonoidHom.comp f
      left_inv := by intro f; ext x; exact (padicQuotEquiv p M).symm_apply_apply (f x)
      right_inv := by intro f; ext x; exact (padicQuotEquiv p M).apply_symm_apply (f x) }
  have hcard := Nat.card_congr eqv
  have hxcard := card_le_card_hom_cyclic_coker p n M (Fact.out : p.Prime)
    u j hj hX hu (hcard ▸ hsmall)
  have hle : Nat.card X ≤ Nat.card Y := hxcard.trans_eq hcard.symm
  exact ⟨hle, hlen⟩

end Bound

end Padic

end RealQuadraticHecke.RelSha
