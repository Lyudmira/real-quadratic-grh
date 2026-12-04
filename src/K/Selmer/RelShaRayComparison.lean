import K.Selmer.RelShaIdeleDivisor

/-! Comparison of the divisor and idelic presentations of the (S,T)-class
group. All congruence conditions are imposed before passing to the divisor
group, including at the coefficient prime. -/

noncomputable section
open NumberField WithZero Valued Subgroup Filter
open scoped Topology

namespace RealQuadraticHecke.RelSha

variable (L : Type) [Field L] [NumberField L]
variable (S T : Set (FinPlace L))

def rayDivisor : Additive (idelesOneAt L T) →+ (OutsideST L S T →₀ ℤ) :=
  (ideleDivisor L S T).comp (idelesOneAt L T).subtype.toAdditive

lemma rayDivisor_surjective : Function.Surjective (rayDivisor L S T) := by
  intro d
  obtain ⟨x, hx, he⟩ := exists_ideleOneAt_divisor L S T d
  exact ⟨Additive.ofMul ⟨x, hx⟩, he⟩

lemma rayDivisor_eq_zero_iff (x : Additive (idelesOneAt L T)) :
    rayDivisor L S T x = 0 ↔ x.toMul.1 ∈ rayUnits L S T := by
  constructor
  · intro h
    refine ⟨mem_idelesUnitOff.2 (fun v hv ↦ ?_), x.toMul.2⟩
    by_cases ht : v ∈ T
    · have hh := (mem_idelesOneAt L).1 x.toMul.2 v ht
      have h' : Valued.v (x.toMul.1.1 v - 1) < Valued.v (1 : LocField v) := by
        simpa only [map_one] using hh
      simpa only [map_one] using (Valued.v (R := LocField v)).map_eq_of_sub_lt h'
    · let w : OutsideST L S T := ⟨v, fun h ↦ h.elim hv ht⟩
      have hh := DFunLike.congr_fun h w
      change -(Valued.v (x.toMul.1.1 v)).log = 0 at hh
      have hn : Valued.v (x.toMul.1.1 v) ≠ 0 := by
        rw [Valuation.ne_zero_iff]
        exact (ideleAt v x.toMul.1).ne_zero
      rw [← WithZero.exp_log hn, neg_eq_zero.mp hh, WithZero.exp_zero]
  · intro h
    ext v
    change -(Valued.v (x.toMul.1.1 v.1)).log = 0
    rw [mem_idelesUnitOff.1 h.1 _ (fun hv ↦ v.2 (Or.inl hv))]
    simp

/-- The projection from ideles satisfying the T-congruence to the ray class
group, in additive notation. -/
def rayProjection : Additive (idelesOneAt L T) →+ Additive (STClassGroup L S T) :=
  ((QuotientGroup.mk' (principalIdele.range ⊔ rayUnits L S T)).comp
    (idelesOneAt L T).subtype).toAdditive

lemma rayDivisor_ker_le : (rayDivisor L S T).ker ≤ (rayProjection L S T).ker := by
  intro x hx
  change rayProjection L S T x = 0
  change (QuotientGroup.mk x.toMul.1 : STClassGroup L S T) = 1
  apply (QuotientGroup.eq_one_iff _).2
  exact (le_sup_right : rayUnits L S T ≤ principalIdele.range ⊔ rayUnits L S T)
    ((rayDivisor_eq_zero_iff L S T x).1 hx)

/-- A divisor outside S and T defines a ray class. -/
def divisorRay : (OutsideST L S T →₀ ℤ) →+ Additive (STClassGroup L S T) :=
  (rayDivisor L S T).liftOfSurjective (rayDivisor_surjective L S T)
    ⟨rayProjection L S T, rayDivisor_ker_le L S T⟩

@[simp] lemma divisorRay_rayDivisor (x : Additive (idelesOneAt L T)) :
    divisorRay L S T (rayDivisor L S T x) = rayProjection L S T x := by
  unfold divisorRay
  rw [AddMonoidHom.liftOfRightInverse_comp_apply]

lemma divisorRay_ker : (divisorRay L S T).ker = (integralDivisor L S T).range := by
  ext d
  obtain ⟨x, rfl⟩ := rayDivisor_surjective L S T d
  change divisorRay L S T (rayDivisor L S T x) = 0 ↔ _
  rw [divisorRay_rayDivisor]
  constructor
  · intro h
    change (QuotientGroup.mk x.toMul.1 : STClassGroup L S T) = 1 at h
    obtain ⟨a, ha, b, hb, hab⟩ := Subgroup.mem_sup.1 ((QuotientGroup.eq_one_iff _).1 h)
    obtain ⟨u, rfl⟩ := ha
    have hu : principalIdele u ∈ idelesOneAt L T := by
      rw [show principalIdele u = x.toMul.1 * b⁻¹ by rw [← hab, mul_inv_cancel_right]]
      exact mul_mem x.toMul.2 (inv_mem hb.2)
    refine ⟨Additive.ofMul ⟨u, hu⟩, ?_⟩
    have hb' := (rayDivisor_eq_zero_iff L S T (Additive.ofMul ⟨b, hb.2⟩)).2 hb
    have hh : x = Additive.ofMul ⟨principalIdele u, hu⟩ + Additive.ofMul ⟨b, hb.2⟩ := by
      apply Subtype.ext
      exact hab.symm
    rw [hh, map_add, hb', add_zero]
    exact (ideleDivisor_principal L S T (Additive.ofMul ⟨u, hu⟩)).symm
  · rintro ⟨u, hu⟩
    let x' : Additive (idelesOneAt L T) := Additive.ofMul ⟨principalIdele u.toMul.1, u.toMul.2⟩
    have he : integralDivisor L S T u = rayDivisor L S T x' :=
      (ideleDivisor_principal L S T u).symm
    have h : rayProjection L S T x' = 0 := by
      change (QuotientGroup.mk (principalIdele u.toMul.1) : STClassGroup L S T) = 1
      exact (QuotientGroup.eq_one_iff _).2
        ((le_sup_left : principalIdele.range ≤ principalIdele.range ⊔ rayUnits L S T) ⟨_, rfl⟩)
    rw [← divisorRay_rayDivisor L S T x', ← he, hu] at h
    rw [← divisorRay_rayDivisor]
    exact h

/-- The divisor cokernel embeds in the idelic ray class group, independently
of any weak approximation or finiteness assumption. -/
def divisorRayEmbedding : DivisorCoker (integralDivisor L S T) →+
    Additive (STClassGroup L S T) :=
  QuotientAddGroup.lift _ (divisorRay L S T) (divisorRay_ker L S T).ge

theorem divisorRayEmbedding_injective : Function.Injective (divisorRayEmbedding L S T) := by
  apply (injective_iff_map_eq_zero _).2
  intro d hd
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective d
  apply (QuotientAddGroup.eq_zero_iff x).2
  rw [← divisorRay_ker L S T]
  exact hd

private lemma isOpen_local_one_ball (v : FinPlace L) :
    IsOpen {x : LocField v | Valued.v x < 1} := by
  simpa only [Valuation.restrict_lt_one_iff] using
    (Valued.isOpen_ball (LocField v) 1)

/-- The finite set of ray congruences is an open condition. -/
theorem idelesOneAt_isOpen (hT : T.Finite) : (idelesOneAt L T).IsOpen := by
  apply (idelesOneAt L T).isOpen_of_mem_nhds
  have hloc (v : FinPlace L) : {a : (𝔸f L)ˣ | Valued.v (a.1 v - 1) < 1} ∈ 𝓝 1 := by
    have hc : Continuous (fun a : (𝔸f L)ˣ ↦ a.1 v) :=
      (continuous_evalAt v).comp Units.continuous_val
    apply (isOpen_local_one_ball L v).preimage (hc.sub continuous_const) |>.mem_nhds
    simp
  filter_upwards [hT.eventually_all.2 (fun v _ ↦ hloc v)] with a ha
  exact (mem_idelesOneAt L).2 ha

/-- Finiteness of the ray class group follows from compactness of the
idele unit group and finiteness of the ordinary class group. -/
theorem finite_STClassGroup (hT : T.Finite) : Finite (STClassGroup L S T) := by
  have hU : (rayUnits L S T).IsOpen := by
    exact IsOpen.inter (isOpen_idelesUnitOff S) (idelesOneAt_isOpen L T hT)
  letI : (principalIdele.range ⊔ rayUnits L S T).FiniteIndex :=
    finiteIndex_idele_subgroup_of_isOpen _ (Subgroup.isOpen_mono le_sup_right hU)
      (fun x _ ↦ (le_sup_left : principalIdele.range ≤ principalIdele.range ⊔ rayUnits L S T)
        ⟨x, rfl⟩)
  infer_instance

/-- Weak approximation moves every finite idele into the T-congruence
subgroup by multiplying it by a principal idele. -/
theorem exists_principal_mul_oneAt (hT : T.Finite) (a : (𝔸f L)ˣ) :
    ∃ x : Lˣ, principalIdele x * a ∈ idelesOneAt L T := by
  have ha (v : FinPlace L) :
      {b : 𝔸f L | Valued.v (b v * a.1 v - 1) < 1} ∈ 𝓝 (a⁻¹ : (𝔸f L)ˣ).1 := by
    have hc : Continuous (fun b : 𝔸f L ↦ b v) := continuous_evalAt v
    apply (isOpen_local_one_ball L v).preimage ((hc.mul continuous_const).sub continuous_const) |>.mem_nhds
    have he := congrArg (fun b : 𝔸f L ↦ b v) a.inv_val
    change (a⁻¹ : (𝔸f L)ˣ).1 v * a.1 v = 1 at he
    change Valued.v ((a⁻¹ : (𝔸f L)ˣ).1 v * a.1 v - 1) < 1
    rw [he, sub_self, map_zero]
    exact zero_lt_one
  obtain ⟨b, hb, hball⟩ := (@denseRange_algebraMap_finAdele L _ _).mem_nhds
    ((eventually_ne_nhds (a⁻¹ : (𝔸f L)ˣ).ne_zero).and
      (hT.eventually_all.2 (fun v _ ↦ ha v)))
  have hb' : b ≠ 0 := by
    intro h
    apply hb
    rw [h, map_zero]
  refine ⟨Units.mk0 b hb', (mem_idelesOneAt L).2 (fun v hv ↦ ?_)⟩
  exact hball v hv

theorem rayProjection_surjective (hT : T.Finite) : Function.Surjective (rayProjection L S T) := by
  intro c
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective c.toMul
  obtain ⟨x, hx⟩ := exists_principal_mul_oneAt L T hT a
  refine ⟨Additive.ofMul ⟨principalIdele x * a, hx⟩, ?_⟩
  change (QuotientGroup.mk (principalIdele x * a) : STClassGroup L S T) = c.toMul
  have h1 : (QuotientGroup.mk (principalIdele x) : STClassGroup L S T) = 1 :=
    (QuotientGroup.eq_one_iff _).2
      ((le_sup_left : principalIdele.range ≤ principalIdele.range ⊔ rayUnits L S T) ⟨x, rfl⟩)
  rw [QuotientGroup.mk_mul, h1, one_mul, ha]

theorem divisorRayEmbedding_surjective (hT : T.Finite) :
    Function.Surjective (divisorRayEmbedding L S T) := by
  intro x
  obtain ⟨a, rfl⟩ := rayProjection_surjective L S T hT x
  exact ⟨QuotientAddGroup.mk (rayDivisor L S T a), divisorRay_rayDivisor L S T a⟩

/-- The ideal-theoretic and finite-idelic presentations are equivalent. -/
def divisorRayEquiv (hT : T.Finite) : DivisorCoker (integralDivisor L S T) ≃+
    Additive (STClassGroup L S T) :=
  AddEquiv.ofBijective (divisorRayEmbedding L S T)
    ⟨divisorRayEmbedding_injective L S T, divisorRayEmbedding_surjective L S T hT⟩

theorem finite_divisorCoker (hT : T.Finite) :
    Finite (DivisorCoker (integralDivisor L S T)) := by
  letI : Finite (STClassGroup L S T) := finite_STClassGroup L S T hT
  exact Finite.of_injective _ (divisorRayEmbedding_injective L S T)

end RealQuadraticHecke.RelSha
