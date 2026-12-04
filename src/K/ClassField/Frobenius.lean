import K.ClassField.RayClass

/-!
# Frobenius elements in Galois extensions of number fields

For a Galois extension `L / K` of number fields, `σ : L ≃ₐ[K] L` acts on `𝓞 L`. We say that `σ`
is a Frobenius element at a prime `Q` of `𝓞 L` for the exponent `q` when `σ x ≡ x ^ q mod Q` for
every integer `x` of `L` (`IsFrobAt`). This file collects existence, uniqueness at unramified primes,
conjugation and restriction, all from Mathlib's `IsArithFrobAt`.
-/

noncomputable section

open NumberField

universe u v w

namespace RealQuadraticHecke.ClassField

/-- `σ` acts on `𝓞 L` as `x ↦ x ^ q` modulo `Q`. -/
def IsFrobAt {G : Type*} {S : Type*} [CommRing S] [Monoid G] [MulSemiringAction G S] (σ : G)
    (Q : Ideal S) (q : ℕ) : Prop :=
  ∀ x : S, σ • x - x ^ q ∈ Q

lemma IsFrobAt.conj {G : Type*} {S : Type*} [CommRing S] [Group G] [MulSemiringAction G S]
    {σ : G} {Q : Ideal S} {q : ℕ} (h : IsFrobAt σ Q q) (τ : G) :
    IsFrobAt (τ * σ * τ⁻¹) (Q.comap (MulSemiringAction.toRingHom G S τ⁻¹)) q := by
  intro x
  rw [Ideal.mem_comap, map_sub, map_pow]
  simp only [MulSemiringAction.toRingHom_apply, mul_smul, inv_smul_smul]
  exact h (τ⁻¹ • x)

lemma IsFrobAt.pow {G : Type*} {S : Type*} [CommRing S] [Monoid G] [MulSemiringAction G S]
    {σ : G} {Q : Ideal S} {q : ℕ} (h : IsFrobAt σ Q q) (n : ℕ) : IsFrobAt (σ ^ n) Q (q ^ n) := by
  induction n with
  | zero => intro x; simp
  | succ n ih =>
    intro x
    rw [pow_succ, mul_smul, pow_succ', pow_mul]
    have h1 := ih (σ • x)
    have h2 : (σ • x) ^ (q ^ n) - (x ^ q) ^ (q ^ n) ∈ Q := by
      obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow (σ • x) (x ^ q) (q ^ n)
      rw [hc]; exact Q.mul_mem_right _ (h x)
    have := Q.add_mem h1 h2
    rwa [sub_add_sub_cancel] at this

variable {K : Type u} [Field K] [NumberField K] {L : Type v} [Field L] [NumberField L]
  [Algebra K L]

lemma smul_eq_galRestrict [IsGalois K L] (σ : L ≃ₐ[K] L) (x : 𝓞 L) :
    σ • x = galRestrict (𝓞 K) K L (𝓞 L) σ x := by
  apply RingOfIntegers.ext
  rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap,
    algebraMap_galRestrict_apply]
  rfl

lemma card_quotient_under {P : Ideal (𝓞 K)} {Q : Ideal (𝓞 L)}
    (hQ : Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) Q = P) :
    Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) = Ideal.absNorm P := by
  rw [Ideal.under, hQ, Ideal.absNorm_apply, Submodule.cardQuot_apply]

lemma isFrobAt_iff_isArithFrobAt [IsGalois K L] (σ : L ≃ₐ[K] L) {P : Ideal (𝓞 K)}
    {Q : Ideal (𝓞 L)} (hQ : Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) Q = P) :
    IsFrobAt σ Q (Ideal.absNorm P) ↔
      (galRestrict (𝓞 K) K L (𝓞 L) σ).toAlgHom.IsArithFrobAt Q := by
  unfold IsFrobAt AlgHom.IsArithFrobAt
  rw [card_quotient_under hQ]
  simp only [smul_eq_galRestrict]
  exact Iff.rfl

/-- Frobenius elements exist at every nonzero prime. -/
lemma exists_isFrobAt [IsGalois K L] (Q : Ideal (𝓞 L)) [Q.IsMaximal] :
    ∃ σ : L ≃ₐ[K] L, IsFrobAt σ Q (Ideal.absNorm (Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) Q)) := by
  have := Algebra.isInvariant_of_isGalois' (𝓞 K) K L (𝓞 L)
  obtain ⟨σ', hσ'⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) (𝓞 L ≃ₐ[𝓞 K] 𝓞 L) Q
  refine ⟨(galRestrict (𝓞 K) K L (𝓞 L)).symm σ', ?_⟩
  rw [isFrobAt_iff_isArithFrobAt _ rfl, MulEquiv.apply_symm_apply]
  exact hσ'

/-- Uniqueness of the Frobenius element at a prime over an unramified prime. -/
lemma isFrobAt_unique [IsGalois K L] {P : Ideal (𝓞 K)} (hP : Algebra.IsUnramifiedIn (𝓞 L) P)
    {Q : Ideal (𝓞 L)} [Q.IsPrime] (hQ : Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) Q = P)
    {σ τ : L ≃ₐ[K] L} (hσ : IsFrobAt σ Q (Ideal.absNorm P)) (hτ : IsFrobAt τ Q (Ideal.absNorm P)) :
    σ = τ := by
  have hlo : Q.LiesOver P := ⟨hQ.symm⟩
  have : Algebra.IsUnramifiedAt (𝓞 K) Q := hP Q inferInstance hlo
  have h := ((isFrobAt_iff_isArithFrobAt σ hQ).mp hσ).eq_of_isUnramifiedAt
    ((isFrobAt_iff_isArithFrobAt τ hQ).mp hτ) Q.primeCompl_le_nonZeroDivisors
  apply (galRestrict (𝓞 K) K L (𝓞 L)).injective
  exact AlgEquiv.ext fun x ↦ DFunLike.congr_fun h x

/-- Restriction of a Frobenius element to an intermediate Galois extension. -/
lemma IsFrobAt.restrictNormal {F : Type w} [Field F] [NumberField F] [Algebra K F] [Algebra L F]
    [IsScalarTower K L F] [Normal K L] {σ : F ≃ₐ[K] F} {Q : Ideal (𝓞 F)} {q : ℕ}
    (h : IsFrobAt σ Q q) :
    IsFrobAt (σ.restrictNormal L) (Q.comap (algebraMap (𝓞 L) (𝓞 F))) q := by
  intro x
  rw [Ideal.mem_comap, map_sub, map_pow]
  have : algebraMap (𝓞 L) (𝓞 F) (σ.restrictNormal L • x) = σ • algebraMap (𝓞 L) (𝓞 F) x := by
    apply RingOfIntegers.ext
    change algebraMap L F ((σ.restrictNormal L) (x : L)) = σ (algebraMap L F (x : L))
    exact AlgEquiv.restrictNormal_commutes σ L (x : L)
  rw [this]
  exact h _

end RealQuadraticHecke.ClassField
