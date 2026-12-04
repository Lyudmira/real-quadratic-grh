import K.Selmer.RelShaReduction
import K.Selmer.RelShaCyclicLength
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Index

/-! Integral cyclic specialization. The reduction used to detect a finite
subgroup of the integral kernel can be deeper than the precision of the
specialized character. The latter precision is kept fixed. -/

noncomputable section
open Function Module

namespace RealQuadraticHecke.RelSha

variable {N X : Type} [AddCommGroup N] [AddCommGroup X]

theorem modNat_nsmul_zero (d : ℕ) (x : ModNat d N) : d • x = 0 := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [← QuotientAddGroup.mk_nsmul]
  exact (QuotientAddGroup.eq_zero_iff _).2 ⟨y, rfl⟩

theorem finite_modNat [Module.Finite ℤ N] {d : ℕ} (hd : d ≠ 0) :
    Finite (ModNat d N) := by
  letI : Module.Finite ℤ (ModNat d N) := Module.Finite.of_surjective
    (QuotientAddGroup.mk' (natMultiple d N).range).toIntLinearMap
    QuotientAddGroup.mk_surjective
  letI : AddGroup.FG (ModNat d N) := Module.Finite.iff_addGroup_fg.mp inferInstance
  exact AddCommGroup.finite_of_fg_isAddTorsion (ModNat d N) fun x ↦
    isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨d, Nat.pos_of_ne_zero hd, modNat_nsmul_zero d x⟩

theorem finite_hom_zmod_of_fg [Module.Finite ℤ N] {d : ℕ} [NeZero d] :
    Finite (N →+ ZMod d) := by
  letI : Finite (ModNat d N) := finite_modNat (NeZero.ne d)
  let f (a : N →+ ZMod d) : ModNat d N →+ ZMod d :=
    QuotientAddGroup.lift _ a (by
      rintro x ⟨y, rfl⟩
      change a (d • y) = 0
      rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul])
  exact Finite.of_injective (fun a ↦ (f a : ModNat d N → ZMod d))
    (fun a b h ↦ AddMonoidHom.ext fun x ↦
      congrFun h (QuotientAddGroup.mk x : ModNat d N))

/-- A sufficiently deep reduction of a finitely generated integral group
does not kill any nonzero element of its bounded primary torsion. -/
theorem exists_modNat_injective_on_primary [Module.Finite ℤ N] (p n M : ℕ)
    (j : X →+ N) (hj : Injective j) (hX : ∀ x : X, p ^ n • x = 0) :
    ∃ q ≥ M, Injective ((QuotientAddGroup.mk' (natMultiple (p ^ q) N).range).comp j) := by
  let u : Module.End ℤ N := (natMultiple p N).toIntLinearMap
  have hu (k : ℕ) (x : N) : (u ^ k) x = p ^ k • x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, pow_succ', mul_nsmul]
      change p • (p ^ k • x) = p ^ k • (p • x)
      rw [← mul_nsmul, ← mul_nsmul, Nat.mul_comm]
  obtain ⟨b, hb⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance u.iterateKer
  let q := max M b
  refine ⟨q, le_max_left _ _, (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_⟩
  obtain ⟨y, hy⟩ := (QuotientAddGroup.eq_zero_iff (j x)).1 hx
  change p ^ q • y = j x at hy
  have hz : y ∈ (u ^ (q + n)).ker := by
    change (u ^ (q + n)) y = 0
    calc
      (u ^ (q + n)) y = p ^ n • (p ^ q • y) := by
        rw [hu, Nat.add_comm q n, pow_add, mul_nsmul]
        exact smul_comm _ _ _
      _ = p ^ n • j x := by rw [hy]
      _ = 0 := by rw [← map_nsmul, hX, map_zero]
  have hqb : b ≤ q := le_max_right _ _
  have hstable : (u ^ q).ker = (u ^ (q + n)).ker :=
    (hb q hqb).symm.trans (hb (q + n) (hqb.trans (Nat.le_add_right _ _)))
  rw [← hstable] at hz
  change (u ^ q) y = 0 at hz
  rw [hu, hy] at hz
  exact hj (hz.trans j.map_zero.symm)

/-- A finite p-primary group with fewer than `p^M` characters into
`ZMod (p^M)` is already killed by `p^M`. Use cyclic primary decomposition;
this includes the cases `M = 0` and the trivial group. -/
theorem pow_nsmul_eq_zero_of_card_hom_lt {Q : Type} [AddCommGroup Q] [Finite Q]
    (p q M : ℕ) (hp : p.Prime) (hQ : ∀ x : Q, p ^ q • x = 0)
    (hsmall : Nat.card (Q →+ ZMod (p ^ M)) < p ^ M) :
    ∀ x : Q, p ^ M • x = 0 := by
  classical
  letI : NeZero (p ^ M) := ⟨pow_ne_zero _ hp.ne_zero⟩
  letI : Finite (Q →+ ZMod (p ^ M)) :=
    Finite.of_injective (fun f : Q →+ ZMod (p ^ M) ↦ (f : Q → ZMod (p ^ M)))
      DFunLike.coe_injective
  obtain ⟨ι, hι, d, hd, ⟨a⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' Q
  letI := hι
  let b := a.trans (DirectSum.addEquivProd (fun i ↦ ZMod (d i)))
  let π (i : ι) : Q →+ ZMod (d i) :=
    { toFun := fun x ↦ b x i
      map_zero' := by simp
      map_add' := fun x y ↦ by simp }
  have hπ (i : ι) : Surjective (π i) := by
    intro z
    refine ⟨b.symm (Function.update 0 i z), ?_⟩
    simp [π]
  have hdiv (i : ι) : d i ∣ p ^ q := by
    obtain ⟨x, hx⟩ := hπ i 1
    have h := congrArg (π i) (hQ x)
    rw [map_nsmul, hx, map_zero, nsmul_eq_mul, mul_one] at h
    exact (ZMod.natCast_eq_zero_iff _ _).1 h
  have hdM (i : ι) : d i ∣ p ^ M := by
    obtain ⟨k, hk, he⟩ := (Nat.dvd_prime_pow hp).1 (hdiv i)
    by_cases h : k ≤ M
    · rw [he]; exact pow_dvd_pow p h
    · have h' : p ^ M ∣ d i := he ▸ pow_dvd_pow p (Nat.le_of_lt (lt_of_not_ge h))
      let f := (ZMod.castHom h' (ZMod (p ^ M))).toAddMonoidHom.comp (π i)
      have hf : Surjective f := (ZMod.castHom_surjective h').comp (hπ i)
      let g (z : ZMod (p ^ M)) : Q →+ ZMod (p ^ M) :=
        { toFun := fun x ↦ z * f x
          map_zero' := by simp
          map_add' := fun x y ↦ by simp [mul_add] }
      have hg : Injective g := by
        intro z w hz
        obtain ⟨x, hx⟩ := hf 1
        simpa [g, hx] using DFunLike.congr_fun hz x
      have hc := Nat.card_le_card_of_injective g hg
      rw [Nat.card_zmod] at hc
      exact (not_lt_of_ge hc hsmall).elim
  intro x
  apply b.injective
  rw [map_nsmul, map_zero]
  funext i
  change p ^ M • b x i = 0
  rw [nsmul_eq_mul, (ZMod.natCast_eq_zero_iff _ _).2 (hdM i), zero_mul]

/-- The integral kernel estimate at fixed precision. The smallness
hypothesis is on the character group of the integral cyclic cokernel,
not on the torsion subgroup of a reduction of the integral kernel. -/
theorem card_le_card_hom_cyclic_coker [Module.Finite ℤ N] [Finite X]
    (p n M : ℕ) (hp : p.Prime) (u : N →+ N) (j : X →+ N)
    (hj : Injective j) (hX : ∀ x : X, p ^ n • x = 0)
    (hu : ∀ x, u (j x) = 0)
    (hsmall : Nat.card ((N ⧸ u.range) →+ ZMod (p ^ M)) < p ^ M) :
    Nat.card X ≤ Nat.card ((N ⧸ u.range) →+ ZMod (p ^ M)) := by
  classical
  letI : NeZero (p ^ M) := ⟨pow_ne_zero _ hp.ne_zero⟩
  letI : Module.Finite ℤ (N ⧸ u.range) := Module.Finite.of_surjective
    (QuotientAddGroup.mk' u.range).toIntLinearMap QuotientAddGroup.mk_surjective
  letI : Finite ((N ⧸ u.range) →+ ZMod (p ^ M)) := finite_hom_zmod_of_fg
  obtain ⟨q, hq, hqj⟩ := exists_modNat_injective_on_primary p n M j hj hX
  let R := ModNat (p ^ q) N
  letI : Finite R := finite_modNat (pow_ne_zero _ hp.ne_zero)
  let v : R →+ R := reduceMap (p ^ q) u
  let k : X → v.ker := fun x ↦ ⟨QuotientAddGroup.mk (j x), by
    change reduceMap (p ^ q) u (QuotientAddGroup.mk (j x)) = 0
    rw [reduceMap_mk, hu]; rfl⟩
  have hk : Injective k := fun x y h ↦ hqj (congrArg Subtype.val h)
  let Q := R ⧸ v.range
  letI : Finite Q := Finite.of_surjective
    (QuotientAddGroup.mk' v.range) QuotientAddGroup.mk_surjective
  letI : Finite (Q →+ ZMod (p ^ M)) :=
    Finite.of_injective (fun f : Q →+ ZMod (p ^ M) ↦ (f : Q → ZMod (p ^ M)))
      DFunLike.coe_injective
  have hcard : Nat.card v.ker = Nat.card Q := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := v.range))
    calc Nat.card v.ker * Nat.card v.range = Nat.card R :=
          AddSubgroup.card_ker_mul_card_range v
      _ = Nat.card Q * Nat.card v.range :=
          AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup v.range
  let f : N →+ Q := (QuotientAddGroup.mk' v.range).comp
    (QuotientAddGroup.mk' (natMultiple (p ^ q) N).range)
  have hf : u.range ≤ f.ker := by
    rintro _ ⟨x, rfl⟩
    change (QuotientAddGroup.mk (QuotientAddGroup.mk (u x) : R) : Q) = 0
    apply (QuotientAddGroup.eq_zero_iff _).2
    exact ⟨QuotientAddGroup.mk x, rfl⟩
  let f' : (N ⧸ u.range) →+ Q := QuotientAddGroup.lift _ f hf
  have hf' : Surjective f' := by
    intro y
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
    exact ⟨QuotientAddGroup.mk x, rfl⟩
  let d (a : Q →+ ZMod (p ^ M)) := a.comp f'
  have hd : Injective d := fun a b h ↦ AddMonoidHom.ext fun y ↦ by
    obtain ⟨x, rfl⟩ := hf' y
    exact DFunLike.congr_fun h x
  have hdc := Nat.card_le_card_of_injective d hd
  have hQ (x : Q) : p ^ q • x = 0 := by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [← QuotientAddGroup.mk_nsmul, modNat_nsmul_zero]
    rfl
  have hkill := pow_nsmul_eq_zero_of_card_hom_lt p q M hp hQ (hdc.trans_lt hsmall)
  have hdual : Nat.card (Q →+ ZMod (p ^ M)) = Nat.card Q := by
    rw [Nat.card_congr (Equiv.ofBijective _ (QZ.bijective_ofZMod_comp hkill)), card_hom_QZ]
  calc
    Nat.card X ≤ Nat.card v.ker := Nat.card_le_card_of_injective k hk
    _ = Nat.card Q := hcard
    _ = Nat.card (Q →+ ZMod (p ^ M)) := hdual.symm
    _ ≤ Nat.card ((N ⧸ u.range) →+ ZMod (p ^ M)) := hdc

end RealQuadraticHecke.RelSha
