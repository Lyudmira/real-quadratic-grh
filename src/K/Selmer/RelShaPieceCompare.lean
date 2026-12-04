import K.Selmer.RelShaWeightPieces
import K.Selmer.RelShaEigenComparison
import K.Selmer.RelShaSmoothing
import K.Imported.Selmer
import K.Selmer.RelShaDyadicInput

/-! The third positive-weight arithmetic piece. All the kernels below
are taken in the integral sign quotient, before any further reduction.
The only arithmetic Fitting input is `IntegralSelmerFittingAt l` at the
coefficient prime: the published Kurihara theorem for odd `l`, and the
explicit hypothesis `DyadicFittingInput` for `l = 2`. -/

noncomputable section
open NumberField Function Module IsDiscreteValuationRing Subgroup
open scoped BigOperators

namespace RealQuadraticHecke.RelSha

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem compare_below_prime (F L : Type) [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] (p : ℕ) (u : FinPlace L) :
    u.below F ∈ placesDividing F p ↔ u ∈ placesDividing L p := by
  change (p : 𝓞 F) ∈ (u.below F).asIdeal ↔ (p : 𝓞 L) ∈ u.asIdeal
  rw [FinPlace.mem_comap, map_natCast]

private theorem compare_below_weightPlaces (F L : Type) [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] (p : ℕ) [Fact p.Prime]
    (u : FinPlace L) :
    u.below F ∈ weightPlaces F p ↔ u ∈ weightPlaces L p := by
  rw [mem_weightPlaces, mem_weightPlaces, compare_below_prime]

/-- A natural-number representative of every element of a finite
p-adic quotient. No lift of a character to a multiplicative integral
character is used. -/
private theorem compare_nat_lift (p : ℕ) [ThePrime p] (n : ℕ)
    (x : QuotSpan ((p : ℤ_[p]) ^ n)) :
    ∃ t : ℕ, (t : QuotSpan ((p : ℤ_[p]) ^ n)) = x := by
  letI : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let b := padicQuotEquiv p n
  refine ⟨(b x).val, b.injective ?_⟩
  rw [map_natCast, ZMod.natCast_zmod_val]

private theorem compare_spec_sum {G : Type} [CommGroup G] [Fintype G]
    (p : ℕ) [ThePrime p] (M : ℕ) (c : G)
    (ψ : G →* (QuotSpan ((p : ℤ_[p]) ^ M))ˣ) (hc : ψ c = -1)
    (θ : MonoidAlgebra ℤ G) :
    specMinus p c M ψ hc (toMinus G p c θ) =
      ∑ g : G, (θ.coeff g : QuotSpan ((p : ℤ_[p]) ^ M)) * (ψ g : QuotSpan ((p : ℤ_[p]) ^ M)) := by
  classical
  induction θ using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro g _
    simp [add_mul]
  | single g k =>
    have h : toMinus G p c (MonoidAlgebra.single g k) =
        Ideal.Quotient.mk _ (MonoidAlgebra.single g (k : ℤ_[p])) := by
      simp [toMinus, MonoidAlgebra.mapRingHom_single]
    rw [h, specMinus_mk, specAlg_single]
    simp [MonoidAlgebra.coeff_single_apply, apply_ite, ite_mul, Finset.sum_ite_eq', Algebra.smul_def]
    simp [Finsupp.single_apply, apply_ite, ite_mul, Finset.sum_ite_eq]

section Arithmetic

variable (E : Type) [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]
variable (l : ℕ) [ThePrime l] (e n : ℕ)

private theorem compare_raw_killed (z : BaseRaw E l e n) : l ^ n • z = 0 := by
  apply Subtype.ext
  funext g u
  simp [↓nsmul_quot_eq_zero]

private theorem compare_raw_scalar (r : ℤ_[l]) :
    ∃ t : ℕ, ∀ z : BaseRaw E l e n, r • z = t • z := by
  obtain ⟨t, ht⟩ := compare_nat_lift l n
    (Ideal.Quotient.mk (Ideal.span {(l : ℤ_[l]) ^ n}) r)
  refine ⟨t, fun z ↦ ?_⟩
  apply Subtype.ext
  funext g u
  change r • z.1 g u = t • z.1 g u
  rw [quotSpan_smul_eq_mk_mul, ← ht, nsmul_eq_mul]

/-- The two different residue characteristics lift to the layer. The
T-unit torsion hypothesis follows from the already proved two-place
torsion lemma, and the pullback of T is finite. -/
private theorem compare_smoothing (M : ℕ) (v w : FinPlace (Ep E))
    (hvw : Nat.Coprime v.q w.q) (SL : Set (FinPlace (LM E l M))) :
    let TL := placesAbove (Ep E) (LM E l M) (↑({v, w} : Finset (FinPlace (Ep E))))
    TL.Finite ∧ ∀ x : fieldSTUnits (LM E l M) SL TL, IsOfFinOrder x → x = 1 := by
  classical
  let L := LM E l M
  let F := Ep E
  let T : Finset (FinPlace F) := {v, w}
  let TL := placesAbove F L (↑T : Set (FinPlace F))
  change TL.Finite ∧ ∀ x : fieldSTUnits L SL TL, IsOfFinOrder x → x = 1
  letI := v.isMaximal
  letI := w.isMaximal
  obtain ⟨p, j, hj, hpv, hp, hqv⟩ := v.asIdeal.exists_prime_and_absNorm_eq_pow
  obtain ⟨r, k, hk, hrw, hr, hqw⟩ := w.asIdeal.exists_prime_and_absNorm_eq_pow
  change v.q = p ^ j at hqv
  change w.q = r ^ k at hqw
  have hpq : p ∣ v.q := by rw [hqv]; exact dvd_pow_self p (Nat.ne_of_gt hj)
  have hrq : r ∣ w.q := by rw [hqw]; exact dvd_pow_self r (Nat.ne_of_gt hk)
  have hpr : p ≠ r := by
    intro h
    have hdiv : p ∣ Nat.gcd v.q w.q := Nat.dvd_gcd hpq (by rw [h]; exact hrq)
    exact hp.not_dvd_one (by simpa [hvw.gcd_eq_one] using hdiv)
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact r.Prime := ⟨hr⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : NeZero r := ⟨hr.ne_zero⟩
  have hTfin : TL.Finite := by
    apply ((finite_natCast_mem (K := L) p).union (finite_natCast_mem (K := L) r)).subset
    intro u hu
    change u.below F ∈ T at hu
    change u ∈ placesDividing L p ∪ placesDividing L r
    rcases Finset.mem_insert.1 hu with hv | hw
    · exact Or.inl ((compare_below_prime F L p u).1 (hv.symm ▸ hpv))
    · have hw' : u.below F = w := Finset.mem_singleton.1 hw
      exact Or.inr ((compare_below_prime F L r u).1 (hw'.symm ▸ hrw))
  obtain ⟨v', _, hv'⟩ := v.isPlaceOver_placeOver.exists_above (L := L)
  obtain ⟨w', _, hw'⟩ := w.isPlaceOver_placeOver.exists_above (L := L)
  have hvT : v' ∈ TL := by change v'.below F ∈ T; rw [hv']; simp [T]
  have hwT : w' ∈ TL := by change w'.below F ∈ T; rw [hw']; simp [T]
  have hvp : (p : 𝓞 L) ∈ v'.asIdeal :=
    (compare_below_prime F L p v').1 (hv'.symm ▸ hpv)
  have hwr : (r : 𝓞 L) ∈ w'.asIdeal :=
    (compare_below_prime F L r w').1 (hw'.symm ▸ hrw)
  refine ⟨hTfin, fun x hx ↦ ?_⟩
  let y : fieldOneAt L TL := ⟨x.1, x.2.2⟩
  have hy : IsOfFinOrder y := by
    obtain ⟨d, hd, heq⟩ := isOfFinOrder_iff_pow_eq_one.1 hx
    have h' := congrArg Subtype.val heq
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨d, hd, Subtype.ext ?_⟩
    rw [Subgroup.coe_pow] at h' ⊢
    exact h'
  have h1 := congrArg Subtype.val
    (fieldOneAt_torsion_eq_one L TL v' w' hvT hwT hpr hp hr hvp hwr y hy)
  apply Subtype.ext
  exact h1

end Arithmetic

set_option maxHeartbeats 4000000 in
/-- The raw module maps through the ray dual to the integral Selmer
module. After the sign quotient the kernel is annihilated by four.
Bound the image in the integral cyclic kernel by the specialization of
the Fitting generator at a sufficiently deep precision. The coefficient
prime `l` is arbitrary; the Fitting statement at `l` is a hypothesis. -/
theorem weightComparison_of_fitting (E : Type) [Field E] [NumberField E]
    [IsCMField E] [Algebra E Ω] (h5040 : ∃ ζ : E, IsPrimitiveRoot ζ 5040) (e : ℕ) (he : 1 ≤ e)
    (l : ℕ) [ThePrime l] (hfitl : IntegralSelmerFittingAt l)
    (hCongr : WeightCongruencePiece E e)
    (v w : FinPlace (Ep E)) (a : ℤ)
    (hv2 : v ∉ weightPlaces (Ep E) 2) (hw2 : w ∉ weightPlaces (Ep E) 2)
    (hvw : Nat.Coprime v.q w.q) (ha : a ≠ 0) (haQ : QuadraticWeightValue E e v w a)
    (hvl : v ∉ weightPlaces (Ep E) l) (hwl : w ∉ weightPlaces (Ep E) l) (n : ℕ) :
    ∃ Z : Submodule ℤ_[l] (Gal(Ω/E) → Unit → QuotSpan ((l : ℤ_[l]) ^ n)),
      Z ≤ shaOdd l E ℤ_[l] e n ∧
      (∀ z ∈ Z, (4 : ℕ) • z = 0) ∧
      relLength (shaOdd l E ℤ_[l] e n) Z ≤ addVal ℤ_[l] (a.natAbs : ℤ_[l]) := by
  classical
  have he0 : e ≠ 0 := by omega
  let h4 := exists_primitive_four E h5040
  letI : NeZero (l ^ n) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  let Raw := shaOdd l E ℤ_[l] e n
  letI : Finite Raw := finite_shaOdd_positive E l ℤ_[l] e n he0
  let A : ℤ_[l] := a.natAbs
  have hA : A ≠ 0 := Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr ha)
  obtain ⟨b, hb⟩ := associated_pow_irreducible hA (PadicInt.irreducible_p (p := l))
  have hbA : addVal ℤ_[l] A = b :=
    ((addVal_eq_iff_associated A ((l : ℤ_[l]) ^ b)).2 hb).trans
      ((PadicInt.irreducible_p (p := l)).addVal_pow b)
  let SE := weightPlaces E 2 ∪ weightPlaces E l
  obtain ⟨M, hnM, hbM, hloc⟩ := exists_uniform_layer_depth E l ℤ_[l] e n (b + 1) he0 SE
  letI : NeZero (l ^ M) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  let F := Ep E
  let L := LM E l M
  let G := Gal(L/F)
  letI : Fintype G := Fintype.ofFinite G
  let idG : G ≃* Gal(L/F) := MulEquiv.refl G
  let r := resLM E l M
  let c : G := r (cF E)
  have hc2 : c * c = 1 := by
    change r (cF E) * r (cF E) = 1
    rw [← map_mul, cF_mul_self, map_one]
  obtain ⟨γ, hgen⟩ := exists_layer_two_generators E l h4 M
  let B := QuotSpan ((l : ℤ_[l]) ^ M)
  let χ : Gal(Ω/F) →* Bˣ := (shaOddChar E l ℤ_[l] e M)⁻¹
  have hχ : r.ker ≤ χ.ker := by
    intro σ hσ
    change χ σ = 1
    have h := shaOddChar_eq_one_of_mem_UM E l ℤ_[l] (e := e) (n := M) (le_refl M)
      ((resLM_eq_one_iff E l M σ).1 hσ)
    change (shaOddChar E l ℤ_[l] e M σ)⁻¹ = 1
    rw [h, inv_one]
  let ψ : G →* Bˣ := r.liftOfSurjective (resLM_surjective E l M) ⟨χ, hχ⟩
  have hψ (σ : Gal(Ω/F)) : ψ (r σ) = (shaOddChar E l ℤ_[l] e M σ)⁻¹ := by
    change ψ (r σ) = χ σ
    exact MonoidHom.liftOfRightInverse_comp_apply r _ _ _ σ
  have hcψ : ψ c = -1 := by
    change ψ (r (cF E)) = -1
    rw [hψ]
    have h : shaOddChar E l ℤ_[l] e M (cF E) = -1 := by
      apply Units.ext
      simpa only [Units.val_neg, Units.val_one] using shaOddChar_cF E l ℤ_[l] (e := e) (n := M)
    rw [h]
    simp
  obtain ⟨t, ht⟩ := compare_nat_lift l M (ψ γ : B)
  let red : B →+* QuotSpan ((l : ℤ_[l]) ^ n) :=
    Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ hnM))
  have hψn (σ : Gal(Ω/F)) (s : ℕ) (hs : (ψ (r σ) : B) = s) :
      (shaOddChar E l ℤ_[l] e n σ⁻¹ : QuotSpan ((l : ℤ_[l]) ^ n)) = s := by
    have h : (shaOddChar E l ℤ_[l] e M σ⁻¹ : B) = s := by
      rw [← hs, hψ, map_inv]
    have hr := congrArg red h
    change red (Ideal.Quotient.mk _ (twistChar E l ℤ_[l] e σ⁻¹ : ℤ_[l])) = red (s : B) at hr
    rw [Ideal.Quotient.factor_mk, map_natCast] at hr
    exact hr
  let S := weightPlaces F 2 ∪ weightPlaces F l
  let T : Finset (FinPlace F) := {v, w}
  let SL := placesAbove F L (↑S : Set (FinPlace F))
  let TL := placesAbove F L (↑T : Set (FinPlace F))
  have hSL : LayerSplitPlaces E l M SE = SL := by
    ext u
    change u.below E ∈ SE ↔ u.below F ∈ S
    simp only [SE, S, Finset.mem_union, compare_below_weightPlaces]
  have hSLfin : SL.Finite := by
    have h : SL = (↑(weightPlaces L 2 ∪ weightPlaces L l) : Set (FinPlace L)) := by
      ext u
      change u.below F ∈ S ↔ u ∈ weightPlaces L 2 ∪ weightPlaces L l
      simp only [S, Finset.mem_union, compare_below_weightPlaces]
    rw [h]
    exact Finset.finite_toSet _
  have hST : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    have huS : u ∈ weightPlaces F 2 ∨ u ∈ weightPlaces F l := Finset.mem_union.1 hu
    rcases Finset.mem_insert.1 hu' with rfl | hw'
    · exact huS.elim hv2 hvl
    · have : u = w := Finset.mem_singleton.1 hw'
      subst u
      exact huS.elim hw2 hwl
  have hS : ∀ u ∉ S, IsUnramifiedIn F L u := by
    intro u hu
    apply layer_unramified_off_two_and_l E l h4 M u
    · exact fun h ↦ hu (Finset.mem_union_left _ ((mem_weightPlaces F 2 u).2 h))
    · exact fun h ↦ hu (Finset.mem_union_right _ ((mem_weightPlaces F l u).2 h))
  obtain ⟨hTLfin, hTtors⟩ := compare_smoothing E l M v w hvw SL
  let φ := galoisRingAut F L G idG
  let hSinv := placesAbove_invariant F L G idG (↑S : Set (FinPlace F))
  let hTinv := placesAbove_invariant F L G idG (↑T : Set (FinPlace F))
  let ρ := selmerRepresentation SL TL φ hSinv hTinv
  let V := ρ.asModule
  letI : Module.Finite ℤ (IntegralSelmer L SL TL) := finite_integralSelmer L SL TL hSLfin hTLfin
  letI : Module.Finite ℤ V := Module.Finite.equiv ρ.asModuleEquiv.symm.toAddEquiv.toIntLinearEquiv
  obtain ⟨θ, hθ, hfit⟩ := hfitl
    F L G idG c (layer_complexConj E l M) S T hST hS hTtors
    (fun u h2 hl ↦ layer_unramified_off_two_and_l E l h4 M u h2 hl)
  obtain ⟨u, hu⟩ := hCongr v w a hv2 hw2 hvw ha haQ l hvl hwl M G idG ψ
    (fun σ ↦ hψ σ) θ hθ
  let τ : ℤ_[l] := (u : ℤ_[l]) * A
  have hτ : Ideal.Quotient.mk _ τ = specMinus l c M ψ hcψ (toMinus G l c θ) := by
    rw [compare_spec_sum]
    exact hu.symm
  have hτval : addVal ℤ_[l] τ = addVal ℤ_[l] A := by
    simp [τ, addVal_mul]
  have hτM : addVal ℤ_[l] τ < addVal ℤ_[l] ((l : ℤ_[l]) ^ M) := by
    rw [hτval, hbA, (PadicInt.irreducible_p (p := l)).addVal_pow]
    exact ENat.natCast_lt_natCast.mpr (show b < M by omega)
  obtain ⟨j, hj, hje⟩ := exists_layer_ray_dual_map_of_eq E l e n M (S := SE) (T := TL)
    SL hSL he0 hnM (fun u hu ↦ Finset.mem_union_right _ ((mem_weightPlaces E l u).2 hu)) hloc
  let f : Raw →+ V :=
    ρ.asModuleEquiv.symm.toAddMonoidHom.comp ((rayDualToSelmer SL TL).comp j)
  have hfker (z : Raw) (hz : f z = 0) : (2 : ℕ) • z = 0 := by
    have h : rayDualToSelmer SL TL (j z) = 0 :=
      ρ.asModuleEquiv.symm.injective (hz.trans ρ.asModuleEquiv.symm.map_zero.symm)
    have hjz : j z = 0 :=
      (rayDualToSelmer_injective SL TL hTLfin) (h.trans (map_zero _).symm)
    exact two_nsmul_eq_zero_of_layer_ray_dual_ker E l e n M he0 j hj z hjz
  have hact (σ : Gal(Ω/F)) (s : ℕ)
      (hs : (shaOddChar E l ℤ_[l] e n σ⁻¹ : QuotSpan ((l : ℤ_[l]) ^ n)) = s)
      (z : Raw) : integralAct (r σ) (f z) = s • f z := by
    have hd : rayDualRepresentation SL TL φ hSinv hTinv (r σ) (j z) = s • j z := by
      apply AddMonoidHom.ext
      intro x
      obtain ⟨a', ha'⟩ := QuotientGroup.mk_surjective x.toMul
      have hx : x = Additive.ofMul (QuotientGroup.mk a' : STClassGroup L SL TL) := ha'.symm
      rw [hx]
      change j z (Additive.ofMul (QuotientGroup.mk
        (a'.map (adeleMap (φ (r σ)⁻¹).toRingHom)))) =
          s • j z (Additive.ofMul (QuotientGroup.mk a'))
      rw [← map_inv r]
      exact hje z σ⁻¹ a' s hs
    change MonoidAlgebra.of ℤ G (r σ) • ρ.asModuleEquiv.symm (rayDualToSelmer SL TL (j z)) =
      s • ρ.asModuleEquiv.symm (rayDualToSelmer SL TL (j z))
    rw [← ρ.asModuleEquiv_symm_map_rho, rayDualToSelmer_equivariant, hd]
    simp only [map_nsmul]
  have hγf (z : Raw) : integralAct γ (f z) = t • f z := by
    obtain ⟨σ, hσ⟩ := resLM_surjective E l M γ
    have hs : (ψ (r σ) : B) = t := by rw [hσ]; exact ht.symm
    have h := hact σ t (hψn σ t hs) z
    rw [show r σ = γ from hσ] at h
    exact h
  have hcf (z : Raw) : integralAct c (f z) = -f z := by
    let s := l ^ n - 1
    have hpos : 0 < l ^ n := pow_pos (Fact.out : l.Prime).pos _
    have hsum : s + 1 = l ^ n := Nat.sub_add_cancel (by omega)
    have hzero : ((l ^ n : ℕ) : QuotSpan ((l : ℤ_[l]) ^ n)) = 0 := by
      have h : (l ^ n : ℕ) • (1 : QuotSpan ((l : ℤ_[l]) ^ n)) = 0 := by
        simp [↓nsmul_quot_eq_zero]
      simpa only [nsmul_eq_mul, mul_one] using h
    have hs : (s : QuotSpan ((l : ℤ_[l]) ^ n)) = -1 := by
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_one, ← Nat.cast_add, hsum, hzero]
    have hcabs : shaOddChar E l ℤ_[l] e n (cF E) = -1 := by
      apply Units.ext
      simpa only [Units.val_neg, Units.val_one] using shaOddChar_cF E l ℤ_[l] (e := e) (n := n)
    have hcs : (shaOddChar E l ℤ_[l] e n (cF E)⁻¹ : QuotSpan ((l : ℤ_[l]) ^ n)) = s := by
      rw [map_inv, hcabs, hs]
      simp
    change integralAct (r (cF E)) (f z) = -f z
    rw [hact (cF E) s hcs z]
    apply eq_neg_of_add_eq_zero_left
    calc
      s • f z + f z = (s + 1) • f z := by rw [add_nsmul, one_nsmul]
      _ = f (l ^ n • z) := by rw [hsum, map_nsmul]
      _ = 0 := by rw [compare_raw_killed E l e n z, map_zero]
  let q : Raw →+ SignQuot (V := V) c := (signProj c).comp f
  have hq4 (z : Raw) (hz : q z = 0) : (4 : ℕ) • z = 0 :=
    four_nsmul_eq_zero_of_sign_composite c hc2 f hcf hfker z hz
  have hqu (z : Raw) : cyclicOnSign (V := V) c γ t (q z) = 0 :=
    cyclicOnSign_zero_of_eigen c γ t f hγf z
  let K : Submodule ℤ_[l] Raw :=
    { carrier := q.ker
      zero_mem' := q.map_zero
      add_mem' := by intro x y hx hy; exact q.ker.add_mem hx hy
      smul_mem' := by
        intro r' z hz
        obtain ⟨s, hs⟩ := compare_raw_scalar E l e n r'
        rw [hs z]
        exact q.ker.nsmul_mem hz s }
  let Z := K.map Raw.subtype
  have hZ : Z ≤ Raw := by
    rintro x ⟨z, hz, rfl⟩
    exact z.2
  have hZ4 : ∀ z ∈ Z, (4 : ℕ) • z = 0 := by
    rintro x ⟨z, hz, rfl⟩
    exact congrArg Subtype.val (hq4 z hz)
  have hK : Z.submoduleOf Raw = K := by
    ext z
    constructor
    · rintro ⟨x, hx, heq⟩
      exact (Subtype.ext heq : x = z) ▸ hx
    · intro hz
      exact ⟨z, hz, rfl⟩
  let X := Raw ⧸ K
  letI : Finite X := Finite.of_surjective K.mkQ K.mkQ_surjective
  let jq : X →+ SignQuot (V := V) c :=
    QuotientAddGroup.lift K.toAddSubgroup q (by intro x hx; exact hx)
  have hjq : Injective jq := by
    apply (injective_iff_map_eq_zero _).2
    intro x hx
    obtain ⟨z, rfl⟩ := K.mkQ_surjective x
    exact (Submodule.Quotient.mk_eq_zero K).2 (show z ∈ K from hx)
  have hX (x : X) : l ^ n • x = 0 := by
    obtain ⟨z, rfl⟩ := K.mkQ_surjective x
    change l ^ n • K.mkQ z = 0
    rw [← map_nsmul, compare_raw_killed E l e n z, map_zero]
  have hXu (x : X) : cyclicOnSign (V := V) c γ t (jq x) = 0 := by
    obtain ⟨z, rfl⟩ := K.mkQ_surjective x
    exact hqu z
  obtain ⟨k, m, hm⟩ := Module.Finite.exists_fin (R := ℤ) (M := V)
  have hmG : Submodule.span (MonoidAlgebra ℤ G) (Set.range m) = ⊤ := by
    apply top_unique
    intro x hx
    have hx' : x ∈ Submodule.span ℤ (Set.range m) := by rw [hm]; exact Submodule.mem_top
    exact Submodule.span_le_restrictScalars ℤ (MonoidAlgebra ℤ G) (Set.range m) hx'
  obtain ⟨hcard, hlen⟩ := card_le_of_integral_cyclic_kernel l c γ t n M hgen ψ hcψ ht.symm
    m hmG (toMinus G l c θ) (hfit (Fin k) m hmG) τ hτ hτM jq hjq hX hXu
  refine ⟨Z, hZ, hZ4, ?_⟩
  change Module.length ℤ_[l] (Raw ⧸ Z.submoduleOf Raw) ≤ addVal ℤ_[l] A
  rw [hK, ← hτval]
  exact (length_le_of_card_dvd_or_le l (.inr ⟨hcard, inferInstance⟩)).trans hlen

/-- The third piece at odd coefficient primes, from the published Kurihara
theorem. -/
theorem weightComparisonPiece (E : Type) [Field E] [NumberField E]
    [IsCMField E] [Algebra E Ω] (h5040 : ∃ ζ : E, IsPrimitiveRoot ζ 5040) (e : ℕ) (he : 1 ≤ e) :
    WeightComparisonPiece E e := by
  intro hCongr v w a hv2 hw2 hvw ha haQ l _ hl2 hvl hwl n
  exact weightComparison_of_fitting E h5040 e he l (integralSelmerFittingAt_of_ne_two l hl2)
    hCongr v w a hv2 hw2 hvw ha haQ hvl hwl n

end RealQuadraticHecke.RelSha
