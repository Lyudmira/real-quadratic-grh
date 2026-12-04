import K.Selmer.RelShaWeightPieces
import K.Selmer.RelShaSmoothedSpecialization
import K.Selmer.RelShaDyadicKernel

/-! The finite-layer weight specialization. The finite inverse twist is
lifted pointwise, never as a characteristic-zero multiplicative character.
Only the quadratic parity character at the positive weight is lifted as a
character. The extra Euler factors at the coefficient prime are units. -/

noncomputable section
open NumberField IsDedekindDomain Filter Set
open scoped BigOperators Topology

namespace RealQuadraticHecke.RelSha

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

section Algebra

variable {G : Type} [CommGroup G] [Fintype G]

private def congrTwice (v w : G) (q r : ℕ) (a : ℕ → G → ℚ) (k : ℕ) : G → ℚ :=
  smoothCoeff w ((r : ℚ) ^ (k + 1)) (smoothCoeff v ((q : ℚ) ^ (k + 1)) (a k))

private theorem congr_twice_delta (p : ℕ) [Fact p.Prime]
    (v w : G) (q r : ℕ) (a : ℕ → G → ℚ) (k : ℕ) (f : G → ℤ_[p]) :
    drDelta p a (q : ℚ_[p]) v k
      (fun g ↦ ((smoothTest w ((r : ℤ_[p]) ^ (k + 1)) f g : ℤ_[p]) : ℚ_[p])) =
      ∑ g, (congrTwice v w q r a k g : ℚ_[p]) * (f g : ℚ_[p]) := by
  symm
  simp only [congrTwice, smoothCoeff, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast]
  change (∑ g, smoothCoeff w ((r : ℚ_[p]) ^ (k + 1))
    (smoothCoeff v ((q : ℚ_[p]) ^ (k + 1)) (fun g ↦ (a k g : ℚ_[p]))) g *
      (f g : ℚ_[p])) = _
  rw [sum_smoothCoeff_mul, sum_smoothCoeff_mul]
  simp only [drDelta, smoothTest, PadicInt.coe_sub, PadicInt.coe_mul,
    PadicInt.coe_pow, PadicInt.coe_natCast]

private theorem congr_twice_char (v w : G) (q r : ℕ) (a : ℕ → G → ℚ)
    (k : ℕ) (χ : G →* ℂˣ) :
    (∑ g, (congrTwice v w q r a k g : ℂ) * (χ g : ℂ)) =
      (1 - (χ w : ℂ) * (r : ℂ) ^ (k + 1)) *
      (1 - (χ v : ℂ) * (q : ℂ) ^ (k + 1)) *
      (∑ g, (χ g : ℂ) * (a k g : ℂ)) := by
  simp only [congrTwice, smoothCoeff, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast]
  change (∑ g, smoothCoeff w ((r : ℂ) ^ (k + 1))
    (smoothCoeff v ((q : ℂ) ^ (k + 1)) (fun g ↦ (a k g : ℂ))) g * (χ g : ℂ)) = _
  rw [sum_smoothCoeff_char, sum_smoothCoeff_char]
  rw [show (∑ g, (a k g : ℂ) * (χ g : ℂ)) = ∑ g, (χ g : ℂ) * (a k g : ℂ) from
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
  ring

end Algebra

section Ideals

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [Algebra F Ω] [Algebra H Ω] [IsScalarTower F H Ω] [Normal F H]
  (G : Type) [CommGroup G] [Fintype G] (j : G ≃* Gal(H/F))

/-- An identity on the prime factors of an ideal gives the norm-weighted
identity on the ideal itself. No lifting of the finite character as a
multiplicative map into the p-adic integers is used. -/
private theorem congr_ideal_test (S : Finset (FinPlace F)) (R : Type) [CommRing R]
    (f g : G →* R) (e : ℕ)
    (h : ∀ v : FinPlace F, v ∉ S →
      f (resG F H G j (frobAt F v)) = g (resG F H G j (frobAt F v)) * (v.q : R) ^ e)
    (I : Ideal (𝓞 F)) (hI : IdealPrimeTo F S I) :
    f (artinSymbol F H G j I) = g (artinSymbol F H G j I) * (Ideal.absNorm I : R) ^ e := by
  classical
  let N : Ideal (𝓞 F) →* R :=
    (Nat.castRingHom R).toMonoidHom.comp
      (Ideal.absNorm : Ideal (𝓞 F) →*₀ ℕ).toMonoidHom
  let P := UniqueFactorizationMonoid.normalizedFactors I
  have hP : P.prod = I := associated_iff_eq.1 (UniqueFactorizationMonoid.prod_normalizedFactors hI.1)
  have hN := congrArg (N ^ e) hP
  rw [map_multiset_prod] at hN
  change f (artinSymbol F H G j I) = g (artinSymbol F H G j I) * (N ^ e) I
  rw [← hN]
  change f ((P.map (frobIdeal F H G j)).prod) =
    g ((P.map (frobIdeal F H G j)).prod) * (P.map (N ^ e)).prod
  rw [map_multiset_prod f, map_multiset_prod g, Multiset.map_map, Multiset.map_map,
    ← Multiset.prod_map_mul]
  apply congrArg Multiset.prod
  refine Multiset.map_congr rfl fun Q hQ ↦ ?_
  have hprime : Prime Q := UniqueFactorizationMonoid.prime_of_normalized_factor Q hQ
  let u : FinPlace F := ⟨Q, Ideal.isPrime_of_prime hprime, hprime.ne_zero⟩
  have hle : I ≤ Q := Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hQ)
  have hu : u ∉ S := fun hm ↦ hI.2 u hm hle
  have hfrob : frobIdeal F H G j Q = resG F H G j (frobAt F u) := by
    have hQ' : Q.IsPrime ∧ Q ≠ ⊥ := ⟨Ideal.isPrime_of_prime hprime, hprime.ne_zero⟩
    unfold frobIdeal
    rw [dif_pos hQ']
  simpa [Function.comp_apply, hfrob, N, u, MonoidHom.pow_apply] using h u hu

private theorem congr_charAt (χ : G →* ℂˣ) (v : FinPlace F)
    (hv : IsUnramifiedIn F H v) :
    charAt F H G j χ v = (χ (resG F H G j (frobAt F v)) : ℂ) := by
  classical
  have hu : CharUnramifiedAt F H G j χ v := by
    intro σ hσ
    have hh := hv (placeOver v) v.isPlaceOver_placeOver σ hσ
    simp [resG, hh]
  simp [charAt, hu]

private theorem congr_cont_insert (χ : G →* ℂˣ) (S : Finset (FinPlace F))
    (v : FinPlace F) (hv : v ∉ S) (f : ℂ → ℂ)
    (hf : IsArtinContinuation F H G j χ ↑S f) :
    IsArtinContinuation F H G j χ ↑(insert v S)
      (fun s ↦ f s * (1 - charAt F H G j χ v * (v.q : ℂ) ^ (-s))) := by
  constructor
  · apply hf.1.mul
    apply Differentiable.differentiableOn
    haveI : NeZero (v.q : ℂ) :=
      ⟨by exact_mod_cast (Nat.ne_of_gt (lt_trans Nat.zero_lt_one v.one_lt_q))⟩
    exact (differentiable_const _).sub ((differentiable_const _).mul
      ((differentiable_const_cpow_of_neZero (v.q : ℂ)).comp differentiable_id.neg))
  · intro s hs
    change f s * (1 - charAt F H G j χ v * (v.q : ℂ) ^ (-s)) = _
    rw [hf.2 s hs, Finset.coe_insert, artinL_insert F H G j χ _ v (by simpa using hv) hs]

private theorem congr_cont_union (χ : G →* ℂˣ) (S U : Finset (FinPlace F))
    (hU : ∀ v ∈ U, v ∉ S) (f : ℂ → ℂ)
    (hf : IsArtinContinuation F H G j χ ↑S f) :
    IsArtinContinuation F H G j χ ↑(S ∪ U)
      (fun s ↦ f s * ∏ v ∈ U, (1 - charAt F H G j χ v * (v.q : ℂ) ^ (-s))) := by
  classical
  induction U using Finset.induction_on with
  | empty => simpa using hf
  | @insert u U hu ih =>
    have huS : u ∉ S := hU u (Finset.mem_insert_self _ _)
    have hnew := congr_cont_insert F H G j χ (S ∪ U) u (by simp [hu, huS]) _
      (ih (fun v hv ↦ hU v (Finset.mem_insert_of_mem hv)))
    have hset : S ∪ insert u U = insert u (S ∪ U) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    rw [hset]
    convert hnew using 1
    ext s
    rw [Finset.prod_insert hu]
    ring

private theorem congr_norm_dvd (p : ℕ) [Fact p.Prime] (v : FinPlace F)
    (hv : v ∈ placesDividing F p) : p ∣ v.q := by
  letI := v.isMaximal
  obtain ⟨r, k, hk, hrmem, hr, hq⟩ := v.asIdeal.exists_prime_and_absNorm_eq_pow
  change (p : 𝓞 F) ∈ v.asIdeal at hv
  have he : p = r := by
    by_contra hne
    obtain ⟨u, t, hut⟩ := Nat.Coprime.cast (R := 𝓞 F)
      ((Nat.coprime_primes (Fact.out : p.Prime) hr).mpr hne)
    apply v.isPrime.ne_top
    rw [Ideal.eq_top_iff_one, ← hut]
    exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left u hv) (v.asIdeal.mul_mem_left t hrmem)
  subst r
  change v.q = p ^ k at hq
  rw [hq]
  exact dvd_pow_self p (Nat.ne_of_gt hk)

end Ideals

section Quadratic

variable (E : Type) [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]

private theorem congr_degree (h5040 : ∃ ζ : E, IsPrimitiveRoot ζ 5040) :
    1 < Module.finrank ℚ (Ep E) := by
  obtain ⟨ζ, hζ⟩ := h5040
  have hζ5 : IsPrimitiveRoot (ζ ^ 1008) 5 := by
    simpa using hζ.pow_of_dvd (p := 1008) (by decide) (by decide)
  have h : Nat.totient 5 ≤ Module.finrank ℚ E := by
    simpa using hζ5.lcm_totient_le_finrank (K := ℚ)
      (IsPrimitiveRoot.one : IsPrimitiveRoot (1 : E) 1)
      (Polynomial.cyclotomic.irreducible_rat (by simp))
  rw [Nat.totient_prime (by decide : Nat.Prime 5)] at h
  have hd := Module.finrank_mul_finrank ℚ (Ep E) E
  rw [Algebra.IsQuadraticExtension.finrank_eq_two (Ep E) E] at hd
  omega

private theorem congr_mem_GE (h4 : ∃ i : E, IsPrimitiveRoot i 4)
    (σ : Gal(Ω/Ep E)) (hσ : cycCharMod Ω 4 σ = 1) : σ ∈ GE E := by
  by_contra hn
  have hcg := cF_mul_mem_GE E hn
  have h := cycCharMod_four_eq_one E h4 (toE E (cF E * σ) hcg)
  have hc : cycCharMod Ω 4 (toE E (cF E * σ) hcg) = cycCharMod Ω 4 (cF E * σ) :=
    cycCharMod_eq_of_equivariant (j := RingHom.id Ω) (fun _ ↦ rfl)
  rw [hc, map_mul, hσ, mul_one, (isComplexConj_cF E).cycCharMod_eq_neg_one] at h
  have hh : (-1 : ZMod 4) = 1 := congrArg Units.val h
  have hh' := congrArg ZMod.val hh
  change (3 : ℕ) = 1 at hh'
  omega

private theorem congr_inertia_GE (h4 : ∃ i : E, IsPrimitiveRoot i 4)
    (v : FinPlace (Ep E)) (hv : v ∉ weightPlaces (Ep E) 2)
    (A : ClosurePlace) (hA : IsPlaceOver A v) (σ : Gal(Ω/Ep E))
    (hσ : σ ∈ inertiaGroup Gal(Ω/Ep E) A) : σ ∈ GE E := by
  apply congr_mem_GE E h4
  have h2 : A (2 : Ω) = 1 := hA.valuation_natCast_eq_one_iff.2
    (fun h ↦ hv ((mem_weightPlaces (Ep E) 2 v).2 h))
  have h4A : A (4 : Ω) = 1 := by
    rw [show (4 : Ω) = 2 ^ 2 by norm_num, map_pow, h2, one_pow]
  exact cycCharMod_of_mem_inertiaGroup hσ h4A

private theorem congr_quad_unramified (h4 : ∃ i : E, IsPrimitiveRoot i 4)
    (v : FinPlace (Ep E)) (hv : v ∉ weightPlaces (Ep E) 2) : IsUnramifiedIn (Ep E) E v := by
  intro A hA σ hσ
  exact (mem_GE_iff_resE E σ).1 (congr_inertia_GE E h4 v hv A hA σ hσ)

open Classical in
private def congrSign : Gal(E/Ep E) →* ℤˣ where
  toFun g := if g = 1 then 1 else -1
  map_one' := by simp
  map_mul' g h := by
    have hc := IsCMField.complexConj_ne_one E
    rcases gal_eq_one_or_complexConj E g with rfl | rfl <;>
      rcases gal_eq_one_or_complexConj E h with rfl | rfl <;>
      simp [hc, complexConj_mul_self]

private theorem congr_sign_res (σ : Gal(Ω/Ep E)) : congrSign E (resE E σ) = sgnE E σ := by
  classical
  change (if resE E σ = 1 then (1 : ℤˣ) else -1) =
    if σ ∈ GE E then 1 else -1
  by_cases hm : σ ∈ GE E
  · rw [if_pos ((mem_GE_iff_resE E σ).1 hm), if_pos hm]
  · rw [if_neg (fun h ↦ hm ((mem_GE_iff_resE E σ).2 h)), if_neg hm]

private theorem congr_parity (n : ℕ) (χ : Gal(E/Ep E) →* ℂˣ)
    (hχ : (χ (IsCMField.complexConj E) : ℂ) = (-1) ^ n) (g : Gal(E/Ep E)) :
    (χ g : ℂ) = (((congrSign E g ^ n : ℤˣ) : ℤ) : ℂ) := by
  rcases gal_eq_one_or_complexConj E g with rfl | rfl
  · simp [congrSign]
  · simp [congrSign, IsCMField.complexConj_ne_one E, hχ, Units.val_pow_eq_pow_val]

variable (l : ℕ) [ThePrime l]

private theorem congr_twist_inv (e : ℕ) (σ : Gal(Ω/Ep E)) :
    (twistChar E l ℤ_[l] e σ)⁻¹ =
      cycCharIn (Γ := Gal(Ω/Ep E)) ℤ_[l] Ω l σ ^ e *
        (Units.map (Int.castRingHom ℤ_[l]).toMonoidHom (sgnE E σ)) ^ (e + 1) := by
  have hs : (sgnE E σ)⁻¹ = sgnE E σ := by
    classical
    change (if σ ∈ GE E then (1 : ℤˣ) else -1)⁻¹ =
      if σ ∈ GE E then 1 else -1
    split <;> simp
  simp only [twistChar, MonoidHom.mul_apply, MonoidHom.pow_apply,
    MonoidHom.inv_apply, MonoidHom.comp_apply, mul_inv_rev, ← inv_pow, inv_inv, ← map_inv, hs]
  exact mul_comm _ _

private theorem congr_res_ker (M : ℕ) (G : Type) [CommGroup G]
    (j : G ≃* Gal(LM E l M/Ep E)) (σ : Gal(Ω/Ep E)) :
    resG (Ep E) (LM E l M) G j σ = 1 ↔ σ ∈ UM E l M := by
  have h : resG (Ep E) (LM E l M) G j σ = 1 ↔
      AlgEquiv.restrictNormalHom (LM E l M) σ = 1 := by
    constructor
    · intro h
      simpa [resG] using congrArg j h
    · intro h
      simp [resG, h]
  rw [h]
  change σ ∈ (AlgEquiv.restrictNormalHom (LM E l M)).ker ↔ _
  rw [IntermediateField.restrictNormalHom_ker]
  exact SetLike.ext_iff.mp (fixingSubgroup_LM E l M) σ

private theorem congr_layer_unramified (h4 : ∃ i : E, IsPrimitiveRoot i 4)
    (M : ℕ) (G : Type) [CommGroup G] (j : G ≃* Gal(LM E l M/Ep E))
    (v : FinPlace (Ep E)) (hv₂ : v ∉ weightPlaces (Ep E) 2) (hvl : v ∉ weightPlaces (Ep E) l) :
    IsUnramifiedIn (Ep E) (LM E l M) v := by
  intro A hA σ hσ
  apply j.symm.injective
  rw [map_one]
  apply (congr_res_ker E l M G j σ).2
  apply (mem_UM_iff E l M σ).2
  refine ⟨congr_inertia_GE E h4 v hv₂ A hA σ hσ, ?_⟩
  have hA' : A (l : Ω) = 1 := hA.valuation_natCast_eq_one_iff.2
    (fun h ↦ hvl ((mem_weightPlaces (Ep E) l v).2 h))
  apply cycCharMod_of_mem_inertiaGroup hσ
  simp [map_pow, hA']

private theorem congr_euler_unit (e : ℕ) (he : e ≠ 0) (u : FinPlace (Ep E))
    (hu : u ∈ weightPlaces (Ep E) l) (s : ℤˣ) :
    IsUnit (1 - ((s : ℤ) : ℤ_[l]) * (u.q : ℤ_[l]) ^ e) := by
  have hq : ‖(u.q : ℤ_[l])‖ < 1 := PadicInt.norm_natCast_lt_one_iff.2
    (congr_norm_dvd (Ep E) l u ((mem_weightPlaces (Ep E) l u).1 hu))
  have hs : ‖((s : ℤ) : ℤ_[l])‖ = 1 := by
    exact PadicInt.norm_units (Units.map (Int.castRingHom ℤ_[l]).toMonoidHom s)
  apply isUnit_one_sub_of_norm_lt_one
  rw [norm_mul, hs, one_mul, norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hq he

end Quadratic

set_option maxHeartbeats 4000000 in
/-- The dual finite-layer Stickelberger evaluation at the inverse twist
is congruent to the fixed quadratic special value times a unit. The
two-weight congruence is Deligne–Ribet, with the coefficient prime in S. -/
theorem weightCongruencePiece (E : Type) [Field E] [NumberField E]
    [IsCMField E] [Algebra E Ω] (h5040 : ∃ ζ : E, IsPrimitiveRoot ζ 5040) (e : ℕ) (he : 1 ≤ e) :
    WeightCongruencePiece E e := by
  classical
  letI : CommGroup Gal(E/Ep E) := weightQuadCommGroup E
  letI : Fintype Gal(E/Ep E) := Fintype.ofFinite _
  intro v w a hv₂ hw₂ hcop ha₀ ha l _ hvl hwl M G _ _ j ψ hψ θ hθ
  obtain ⟨θq, hθq, χ, hχ, ha⟩ := ha
  let S₂ := weightPlaces (Ep E) 2
  let S := S₂ ∪ weightPlaces (Ep E) l
  let U := weightPlaces (Ep E) l \ S₂
  let H := LM E l M
  let r := resG (Ep E) H G j
  let m := Ideal.Quotient.mk (Ideal.span {((l : ℤ_[l]) ^ M)})
  have hr : Function.Surjective r := j.symm.surjective.comp (AlgEquiv.restrictNormalHom_surjective Ω)
  have hker : r.ker ≤ (resE E).ker := by
    intro σ hσ
    exact (mem_GE_iff_resE E σ).1 ((mem_UM_iff E l M σ).1
      ((congr_res_ker E l M G j σ).1 hσ)).1
  let π : G →* Gal(E/Ep E) := r.liftOfSurjective hr ⟨resE E, hker⟩
  have hπ (σ : Gal(Ω/Ep E)) : π (r σ) = resE E σ := by
    simp [π]
  have hπ' (σ : Gal(Ω/Ep E)) : π (resG (Ep E) H G j σ) =
      resG (Ep E) E Gal(E/Ep E) (MulEquiv.refl _) σ := hπ σ
  let η : G →* ℤˣ := ((congrSign E).comp π) ^ (e + 1)
  let f₁ : G → ℤ_[l] := fun g ↦ ((η g : ℤ) : ℤ_[l])
  choose f₀ hf₀ using fun g : G ↦ Ideal.Quotient.mk_surjective (ψ g : QuotSpan ((l : ℤ_[l]) ^ M))
  have h4 := exists_primitive_four E h5040
  have hS : ∀ u ∉ S, IsUnramifiedIn (Ep E) H u := by
    intro u hu
    exact congr_layer_unramified E l h4 M G j u
      (fun h ↦ hu (Finset.mem_union_left _ h)) (fun h ↦ hu (Finset.mem_union_right _ h))
  have hS₂ : ∀ u ∉ S₂, IsUnramifiedIn (Ep E) E u := congr_quad_unramified E h4
  have hSQ : ∀ u ∉ S, IsUnramifiedIn (Ep E) E u :=
    fun u hu ↦ hS₂ u (fun h ↦ hu (Finset.mem_union_left _ h))
  have hpS : ∀ u ∈ placesDividing (Ep E) l, u ∈ S :=
    fun u hu ↦ Finset.mem_union_right _ ((mem_weightPlaces (Ep E) l u).2 hu)
  have hvS : v ∉ S := by simp [S, S₂, hv₂, hvl]
  have hwS : w ∉ S := by simp [S, S₂, hw₂, hwl]
  have hvw : v ≠ w := by
    intro h
    subst w
    have h' : v.q = 1 := by simpa using hcop.gcd_eq_one
    exact v.one_lt_q.ne' h'
  have hvp : v ∉ placesDividing (Ep E) l := fun h ↦ hvl ((mem_weightPlaces (Ep E) l v).2 h)
  have hwp : w ∉ placesDividing (Ep E) l := fun h ↦ hwl ((mem_weightPlaces (Ep E) l w).2 h)
  -- Prime-factor identity for the quotient-valued inverse twist.
  let ψr : G →* QuotSpan ((l : ℤ_[l]) ^ M) := (Units.coeHom _).comp ψ
  let ηr : G →* QuotSpan ((l : ℤ_[l]) ^ M) :=
    m.toMonoidHom.comp ((Int.castRingHom ℤ_[l]).toMonoidHom.comp ((Units.coeHom ℤ).comp η))
  have hfrob (u : FinPlace (Ep E)) (hu : u ∉ S) :
      ψr (r (frobAt (Ep E) u)) = ηr (r (frobAt (Ep E) u)) *
        (u.q : QuotSpan ((l : ℤ_[l]) ^ M)) ^ e := by
    let σ := frobAt (Ep E) u
    have hcyc := cycChar_frobAt (Ep E) l u (fun h ↦ hu (hpS u h))
    have hs : congrSign E (π (r σ)) = sgnE E σ := by rw [hπ, congr_sign_res]
    have hcyc' : (cycCharIn (Γ := Gal(Ω/Ep E)) ℤ_[l] Ω l σ : ℤ_[l]) =
        (u.q : ℤ_[l]) := by
      simpa [cycCharIn, σ] using hcyc
    have hs' : (((Units.map (Int.castRingHom ℤ_[l]).toMonoidHom
        (sgnE E σ)) ^ (e + 1) : ℤ_[l]ˣ) : ℤ_[l]) = f₁ (r σ) := by
      simp [f₁, η, hs, Units.val_pow_eq_pow_val]
    have ht : (((twistChar E l ℤ_[l] e σ)⁻¹ : ℤ_[l]ˣ) : ℤ_[l]) =
        f₁ (r σ) * (u.q : ℤ_[l]) ^ e := by
      rw [congr_twist_inv]
      rw [Units.val_mul,
        Units.val_pow_eq_pow_val (cycCharIn (Γ := Gal(Ω/Ep E)) ℤ_[l] Ω l σ) e,
        hcyc', hs']
      exact mul_comm _ _
    change (ψ (r σ) : QuotSpan ((l : ℤ_[l]) ^ M)) =
      m (f₁ (r σ)) * (u.q : QuotSpan ((l : ℤ_[l]) ^ M)) ^ e
    have hh := hψ σ
    change ψ (r σ) = (Units.map m.toMonoidHom (twistChar E l ℤ_[l] e σ))⁻¹ at hh
    rw [hh, ← map_inv]
    change m (((twistChar E l ℤ_[l] e σ)⁻¹ : ℤ_[l]ˣ) : ℤ_[l]) = _
    rw [ht, map_mul, map_pow, map_natCast]
  have htest (I : Ideal (𝓞 (Ep E))) (hI : IdealPrimeTo (Ep E) S I) :
      ∃ z : ℤ_[l], (f₁ (artinSymbol (Ep E) H G j I) : ℚ_[l]) *
        (Ideal.absNorm I : ℚ_[l]) ^ e - (f₀ (artinSymbol (Ep E) H G j I) : ℚ_[l]) =
        (l : ℚ_[l]) ^ M * (z : ℚ_[l]) := by
    let g := artinSymbol (Ep E) H G j I
    have hh := congr_ideal_test (Ep E) H G j S _ ψr ηr e hfrob I hI
    change (ψ g : QuotSpan ((l : ℤ_[l]) ^ M)) = m (f₁ g) *
      (Ideal.absNorm I : QuotSpan ((l : ℤ_[l]) ^ M)) ^ e at hh
    have hq : m (f₁ g * (Ideal.absNorm I : ℤ_[l]) ^ e) = m (f₀ g) := by
      rw [map_mul, map_pow, map_natCast, hf₀ g]
      exact hh.symm
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 hq)
    refine ⟨z, ?_⟩
    have hz' := congrArg (fun x : ℤ_[l] ↦ (x : ℚ_[l])) hz
    simpa only [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast] using hz'
  -- Deligne–Ribet at the two weights with exactly the same smoothing pair.
  obtain ⟨Z, b, hZ, hb, hK⟩ := exists_drKummer (Ep E) H G j S l
    (congr_degree E h5040) hS hpS
  let d := r (frobAt (Ep E) v)
  let c := r (frobAt (Ep E) w)
  let B := congrTwice d c v.q w.q b
  obtain ⟨z, hz⟩ := drDelta_two_smoothing_congr (Ep E) H G j S l hK e M (by omega)
    f₀ f₁ htest v w hwS
  rw [cycChar_frobAt (Ep E) l v hvp, PadicInt.coe_natCast] at hz
  replace hz : drDelta l b (v.q : ℚ_[l]) d e
      (fun g ↦ ((smoothTest c ((w.q : ℤ_[l]) ^ (e + 1)) f₁ g : ℤ_[l]) : ℚ_[l])) -
    drDelta l b (v.q : ℚ_[l]) d 0
      (fun g ↦ ((smoothTest c ((w.q : ℤ_[l]) ^ (0 + 1)) f₀ g : ℤ_[l]) : ℚ_[l])) =
      (l : ℚ_[l]) ^ M * (z : ℚ_[l]) := by
    rw [zero_add, pow_one]
    exact hz
  rw [congr_twice_delta, congr_twice_delta] at hz
  change (∑ g, (B e g : ℚ_[l]) * (f₁ g : ℚ_[l])) -
      (∑ g, (B 0 g : ℚ_[l]) * (f₀ g : ℚ_[l])) = _ at hz
  have hB₀ (g : G) : (θ.coeff g : ℚ) = B 0 g := by
    have hh := dualStickelberger_coeff_two (Ep E) H G j S hS Z hZ (b 0)
      (fun g ↦ by simpa using hb 0 g) v w hvw θ hθ g
    simpa [B, congrTwice, d, c, r] using hh
  -- Pull the parity character back to the finite layer and identify its
  -- L-function with the quadratic one on the convergence half-plane.
  let χG : G →* ℂˣ := χ.comp π
  have hη (g : G) : (χG g : ℂ) = ((η g : ℤ) : ℂ) := by
    simpa only [χG, η, MonoidHom.comp_apply, MonoidHom.pow_apply] using
      congr_parity E (e + 1) χ hχ (π g)
  let L : ℂ → ℂ := fun s ↦ ∑ g, (χG g : ℂ) * Z g s
  have hL := artinContinuation_partialZeta_sum (Ep E) H G j S hS Z hZ χG
  have hLq : IsArtinContinuation (Ep E) E Gal(E/Ep E) (MulEquiv.refl _) χ ↑S L := by
    refine ⟨hL.1, fun s hs ↦ ?_⟩
    rw [show L s = artinL (Ep E) H G j χG ↑S s from hL.2 s hs]
    unfold artinL
    apply tsum_congr
    intro I
    by_cases hI : IdealPrimeTo (Ep E) S I
    · rw [charIdeal_of_idealPrimeTo (Ep E) H G j χG S (by simpa using hS) hI,
        charIdeal_of_idealPrimeTo (Ep E) E Gal(E/Ep E) (MulEquiv.refl _) χ S
          (by simpa using hSQ) hI,
        artinSymbol_proj (Ep E) H G j E Gal(E/Ep E) (MulEquiv.refl _) π hπ' I] <;> rfl
    · rw [charIdeal_of_not_idealPrimeTo (Ep E) H G j χG S hI,
        charIdeal_of_not_idealPrimeTo (Ep E) E Gal(E/Ep E) (MulEquiv.refl _) χ S hI]
  obtain ⟨Lq, hLq₂, hval⟩ := hθq χ
  have hU (u : FinPlace (Ep E)) (hu : u ∈ U) : u ∉ S₂ := (Finset.mem_sdiff.1 hu).2
  have hS_eq : S₂ ∪ U = S := by
    ext u
    simp only [S, U, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hLU := congr_cont_union (Ep E) E Gal(E/Ep E) (MulEquiv.refl _) χ S₂ U hU Lq hLq₂
  rw [hS_eq] at hLU
  have hpoint : -(e : ℂ) ∈ ({1} : Set ℂ)ᶜ := by
    simp only [mem_compl_iff, mem_singleton_iff]
    intro h
    have hh := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.natCast_re, Complex.one_re] at hh
    have he' : (0 : ℝ) ≤ e := by positivity
    linarith
  have hLvalue := artinContinuation_eqOn (Ep E) E Gal(E/Ep E) (MulEquiv.refl _) S χ L _
    hLq hLU hpoint
  let Eu : FinPlace (Ep E) → ℤ := fun u ↦
    1 - ((congrSign E (resE E (frobAt (Ep E) u)) ^ (e + 1) : ℤˣ) : ℤ) * (u.q : ℤ) ^ e
  have hEu (u : FinPlace (Ep E)) (hu : u ∈ U) :
      (1 - charAt (Ep E) E Gal(E/Ep E) (MulEquiv.refl _) χ u * (u.q : ℂ) ^ (-(-(e : ℂ)))) =
        (Eu u : ℂ) := by
    rw [congr_charAt (Ep E) E Gal(E/Ep E) (MulEquiv.refl _) χ u (hS₂ u (hU u hu)),
      neg_neg, Complex.cpow_natCast, congr_parity E (e + 1) χ hχ]
    push_cast [Eu, resG] <;> rfl
  have hLvalue' : L (-(e : ℂ)) = Lq (-(e : ℂ)) * ∏ u ∈ U, (Eu u : ℂ) := by
    calc
      _ = Lq (-(e : ℂ)) * ∏ u ∈ U,
          (1 - charAt (Ep E) E Gal(E/Ep E) (MulEquiv.refl _) χ u * (u.q : ℂ) ^ (-(-(e : ℂ)))) := hLvalue
      _ = _ := by congr 1; exact Finset.prod_congr rfl hEu
  have hpoint' : (1 : ℂ) - ((e + 1 : ℕ) : ℂ) = -(e : ℂ) := by push_cast; ring
  rw [hpoint'] at hval
  have hqval : (a : ℂ) =
      (1 - (χ (resE E (frobAt (Ep E) v)) : ℂ) * (v.q : ℂ) ^ (e + 1)) *
      (1 - (χ (resE E (frobAt (Ep E) w)) : ℂ) * (w.q : ℂ) ^ (e + 1)) * Lq (-(e : ℂ)) := by
    rw [ha, hval]
    simp [Finset.prod_insert, hvw, resG]
  -- Rationality permits comparison in Q_p, via the equality in C.
  let A : ℤ := (∏ u ∈ U, Eu u) * a
  have hBe : (∑ g, B e g * ((η g : ℤ) : ℚ)) = (A : ℚ) := by
    have hC : ((∑ g, B e g * ((η g : ℤ) : ℚ) : ℚ) : ℂ) = (A : ℂ) := by
      push_cast
      simp_rw [← hη]
      rw [show B e = congrTwice d c v.q w.q b e from rfl, congr_twice_char]
      simp_rw [hb]
      change (1 - (χG c : ℂ) * (w.q : ℂ) ^ (e + 1)) *
        (1 - (χG d : ℂ) * (v.q : ℂ) ^ (e + 1)) * L (-(e : ℂ)) = (A : ℂ)
      rw [hLvalue']
      have hd : (χG d : ℂ) = (χ (resE E (frobAt (Ep E) v)) : ℂ) := by
        simp [χG, d, hπ]
      have hc : (χG c : ℂ) = (χ (resE E (frobAt (Ep E) w)) : ℂ) := by
        simp [χG, c, hπ]
      rw [hd, hc, show (A : ℂ) = (∏ u ∈ U, (Eu u : ℂ)) * (a : ℂ) by simp [A], hqval]
      ring
    exact_mod_cast hC
  let X : ℤ_[l] := ∑ g, (θ.coeff g : ℤ_[l]) * f₀ g
  have hX : (X : ℚ_[l]) = ∑ g, (B 0 g : ℚ_[l]) * (f₀ g : ℚ_[l]) := by
    simp only [X, PadicInt.coe_sum, PadicInt.coe_mul, PadicInt.coe_intCast]
    apply Finset.sum_congr rfl
    intro g _
    have hh := congrArg (fun x : ℚ ↦ (x : ℚ_[l])) (hB₀ g)
    simpa only [Rat.cast_intCast] using congrArg (fun x : ℚ_[l] ↦ x * (f₀ g : ℚ_[l])) hh
  have hY : (∑ g, (B e g : ℚ_[l]) * (f₁ g : ℚ_[l])) = ((A : ℤ_[l]) : ℚ_[l]) := by
    have hh := congrArg (fun x : ℚ ↦ (x : ℚ_[l])) hBe
    simpa [f₁, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, PadicInt.coe_intCast] using hh
  rw [hY, ← hX] at hz
  have hdiv : (A : ℤ_[l]) - X = (l : ℤ_[l]) ^ M * z := by
    apply Subtype.coe_injective
    simpa only [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast] using hz
  have hmk : m (A : ℤ_[l]) = m X := Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ⟨z, hdiv⟩)
  have hXq : m X = ∑ g : G, (θ.coeff g : QuotSpan ((l : ℤ_[l]) ^ M)) *
      (ψ g : QuotSpan ((l : ℤ_[l]) ^ M)) := by
    simp only [X, map_sum, map_mul, map_intCast]
    apply Finset.sum_congr rfl
    intro g _
    rw [hf₀ g]
  have hunit (u : FinPlace (Ep E)) (hu : u ∈ U) : IsUnit (Eu u : ℤ_[l]) := by
    have h := congr_euler_unit E l e (by omega) u (Finset.mem_sdiff.1 hu).1
      ((congrSign E (resE E (frobAt (Ep E) u))) ^ (e + 1))
    simpa [Eu] using h
  have hprod : IsUnit (∏ u ∈ U, (Eu u : ℤ_[l])) := IsUnit.prod_iff.2 hunit
  obtain ⟨unit, hunit⟩ := hprod
  by_cases ha : 0 ≤ a
  · refine ⟨unit, ?_⟩
    rw [← hXq, ← hmk]
    change m (A : ℤ_[l]) = m ((unit : ℤ_[l]) * (a.natAbs : ℤ_[l]))
    apply congrArg m
    have habs : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg ha
    have hcast : (a : ℤ_[l]) = (a.natAbs : ℤ_[l]) := by
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ ↦ (z : ℤ_[l])) habs.symm
    simp [A, hunit, hcast]
  · refine ⟨-unit, ?_⟩
    rw [← hXq, ← hmk]
    change m (A : ℤ_[l]) = m ((↑(-unit) : ℤ_[l]) * (a.natAbs : ℤ_[l]))
    apply congrArg m
    have habs : a = -(a.natAbs : ℤ) := by omega
    have hcast : (a : ℤ_[l]) = -(a.natAbs : ℤ_[l]) := by
      simpa only [Int.cast_neg, Int.cast_natCast] using
        congrArg (fun z : ℤ ↦ (z : ℤ_[l])) habs
    simp [A, hunit, hcast]

end RealQuadraticHecke.RelSha
