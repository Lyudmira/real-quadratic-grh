import K.Selmer.RelShaWeightPieces
import K.Selmer.RelShaQuadValue
import K.Selmer.RelShaDyadicKernel
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

/-! Fixed quadratic special values for the positive-weight Selmer bound.
The three pairs use residue characteristics (3,5), (3,7), (5,7).
No finite cyclotomic layer or coefficient ring occurs in the integers. -/

noncomputable section
open NumberField IsDedekindDomain.HeightOneSpectrum
open scoped BigOperators

namespace RealQuadraticHecke.RelSha

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

section Places

variable (F : Type) [Field F] [NumberField F]

/-- The residue characteristics of two distinct rational primes cannot
occur at the same finite place. -/
private theorem quad_prime_eq (p r : ℕ) (hp : p.Prime) (hr : r.Prime)
    (v : FinPlace F) (h₁ : v ∈ placesDividing F p) (h₂ : v ∈ placesDividing F r) :
    p = r := by
  by_contra hne
  obtain ⟨u, t, hut⟩ := Nat.Coprime.cast (R := 𝓞 F) ((Nat.coprime_primes hp hr).mpr hne)
  change (p : 𝓞 F) ∈ v.asIdeal at h₁
  change (r : 𝓞 F) ∈ v.asIdeal at h₂
  apply v.isPrime.ne_top
  rw [Ideal.eq_top_iff_one, ← hut]
  exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left u h₁) (v.asIdeal.mul_mem_left t h₂)

private theorem quad_exists_place (p : ℕ) [Fact p.Prime] :
    ∃ v : FinPlace F, v ∈ weightPlaces F p := by
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
  haveI : P.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
  obtain ⟨Q, hQ, hover⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := 𝓞 F) P
  letI : Q.IsMaximal := hQ
  let v : FinPlace F := ⟨Q, hQ.isPrime, Ideal.IsMaximal.ne_bot_of_isIntegral_int Q⟩
  refine ⟨v, (mem_weightPlaces F p v).2 ?_⟩
  change (p : 𝓞 F) ∈ Q
  have hmem : (p : ℤ) ∈ P := Ideal.subset_span (by simp)
  rw [hover.over] at hmem
  simpa [Ideal.under, Ideal.mem_comap] using hmem

private theorem quad_norm_coprime (p r : ℕ) [Fact p.Prime] [Fact r.Prime]
    (hne : p ≠ r) (v w : FinPlace F) (hv : v ∈ weightPlaces F p)
    (hw : w ∈ weightPlaces F r) : Nat.Coprime v.q w.q := by
  letI := v.isMaximal
  letI := w.isMaximal
  obtain ⟨p', j, _, hp'mem, hp', hqv⟩ := v.asIdeal.exists_prime_and_absNorm_eq_pow
  obtain ⟨r', k, _, hr'mem, hr', hqw⟩ := w.asIdeal.exists_prime_and_absNorm_eq_pow
  have ep : p = p' := quad_prime_eq F p p' Fact.out hp' v
    ((mem_weightPlaces F p v).1 hv) hp'mem
  have er : r = r' := quad_prime_eq F r r' Fact.out hr' w
    ((mem_weightPlaces F r w).1 hw) hr'mem
  change v.q = p' ^ j at hqv
  change w.q = r' ^ k at hqw
  rw [hqv, hqw, ← ep, ← er]
  exact Nat.coprime_pow_primes j k Fact.out Fact.out hne

private theorem quad_place_away (p r : ℕ) [Fact p.Prime] [Fact r.Prime]
    (hne : p ≠ r) (v : FinPlace F) (hv : v ∈ weightPlaces F p) :
    v ∉ weightPlaces F r := fun hr ↦ hne (quad_prime_eq F p r Fact.out Fact.out v
      ((mem_weightPlaces F p v).1 hv) ((mem_weightPlaces F r v).1 hr))

/-- The product of the norms of any distinct primes over p divides the
norm of (p). This uses coprimality of height-one primes, so no choice of
ramification or inertia-degree conventions is needed. -/
private theorem quad_prod_norm_le (p : ℕ) [Fact p.Prime] (S : Finset (FinPlace F))
    (hS : ∀ v ∈ S, v ∈ weightPlaces F p) :
    (∏ v ∈ S, v.q) ≤ p ^ Module.finrank ℚ F := by
  classical
  have hd : (∏ v ∈ S, v.asIdeal) ∣ Ideal.span {(p : 𝓞 F)} := by
    apply Finset.prod_dvd_of_coprime
    · intro v _ w _ hne
      exact v.isCoprime_of_ne w hne
    · intro v hv
      exact Ideal.dvd_span_singleton.mpr ((mem_weightPlaces F p v).1 (hS v hv))
  have hn := map_dvd (Ideal.absNorm : Ideal (𝓞 F) →*₀ ℕ) hd
  rw [map_prod, Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank] at hn
  exact Nat.le_of_dvd (pow_pos (Fact.out : p.Prime).pos _) hn

private theorem quad_norm_le (p : ℕ) [Fact p.Prime] (v : FinPlace F)
    (hv : v ∈ weightPlaces F p) : v.q ≤ p ^ Module.finrank ℚ F := by
  simpa using quad_prod_norm_le F p {v} (by simpa using hv)

end Places

section Quadratic

variable (E : Type) [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]

/-- E contains the fourth roots of unity, so the quadratic extension of
its maximal real subfield is unramified outside 2. This repeats only the
quadratic argument from the layer construction, not its cyclic part. -/
private theorem quad_unramified (h4 : ∃ i : E, IsPrimitiveRoot i 4)
    (v : FinPlace (Ep E)) (hv : v ∉ weightPlaces (Ep E) 2) :
    IsUnramifiedIn (Ep E) E v := by
  intro A hA g hg
  apply (mem_GE_iff_resE E g).1
  have h2 : A (2 : Ω) = 1 := hA.valuation_natCast_eq_one_iff.2
    (fun h ↦ hv ((mem_weightPlaces (Ep E) 2 v).2 h))
  have h4A : A (4 : Ω) = 1 := by
    rw [show (4 : Ω) = 2 ^ 2 by norm_num, map_pow, h2, one_pow]
  have hcyc : cycCharMod Ω 4 g = 1 := cycCharMod_of_mem_inertiaGroup hg h4A
  by_contra h
  have hcg := cF_mul_mem_GE E h
  have h' := cycCharMod_four_eq_one E h4 (toE E (cF E * g) hcg)
  rw [cycCharMod_toE, map_mul, hcyc, mul_one,
    (isComplexConj_cF E).cycCharMod_eq_neg_one] at h'
  have hh : (-1 : ZMod 4) = 1 := by
    simpa using congrArg (fun u : (ZMod 4)ˣ ↦ (u : ZMod 4)) h'
  rcases ZMod.neg_one_eq_one_iff.mp hh with hh | hh <;> omega

private theorem quad_degree (h5040 : ∃ ζ : E, IsPrimitiveRoot ζ 5040) :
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

open Classical in
private def quadParity (n : ℕ) : Gal(E/Ep E) →* ℂˣ where
  toFun g := if g = 1 then 1 else (-1) ^ n
  map_one' := by simp
  map_mul' g h := by
    have hc := IsCMField.complexConj_ne_one E
    rcases gal_eq_one_or_complexConj E g with rfl | rfl <;>
      rcases gal_eq_one_or_complexConj E h with rfl | rfl <;>
      simp [hc, complexConj_mul_self, ← mul_pow]

private theorem quadParity_conj (n : ℕ) :
    (quadParity E n (IsCMField.complexConj E) : ℂ) = (-1) ^ n := by
  simp [quadParity, IsCMField.complexConj_ne_one E, Units.val_pow_eq_pow_val]

/-- A coarse estimate for the three elementary factors in the already
proved quadratic special-value estimate. We use d = [E:Q], rather than
half that degree, throughout; the exponent 12*d*n still has slack. -/
private theorem quad_size (n : ℕ) (hn : 2 ≤ n) (v w : FinPlace (Ep E))
    (hv : v.q ≤ 7 ^ Module.finrank ℚ (Ep E))
    (hw : w.q ≤ 7 ^ Module.finrank ℚ (Ep E)) :
    ((n : ℝ) ^ n * 3) ^ Module.finrank ℚ (Ep E) *
      (∏ u ∈ weightPlaces (Ep E) 2, (2 * (u.q : ℝ) ^ n)) *
      (4 * ((v.q : ℝ) * w.q) ^ n) ≤
    ((n + 1 : ℕ) : ℝ) ^ (Module.finrank ℚ E * n) *
      (2 : ℝ) ^ (12 * (Module.finrank ℚ E * n)) := by
  classical
  let f := Module.finrank ℚ (Ep E)
  let d := Module.finrank ℚ E
  have hfd : f ≤ d := by
    have h := Module.finrank_mul_finrank ℚ (Ep E) E
    rw [Algebra.IsQuadraticExtension.finrank_eq_two (Ep E) E] at h
    dsimp [f, d]
    omega
  have hd : 1 ≤ d := Module.finrank_pos
  have hdn : 1 ≤ d * n := Nat.mul_pos hd (by omega)
  have hfn : f * n ≤ d * n := Nat.mul_le_mul_right n hfd
  have hn3 : (3 : ℕ) ≤ 2 ^ n := (by decide : 3 ≤ 2 ^ 2).trans
    (Nat.pow_le_pow_right (by decide) hn)
  have hfirst : ((n : ℝ) ^ n * 3) ^ f ≤
      ((n + 1 : ℕ) : ℝ) ^ (d * n) * (2 : ℝ) ^ (d * n) := by
    have h : (n ^ n * 3) ^ f ≤ (n + 1) ^ (d * n) * 2 ^ (d * n) := calc
      _ ≤ (((n + 1) ^ n) * 2 ^ n) ^ f := Nat.pow_le_pow_left
        (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_succ n) n) hn3) f
      _ = (n + 1) ^ (f * n) * 2 ^ (f * n) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm n f]
      _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hfn)
        (Nat.pow_le_pow_right (by decide) hfn)
    exact_mod_cast h
  let S := weightPlaces (Ep E) 2
  have hp : (∏ u ∈ S, u.q) ≤ 2 ^ f := quad_prod_norm_le (Ep E) 2 S fun _ hu ↦ hu
  have hmiddle : (∏ u ∈ S, (2 * (u.q : ℝ) ^ n)) ≤ (2 : ℝ) ^ (2 * (d * n)) := by
    have h : (∏ u ∈ S, 2 * u.q ^ n) ≤ 2 ^ (2 * (d * n)) := calc
      _ ≤ ∏ u ∈ S, u.q ^ (n + 1) := by
        apply Finset.prod_le_prod'
        intro u _
        rw [pow_succ, Nat.mul_comm 2 (u.q ^ n)]
        exact Nat.mul_le_mul_left _ u.one_lt_q
      _ = (∏ u ∈ S, u.q) ^ (n + 1) := Finset.prod_pow S _ _
      _ ≤ (2 ^ f) ^ (n + 1) := Nat.pow_le_pow_left hp _
      _ = 2 ^ (f * (n + 1)) := by rw [pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (calc
        f * (n + 1) ≤ d * (n + 1) := Nat.mul_le_mul_right _ hfd
        _ ≤ d * (2 * n) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * (d * n) := by ring)
    exact_mod_cast h
  have hnorm (q : ℕ) (hq : q ≤ 7 ^ f) : q ≤ 2 ^ (3 * d) := calc
    _ ≤ 7 ^ f := hq
    _ ≤ (2 ^ 3) ^ f := Nat.pow_le_pow_left (by decide) _
    _ = 2 ^ (3 * f) := by rw [pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hfd)
  have hlast : 4 * ((v.q : ℝ) * w.q) ^ n ≤ (2 : ℝ) ^ (8 * (d * n)) := by
    have h : 4 * (v.q * w.q) ^ n ≤ 2 ^ (8 * (d * n)) := calc
      _ ≤ 4 * (2 ^ (3 * d) * 2 ^ (3 * d)) ^ n := Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.mul_le_mul (hnorm v.q hv) (hnorm w.q hw)) _)
      _ = 2 ^ (2 + (3 * d + 3 * d) * n) := by
        rw [← pow_add, ← pow_mul, pow_add]
        norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (calc
        2 + (3 * d + 3 * d) * n = 2 + 6 * (d * n) := by ring
        _ ≤ 8 * (d * n) := by omega)
    exact_mod_cast h
  change _ * _ * _ ≤ ((n + 1 : ℕ) : ℝ) ^ (d * n) * 2 ^ (12 * (d * n))
  calc
    _ ≤ (((n + 1 : ℕ) : ℝ) ^ (d * n) * 2 ^ (d * n)) *
        2 ^ (2 * (d * n)) * 2 ^ (8 * (d * n)) := by
      exact mul_le_mul (mul_le_mul hfirst hmiddle (by positivity) (by positivity))
        hlast (by positivity) (by positivity)
    _ = ((n + 1 : ℕ) : ℝ) ^ (d * n) * 2 ^ (11 * (d * n)) := by
      rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add]
      rw [show d * n + (2 * (d * n) + 8 * (d * n)) = 11 * (d * n) by omega]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (by omega)) (by positivity)

private theorem quad_value (h5040 : ∃ ζ : E, IsPrimitiveRoot ζ 5040)
    (e : ℕ) (he : 1 ≤ e) (v w : FinPlace (Ep E))
    (hv : v ∉ weightPlaces (Ep E) 2) (hw : w ∉ weightPlaces (Ep E) 2)
    (hc : Nat.Coprime v.q w.q)
    (hvq : v.q ≤ 7 ^ Module.finrank ℚ (Ep E))
    (hwq : w.q ≤ 7 ^ Module.finrank ℚ (Ep E)) :
    ∃ a : ℤ, a ≠ 0 ∧ QuadraticWeightValue E e v w a ∧
      (a.natAbs : ℝ) ≤ |(discr E : ℝ)| ^ (e + 1) *
        ((e + 2 : ℕ) : ℝ) ^ (Module.finrank ℚ E * (e + 1)) *
        (2 : ℝ) ^ (12 * (Module.finrank ℚ E * (e + 1))) := by
  classical
  letI : CommGroup Gal(E/Ep E) := weightQuadCommGroup E
  letI : Fintype Gal(E/Ep E) := Fintype.ofFinite _
  obtain ⟨θ, hθ, hB⟩ := exists_smoothedStickelberger_value (Ep E) E
    Gal(E/Ep E) (MulEquiv.refl _) (Algebra.IsQuadraticExtension.finrank_eq_two (Ep E) E)
    (quad_degree E h5040) (IsCMField.complexConj E)
    (fun φ x ↦ IsCMField.complexEmbedding_complexConj E φ x)
    (weightPlaces (Ep E) 2) (quad_unramified E (exists_primitive_four E h5040))
    v w hv hw hc (e + 1) (by omega)
  let χ : Gal(E/Ep E) →* ℂˣ := quadParity E (e + 1)
  let a : ℤ := ∑ g : Gal(E/Ep E), θ.coeff g * (if g = 1 then 1 else (-1) ^ (e + 1))
  have ha : (a : ℂ) = ∑ g, (θ.coeff g : ℂ) * (χ g : ℂ) := by
    dsimp only [a]
    push_cast
    apply Finset.sum_congr rfl
    intro g _
    by_cases hg : g = 1
    · have hχ : χ g = 1 := by
        change (if g = 1 then (1 : ℂˣ) else (-1) ^ (e + 1)) = 1
        exact if_pos hg
      rw [if_pos hg, hχ] <;> simp
    · have hχ : χ g = (-1) ^ (e + 1) := by
        change (if g = 1 then (1 : ℂˣ) else (-1) ^ (e + 1)) = _
        exact if_neg hg
      rw [if_neg hg, hχ] <;> simp [Units.val_pow_eq_pow_val]
  obtain ⟨hne, hle⟩ := hB χ (quadParity_conj E (e + 1))
  have hne' : (a : ℂ) ≠ 0 := fun h ↦ hne (ha.symm.trans h)
  have ha0 : a ≠ 0 := by exact_mod_cast hne'
  have hle' := (congrArg norm ha).le.trans hle
  have hnorm : ‖(a : ℂ)‖ = (a.natAbs : ℝ) := by
    rw [Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]
  rw [hnorm] at hle'
  have hd : ((discr E).natAbs : ℝ) = |(discr E : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [hd] at hle'
  refine ⟨a, ha0, ?_, ?_⟩
  · exact ⟨θ, hθ, χ, quadParity_conj E (e + 1), ha⟩
  · apply hle'.trans
    have hb := quad_size E (e + 1) (by omega) v w hvq hwq
    rw [show e + 1 + 1 = e + 2 by omega] at hb
    calc
      _ = |(discr E : ℝ)| ^ (e + 1) *
          (((((e + 1 : ℕ) : ℝ) ^ (e + 1) * 3) ^ Module.finrank ℚ (Ep E)) *
            (∏ u ∈ weightPlaces (Ep E) 2, (2 * (u.q : ℝ) ^ (e + 1))) *
            (4 * ((v.q : ℝ) * w.q) ^ (e + 1))) := by ring
      _ ≤ |(discr E : ℝ)| ^ (e + 1) *
          (((e + 2 : ℕ) : ℝ) ^ (Module.finrank ℚ E * (e + 1)) *
            (2 : ℝ) ^ (12 * (Module.finrank ℚ E * (e + 1)))) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := by ring

/-- The fixed signed integers and the three smoothing pairs, independent of
the coefficient prime. -/
theorem weightQuadraticPiece (E : Type) [Field E] [NumberField E]
    [IsCMField E] [Algebra E Ω] (h5040 : ∃ ζ : E, IsPrimitiveRoot ζ 5040) (e : ℕ) (he : 1 ≤ e) :
    WeightQuadraticPiece E e := by
  classical
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨v3, hv3⟩ := quad_exists_place (Ep E) 3
  obtain ⟨v5, hv5⟩ := quad_exists_place (Ep E) 5
  obtain ⟨v7, hv7⟩ := quad_exists_place (Ep E) 7
  let v : Fin 3 → FinPlace (Ep E) := ![v3, v3, v5]
  let w : Fin 3 → FinPlace (Ep E) := ![v5, v7, v7]
  have hv32 := quad_place_away (Ep E) 3 2 (by decide) v3 hv3
  have hv52 := quad_place_away (Ep E) 5 2 (by decide) v5 hv5
  have hv72 := quad_place_away (Ep E) 7 2 (by decide) v7 hv7
  have h35 := quad_norm_coprime (Ep E) 3 5 (by decide) v3 v5 hv3 hv5
  have h37 := quad_norm_coprime (Ep E) 3 7 (by decide) v3 v7 hv3 hv7
  have h57 := quad_norm_coprime (Ep E) 5 7 (by decide) v5 v7 hv5 hv7
  have h3 := (quad_norm_le (Ep E) 3 v3 hv3).trans
    (Nat.pow_le_pow_left (by decide : 3 ≤ 7) _)
  have h5 := (quad_norm_le (Ep E) 5 v5 hv5).trans
    (Nat.pow_le_pow_left (by decide : 5 ≤ 7) _)
  have h7 := quad_norm_le (Ep E) 7 v7 hv7
  have hp (i : Fin 3) : v i ∉ weightPlaces (Ep E) 2 ∧ w i ∉ weightPlaces (Ep E) 2 ∧
      Nat.Coprime (v i).q (w i).q ∧
      (v i).q ≤ 7 ^ Module.finrank ℚ (Ep E) ∧ (w i).q ≤ 7 ^ Module.finrank ℚ (Ep E) := by
    fin_cases i
    · simpa [v, w] using And.intro hv32 (And.intro hv52 (And.intro h35 (And.intro h3 h5)))
    · simpa [v, w] using And.intro hv32 (And.intro hv72 (And.intro h37 (And.intro h3 h7)))
    · simpa [v, w] using And.intro hv52 (And.intro hv72 (And.intro h57 (And.intro h5 h7)))
  choose a ha using fun i ↦ quad_value E h5040 e he (v i) (w i)
    (hp i).1 (hp i).2.1 (hp i).2.2.1 (hp i).2.2.2.1 (hp i).2.2.2.2
  refine ⟨v, w, a, fun i ↦ ⟨(hp i).1, (hp i).2.1, (hp i).2.2.1,
    (ha i).1, (ha i).2.1, (ha i).2.2⟩, ?_⟩
  intro l _
  by_cases h3l : l = 3
  · subst l
    refine ⟨2, ?_, ?_⟩
    · simpa [v] using quad_place_away (Ep E) 5 3 (by decide) v5 hv5
    · simpa [w] using quad_place_away (Ep E) 7 3 (by decide) v7 hv7
  · by_cases h5l : l = 5
    · subst l
      refine ⟨1, ?_, ?_⟩
      · simpa [v] using quad_place_away (Ep E) 3 5 (by decide) v3 hv3
      · simpa [w] using quad_place_away (Ep E) 7 5 (by decide) v7 hv7
    · refine ⟨0, ?_, ?_⟩
      · simpa [v] using quad_place_away (Ep E) 3 l (Ne.symm h3l) v3 hv3
      · simpa [w] using quad_place_away (Ep E) 5 l (Ne.symm h5l) v5 hv5

end Quadratic

end RealQuadraticHecke.RelSha
