import K.Host.RelHostInstance
import K.Curve.RelInertPlaces

noncomputable section

open NumberField IntermediateField

namespace RealQuadraticHecke.KFixedField

variable {P : KParams} (X : KFixedField P)
variable {S c : ℕ} {aux : Finset ℕ} [NeZero (∏ q ∈ aux, q)]

local notation "AA" => ∏ q ∈ aux, q
local notation "nA" => P.nNew S c AA

lemma not_dvd_of_modEq_one {p m : ℕ} (hp : p.Prime) (hm : p ≡ 1 [MOD m]) : ¬ p ∣ m := by
  intro h
  have := Nat.ModEq.of_dvd h hm
  change p % p = 1 % p at this
  rw [Nat.mod_self, Nat.mod_eq_of_lt hp.one_lt] at this
  omega

lemma frob_fix_sE {p : ℕ} [Fact p.Prime] (hχ : chiK P.d p = 1) (w : FinPlace (X.Eint nA))
    (hw : (p : 𝓞 (X.Eint nA)) ∈ w.1) (hpd : ¬p ∣ P.d) (hp2 : p ≠ 2)
    (F : X.Eint nA ≃ₐ[ℚ] X.Eint nA) (hF : ∀ x : 𝓞 (X.Eint nA), F • x - x ^ p ∈ w.1) :
    F (X.sE (n := nA) : X.Eint nA) = (X.sE (n := nA) : X.Eint nA) := by
  rcases X.galQ_sE F with h | h
  · exact h
  · exfalso
    let Q := w.1.comap (algebraMap (𝓞 (QuadField P.d)) (𝓞 (X.Eint nA)))
    have hQp : Q.IsPrime := Ideal.comap_isPrime _ _
    have hpQ : (p : 𝓞 (QuadField P.d)) ∈ Q := by rw [show Q = _ from rfl, Ideal.mem_comap, map_natCast]; exact hw
    have hQ0 : Q ≠ ⊥ := by
      intro hh
      rw [hh, Ideal.mem_bot] at hpQ
      exact (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) hpQ
    let w' : FinPlace (QuadField P.d) := ⟨Q, hQp, hQ0⟩
    have hq : w'.q = p := (QuadField.q_eq_iff_legendreSym_ne_neg_one w' hpQ).2 (by rw [hχ]; decide)
    obtain ⟨f, hf, hff⟩ := w'.exists_q_eq_pow hpQ
    have hf1 : f = 1 := ((Fact.out : p.Prime).pow_eq_iff.mp (hf.symm.trans hq)).2
    have hpow := (hff 1).1 (by rw [hf1]) (QuadField.sqrtNegDInt P.d)
    rw [pow_one, ← map_pow, Ideal.Quotient.eq] at hpow
    let z : 𝓞 (X.Eint nA) := algebraMap (𝓞 (QuadField P.d)) (𝓞 (X.Eint nA)) (QuadField.sqrtNegDInt P.d)
    have hz : (z : X.Eint nA) = (X.sE (n := nA) : X.Eint nA) := by
      change ((algebraMap (𝓞 (QuadField P.d)) (𝓞 (X.Eint nA)) (QuadField.sqrtNegDInt P.d) : 𝓞 (X.Eint nA)) : X.Eint nA) = _
      rw [X.algebraMap_sqrtNegDInt]
    have hpow' : z ^ p - z ∈ w.1 := by
      change algebraMap (𝓞 (QuadField P.d)) (𝓞 (X.Eint nA)) (_ - _) ∈ w.1 at hpow
      simpa only [z, map_sub, map_pow] using hpow
    have hneg : F • z = -z := by
      apply RingOfIntegers.ext
      change F (z : X.Eint nA) = -(z : X.Eint nA)
      rw [hz, h]
    have hz2 : z ^ 2 = -(P.d : 𝓞 (X.Eint nA)) := by
      apply RingOfIntegers.ext
      change (z : X.Eint nA) ^ 2 = -(P.d : X.Eint nA)
      rw [hz, X.sE_sq]
    have hm := w.1.add_mem (hF z) hpow'
    rw [hneg, show -z - z ^ p + (z ^ p - z) = -(2 * z) by ring, neg_mem_iff] at hm
    rcases w.isPrime.mem_or_mem hm with h2 | hzmem
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).1
        ((w.natCast_mem_iff_dvd hw).1 (by exact_mod_cast h2)))
    · have hm : z ^ 2 ∈ w.1 := by rw [pow_two]; exact w.1.mul_mem_left _ hzmem
      rw [hz2, neg_mem_iff] at hm
      exact hpd ((w.natCast_mem_iff_dvd hw).1 hm)

lemma frobC_eq_one {p : ℕ} (hm : p ≡ 1 [MOD P.Ns S c AA * P.d]) :
    P.frobC S c AA p = 1 := by
  have hd : nA ∣ P.Ns S c AA * P.d := by rw [P.Ns_eq]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hq := Nat.ModEq.of_dvd ((P.q_pow_dvd_nNew S c AA).trans hd) hm
  have hr := Nat.ModEq.of_dvd ((P.rt_pow_dvd_nNew S c AA).trans hd) hm
  have ha := Nat.ModEq.of_dvd ((P.A_dvd_nNew S c AA).trans hd) hm
  have eqQ : (p : ZMod (P.q ^ S)) = 1 := by exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).2 hq
  have eqR : (p : ZMod (P.rt ^ c)) = 1 := by exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).2 hr
  have eqA : (p : ZMod AA) = 1 := by exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).2 ha
  simp only [KParams.frobC, eqQ, eqR, eqA, isUnit_one, dif_pos]
  apply Prod.ext
  · apply Prod.ext <;> apply Units.ext <;> exact IsUnit.unit_spec _
  · apply Units.ext; exact IsUnit.unit_spec _

lemma host_splitCompatible (hA : P.AuxAdmissible aux) : (X.host (S := S) (c := c) hA).SplitCompatible := by
  classical
  intro p hp hfr hm
  letI : Fact p.Prime := ⟨hp⟩
  let H := X.host (S := S) (c := c) hA
  have hnd := not_dvd_of_modEq_one hp hm
  have hnpr : ¬p ∣ P.Npr * P.d := fun h ↦ hnd (h.trans (by rw [P.Ns_eq]; exact Nat.mul_dvd_mul_right (dvd_mul_right _ _) _))
  have hnn : ¬p ∣ nA := fun h ↦ hnd (h.trans (by rw [P.Ns_eq]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _))
  have hpd : ¬p ∣ P.d := fun h ↦ hnpr (dvd_mul_of_dvd_right h _)
  have hp2 : p ≠ 2 := fun h ↦ hnpr (h ▸ dvd_mul_of_dvd_left ((by norm_num : 2 ∣ 5040).trans P.dvd_5040) _)
  have hχ := chiK_eq_one_of_modEq_one hm
  have hdata (w : FinPlace (X.Eint nA)) (hw : (p : 𝓞 (X.Eint nA)) ∈ w.1) :
      w.q = p ∧ ∀ g : X.Eint nA ≃ₐ[ℚ] X.Eint nA, (∀ x : 𝓞 (X.Eint nA), x ∈ w.1 → g • x ∈ w.1) → g = 1 := by
    letI : w.1.IsMaximal := w.isMaximal
    letI : w.1.IsPrime := w.isPrime
    letI : Algebra.IsUnramifiedAt ℤ w.1 := @KFixedField.isUnramifiedAt P X nA _ (P.coprime_nNew hA) p hp hnn hnpr w.1 w.isPrime hw
    obtain ⟨F, hF, -⟩ := ClassField.exists_isFrobAt_rat w.1 hp hw
    have hs := X.frob_fix_sE hχ w hw hpd hp2 F hF
    have hs' : F (algebraMap (QuadField P.d) (X.Eint nA) (QuadField.sqrtNegD P.d)) =
        algebraMap (QuadField P.d) (X.Eint nA) (QuadField.sqrtNegD P.d) := by
      rw [← X.sE_eq]; exact hs
    let g := Host.toGalK F hs'
    obtain ⟨τ, hτ⟩ := X.resM_frob S c aux hp hnn (fun h ↦ hnpr (dvd_mul_of_dvd_left h _)) w hw F hF
    have hG : X.galEquiv hA g = 1 := by
      rw [X.galEquiv_apply, Host.toGalK_restrictScalars, hτ, hfr, frobC_eq_one hm]
      simp
    have hg : g = 1 := (X.galEquiv hA).injective (by simpa only [map_one] using hG)
    have hF1 : F = 1 := by
      calc
        F = g.restrictScalars ℚ := (Host.toGalK_restrictScalars F hs').symm
        _ = 1 := by rw [hg]; rfl
    have hc := Host.card_quotient_eq w hw hF
    rw [hF1, orderOf_one, pow_one] at hc
    have hq : w.q = p := by simpa only [FinPlace.q, Ideal.absNorm_apply, Submodule.cardQuot_apply] using hc
    exact ⟨hq, fun g hg ↦ Host.eq_one_of_stab w hw hq g hg⟩
  have hdata' (w : FinPlace H.E) (hw : (p : 𝓞 H.E) ∈ w.1) :
      w.q = p ∧ ∀ g : H.E ≃ₐ[ℚ] H.E, (∀ x : 𝓞 H.E, x ∈ w.1 → g • x ∈ w.1) → g = 1 := hdata w hw
  refine ⟨fun w hw ↦ (hdata' w hw).1, ?_, ?_⟩
  · intro v w hw hv
    have hg : (H.galOfPlace v).restrictScalars ℚ = 1 := (hdata' w hw).2 _ (fun x hx ↦ by
      change H.galOfPlaceInt v x ∈ w.1
      rw [← H.mem_smul, hv]; exact hx)
    apply H.galOfPlace.injective
    rw [map_one]
    exact AlgEquiv.restrictScalars_injective ℚ (by rw [hg]; rfl)
  · intro v w hw hv
    have hg : (H.galOfPlace v).restrictScalars ℚ * H.conjQ = 1 := (hdata' w hw).2 _ (fun x hx ↦ by
      rw [mul_smul, H.conjQ_smul]
      change H.galOfPlaceInt v (star x) ∈ w.1
      rw [← H.mem_smul, hv, mem_star_place, star_star]
      exact hx)
    have hs := congrArg (fun f : H.E ≃ₐ[ℚ] H.E ↦ f (H.sqrtNegDInE : H.E)) hg
    have hstar : H.conjQ (H.sqrtNegDInE : H.E) = -(H.sqrtNegDInE : H.E) := by
      show star (H.sqrtNegDInE : H.E) = _
      rw [← coe_star_ringOfIntegers, H.star_sqrtNegDInE]
      rfl
    have hfix : (H.galOfPlace v).restrictScalars ℚ (H.sqrtNegDInE : H.E) = H.sqrtNegDInE := by
      show H.galOfPlace v (H.sqrtNegDInE : H.E) = _
      rw [H.sqrtNegDInE_coe, AlgEquiv.commutes]
    simp only [AlgEquiv.mul_apply, hstar, map_neg, hfix, AlgEquiv.one_apply] at hs
    have h2 : (2 : H.E) * (H.sqrtNegDInE : H.E) = 0 := by linear_combination -hs
    exact H.sqrtNegDInE_ne_zero ((mul_eq_zero.1 h2).resolve_left two_ne_zero)

end RealQuadraticHecke.KFixedField
