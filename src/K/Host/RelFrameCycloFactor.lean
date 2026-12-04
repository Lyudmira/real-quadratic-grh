import K.Host.RelFrameCycloCoeff

/-! The factor identity (10.2), for the actual chosen different generator. -/

noncomputable section

open Finset NumberField IntermediateField

namespace RealQuadraticHecke.Host

/-- Product of the other rational primes of the conductor. -/
def framePrimeM (n : ℕ) (l : n.primeFactors) : ℕ := ∏ p ∈ n.primeFactors.erase l, p

lemma framePrimeM_le {n : ℕ} (hn : n ≠ 0) (l : n.primeFactors) :
    framePrimeM n l ≤ n := by
  apply Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
  exact (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)).trans
    (Nat.prod_primeFactors_dvd n)

lemma dvd_framePrimeM_iff {n : ℕ} (l p : n.primeFactors) :
    (p : ℕ) ∣ framePrimeM n l ↔ p ≠ l := by
  classical
  have hp := Nat.prime_of_mem_primeFactors p.property
  unfold framePrimeM
  constructor
  · intro h he
    subst p
    obtain ⟨q, hq, hlq⟩ := (Prime.dvd_finset_prod_iff hp.prime _).1 h
    exact (Finset.mem_erase.1 hq).1 ((Nat.prime_dvd_prime_iff_eq hp
      (Nat.prime_of_mem_primeFactors (Finset.mem_erase.1 hq).2)).1 hlq).symm
  · intro h
    exact Finset.dvd_prod_of_mem (fun q : ℕ ↦ q) (Finset.mem_erase.2 ⟨
      fun e ↦ h (Subtype.ext e), p.property⟩)

/-- In a domain, the product expression for the different gives the required
factorization by cancellation, without changing the chosen generator. -/
lemma exists_framePrimeV {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    {n : ℕ} (hn : n ≠ 0) (ζ δ : R) (hζ : IsPrimitiveRoot ζ n)
    (hδ : δ * ∏ p ∈ n.primeFactors, (1 - ζ ^ (n / p)) = n)
    (l : n.primeFactors) : ∃ V : R, V ∣ (framePrimeM n l : R) ∧
      δ * (ζ ^ (n / l.val) - 1) * (framePrimeM n l : R) = (n : R) * V := by
  classical
  let B := ∏ p ∈ n.primeFactors.erase l, (1 - ζ ^ (n / p))
  have hdvd : B ∣ (framePrimeM n l : R) := by
    rw [framePrimeM, Nat.cast_prod]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hp' := (Finset.mem_erase.1 hp).2
    have hpp := Nat.prime_of_mem_primeFactors hp'
    have hprim : IsPrimitiveRoot (ζ ^ (n / p)) p :=
      hζ.pow (Nat.pos_of_ne_zero hn) (Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp')).symm
    exact (neg_dvd.1 (by simpa only [neg_sub] using hprim.sub_one_dvd_natCast hpp.one_lt) :
      1 - ζ ^ (n / p) ∣ (p : R))
  obtain ⟨v, hv⟩ := hdvd
  have hfac : δ * (1 - ζ ^ (n / l.val)) * B = n := by
    rw [mul_assoc, mul_comm (1 - ζ ^ (n / l.val)) B]
    rw [show B * (1 - ζ ^ (n / l.val)) = ∏ p ∈ n.primeFactors, (1 - ζ ^ (n / p)) from
      Finset.prod_erase_mul _ _ l.property]
    exact hδ
  refine ⟨-v, ⟨-B, ?_⟩, ?_⟩
  · rw [hv]; ring
  · rw [hv, show ζ ^ (n / l.val) - 1 = -(1 - ζ ^ (n / l.val)) by ring]
    linear_combination -v * hfac

end RealQuadraticHecke.Host
