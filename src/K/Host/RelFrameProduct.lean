import K.Host.RelFrameCycloBound

/-! Transfer of fixed half-codifferent vectors to the varying host, and
membership of their products with the cyclotomic vectors. -/

noncomputable section
open NumberField IntermediateField Finset

namespace RealQuadraticHecke.KFixedField

variable {P : KParams} (X : KFixedField P)
variable {S c : ℕ} {aux : Finset ℕ} [NeZero (∏ q ∈ aux, q)]
variable (hA : P.AuxAdmissible aux)

local notation "AA" => ∏ q ∈ aux, q
local notation "nA" => P.nNew S c AA
local notation "H" => X.host (S := S) (c := c) hA

def fixedVector (x : X.L) : (H).E := inclusion (X.L_le nA) x

def oldSelector : 𝓞 (H).E := Host.intIncl (X.L_le nA) (Host.intIncl X.K_le (QuadField.c₀ P.d))

lemma oldSelector_eq : X.oldSelector (S := S) (c := c) hA =
    algebraMap (𝓞 (QuadField P.d)) (𝓞 (H).E) (QuadField.c₀ P.d) := rfl

lemma fixedVector_integral {x : X.L} (hx : IsIntegral ℤ x) :
    IsIntegral ℤ (X.fixedVector (S := S) (c := c) hA x) := by
  exact IsIntegral.map_of_comp_eq (RingHom.id ℤ) (inclusion (X.L_le nA)).toRingHom (by ext; simp) hx

/-- A prime divisor of a nonzero rational integer in a prime ideal can be chosen
to lie in the same prime ideal. -/
private lemma exists_prime_factor_mem {E : Type} [Field E] [NumberField E]
    (w : FinPlace E) {m : ℕ} (hm : m ≠ 0) (hw : (m : 𝓞 E) ∈ w.1) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ (p : 𝓞 E) ∈ w.1 := by
  have h : (∏ p ∈ m.primeFactors, (p : 𝓞 E) ^ m.factorization p) ∈ w.1 := by
    simpa only [Nat.cast_prod, Nat.cast_pow] using (show ((∏ p ∈ m.primeFactors, p ^ m.factorization p : ℕ) : 𝓞 E) ∈ w.1 from by rw [← Nat.prod_primeFactors_pow_factorization hm]; exact hw)
  obtain ⟨p, hp, hpw⟩ := (w.isPrime.prod_mem_iff).1 h
  exact ⟨p, Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp,
    w.isPrime.mem_of_pow_mem _ hpw⟩

/-- On an old prime, the old and new selectors select the same half. -/
lemma oldSelector_notMem_of_M₀_mem (w : FinPlace (H).E)
    (hM : (X.M₀ : 𝓞 (H).E) ∈ w.1) (hc : (H).cNInE ∉ w.1) :
    X.oldSelector hA ∉ w.1 := by
  obtain ⟨p, hp, hpM, hpw⟩ := exists_prime_factor_mem w X.M₀_pos.ne' hM
  obtain ⟨a, _, _, _, hres⟩ := X.host_selector_spec (S := S) (c := c) hA
  obtain ⟨y, hy⟩ := hres p hp ((X.M₀_prime p hp hpM).trans P.Npr_dvd_N₀)
  have hy' := congrArg (algebraMap (𝓞 (QuadField P.d)) (𝓞 (H).E)) hy
  rw [map_sub, map_mul, map_natCast] at hy'
  change (H).cNInE - _ = _ at hy'
  rw [← X.oldSelector_eq hA] at hy'
  intro h
  apply hc
  have hdiff : (H).cNInE - X.oldSelector hA ∈ w.1 := by
    rw [hy']; exact w.1.mul_mem_right _ hpw
  simpa using w.1.add_mem hdiff h

/-- For a fixed vector satisfying the two fixed integrality tests, a denominator
can be cleared outside any unselected place of the varying host. -/
lemma fixedVector_clear {x : X.L} {k : ℕ}
    (hx : IsIntegral ℤ ((X.γ₀ : X.L) * x))
    (hx' : IsIntegral ℤ (inclusion X.K_le (QuadField.c₀ P.d : QuadField P.d) ^ k * x))
    (w : FinPlace (H).E) (hc : (H).cNInE ∉ w.1) :
    ∃ b : 𝓞 (H).E, b ∉ w.1 ∧ IsIntegral ℤ ((b : (H).E) * X.fixedVector hA x) := by
  by_cases hM : (X.M₀ : 𝓞 (H).E) ∈ w.1
  · refine ⟨X.oldSelector hA ^ k, fun h ↦ X.oldSelector_notMem_of_M₀_mem hA w hM hc
      (w.isPrime.mem_of_pow_mem _ h), ?_⟩
    have h := X.fixedVector_integral (S := S) (c := c) hA hx'
    change IsIntegral ℤ (((X.oldSelector hA : 𝓞 (H).E) : (H).E) ^ k * X.fixedVector hA x)
    change IsIntegral ℤ (X.fixedVector hA (inclusion X.K_le (QuadField.c₀ P.d : QuadField P.d)) ^ k * X.fixedVector hA x)
    let f : X.L →+* (H).E := (inclusion (X.L_le nA)).toRingHom
    change IsIntegral ℤ (f (inclusion X.K_le (QuadField.c₀ P.d : QuadField P.d)) ^ k * f x)
    change IsIntegral ℤ (f (inclusion X.K_le (QuadField.c₀ P.d : QuadField P.d) ^ k * x)) at h
    rw [map_mul, map_pow] at h
    exact h
  · obtain ⟨b, hb⟩ := X.γ₀_dvd_M₀
    have hbint : IsIntegral ℤ (b : X.L) := b.2
    have h := hbint.mul hx
    have h' : IsIntegral ℤ ((X.M₀ : X.L) * x) := by
      have hb' := congrArg (fun a : 𝓞 X.L ↦ (a : X.L)) hb
      push_cast at hb'
      rw [hb', mul_comm (X.γ₀ : X.L), mul_assoc]; exact h
    refine ⟨X.M₀, hM, ?_⟩
    change IsIntegral ℤ ((X.M₀ : (H).E) * X.fixedVector hA x)
    have h := X.fixedVector_integral (S := S) (c := c) hA h'
    let f : X.L →+* (H).E := (inclusion (X.L_le nA)).toRingHom
    change IsIntegral ℤ (f ((X.M₀ : X.L) * x)) at h
    rw [map_mul, map_natCast] at h
    exact h

/-- A fixed and a cyclotomic vector multiply into the host half lattice. -/
lemma product_mem {x : X.L} {k : ℕ} {y : (H).E}
    (hx : IsIntegral ℤ ((X.γ₀ : X.L) * x))
    (hx' : IsIntegral ℤ (inclusion X.K_le (QuadField.c₀ P.d : QuadField P.d) ^ k * x))
    (hy : IsIntegral ℤ (((X.cycloDelta (S := S) (c := c) hA : 𝓞 (H).E) : (H).E) * y))
    (hy' : IsIntegral ℤ (((H).cNInE : (H).E) ^ nA * y)) :
    finiteImage (E := (H).E) id (X.fixedVector hA x * y) ∈ Ô (H).E := by
  apply (H).mem_Ô_of
  · have hxE := X.fixedVector_integral (S := S) (c := c) hA hx
    let u : 𝓞 (H).E := X.uE (n := nA)
    have hu : IsIntegral ℤ (u : (H).E) := u.2
    have hh := hu.mul (hxE.mul hy)
    let g : 𝓞 (H).E := X.γE (n := nA)
    change IsIntegral ℤ ((g : (H).E) * (X.fixedVector hA x * y))
    let d : 𝓞 (H).E := X.cycloDelta hA
    let t : 𝓞 (H).E := X.γ₀E (n := nA)
    have hg : g = u * d * t := rfl
    rw [hg]
    push_cast
    let f : X.L →+* (H).E := (inclusion (X.L_le nA)).toRingHom
    have ht : (t : (H).E) = f (X.γ₀ : X.L) := rfl
    change IsIntegral ℤ ((u : (H).E) * (d : (H).E) * f (X.γ₀ : X.L) * (f x * y))
    change IsIntegral ℤ ((u : (H).E) * (f ((X.γ₀ : X.L) * x) * ((d : (H).E) * y))) at hh
    rw [map_mul] at hh
    convert hh using 1 <;> ring
  · intro w hc
    obtain ⟨b, hb, hint⟩ := X.fixedVector_clear hA hx hx' w hc
    refine ⟨b * (H).cNInE ^ nA, fun h ↦ (w.isPrime.mem_or_mem h).elim hb
      (fun h' ↦ hc (w.isPrime.mem_of_pow_mem _ h')), ?_⟩
    push_cast
    convert hint.mul hy' using 1 <;> ring

end RealQuadraticHecke.KFixedField
