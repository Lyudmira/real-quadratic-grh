import K.Host.RelConductor

/-!
# The half selector `c_N` (readable §5.6)

`c_N = (1 + t √-d)/2 = (1 − t)/2 + t c₀` for an integer `t ≡ 1 mod N₀` with `A ∣ d t² + 1`
(Chinese remainder theorem; `−d` is a square modulo every auxiliary prime `q_i ≡ 1 mod 4d`):
`c_N + c̄_N = 1` and `c_N c̄_N = (1 + d t²)/4`, divisible by every prime of `N₀ A`.
-/

noncomputable section

open NumberField

namespace RealQuadraticHecke

namespace Host

lemma dvd_d_mul_sq_add_one_of_dvd_sub {a x t : ℤ} (d : ℤ) (h1 : a ∣ d * x ^ 2 + 1)
    (h2 : a ∣ t - x) : a ∣ d * t ^ 2 + 1 := by
  have : d * t ^ 2 + 1 = (d * x ^ 2 + 1) + d * (t + x) * (t - x) := by ring
  rw [this]
  exact dvd_add h1 (dvd_mul_of_dvd_right h2 _)

/-- Chinese remainder theorem for two coprime integers. -/
lemma exists_crt {a b : ℤ} (h : IsCoprime a b) (x y : ℤ) : ∃ t, a ∣ t - x ∧ b ∣ t - y := by
  obtain ⟨u, v, huv⟩ := h
  refine ⟨x * v * b + y * u * a, ⟨(y - x) * u, ?_⟩, ⟨(x - y) * v, ?_⟩⟩
  · linear_combination x * huv
  · linear_combination y * huv

/-- `−d` is a square modulo a prime `q ≡ 1 mod 4`, `q ≡ 1 mod d`: some `s` has
`q ∣ d s² + 1`. -/
lemma exists_dvd_d_mul_sq_add_one {d q : ℕ} (hd : d.Prime) (hd2 : d ≠ 2) (hq : q.Prime)
    (h4 : q % 4 = 1) (hqd : q ≡ 1 [MOD d]) : ∃ s : ℤ, (q : ℤ) ∣ d * s ^ 2 + 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have : Fact d.Prime := ⟨hd⟩
  have hq2 : q ≠ 2 := by omega
  have hqd' : q % d = 1 := by
    rw [hqd]; exact Nat.one_mod_eq_one.2 hd.one_lt.ne'
  have hdq : ¬ q ∣ d := by
    intro h
    have h1 := (Nat.prime_dvd_prime_iff_eq hq hd).1 h
    rw [h1, Nat.mod_self] at hqd'
    exact zero_ne_one hqd'
  have hd0 : (d : ZMod q) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]; exact hdq
  have hleg : legendreSym q (-(d : ℤ)) = 1 := by
    rw [neg_eq_neg_one_mul, legendreSym.mul, legendreSym.at_neg_one hq2,
      ZMod.χ₄_nat_one_mod_four h4, one_mul,
      ← legendreSym.quadratic_reciprocity_one_mod_four h4 hd2, legendreSym.mod d (q : ℤ)]
    have : (q : ℤ) % d = 1 := by exact_mod_cast hqd'
    rw [this, legendreSym.at_one]
  have hne : ((-(d : ℤ) : ℤ) : ZMod q) ≠ 0 := by
    rw [Int.cast_neg, Int.cast_natCast, neg_ne_zero]; exact hd0
  obtain ⟨x, hx⟩ := (legendreSym.eq_one_iff q hne).1 hleg
  rw [Int.cast_neg, Int.cast_natCast] at hx
  refine ⟨((x * (d : ZMod q)⁻¹ : ZMod q).val : ℤ), ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val]
  have : (d : ZMod q) * (x * (d : ZMod q)⁻¹) ^ 2 = x * x * (d : ZMod q)⁻¹ := by
    field_simp
  rw [this, ← hx, neg_mul, mul_inv_cancel₀ hd0]
  ring

lemma eight_dvd_sq_sub_one {t : ℤ} (ht : Odd t) : 8 ∣ t ^ 2 - 1 := by
  obtain ⟨k, rfl⟩ := ht
  obtain ⟨m, hm⟩ := Int.even_mul_succ_self k
  refine ⟨m, ?_⟩
  linear_combination 4 * hm

end Host

namespace KParams

variable (P : KParams)

/-- Every admissible auxiliary prime is `1 mod 4` and `1 mod d`. -/
lemma AuxAdmissible.mod_four {aux : Finset ℕ} (h : P.AuxAdmissible aux) {q : ℕ} (hq : q ∈ aux) :
    q % 4 = 1 ∧ q ≡ 1 [MOD P.d] := by
  have h4 : 4 ∣ P.N₀ * P.d := ((by norm_num : 4 ∣ 18480).trans P.dvd_N₀).mul_right _
  have hm := (h q hq).2
  exact ⟨hm.of_dvd h4, hm.of_dvd (dvd_mul_left _ _)⟩

/-- Some `s` has `A ∣ d s² + 1`. -/
lemma exists_dvd_aux (aux : Finset ℕ) (h : P.AuxAdmissible aux) :
    ∃ s : ℤ, ((∏ q ∈ aux, q : ℕ) : ℤ) ∣ P.d * s ^ 2 + 1 := by
  classical
  induction aux using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert q s hqs ih =>
    have hs : P.AuxAdmissible s := fun x hx ↦ h x (Finset.mem_insert_of_mem hx)
    obtain ⟨t₁, ht₁⟩ := ih hs
    have hq := h q (Finset.mem_insert_self q s)
    obtain ⟨h4, hqd⟩ := AuxAdmissible.mod_four P h (Finset.mem_insert_self q s)
    obtain ⟨t₂, ht₂⟩ := Host.exists_dvd_d_mul_sq_add_one P.d_prime
      (by have := P.d_mod_eight; omega) hq.1 h4 hqd
    have hcop : IsCoprime (q : ℤ) ((∏ x ∈ s, x : ℕ) : ℤ) := by
      rw [Nat.isCoprime_iff_coprime]
      exact Nat.Coprime.prod_right fun x hx ↦ (Nat.coprime_primes hq.1 (hs x hx).1).2
        (fun e ↦ hqs (e ▸ hx))
    obtain ⟨t, h1, h2⟩ := Host.exists_crt hcop t₂ t₁
    refine ⟨t, ?_⟩
    rw [Finset.prod_insert hqs, Nat.cast_mul]
    exact hcop.mul_dvd (Host.dvd_d_mul_sq_add_one_of_dvd_sub _ ht₂ h1)
      (Host.dvd_d_mul_sq_add_one_of_dvd_sub _ ht₁ h2)

/-- **The half selector** (readable §5.6): some `c_N ∈ 𝓞_K` with `c_N + c̄_N = 1` and
`c_N c̄_N` a natural number divisible by every prime of `N₀ A`, at most `d (N₀ A)²` (readable §5.6:
`|t_N| ≤ 2 rad(N)`), and `c_N ≡ c₀ = (1 + √-d)/2` modulo every prime of `N₀` (the old residues are
retained: the selected half above an old prime is the fixed one). -/
theorem exists_cN (aux : Finset ℕ) (h : P.AuxAdmissible aux) :
    ∃ cN : 𝓞 (QuadField P.d), cN + star cN = 1 ∧ ∃ n : ℕ, cN * star cN = n ∧
      (∀ p : ℕ, p.Prime → p ∣ P.N₀ * ∏ q ∈ aux, q → p ∣ n) ∧
      n ≤ P.d * (P.N₀ * ∏ q ∈ aux, q) ^ 2 ∧
      ∀ p : ℕ, p.Prime → p ∣ P.N₀ → ∃ y : 𝓞 (QuadField P.d), cN - QuadField.c₀ P.d = p * y := by
  obtain ⟨s, hs⟩ := P.exists_dvd_aux aux h
  have hcop : IsCoprime (P.N₀ : ℤ) ((∏ q ∈ aux, q : ℕ) : ℤ) := by
    rw [Nat.isCoprime_iff_coprime]
    exact (Nat.Coprime.coprime_dvd_right (dvd_mul_right _ _) h.coprime).symm
  obtain ⟨t₀, h1₀, h2₀⟩ := Host.exists_crt hcop 1 s
  set Mm : ℤ := (P.N₀ : ℤ) * ((∏ q ∈ aux, q : ℕ) : ℤ) with hMm
  have hMm0 : 0 < Mm := by
    have := P.N₀_pos
    have := h.prod_pos
    positivity
  set t : ℤ := t₀ % Mm with htdef
  have hdiv : Mm ∣ t - t₀ := by
    rw [htdef, Int.emod_def]; exact ⟨-(t₀ / Mm), by ring⟩
  have h1 : (P.N₀ : ℤ) ∣ t - 1 := by
    have : t - 1 = (t - t₀) + (t₀ - 1) := by ring
    rw [this]; exact dvd_add ((dvd_mul_right _ _).trans hdiv) h1₀
  have h2 : ((∏ q ∈ aux, q : ℕ) : ℤ) ∣ t - s := by
    have : t - s = (t - t₀) + (t₀ - s) := by ring
    rw [this]; exact dvd_add ((dvd_mul_left _ _).trans hdiv) h2₀
  have ht0 : 0 ≤ t := Int.emod_nonneg _ hMm0.ne'
  have htM : t < Mm := Int.emod_lt_of_pos _ hMm0
  have hA : ((∏ q ∈ aux, q : ℕ) : ℤ) ∣ P.d * t ^ 2 + 1 :=
    Host.dvd_d_mul_sq_add_one_of_dvd_sub _ hs h2
  have h2N : (2 : ℤ) ∣ P.N₀ := by
    exact_mod_cast ((by norm_num : 2 ∣ 18480).trans P.dvd_N₀)
  have hodd : Odd t := by
    obtain ⟨k, hk⟩ := h2N.trans h1
    exact ⟨k, by linarith⟩
  obtain ⟨a, ha⟩ : ∃ a : ℤ, 1 - t = 2 * a := by
    obtain ⟨k, hk⟩ := hodd; exact ⟨-k, by linarith⟩
  have h4d : 4 ∣ P.d + 1 := by
    have := P.d_mod_eight; omega
  set e : ℕ := (P.d + 1) / 4 with he
  have he4 : ((P.d : ℤ) + 1) = 4 * e := by
    have := Nat.div_mul_cancel h4d
    rw [← he] at this
    have : ((P.d + 1 : ℕ) : ℤ) = ((e * 4 : ℕ) : ℤ) := by rw [this]
    push_cast at this; linarith
  set m : ℤ := a ^ 2 + a * t + t ^ 2 * e with hm
  have h4m : 4 * m = P.d * t ^ 2 + 1 := by
    rw [hm]
    have : (4 : ℤ) * a ^ 2 + 4 * a * t = 1 - t ^ 2 := by
      have : 2 * a = 1 - t := ha.symm
      nlinarith [this]
    linear_combination this - t ^ 2 * he4
  have hm0 : 0 ≤ m := by nlinarith [sq_nonneg t, (Nat.cast_nonneg P.d : (0 : ℤ) ≤ P.d)]
  let cN : 𝓞 (QuadField P.d) := (a : 𝓞 (QuadField P.d)) + (t : 𝓞 (QuadField P.d)) * QuadField.c₀ P.d
  have hstar : star cN = (a : 𝓞 (QuadField P.d)) + t * (1 - QuadField.c₀ P.d) := by
    simp only [cN, star_add, star_mul', star_intCast, QuadField.star_c₀]
  refine ⟨cN, ?_, m.toNat, ?_, ?_, ?_, ?_⟩
  · rw [hstar]
    have : (2 * a : 𝓞 (QuadField P.d)) = 1 - t := by exact_mod_cast ha.symm
    simp only [cN]
    linear_combination this
  · rw [hstar]
    have hc := QuadField.c₀_mul_one_sub P.d
    have hcast : ((m.toNat : ℕ) : 𝓞 (QuadField P.d)) = (m : 𝓞 (QuadField P.d)) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hm0]
    rw [hcast, hm]
    simp only [cN]
    push_cast
    rw [← he] at hc
    linear_combination (t : 𝓞 (QuadField P.d)) ^ 2 * hc
  · intro p hp hpd
    have hpm : (p : ℤ) ∣ m := by
      rcases (Nat.Prime.dvd_mul hp).1 hpd with hN | hAp
      · by_cases hp2 : p = 2
        · subst hp2
          -- `8 ∣ 1 + d t²`
          have h8 : (8 : ℤ) ∣ P.d * t ^ 2 + 1 := by
            have hd8 : (8 : ℤ) ∣ (P.d : ℤ) + 1 := by
              have := P.d_mod_eight
              exact_mod_cast (show 8 ∣ P.d + 1 by omega)
            have := Host.eight_dvd_sq_sub_one hodd
            have : P.d * t ^ 2 + 1 = ((P.d : ℤ) + 1) * t ^ 2 - (t ^ 2 - 1) := by ring
            rw [this]
            exact dvd_sub (dvd_mul_of_dvd_left hd8 _) (Host.eight_dvd_sq_sub_one hodd)
          rw [← h4m] at h8
          obtain ⟨k, hk⟩ := h8
          exact ⟨k, by push_cast; linarith⟩
        · have hpd1 : (p : ℤ) ∣ P.d * t ^ 2 + 1 := by
            have hpN : (p : ℤ) ∣ P.N₀ := Int.natCast_dvd_natCast.2 hN
            have hp1 : (p : ℤ) ∣ (P.d : ℤ) + 1 := by
              exact_mod_cast P.dvd_d_add_one_of_dvd hp hN
            have : P.d * t ^ 2 + 1 = ((P.d : ℤ) + 1) * t ^ 2 - (t - 1) * (t + 1) := by ring
            rw [this]
            exact dvd_sub (dvd_mul_of_dvd_left hp1 _) (dvd_mul_of_dvd_left (hpN.trans h1) _)
          rw [← h4m] at hpd1
          have hpp := Nat.prime_iff_prime_int.1 hp
          rcases hpp.dvd_or_dvd hpd1 with h4 | h4
          · exfalso
            have : p ∣ 4 := by exact_mod_cast h4
            have : p ∣ 2 ^ 2 := by norm_num; exact this
            exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow this))
          · exact h4
      · have hpd1 : (p : ℤ) ∣ P.d * t ^ 2 + 1 := (Int.natCast_dvd_natCast.2 hAp).trans hA
        rw [← h4m] at hpd1
        have hpp := Nat.prime_iff_prime_int.1 hp
        rcases hpp.dvd_or_dvd hpd1 with h4 | h4
        · exfalso
          -- the auxiliary primes are odd
          obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finset_prod_iff hp.prime _).1 hAp
          have hqq := (h q hq).1
          have hpq' := (Nat.prime_dvd_prime_iff_eq hp hqq).1 hpq
          have h4' := (AuxAdmissible.mod_four P h hq).1
          have : p ∣ 4 := by exact_mod_cast h4
          have : p ∣ 2 ^ 2 := by norm_num; exact this
          have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow this)
          omega
        · exact h4
    have : (p : ℤ) ∣ ((m.toNat : ℕ) : ℤ) := by rw [Int.toNat_of_nonneg hm0]; exact hpm
    exact Int.natCast_dvd_natCast.1 this
  · -- the size: `4 m = d t² + 1 ≤ 4 d (N₀ A)²`
    have hd1 : (1 : ℤ) ≤ P.d := by exact_mod_cast P.d_prime.one_le
    have hM1 : (1 : ℤ) ≤ Mm := hMm0
    have hmle : m ≤ P.d * Mm ^ 2 := by
      have ht2 : t ^ 2 ≤ Mm ^ 2 := pow_le_pow_left₀ ht0 htM.le 2
      have : (P.d : ℤ) * t ^ 2 ≤ P.d * Mm ^ 2 := mul_le_mul_of_nonneg_left ht2 (by positivity)
      nlinarith
    have hcast : ((P.d * (P.N₀ * ∏ q ∈ aux, q) ^ 2 : ℕ) : ℤ) = P.d * Mm ^ 2 := by
      rw [hMm]; push_cast; ring
    have : ((m.toNat : ℕ) : ℤ) ≤ ((P.d * (P.N₀ * ∏ q ∈ aux, q) ^ 2 : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hm0, hcast]; exact hmle
    exact_mod_cast this
  · -- `c_N − c₀ = a + (t − 1) c₀` with `N₀/2 ∣ a`, `N₀ ∣ t − 1`
    intro p hp hpN
    obtain ⟨k, hk⟩ := h1
    have h4 : (4 : ℤ) ∣ P.N₀ := by exact_mod_cast (by norm_num : 4 ∣ 18480).trans P.dvd_N₀
    obtain ⟨n₂, hn₂⟩ : ∃ n₂ : ℤ, (P.N₀ : ℤ) = 2 * n₂ := by
      obtain ⟨j, hj⟩ := h4; exact ⟨2 * j, by rw [hj]; ring⟩
    have hpn₂ : (p : ℤ) ∣ n₂ := by
      have hpN' : (p : ℤ) ∣ 2 * n₂ := by rw [← hn₂]; exact_mod_cast hpN
      by_cases hp2 : p = 2
      · subst hp2
        obtain ⟨j, hj⟩ := h4
        exact ⟨j, by push_cast; linarith⟩
      · have hpp := Nat.prime_iff_prime_int.1 hp
        rcases hpp.dvd_or_dvd hpN' with h2' | h2'
        · exfalso
          have : p ∣ 2 := by exact_mod_cast h2'
          exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
        · exact h2'
    obtain ⟨j, hj⟩ := hpn₂
    have hak : a = -(p * j * k) := by
      have : 2 * a = 2 * (-(n₂ * k)) := by linear_combination -ha - hk - k * hn₂
      rw [mul_left_cancel₀ two_ne_zero this, hj]
    have htk : t = 1 + p * (j * 2 * k) := by linear_combination hk + k * hn₂ + 2 * k * hj
    refine ⟨((-(j * k) : ℤ) : 𝓞 (QuadField P.d)) + ((j * 2 * k : ℤ) : 𝓞 (QuadField P.d)) *
      QuadField.c₀ P.d, ?_⟩
    simp only [cN]
    rw [hak, htk]; push_cast; ring

end KParams

end RealQuadraticHecke
