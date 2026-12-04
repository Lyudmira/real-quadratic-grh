import K.Host.RelHostFrob
import K.PrimeWindow.FixedFieldWindows

/-! Frobenius inputs for the fixed quotient of the relative host. -/

noncomputable section

open NumberField Filter

namespace RealQuadraticHecke.Host

/-- Complete splitting makes the chosen arithmetic Frobenius trivial. -/
lemma frobRat_eq_one_of_splits (M : Type*) [Field M] [NumberField M] [IsGalois ℚ M]
    {p : ℕ} (hp : p.Prime) (hs : PrimeWindow.SplitsCompletely M p) :
    ClassField.frobRat M p = 1 := by
  classical
  obtain ⟨Q, hQ, hpQ, hfr⟩ := ClassField.frobRat_spec M hp
  letI : Q.IsMaximal := hQ
  obtain ⟨hu, hn⟩ := hs Q hpQ
  letI : Algebra.IsUnramifiedAt ℤ Q := hu
  letI := Ideal.Quotient.field Q
  have hfinite : Finite (𝓞 M ⧸ Q) := Q.finiteQuotientOfFreeOfNeBot (by
    intro h
    rw [h, Ideal.mem_bot] at hpQ
    exact hp.ne_zero (by exact_mod_cast hpQ))
  letI := Fintype.ofFinite (𝓞 M ⧸ Q)
  have hcard : Fintype.card (𝓞 M ⧸ Q) = p := by
    rw [← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, hn]
  have h1 : ClassField.IsFrobAt (1 : M ≃ₐ[ℚ] M) Q p := by
    intro x
    rw [one_smul, ← Ideal.Quotient.eq, map_pow, ← hcard, FiniteField.pow_card]
  have hbase : Nat.card (ℤ ⧸ Q.under ℤ) = p := by
    rw [ClassField.under_eq_span_of_mem hp hpQ, Int.card_ideal_quot]
  have hA : (MulSemiringAction.toAlgHom ℤ (𝓞 M) (ClassField.frobRat M p)).IsArithFrobAt Q :=
    fun x ↦ by rw [hbase]; exact hfr x
  have hB : (MulSemiringAction.toAlgHom ℤ (𝓞 M) (1 : M ≃ₐ[ℚ] M)).IsArithFrobAt Q :=
    fun x ↦ by rw [hbase]; exact h1 x
  have h := hA.eq_of_isUnramifiedAt hB Q.primeCompl_le_nonZeroDivisors
  apply (galRestrict ℤ ℚ M (𝓞 M)).injective
  ext x
  have hx := congrArg (fun f : 𝓞 M →ₐ[ℤ] 𝓞 M ↦ f x) h
  simp only [MulSemiringAction.toAlgHom_apply, one_smul] at hx
  rw [← ClassField.smul_eq_galRestrict_int, hx, map_one]
  rfl

/-- The prime-window theorem supplies the chosen Frobenius of the fixed quotient. -/
theorem fixed_frob_supply (M : Type*) [Field M] [NumberField M] [IsGalois ℚ M]
    [IsTotallyComplex M] :
    ∀ (D : ℕ) (δ : ℝ), 0 < δ → ∀ᶠ v : ℝ in atTop, ∀ n : ℕ, 0 < n →
      Real.log n ≤ v ^ D → ∀ U : ℝ, Real.exp (δ * v) ≤ U → ∃ p : ℕ,
        p.Prime ∧ ClassField.frobRat M p = 1 ∧ p ≡ 1 [MOD n] ∧
        Real.log p ∈ Set.Icc U (U + 1) := by
  intro D δ hδ
  filter_upwards [PrimeWindow.fixedField_prime_windows M D δ hδ] with v hv
  intro n hn hvn U hU
  obtain ⟨p, hp, hs, hm, hl⟩ := hv n hn hvn U hU
  exact ⟨p, hp, frobRat_eq_one_of_splits M hp hs, hm, hl⟩

/-- The prescribed residue class survives removal of the two odd tower primes. -/
lemma fixed_congr {n q r d : ℕ} (hq : Odd q) (hr : Odd r)
    (hcq : n.Coprime q) (hcr : n.Coprime r)
    (h : n * q * r ∣ 2 * (d + 1) ∧ ¬n * q * r ∣ d + 1) :
    n ∣ 2 * (d + 1) ∧ ¬n ∣ d + 1 := by
  refine ⟨(dvd_mul_right n q).trans ((dvd_mul_right (n * q) r).trans h.1), ?_⟩
  intro hn
  apply h.2
  have hqr : q * r ∣ 2 * (d + 1) := by
    apply dvd_trans _ h.1
    rw [mul_assoc]
    exact dvd_mul_left _ _
  have hqr2 : (q * r).Coprime 2 := Nat.coprime_two_right.mpr (hq.mul hr)
  rw [mul_assoc]
  exact (hcq.mul_right hcr).mul_dvd_of_dvd_of_dvd hn (hqr2.dvd_of_dvd_mul_left hqr)

/-- With the half-period residue, every power is either `1` or `d` modulo the fixed conductor;
neither residue is `-1`. -/
lemma fixed_not_dvd_pow_add_one {n d : ℕ} (hn : 16 ∣ n) (hd : Odd d)
    (h : n ∣ 2 * (d + 1) ∧ ¬n ∣ d + 1) (e : ℕ) : ¬n ∣ d ^ e + 1 := by
  have hzero : (2 : ZMod n) * ((d : ZMod n) + 1) = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (2 * (d + 1)) n).2 h.1
  obtain ⟨k, hk⟩ := hd
  have hk' : (d : ZMod n) = 2 * (k : ZMod n) + 1 := by
    rw [hk]; push_cast; ring
  have hs : (d : ZMod n) ^ 2 = 1 := calc
    _ = 1 + (2 * ((d : ZMod n) + 1)) * (k : ZMod n) := by rw [hk']; ring
    _ = 1 := by rw [hzero, zero_mul, add_zero]
  have hpows : ∀ j : ℕ, (d : ZMod n) ^ j = 1 ∨ (d : ZMod n) ^ j = d := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      rcases ih with h1 | h1
      · exact Or.inr (by rw [h1, one_mul])
      · exact Or.inl (by rw [h1, ← pow_two, hs])
  intro he
  have hz : (d : ZMod n) ^ e + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (d ^ e + 1) n).2 he
  rcases hpows e with he1 | hed
  · rw [he1] at hz
    have h2 : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).1 (by simpa [one_add_one_eq_two] using hz)
    exact (by decide : ¬16 ∣ 2) (hn.trans h2)
  · rw [hed] at hz
    exact h.2 ((ZMod.natCast_eq_zero_iff (d + 1) n).1 (by exact_mod_cast hz))

/-- A Frobenius power cannot equal an automorphism inverting a primitive fixed-conductor root
of unity if the prime has the prescribed half-period residue. -/
theorem fixed_frob_pow_ne (M : Type*) [Field M] [NumberField M] [IsGalois ℚ M]
    {n d : ℕ} (hd : d.Prime) (hdn : ¬d ∣ n) (h16 : 16 ∣ n) (hdodd : Odd d)
    (hcongr : n ∣ 2 * (d + 1) ∧ ¬n ∣ d + 1)
    (ζ : 𝓞 M) (hζ : IsPrimitiveRoot ζ n) (c : M ≃ₐ[ℚ] M)
    (hc : (c • ζ) * ζ = 1) (e : ℕ) : ClassField.frobRat M d ^ e ≠ c := by
  obtain ⟨Q, hQ, hdQ, hfr⟩ := ClassField.frobRat_spec M hd
  letI : Q.IsMaximal := hQ
  have hnQ : (n : 𝓞 M) ∉ Q := by
    intro hn
    apply hdn
    exact Int.natCast_dvd_natCast.1 ((ClassField.intCast_mem_iff hd hdQ (n : ℤ)).1 (by simpa using hn))
  intro he
  have h := ClassField.IsFrobAt.pow hfr e ζ
  rw [he] at h
  have hm := Q.mul_mem_right ζ h
  rw [sub_mul, hc, ← pow_succ] at hm
  have hm' : ζ ^ (d ^ e + 1) - ζ ^ 0 ∈ Q := by simpa only [neg_sub, pow_zero] using Q.neg_mem hm
  have hmod := modEq_of_pow_sub_pow_mem hζ hnQ hm'
  exact fixed_not_dvd_pow_add_one h16 hdodd hcongr e (Nat.dvd_of_mod_eq_zero hmod)

/-- Every arithmetic Frobenius above an unramified rational prime is conjugate to the
chosen Frobenius, including restrictions from ramified overfields. -/
lemma frobRat_conj_of_isFrobAt (M : Type*) [Field M] [NumberField M] [IsGalois ℚ M]
    {p : ℕ} (hp : p.Prime) (hu : ¬(p : ℤ) ∣ discr M)
    (Q : Ideal (𝓞 M)) [Q.IsPrime] (hpQ : (p : 𝓞 M) ∈ Q)
    (g : M ≃ₐ[ℚ] M) (hg : ClassField.IsFrobAt g Q p) :
    ∃ τ : M ≃ₐ[ℚ] M, g = τ * ClassField.frobRat M p * τ⁻¹ := by
  classical
  have hQ0 : Q ≠ ⊥ := by
    intro h; rw [h, Ideal.mem_bot] at hpQ; exact hp.ne_zero (by exact_mod_cast hpQ)
  letI : Q.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hQ0
  obtain ⟨Q₀, hQ₀, hpQ₀, hf⟩ := ClassField.frobRat_spec M hp
  letI : Q₀.IsMaximal := hQ₀
  obtain ⟨τ, hτ⟩ := Ideal.exists_comap_galRestrict_eq ℤ ℚ M (𝓞 M)
    (p := Ideal.span {(p : ℤ)})
    (P₁ := Q₀) (P₂ := Q)
    ⟨inferInstance, ⟨(ClassField.under_eq_span_of_mem hp hpQ₀).symm⟩⟩
    ⟨inferInstance, ⟨(ClassField.under_eq_span_of_mem hp hpQ).symm⟩⟩
  have h := hf.conj τ⁻¹
  rw [inv_inv] at h
  have he : Q₀.comap (MulSemiringAction.toRingHom (M ≃ₐ[ℚ] M) (𝓞 M) τ) = Q := by
    convert hτ using 1
    congr 1
    ext x
    exact congrArg (fun y : 𝓞 M ↦ (y : M)) (ClassField.smul_eq_galRestrict_int τ x)
  rw [he] at h
  letI : Algebra.IsUnramifiedAt ℤ Q :=
    (NumberField.not_dvd_discr_iff_forall_mem M (𝓞 M) (Nat.prime_iff_prime_int.1 hp)).1
      hu Q inferInstance (by simpa using hpQ)
  have hbase : Nat.card (ℤ ⧸ Q.under ℤ) = p := by
    rw [ClassField.under_eq_span_of_mem hp hpQ, Int.card_ideal_quot]
  have hA : (MulSemiringAction.toAlgHom ℤ (𝓞 M) g).IsArithFrobAt Q :=
    fun x ↦ by rw [hbase]; exact hg x
  have hB : (MulSemiringAction.toAlgHom ℤ (𝓞 M) (τ⁻¹ * ClassField.frobRat M p * τ)).IsArithFrobAt Q :=
    fun x ↦ by rw [hbase]; exact h x
  have heq := hA.eq_of_isUnramifiedAt hB Q.primeCompl_le_nonZeroDivisors
  refine ⟨τ⁻¹, ?_⟩
  rw [inv_inv]
  apply (galRestrict ℤ ℚ M (𝓞 M)).injective
  ext x
  have hx := congrArg (fun f : 𝓞 M →ₐ[ℤ] 𝓞 M ↦ f x) heq
  simp only [MulSemiringAction.toAlgHom_apply] at hx
  rw [← ClassField.smul_eq_galRestrict_int, ← ClassField.smul_eq_galRestrict_int]
  exact congrArg (fun y : 𝓞 M ↦ (y : M)) hx

end RealQuadraticHecke.Host
