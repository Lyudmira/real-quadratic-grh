import K.Host.RelHostField

/-!
# The roots of unity of the host: `μ(E) = μ_N` (readable (5.14))

Let `y ∈ E = L ℚ(ζ_n)` have order `p^k`, `p` prime.
* If `p ∤ n`: `T = L(y)` has discriminant prime to `n` (`𝔇_{T/L} ∋ p^k`), so `T` and `ℚ(ζ_n)` are
  linearly disjoint; `[T ℚ(ζ_n) : ℚ] = [T:ℚ] φ(n) ≤ [E:ℚ] = [L:ℚ] φ(n)` gives `T = L`, and the
  roots of unity of `L` are `N_pr`-th roots of unity.
* If `p ∣ n` and `p^k ∤ n`: `ℚ(y^{…}) ℚ(ζ_n)` is cyclotomic of conductor divisible by `p n`,
  linearly disjoint from `L`, so `p φ(n) ≤ φ(n)`.
Hence the order of every root of unity of `E` divides `N = N_pr n`.
-/

noncomputable section

open NumberField IntermediateField Polynomial

namespace RealQuadraticHecke

namespace Host

lemma isCyclotomicExtension_adjoin {w : ℂ} {m : ℕ} [NeZero m] (hw : IsPrimitiveRoot w m) :
    IsCyclotomicExtension {m} ℚ ℚ⟮w⟯ := by
  have hint : IsIntegral ℚ w := (hw.isIntegral (NeZero.pos m)).tower_top
  change IsCyclotomicExtension {m} ℚ (IntermediateField.adjoin ℚ {w}).toSubalgebra
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic]
  exact hw.adjoin_isCyclotomicExtension ℚ

/-- A prime dividing the discriminant of a cyclotomic field of conductor `m` divides `m`. -/
lemma prime_dvd_of_dvd_discr_cyclo {K : Type*} [Field K] [NumberField K] (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} ℚ K] {p : ℕ} (hp : p.Prime) (h : (p : ℤ) ∣ discr K) : p ∣ m := by
  have h1 : p ∣ (discr K).natAbs := Int.natCast_dvd.1 h
  rw [IsCyclotomicExtension.Rat.natAbs_discr m K] at h1
  exact hp.dvd_of_dvd_pow (h1.trans
    (Nat.div_dvd_of_dvd (Nat.prod_primeFactors_pow_totient_ediv_dvd (NeZero.pos m))))

/-- `F(w) ⊆ ℂ` for a subfield `F` of `ℂ`. -/
def adjoinOver (F : IntermediateField ℚ ℂ) (w : ℂ) : IntermediateField ℚ ℂ :=
  (IntermediateField.adjoin F {w}).restrictScalars ℚ

variable (F : IntermediateField ℚ ℂ) (w : ℂ)

lemma le_adjoinOver : F ≤ adjoinOver F w := fun x hx ↦
  (IntermediateField.adjoin F {w}).algebraMap_mem ⟨x, hx⟩

lemma mem_adjoinOver : w ∈ adjoinOver F w := IntermediateField.mem_adjoin_simple_self F w

lemma adjoinOver_le {Z : IntermediateField ℚ ℂ} (hF : F ≤ Z) (hw : w ∈ Z) :
    adjoinOver F w ≤ Z := by
  intro x hx
  have : IntermediateField.adjoin F {w} ≤ IntermediateField.extendScalars hF := by
    rw [IntermediateField.adjoin_simple_le_iff]; exact hw
  exact this hx

variable [NumberField F] {m : ℕ} (hm : 0 < m) (hw : w ^ m = 1)
include hm hw

lemma isIntegral_of_pow_eq_one : IsIntegral F w := by
  have h : IsIntegral ℤ w := ⟨X ^ m - 1, monic_X_pow_sub_C 1 hm.ne', by simp [hw]⟩
  exact h.tower_top

lemma finiteDimensional_adjoinOver : FiniteDimensional ℚ (adjoinOver F w) := by
  rw [adjoinOver, restrictScalars_adjoin_eq_sup]
  have hint : IsIntegral ℚ w := by
    have h : IsIntegral ℤ w := ⟨X ^ m - 1, monic_X_pow_sub_C 1 hm.ne', by simp [hw]⟩
    exact h.tower_top
  have : FiniteDimensional ℚ ℚ⟮w⟯ := IntermediateField.adjoin.finiteDimensional hint
  infer_instance

/-- A prime dividing the discriminant of `F(w)`, `w^m = 1`, divides `m` or the discriminant of
`F`. -/
lemma prime_dvd_discr_adjoinOver {p : ℕ} (hp : p.Prime) :
    haveI := finiteDimensional_adjoinOver F w hm hw
    (p : ℤ) ∣ @discr (adjoinOver F w) _ (numberField_of_fd _) → p ∣ m ∨ (p : ℤ) ∣ discr F := by
  have hfd : FiniteDimensional F (IntermediateField.adjoin F {w}) :=
    IntermediateField.adjoin.finiteDimensional (isIntegral_of_pow_eq_one F w hm hw)
  have : NumberField (IntermediateField.adjoin F {w}) :=
    { to_finiteDimensional := Module.Finite.trans F (IntermediateField.adjoin F {w}) }
  intro h
  have hgen : Algebra.adjoin F {AdjoinSimple.gen F w} = ⊤ := by
    rw [← adjoin_simple_eq_top_iff_of_isAlgebraic
      ((AdjoinSimple.isIntegral_gen F w).2 (isIntegral_of_pow_eq_one F w hm hw)).isAlgebraic]
    apply lift_injective
    rw [lift_adjoin_simple, lift_top]
    rfl
  have hξ : (AdjoinSimple.gen F w) ^ m = 1 := Subtype.val_injective (by simpa using hw)
  have hmem := natCast_mem_differentIdeal_of_pow_eq_one hm hξ hgen
  exact prime_dvd_of_dvd_discr_of_natCast_mem_differentIdeal hmem hp h

end Host

namespace KFixedField

variable {P : KParams} (X : KFixedField P) {n : ℕ} [NeZero n]

lemma isPrimitiveRoot_coe {y : X.Eint n} {m : ℕ} (hy : orderOf y = m) :
    IsPrimitiveRoot (y : ℂ) m :=
  IsPrimitiveRoot.coe_submonoidClass_iff.2 (hy ▸ IsPrimitiveRoot.orderOf y)

/-- A root of unity of `E` of order `p^k`, `p ∤ n`, lies in `L`: `p^k ∣ N_pr`. -/
lemma pow_dvd_Npr_of_not_dvd (hn : n.Coprime (P.Npr * P.d)) {y : X.Eint n} {p k : ℕ}
    (hp : p.Prime) (hy : orderOf y = p ^ k) (hpn : ¬p ∣ n) : p ^ k ∣ P.Npr := by
  have hpk : 0 < p ^ k := pow_pos hp.pos k
  have hprim := X.isPrimitiveRoot_coe hy
  set w : ℂ := (y : ℂ)
  have hw : w ^ (p ^ k) = 1 := hprim.pow_eq_one
  have hfd := Host.finiteDimensional_adjoinOver X.L w hpk hw
  have hNF : NumberField (Host.adjoinOver X.L w) := Host.numberField_of_fd _
  have hTE : Host.adjoinOver X.L w ≤ X.Eint n := Host.adjoinOver_le X.L w (X.L_le n) y.2
  have hcop : (p ^ k * (P.Npr * P.d)).Coprime n :=
    Nat.Coprime.mul_left (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpn)) hn.symm
  have hc : IsCoprime (@discr (Host.adjoinOver X.L w) _ hNF)
      (@discr (Host.cycloC n) _ (Host.numberField_of_fd _)) := by
    refine Host.isCoprime_of_prime_dvd hcop (fun q hq h ↦ ?_)
      (fun _ hq h ↦ Host.prime_dvd_of_dvd_discr_cycloC n hq h)
    rcases Host.prime_dvd_discr_adjoinOver X.L w hpk hw hq h with h1 | h1
    · exact dvd_mul_of_dvd_left h1 _
    · exact dvd_mul_of_dvd_right (X.prime_dvd_of_dvd_discr q hq h1) _
  have hdeg := Host.finrank_sup_of_isCoprime_discr (Host.adjoinOver X.L w) (Host.cycloC n) hc
  have hle : Module.finrank ℚ ↥(Host.adjoinOver X.L w ⊔ Host.cycloC n) ≤
      Module.finrank ℚ (X.Eint n) :=
    IntermediateField.finrank_le_of_le_right (sup_le hTE (X.cyclo_le n))
  rw [hdeg, X.finrank_Eint hn, Host.finrank_cycloC] at hle
  have hTL : Module.finrank ℚ (Host.adjoinOver X.L w) ≤ Module.finrank ℚ X.L :=
    Nat.le_of_mul_le_mul_right hle (Nat.totient_pos.2 (NeZero.pos n))
  have heq : X.L = Host.adjoinOver X.L w :=
    IntermediateField.eq_of_le_of_finrank_le (Host.le_adjoinOver X.L w) hTL
  have hwL : w ∈ X.L := heq ▸ Host.mem_adjoinOver X.L w
  have h1 := X.torsion w hwL (isOfFinOrder_iff_pow_eq_one.2 ⟨p ^ k, hpk, hw⟩)
  exact hprim.dvd_of_pow_eq_one _ h1

/-- A root of unity of `E` of order `p^k`, `p ∣ n`, has `p^k ∣ n`. -/
lemma pow_dvd_n_of_dvd (hn : n.Coprime (P.Npr * P.d)) {y : X.Eint n} {p k : ℕ}
    (hp : p.Prime) (hy : orderOf y = p ^ k) (hpn : p ∣ n) : p ^ k ∣ n := by
  by_contra hk
  obtain ⟨j, r, hr, hnr⟩ := Nat.exists_eq_pow_mul_and_not_dvd (NeZero.ne n) p hp.ne_one
  have hjk : j < k := by
    by_contra h
    push_neg at h
    exact hk ((pow_dvd_pow p h).trans ⟨r, hnr⟩)
  have hdvd : p ^ (k - (j + 1)) ∣ orderOf y := hy ▸ pow_dvd_pow p (Nat.sub_le _ _)
  set z := y ^ p ^ (k - (j + 1)) with hzdef
  have hz : orderOf z = p ^ (j + 1) := by
    rw [hzdef, orderOf_pow_of_dvd (pow_ne_zero _ hp.ne_zero) hdvd, hy,
      Nat.pow_div (Nat.sub_le _ _) hp.pos]
    congr 1
    omega
  have hzC := X.isPrimitiveRoot_coe hz
  have : NeZero (p ^ (j + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : IsCyclotomicExtension {p ^ (j + 1)} ℚ ℚ⟮(z : ℂ)⟯ := Host.isCyclotomicExtension_adjoin hzC
  have hcyc : IsCyclotomicExtension {(p ^ (j + 1)).lcm n} ℚ ↥(ℚ⟮(z : ℂ)⟯ ⊔ Host.cycloC n) :=
    IntermediateField.isCyclotomicExtension_lcm_sup ℚ ℂ (p ^ (j + 1)) n ℚ⟮(z : ℂ)⟯
      (Host.cycloC n)
  set M := (p ^ (j + 1)).lcm n with hM
  have hM0 : NeZero M := ⟨Nat.lcm_ne_zero (pow_ne_zero _ hp.ne_zero) (NeZero.ne n)⟩
  have : FiniteDimensional ℚ ↥(ℚ⟮(z : ℂ)⟯ ⊔ Host.cycloC n) :=
    IsCyclotomicExtension.finite_of_singleton M ℚ _
  have hNF : NumberField ↥(ℚ⟮(z : ℂ)⟯ ⊔ Host.cycloC n) := Host.numberField_of_fd _
  have : IsGalois ℚ ↥(ℚ⟮(z : ℂ)⟯ ⊔ Host.cycloC n) := IsCyclotomicExtension.isGalois {M} ℚ _
  have hFE : ℚ⟮(z : ℂ)⟯ ⊔ Host.cycloC n ≤ X.Eint n :=
    sup_le (adjoin_simple_le_iff.2 z.2) (X.cyclo_le n)
  have hc : IsCoprime (discr X.L) (@discr ↥(ℚ⟮(z : ℂ)⟯ ⊔ Host.cycloC n) _ hNF) := by
    refine Host.isCoprime_of_prime_dvd hn.symm X.prime_dvd_of_dvd_discr (fun q hq h ↦ ?_)
    have h1 := Host.prime_dvd_of_dvd_discr_cyclo M hq h
    have h2 : q ∣ p ^ (j + 1) * n := h1.trans (Nat.lcm_dvd_mul _ _)
    rcases (Nat.Prime.dvd_mul hq).1 h2 with h3 | h3
    · exact ((Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow h3)) ▸ hpn
    · exact h3
  have hdeg := Host.finrank_sup_of_isCoprime_discr X.L _ hc
  have hle : Module.finrank ℚ ↥(X.L ⊔ (ℚ⟮(z : ℂ)⟯ ⊔ Host.cycloC n)) ≤
      Module.finrank ℚ (X.Eint n) :=
    IntermediateField.finrank_le_of_le_right (sup_le (X.L_le n) hFE)
  rw [hdeg, X.finrank_Eint hn,
    IsCyclotomicExtension.Rat.finrank M ↥(ℚ⟮(z : ℂ)⟯ ⊔ Host.cycloC n)] at hle
  have hle' : M.totient ≤ n.totient :=
    Nat.le_of_mul_le_mul_left hle Module.finrank_pos
  have hpn' : p * n ∣ M := by
    rw [hnr, ← mul_assoc, ← pow_succ']
    have hcop : (p ^ (j + 1)).Coprime r :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hr)
    exact hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_lcm_left _ _)
      ((dvd_mul_left r (p ^ j)).trans (hnr ▸ Nat.dvd_lcm_right _ _))
  have h1 : (p * n).totient ≤ M.totient :=
    Nat.le_of_dvd (Nat.totient_pos.2 (NeZero.pos M)) (Nat.totient_dvd_of_dvd hpn')
  rw [Nat.totient_mul_of_prime_of_dvd hp hpn] at h1
  have h2 : 0 < n.totient := Nat.totient_pos.2 (NeZero.pos n)
  have h3 := hp.two_le
  nlinarith

/-- **`μ(E) = μ_N`** (readable (5.14)): every root of unity of `E_n` is an `N_pr n`-th root of
unity. -/
theorem pow_eq_one_of_isOfFinOrder (hn : n.Coprime (P.Npr * P.d)) {y : X.Eint n}
    (hy : IsOfFinOrder y) : y ^ (P.Npr * n) = 1 := by
  rw [← orderOf_dvd_iff_pow_eq_one, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hpk
  have hp' : p.Prime := hp
  have hm := hy.orderOf_pos
  have hd : orderOf y / p ^ k ∣ orderOf y := Nat.div_dvd_of_dvd hpk
  have hd0 : orderOf y / p ^ k ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd hm hpk) (pow_pos hp'.pos k)).ne'
  have hz : orderOf (y ^ (orderOf y / p ^ k)) = p ^ k := by
    rw [orderOf_pow_of_dvd hd0 hd, Nat.div_div_self hpk hm.ne']
  by_cases hpn : p ∣ n
  · exact (X.pow_dvd_n_of_dvd hn hp' hz hpn).mul_left _
  · exact (X.pow_dvd_Npr_of_not_dvd hn hp' hz hpn).mul_right _

end KFixedField

end RealQuadraticHecke
