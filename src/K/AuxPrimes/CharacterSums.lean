import K.AuxPrimes.ExplicitOrthogonality

/-!
# Character sums for the auxiliary primes (readable §6.2–6.4)

Consequences of the Dirichlet explicit formula (1.4) (`unconditional_dirichlet_explicit_formula`)
used in readable §6.3–6.4:
1. `norm_sum_Ioc_div_le`: discrete partial summation, `|∑_{M<k≤N} a_k / k| ≤ 3B/√M` when the partial
   sums satisfy `|∑_{k≤n} a_k| ≤ B √n` on `[M, N]`.
2. `auxLegChar q`: the quadratic character modulo a prime `q`, `auxLegChar q n = J(n | q)`.
3. `norm_twisted_progression_le`: the prime sum in a class `a mod M` twisted by a nontrivial
   character modulo a coprime `R` has no main term and the square-root error of (1.4) with modulus
   `MR` (readable (6.4)).
4. `auxSubsetChar aux A = ∏_{q ∈ A} (·/q)` modulo `∏_{q ∈ aux} q`, nontrivial for `A ≠ ∅`
   (`auxSubsetChar_ne_one`), and the expansion (6.8) of the indicator of `J(p | q) ≠ -1` for all
   `q ∈ aux` (`indicator_eq_avg_auxSubsetChar`).
5. `tail_sum_le` (readable (6.9)–(6.10)): the primes `p ∈ (M, N]` that are residues modulo every
   `q ∈ aux ⊆ [1, M]` carry `∑ log p / p ≤ 2^{-#aux} log N (1 + log N) + 3 C log² (2 Q N) / √M`.
-/

noncomputable section

open scoped BigOperators
open Finset Real

namespace RealQuadraticHecke.AuxPrimes

/-- The explicit-formula bound (1.4) with constant `C`, for every modulus and every (possibly
imprimitive) Dirichlet character. -/
def ExplicitBound (C : ℝ) : Prop :=
  ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (u : ℝ), 2 ≤ u →
    ‖(∑ p ∈ (Finset.Icc 1 ⌊u⌋₊).filter Nat.Prime, χ p * (Real.log p : ℂ)) -
        (if χ = 1 then (u : ℂ) else 0)‖ ≤
      C * Real.sqrt u * (Real.log (2 * (Q : ℝ) * u)) ^ 2

lemma exists_explicitBound : ∃ C : ℝ, 0 < C ∧ ExplicitBound C :=
  unconditional_dirichlet_explicit_formula

lemma ExplicitBound.mono {C C' : ℝ} (h : ExplicitBound C) (hCC' : C ≤ C') : ExplicitBound C' := by
  intro Q _ χ u hu
  refine (h Q χ u hu).trans ?_
  have : 0 ≤ Real.sqrt u * (Real.log (2 * (Q : ℝ) * u)) ^ 2 := by positivity
  nlinarith

/-! ### Discrete partial summation -/

lemma sqrt_div_mul_succ_le {n : ℝ} (hn : 1 ≤ n) :
    Real.sqrt n / (n * (n + 1)) ≤ 2 * (1 / Real.sqrt n - 1 / Real.sqrt (n + 1)) := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  have ht : 0 < Real.sqrt (n + 1) := Real.sqrt_pos.2 (by linarith)
  have hs2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt (by linarith)
  have ht2 : Real.sqrt (n + 1) ^ 2 = n + 1 := Real.sq_sqrt (by linarith)
  have hst : Real.sqrt n ≤ Real.sqrt (n + 1) := Real.sqrt_le_sqrt (by linarith)
  set s := Real.sqrt n
  set t := Real.sqrt (n + 1)
  have key : 1 ≤ 2 * (t - s) * t := by nlinarith
  have hrhs : 2 * (1 / s - 1 / t) = 2 * (t - s) / (s * t) := by field_simp
  rw [hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
  calc s * (s * t) = n * t := by rw [← hs2]; ring
    _ ≤ n * t * (2 * (t - s) * t) := le_mul_of_one_le_right (by positivity) key
    _ = 2 * (t - s) * (n * (n + 1)) := by rw [← ht2]; ring

/-- **Discrete partial summation.** If the partial sums `S n = ∑_{k ≤ n} a k` satisfy
`‖S n‖ ≤ B √n` for `M ≤ n ≤ N`, then `‖∑_{M < k ≤ N} a k / k‖ ≤ 3 B / √M`. -/
theorem norm_sum_Ioc_div_le (a : ℕ → ℂ) {B : ℝ} (hB : 0 ≤ B) {M N : ℕ} (hM : 1 ≤ M)
    (hS : ∀ n, M ≤ n → n ≤ N → ‖∑ k ∈ Icc 1 n, a k‖ ≤ B * Real.sqrt n) :
    ‖∑ k ∈ Ioc M N, a k / k‖ ≤ 3 * B / Real.sqrt M := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hsM : 0 < Real.sqrt M := Real.sqrt_pos.2 hMpos
  have hdiv : ∀ n : ℕ, 1 ≤ n → ‖∑ k ∈ Icc 1 n, a k‖ ≤ B * Real.sqrt n →
      ‖(∑ k ∈ Icc 1 n, a k) / n‖ ≤ B / Real.sqrt n := by
    intro n hn h
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
    rw [norm_div, Complex.norm_natCast, div_le_div_iff₀ hnpos hsn]
    calc ‖∑ k ∈ Icc 1 n, a k‖ * Real.sqrt n ≤ B * Real.sqrt n * Real.sqrt n := by gcongr
      _ = B * n := by rw [mul_assoc, Real.mul_self_sqrt hnpos.le]
  have main : ∀ n, M ≤ n → n ≤ N →
      ‖(∑ k ∈ Ioc M n, a k / k) - (∑ k ∈ Icc 1 n, a k) / n‖ ≤
        B / Real.sqrt M + 2 * B * (1 / Real.sqrt M - 1 / Real.sqrt n) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro hMN
      rw [Ioc_self, sum_empty, zero_sub, norm_neg, sub_self, mul_zero, add_zero]
      exact hdiv M hM (hS M le_rfl hMN)
    | succ n hn ih =>
      intro hn1
      have ih' := ih (by omega)
      have hn0 : 1 ≤ n := le_trans hM hn
      have hn0' : (1 : ℝ) ≤ n := by exact_mod_cast hn0
      have hSn := hS n hn (by omega)
      rw [sum_Ioc_succ_top hn, sum_Icc_succ_top (by omega)]
      have h1 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have h2 : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
      have hid : (∑ k ∈ Ioc M n, a k / k) + a (n + 1) / ((n + 1 : ℕ) : ℂ) -
          ((∑ k ∈ Icc 1 n, a k) + a (n + 1)) / ((n + 1 : ℕ) : ℂ) =
          ((∑ k ∈ Ioc M n, a k / k) - (∑ k ∈ Icc 1 n, a k) / n) +
            (∑ k ∈ Icc 1 n, a k) / ((n : ℂ) * ((n + 1 : ℕ) : ℂ)) := by
        field_simp
        push_cast
        ring
      rw [hid]
      have hnorm : ‖(∑ k ∈ Icc 1 n, a k) / ((n : ℂ) * ((n + 1 : ℕ) : ℂ))‖ ≤
          B * (Real.sqrt n / (n * (n + 1))) := by
        rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
        push_cast
        rw [mul_div_assoc']
        gcongr
      have hsq := sqrt_div_mul_succ_le hn0'
      have hcast : Real.sqrt ((n + 1 : ℕ) : ℝ) = Real.sqrt ((n : ℝ) + 1) := by push_cast; rfl
      rw [hcast]
      calc _ ≤ ‖(∑ k ∈ Ioc M n, a k / k) - (∑ k ∈ Icc 1 n, a k) / n‖ +
            ‖(∑ k ∈ Icc 1 n, a k) / ((n : ℂ) * ((n + 1 : ℕ) : ℂ))‖ := norm_add_le _ _
        _ ≤ (B / Real.sqrt M + 2 * B * (1 / Real.sqrt M - 1 / Real.sqrt n)) +
            B * (2 * (1 / Real.sqrt n - 1 / Real.sqrt (n + 1))) := by
          gcongr
          exact hnorm.trans (by gcongr)
        _ = B / Real.sqrt M + 2 * B * (1 / Real.sqrt M - 1 / Real.sqrt (n + 1)) := by ring
  by_cases hMN : M ≤ N
  · have h1 := main N hMN le_rfl
    have hN : 1 ≤ N := le_trans hM hMN
    have h3 := hdiv N hN (hS N hMN le_rfl)
    have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast hN)
    have hBN : 0 ≤ B / Real.sqrt N := div_nonneg hB hsN.le
    calc ‖∑ k ∈ Ioc M N, a k / k‖ =
          ‖((∑ k ∈ Ioc M N, a k / k) - (∑ k ∈ Icc 1 N, a k) / N) +
            (∑ k ∈ Icc 1 N, a k) / N‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ (B / Real.sqrt M + 2 * B * (1 / Real.sqrt M - 1 / Real.sqrt N)) + B / Real.sqrt N :=
          add_le_add h1 h3
      _ = 3 * B / Real.sqrt M - B / Real.sqrt N := by ring
      _ ≤ 3 * B / Real.sqrt M := by linarith
  · push_neg at hMN
    rw [Ioc_eq_empty_of_le hMN.le, sum_empty, norm_zero]
    positivity

/-! ### Quadratic characters and products of changes of level -/

/-- The quadratic character modulo a prime `q` (the trivial character if `q` is not prime). -/
def auxLegChar (q : ℕ) : DirichletCharacter ℂ q :=
  if h : q.Prime then
    haveI : Fact q.Prime := ⟨h⟩
    (@quadraticChar (ZMod q) _ _ (ZMod.decidableEq q)).ringHomComp (Int.castRingHom ℂ)
  else 1

lemma auxLegChar_apply_int {q : ℕ} (hq : q.Prime) (n : ℤ) :
    auxLegChar q n = (jacobiSym n q : ℂ) := by
  haveI : Fact q.Prime := ⟨hq⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  simp only [auxLegChar, dif_pos hq, MulChar.ringHomComp_apply, legendreSym, eq_intCast]

lemma auxLegChar_apply_nat {q : ℕ} (hq : q.Prime) (n : ℕ) :
    auxLegChar q n = (jacobiSym n q : ℂ) := by
  have := auxLegChar_apply_int hq (n : ℤ)
  simpa using this

lemma auxLegChar_ne_one {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) : auxLegChar q ≠ 1 := by
  haveI : Fact q.Prime := ⟨hq⟩
  obtain ⟨b, hb⟩ := FiniteField.exists_nonsquare (F := ZMod q) (by rwa [ZMod.ringChar_zmod_n])
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hb IsSquare.zero
  intro h
  have h1 : auxLegChar q (b.val : ℕ) = 1 := by
    rw [h, ZMod.natCast_zmod_val]; exact MulChar.one_apply (isUnit_iff_ne_zero.2 hb0)
  have h2 : jacobiSym (b.val : ℕ) q = -1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_neg_one_iff, Int.cast_natCast,
      ZMod.natCast_zmod_val]
    exact hb
  rw [auxLegChar_apply_nat hq, h2] at h1
  norm_num at h1

lemma changeLevel_mul_apply {M R : ℕ} (_hMR : M.Coprime R)
    (χ : DirichletCharacter ℂ M) (ψ : DirichletCharacter ℂ R) (n : ℕ) :
    (χ.changeLevel (dvd_mul_right M R) * ψ.changeLevel (dvd_mul_left R M)) n = χ n * ψ n := by
  by_cases hn : n.Coprime (M * R)
  · rw [MulChar.mul_apply]
    have hc : IsCoprime (n : ℤ) ((M * R : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.2 hn
    have e1 := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ (dvd_mul_right M R) hc
    have e2 := DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ (dvd_mul_left R M) hc
    simp only [Int.cast_natCast] at e1 e2
    rw [e1, e2]
  · have hnu : ¬ IsUnit (n : ZMod (M * R)) := by rwa [ZMod.isUnit_iff_coprime]
    rw [MulChar.map_nonunit _ hnu]
    rw [Nat.coprime_mul_iff_right] at hn
    by_cases h1 : n.Coprime M
    · have h2 : ¬ n.Coprime R := fun h2 ↦ hn ⟨h1, h2⟩
      rw [MulChar.map_nonunit ψ (by rwa [ZMod.isUnit_iff_coprime]), mul_zero]
    · rw [MulChar.map_nonunit χ (by rwa [ZMod.isUnit_iff_coprime]), zero_mul]

lemma changeLevel_mul_ne_one {M R : ℕ} [NeZero M] [NeZero R] (hMR : M.Coprime R)
    (χ : DirichletCharacter ℂ M) {ψ : DirichletCharacter ℂ R} (hψ : ψ ≠ 1) :
    χ.changeLevel (dvd_mul_right M R) * ψ.changeLevel (dvd_mul_left R M) ≠ 1 := by
  obtain ⟨b, hb⟩ := MulChar.ne_one_iff.1 hψ
  obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder hMR 1 (b : ZMod R).val
  have hkM : (k : ZMod M) = 1 := by
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]; exact hk1
  have hkR : (k : ZMod R) = b := by
    rw [← ZMod.natCast_zmod_val (b : ZMod R), ZMod.natCast_eq_natCast_iff]; exact hk2
  have hcopM : k.Coprime M := by
    rw [← ZMod.isUnit_iff_coprime, hkM]; exact isUnit_one
  have hcopR : k.Coprime R := by
    rw [← ZMod.isUnit_iff_coprime, hkR]; exact b.isUnit
  have hcop : k.Coprime (M * R) := Nat.Coprime.mul_right hcopM hcopR
  intro h
  have h1 := changeLevel_mul_apply hMR χ ψ k
  rw [h, MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).2 hcop), hkM, hkR, map_one,
    one_mul] at h1
  exact hb h1.symm

/-- **Twisted progressions** (readable (6.4)): the prime sum in a class `a mod M` twisted by a
nontrivial character `ψ` modulo a coprime `R` has the square-root error of (1.4) with modulus `MR`
and no main term: the coefficient `1/φ(M)` cancels the number of characters. -/
theorem norm_twisted_progression_le {C : ℝ} (hC : ExplicitBound C)
    {M R : ℕ} [NeZero M] [NeZero R] (hMR : M.Coprime R)
    {ψ : DirichletCharacter ℂ R} (hψ : ψ ≠ 1) (a : (ZMod M)ˣ) {u : ℝ} (hu : 2 ≤ u) :
    ‖∑ p ∈ (Icc 1 ⌊u⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ZMod M) = (a : ZMod M)),
        ψ p * (Real.log p : ℂ)‖ ≤
      C * Real.sqrt u * (Real.log (2 * ((M * R : ℕ) : ℝ) * u)) ^ 2 := by
  have htot : (0 : ℝ) < M.totient := by exact_mod_cast Nat.totient_pos.2 (NeZero.pos M)
  set E := C * Real.sqrt u * (Real.log (2 * ((M * R : ℕ) : ℝ) * u)) ^ 2
  have key : (M.totient : ℂ) * ∑ p ∈ (Icc 1 ⌊u⌋₊).filter
        (fun p : ℕ ↦ p.Prime ∧ (p : ZMod M) = (a : ZMod M)), ψ p * (Real.log p : ℂ) =
      ∑ χ : DirichletCharacter ℂ M, χ ((a⁻¹ : (ZMod M)ˣ) : ZMod M) *
        ∑ p ∈ (Icc 1 ⌊u⌋₊).filter Nat.Prime,
          (χ.changeLevel (dvd_mul_right M R) * ψ.changeLevel (dvd_mul_left R M)) p *
            (Real.log p : ℂ) := by
    simp_rw [changeLevel_mul_apply hMR, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hp : ∀ p ∈ (Icc 1 ⌊u⌋₊).filter Nat.Prime,
        ∑ χ : DirichletCharacter ℂ M, χ ((a⁻¹ : (ZMod M)ˣ) : ZMod M) *
            (χ p * ψ p * (Real.log p : ℂ)) =
          if (p : ZMod M) = (a : ZMod M) then (M.totient : ℂ) * (ψ p * Real.log p) else 0 := by
      intro p _
      have horth := dirichlet_orthogonality_indicator a p
      calc _ = (∑ χ : DirichletCharacter ℂ M, χ ((a⁻¹ : (ZMod M)ˣ) : ZMod M) * χ p) *
            (ψ p * Real.log p) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun χ _ ↦ by ring
        _ = _ := by rw [horth]; split_ifs <;> simp
    rw [Finset.sum_congr rfl hp, ← Finset.sum_filter, Finset.filter_filter]
  have hbound : ∀ χ : DirichletCharacter ℂ M,
      ‖∑ p ∈ (Icc 1 ⌊u⌋₊).filter Nat.Prime,
          (χ.changeLevel (dvd_mul_right M R) * ψ.changeLevel (dvd_mul_left R M)) p *
            (Real.log p : ℂ)‖ ≤ E := by
    intro χ
    have h := hC (M * R) (χ.changeLevel (dvd_mul_right M R) * ψ.changeLevel (dvd_mul_left R M))
      u hu
    rwa [if_neg (changeLevel_mul_ne_one hMR χ hψ), sub_zero] at h
  have hle : (M.totient : ℝ) * ‖∑ p ∈ (Icc 1 ⌊u⌋₊).filter
        (fun p : ℕ ↦ p.Prime ∧ (p : ZMod M) = (a : ZMod M)), ψ p * (Real.log p : ℂ)‖ ≤
      (M.totient : ℝ) * E := by
    have h1 : (M.totient : ℝ) * ‖∑ p ∈ (Icc 1 ⌊u⌋₊).filter
        (fun p : ℕ ↦ p.Prime ∧ (p : ZMod M) = (a : ZMod M)), ψ p * (Real.log p : ℂ)‖ =
        ‖(M.totient : ℂ) * ∑ p ∈ (Icc 1 ⌊u⌋₊).filter
          (fun p : ℕ ↦ p.Prime ∧ (p : ZMod M) = (a : ZMod M)), ψ p * (Real.log p : ℂ)‖ := by
      rw [norm_mul, Complex.norm_natCast]
    rw [h1, key]
    calc _ ≤ ∑ χ : DirichletCharacter ℂ M, ‖χ ((a⁻¹ : (ZMod M)ˣ) : ZMod M) *
          ∑ p ∈ (Icc 1 ⌊u⌋₊).filter Nat.Prime,
            (χ.changeLevel (dvd_mul_right M R) * ψ.changeLevel (dvd_mul_left R M)) p *
              (Real.log p : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ _χ : DirichletCharacter ℂ M, E := by
          refine Finset.sum_le_sum fun χ _ ↦ ?_
          rw [norm_mul, norm_apply_unit_eq_one χ a⁻¹, one_mul]
          exact hbound χ
      _ = (M.totient : ℝ) * E := by
          rw [Finset.sum_const, Finset.card_univ, card_dirichletCharacter_eq_totient M,
            nsmul_eq_mul]
  exact le_of_mul_le_mul_left hle htot

/-! ### Products of quadratic characters over subsets (readable (6.8)) -/

lemma mulChar_prod_apply_of_isUnit {R R' : Type*} [CommMonoid R] [CommMonoidWithZero R']
    {ι : Type*} (s : Finset ι) (f : ι → MulChar R R') {x : R} (hx : IsUnit x) :
    (∏ i ∈ s, f i) x = ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MulChar.one_apply hx]
  | insert j s hj ih => rw [prod_insert hj, prod_insert hj, MulChar.mul_apply, ih]

/-- The character `χ_A = ∏_{q ∈ A} (·/q)` modulo `Q_aux = ∏_{q ∈ aux} q` (readable (6.8)). -/
def auxSubsetChar (aux A : Finset ℕ) : DirichletCharacter ℂ (∏ q ∈ aux, q) :=
  ∏ q ∈ A, if h : q ∣ ∏ q' ∈ aux, q' then (auxLegChar q).changeLevel h else 1

lemma auxSubsetChar_apply {aux A : Finset ℕ} (haux : ∀ q ∈ aux, q.Prime) (hA : A ⊆ aux) {n : ℕ}
    (hn : n.Coprime (∏ q ∈ aux, q)) :
    auxSubsetChar aux A n = ∏ q ∈ A, (jacobiSym n q : ℂ) := by
  rw [auxSubsetChar, mulChar_prod_apply_of_isUnit _ _ ((ZMod.isUnit_iff_coprime _ _).2 hn)]
  refine Finset.prod_congr rfl fun q hq ↦ ?_
  have hqd : q ∣ ∏ q' ∈ aux, q' := Finset.dvd_prod_of_mem _ (hA hq)
  rw [dif_pos hqd]
  have hc : IsCoprime (n : ℤ) ((∏ q' ∈ aux, q' : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.2 hn
  have e := DirichletCharacter.changeLevel_eq_cast_of_dvd' (auxLegChar q) hqd hc
  simp only [Int.cast_natCast] at e
  rw [e, auxLegChar_apply_nat (haux q (hA hq))]

lemma auxSubsetChar_ne_one {aux A : Finset ℕ} (haux : ∀ q ∈ aux, q.Prime ∧ q ≠ 2) (hA : A ⊆ aux)
    (hne : A.Nonempty) : auxSubsetChar aux A ≠ 1 := by
  obtain ⟨j, hj⟩ := hne
  have hjaux := hA hj
  obtain ⟨hjp, hj2⟩ := haux j hjaux
  haveI : Fact j.Prime := ⟨hjp⟩
  obtain ⟨b, hb⟩ := FiniteField.exists_nonsquare (F := ZMod j) (by rwa [ZMod.ringChar_zmod_n])
  have hQ : ∏ q ∈ aux, q = j * ∏ q ∈ aux.erase j, q := (Finset.mul_prod_erase aux id hjaux).symm
  have hjR : j.Coprime (∏ q ∈ aux.erase j, q) := Nat.Coprime.prod_right fun q hq ↦
    (Nat.coprime_primes hjp (haux q (mem_of_mem_erase hq)).1).2 (ne_of_mem_erase hq).symm
  obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder hjR b.val 1
  have hkj : (k : ZMod j) = b := by
    rw [← ZMod.natCast_zmod_val b, ZMod.natCast_eq_natCast_iff]; exact hk1
  have hJj : jacobiSym k j = -1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_neg_one_iff, Int.cast_natCast, hkj]
    exact hb
  have hJq : ∀ q ∈ aux.erase j, jacobiSym k q = 1 := by
    intro q hq
    have hkq : k ≡ 1 [MOD q] := Nat.ModEq.of_dvd (Finset.dvd_prod_of_mem _ hq) hk2
    have hmod : (k : ℤ) % q = (1 : ℤ) % q := by exact_mod_cast (hkq : k % q = 1 % q)
    rw [jacobiSym.mod_left' hmod, jacobiSym.one_left]
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hb (IsSquare.zero)
  have hcop : k.Coprime (∏ q ∈ aux, q) := by
    rw [hQ]
    refine Nat.Coprime.mul_right ?_ ?_
    · rw [← ZMod.isUnit_iff_coprime, hkj]; exact isUnit_iff_ne_zero.2 hb0
    · rw [Nat.Coprime, Nat.ModEq.gcd_eq hk2, Nat.gcd_one_left]
  intro h
  have hval := auxSubsetChar_apply (fun q hq ↦ (haux q hq).1) hA hcop
  rw [h, MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).2 hcop),
    ← Finset.mul_prod_erase A _ hj, hJj,
    Finset.prod_eq_one (fun q hq ↦ by rw [hJq q (Finset.erase_subset_erase j hA hq)]; simp)]
    at hval
  norm_num at hval

/-- The expansion (6.8): for a prime `p` outside `aux`, the indicator of `J(p | q) ≠ -1` for all
`q ∈ aux` is the average of the characters `χ_A`, `A ⊆ aux`. -/
lemma indicator_eq_avg_auxSubsetChar {aux : Finset ℕ} (haux : ∀ q ∈ aux, q.Prime) {p : ℕ}
    (hp : p.Prime) (hpaux : ∀ q ∈ aux, q ≠ p) :
    (if ∀ q ∈ aux, jacobiSym p q ≠ -1 then (1 : ℂ) else 0) =
      (1 / 2 : ℂ) ^ #aux * ∑ A ∈ aux.powerset, auxSubsetChar aux A p := by
  have hcop : p.Coprime (∏ q ∈ aux, q) := Nat.Coprime.prod_right fun q hq ↦
    (Nat.coprime_primes hp (haux q hq)).2 (hpaux q hq).symm
  have hval : ∀ q ∈ aux, jacobiSym p q = 1 ∨ jacobiSym p q = -1 := fun q hq ↦
    jacobiSym.eq_one_or_neg_one (by
      rw [Int.gcd_natCast_natCast]; exact (Nat.coprime_primes hp (haux q hq)).2 (hpaux q hq).symm)
  rw [Finset.sum_congr rfl fun A hA ↦ auxSubsetChar_apply haux (mem_powerset.1 hA) hcop]
  have hexp := Finset.prod_one_add (f := fun q : ℕ ↦ (jacobiSym p q : ℂ)) aux
  rw [← hexp, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  split_ifs with h
  · refine (Finset.prod_eq_one fun q hq ↦ ?_).symm
    rcases hval q hq with h1 | h1
    · rw [h1]; norm_num
    · exact absurd h1 (h q hq)
  · push_neg at h
    obtain ⟨q, hq, hq1⟩ := h
    refine (Finset.prod_eq_zero hq ?_).symm
    rw [hq1]; norm_num

/-- `∑_{p ≤ N} log p / p ≤ log N (1 + log N)` (crude, through the harmonic sum). -/
lemma sum_log_div_le (P : Finset ℕ) {N : ℕ} (hP : P ⊆ Icc 1 N) :
    ∑ p ∈ P, Real.log p / p ≤ Real.log N * (1 + Real.log N) := by
  calc ∑ p ∈ P, Real.log p / p ≤ ∑ k ∈ Icc 1 N, Real.log k / k := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hP fun k _ _ ↦ ?_
        exact div_nonneg (Real.log_natCast_nonneg k) (Nat.cast_nonneg k)
    _ ≤ ∑ k ∈ Icc 1 N, Real.log N * (k : ℝ)⁻¹ := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
        have hkN : k ≤ N := (Finset.mem_Icc.1 hk).2
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right
          (Real.log_le_log (by exact_mod_cast hk1) (by exact_mod_cast hkN)) (by positivity)
    _ = Real.log N * harmonic N := by
        rw [← Finset.mul_sum, harmonic_eq_sum_Icc]
        push_cast
        rfl
    _ ≤ Real.log N * (1 + Real.log N) :=
        mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (Real.log_natCast_nonneg N)

/-- **The tail (readable (6.9)–(6.10)).** Let `aux` be a set of odd primes `q ≤ M`, `M ≥ 2`. The
primes `p ∈ (M, N]` with `J(p | q) ≠ -1` for every `q ∈ aux` carry
`∑ log p / p ≤ 2^{-#aux} log N (1 + log N) + 3 C log² (2 Q_aux N) / √M`. -/
theorem tail_sum_le {C : ℝ} (hC0 : 0 ≤ C) (hC : ExplicitBound C) {aux : Finset ℕ}
    (haux : ∀ q ∈ aux, q.Prime ∧ q ≠ 2) {M N : ℕ} (hM : 2 ≤ M) (hqM : ∀ q ∈ aux, q ≤ M) :
    ∑ p ∈ (Ioc M N).filter (fun p : ℕ ↦ p.Prime ∧ ∀ q ∈ aux, jacobiSym p q ≠ -1),
        Real.log p / p ≤
      (1 / 2) ^ #aux * (Real.log N * (1 + Real.log N)) +
        3 * (C * Real.log (2 * ((∏ q ∈ aux, q : ℕ) : ℝ) * N) ^ 2) / Real.sqrt M := by
  classical
  have hQpos : 0 < ∏ q ∈ aux, q := Finset.prod_pos fun q hq ↦ (haux q hq).1.pos
  haveI : NeZero (∏ q ∈ aux, q) := ⟨hQpos.ne'⟩
  set B := C * Real.log (2 * ((∏ q ∈ aux, q : ℕ) : ℝ) * N) ^ 2 with hBdef
  set H := Real.log N * (1 + Real.log N) with hHdef
  have hB : 0 ≤ B := by positivity
  have hsM : 0 < Real.sqrt M := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < M))
  have hPsub : (Ioc M N).filter Nat.Prime ⊆ Icc 1 N := fun p hp ↦ by
    simp only [mem_filter, mem_Ioc] at hp
    simp only [mem_Icc]; omega
  -- the sum as an average of character sums
  set G : Finset ℕ → ℂ := fun A ↦
    ∑ p ∈ (Ioc M N).filter Nat.Prime, auxSubsetChar aux A p * (Real.log p : ℂ) / p with hGdef
  have hpaux : ∀ p ∈ (Ioc M N).filter Nat.Prime, ∀ q ∈ aux, q ≠ p := by
    intro p hp q hq hqp
    simp only [mem_filter, mem_Ioc] at hp
    have := hqM q hq
    omega
  have hind : ∀ p ∈ (Ioc M N).filter Nat.Prime,
      (if ∀ q ∈ aux, jacobiSym p q ≠ -1 then (1 : ℂ) else 0) =
        (1 / 2 : ℂ) ^ #aux * ∑ A ∈ aux.powerset, auxSubsetChar aux A p := fun p hp ↦
    indicator_eq_avg_auxSubsetChar (fun q hq ↦ (haux q hq).1) (Finset.mem_filter.1 hp).2
      (hpaux p hp)
  have hcomplex : ((∑ p ∈ (Ioc M N).filter (fun p : ℕ ↦ p.Prime ∧ ∀ q ∈ aux, jacobiSym p q ≠ -1),
      Real.log p / p : ℝ) : ℂ) = (1 / 2 : ℂ) ^ #aux * ∑ A ∈ aux.powerset, G A := by
    rw [← Finset.filter_filter, Finset.sum_filter, Complex.ofReal_sum]
    calc ∑ p ∈ (Ioc M N).filter Nat.Prime,
          (((if ∀ q ∈ aux, jacobiSym p q ≠ -1 then Real.log p / p else 0 : ℝ)) : ℂ)
        = ∑ p ∈ (Ioc M N).filter Nat.Prime, (Real.log p : ℂ) / p *
            (if ∀ q ∈ aux, jacobiSym p q ≠ -1 then (1 : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          split_ifs <;> push_cast <;> ring
      _ = ∑ p ∈ (Ioc M N).filter Nat.Prime, (Real.log p : ℂ) / p *
            ((1 / 2 : ℂ) ^ #aux * ∑ A ∈ aux.powerset, auxSubsetChar aux A p) :=
          Finset.sum_congr rfl fun p hp ↦ by rw [hind p hp]
      _ = (1 / 2 : ℂ) ^ #aux * ∑ A ∈ aux.powerset, G A := by
          simp only [hGdef, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
          ring
  have hQ1 : (1 : ℝ) ≤ ((∏ q ∈ aux, q : ℕ) : ℝ) := by exact_mod_cast hQpos
  have hGle : ∀ A ∈ aux.powerset, ‖G A‖ ≤ (if A = ∅ then H else 0) + 3 * B / Real.sqrt M := by
    intro A hA
    have hAsub := mem_powerset.1 hA
    by_cases hA0 : A = ∅
    · rw [if_pos hA0]
      have h3 : 0 ≤ 3 * B / Real.sqrt M := by positivity
      refine le_trans ?_ (le_add_of_nonneg_right h3)
      calc ‖G A‖ ≤ ∑ p ∈ (Ioc M N).filter Nat.Prime,
            ‖auxSubsetChar aux A p * (Real.log p : ℂ) / p‖ := norm_sum_le _ _
        _ ≤ ∑ p ∈ (Ioc M N).filter Nat.Prime, Real.log p / p := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.log_natCast_nonneg p)]
          have h1 := DirichletCharacter.norm_le_one (auxSubsetChar aux A) (p : ZMod _)
          have h2 := Real.log_natCast_nonneg p
          have h3 : ‖auxSubsetChar aux A p‖ * Real.log p ≤ Real.log p := by nlinarith
          exact div_le_div_of_nonneg_right h3 (Nat.cast_nonneg _)
        _ ≤ H := sum_log_div_le _ hPsub
    · rw [if_neg hA0, zero_add]
      have hne : A.Nonempty := Finset.nonempty_iff_ne_empty.2 hA0
      have hχ := auxSubsetChar_ne_one haux hAsub hne
      set a : ℕ → ℂ := fun k ↦ if k.Prime then auxSubsetChar aux A k * (Real.log k : ℂ) else 0
        with hadef
      have hG : G A = ∑ k ∈ Ioc M N, a k / k := by
        simp only [hGdef, hadef, Finset.sum_filter, ite_div, zero_div]
      rw [hG]
      refine norm_sum_Ioc_div_le a hB (by omega) fun n hMn hnN ↦ ?_
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast le_trans hM hMn
      have h := hC (∏ q ∈ aux, q) (auxSubsetChar aux A) n hn2
      rw [if_neg hχ, sub_zero, Nat.floor_natCast] at h
      have hsum : ∑ k ∈ Icc 1 n, a k =
          ∑ p ∈ (Icc 1 n).filter Nat.Prime, auxSubsetChar aux A p * (Real.log p : ℂ) := by
        simp only [hadef, Finset.sum_filter]
      rw [hsum]
      refine h.trans ?_
      have hlog0 : 0 ≤ Real.log (2 * ((∏ q ∈ aux, q : ℕ) : ℝ) * n) :=
        Real.log_nonneg (by nlinarith)
      have hlogle : Real.log (2 * ((∏ q ∈ aux, q : ℕ) : ℝ) * n) ≤
          Real.log (2 * ((∏ q ∈ aux, q : ℕ) : ℝ) * N) :=
        Real.log_le_log (by nlinarith) (by gcongr)
      calc C * Real.sqrt n * Real.log (2 * ((∏ q ∈ aux, q : ℕ) : ℝ) * n) ^ 2 ≤
            C * Real.sqrt n * Real.log (2 * ((∏ q ∈ aux, q : ℕ) : ℝ) * N) ^ 2 := by gcongr
        _ = B * Real.sqrt n := by rw [hBdef]; ring
  have hLHS0 : 0 ≤ ∑ p ∈ (Ioc M N).filter (fun p : ℕ ↦ p.Prime ∧ ∀ q ∈ aux, jacobiSym p q ≠ -1),
      Real.log p / p :=
    Finset.sum_nonneg fun p _ ↦ div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
  have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  calc ∑ p ∈ (Ioc M N).filter (fun p : ℕ ↦ p.Prime ∧ ∀ q ∈ aux, jacobiSym p q ≠ -1),
        Real.log p / p
      = ‖((∑ p ∈ (Ioc M N).filter (fun p : ℕ ↦ p.Prime ∧ ∀ q ∈ aux, jacobiSym p q ≠ -1),
          Real.log p / p : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hLHS0]
    _ = ‖(1 / 2 : ℂ) ^ #aux * ∑ A ∈ aux.powerset, G A‖ := by rw [hcomplex]
    _ ≤ (1 / 2) ^ #aux * ∑ A ∈ aux.powerset, ‖G A‖ := by
        rw [norm_mul, norm_pow, h12]
        gcongr
        exact norm_sum_le _ _
    _ ≤ (1 / 2) ^ #aux * ∑ A ∈ aux.powerset, ((if A = ∅ then H else 0) + 3 * B / Real.sqrt M) := by
        gcongr with A hA
        exact hGle A hA
    _ = (1 / 2) ^ #aux * (H + 2 ^ #aux * (3 * B / Real.sqrt M)) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.empty_mem_powerset aux),
          Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
        push_cast
        ring
    _ = (1 / 2) ^ #aux * H + 3 * B / Real.sqrt M := by
        have h2 : (1 / 2 : ℝ) ^ #aux * 2 ^ #aux = 1 := by rw [← mul_pow]; norm_num
        rw [mul_add, ← mul_assoc ((1 / 2 : ℝ) ^ #aux) (2 ^ #aux), h2, one_mul]

end RealQuadraticHecke.AuxPrimes
