import K.Curve.RelDepthPairs
import K.Columns.RelJetExponentBound
import K.Selmer.RelThickSpacing

/-!
# Frobenius packing (port of compact `Data.exists_isFrobPacking`, `New/Curve/DepthPairs.lean`;
readable §10.5, (10.16)–(10.20), Fact B.34)

The pairing data for the partners `pk p j σ = (k T(p^j) k⁻¹) σ` of the jets, `k = KData.frobConj p`
(the conjugator given to `KHost.exists_hasLargeSplit_of_pairs`), with the rounding tolerance
`KData.J` in place of compact's `x⁴²`. The forced part is read with these partners
(`KData.forcedPart_eq`: conjugation by `k` preserves the nominal weights).

* `p > κ`: compact's branch, `i = 1`, `y_σ = min(n_{uσ}, ⌊(n_σ − c)/p⌋)` with `u = k T(p) k⁻¹`
  (readable (10.18)).
* `p ≤ κ` (readable (10.19)–(10.20)): `y_σ = ⌊n_σ/p^{i_σ}⌋` at the thick `σ` with a thick partner
  `u^{i_σ} σ`, `i_σ` odd, `i_σ < h_pack` (`KData.IsThickReturn`), and `0` elsewhere. There are no
  three thick places `σ, uⁱσ, uʲσ` with `0 < i < j ≤ 2 h_pack` (`KData.not_three_thick`): the
  `C`-component of `u` is that of `T(p)`, whose `q`-coordinate is `−p`, so the three-term exclusion
  (7.10) (`KData.three_term`) gives `(−p)ⁱ ≡ 1 mod q^S`, against lifting the exponent (7.14)
  (`pow_le_of_dvd_pow_sub_one`, `pow_mul_lt_q_pow`). This replaces compact's 2-tower exclusion
  (`two_pow_le_of_pow_eq_one`). At `p = d` no partner of a thick place is thick
  (`KData.ne_d_of_snd_eq`: all thick places lie over `c₀`, readable (7.15)).
* The horizon is `h_pack = ⌈log Q⌉` (`KData.hpack`; readable takes `⌊H_arc/2⌋`). The argument needs
  `2 h_pack ≤ H_arc` for the three-term exclusion and `κ ≤ e^{h_pack − 1}` for the tail; compact's
  termwise errors `c/(2p·2^e)` for `e < h_pack` need moreover `2^{h_pack} ≪ x₁/(x κ²)`, which holds
  for this horizon (readable's count `(h_pack + 4) b₂ ≤ c/(8κ)` holds for either).
-/

noncomputable section

open Nat Finset Real

namespace RealQuadraticHecke

namespace KData

variable {P : KParams} (D : KData P)

/-- The packing horizon `h_pack = ⌈log Q⌉` (readable §10.5). -/
def hpack : ℕ := ⌈D.logQ⌉₊

/-- The length `c = ⌈60 b/κ⌉` of the depth-loss integer (readable §10.5, `c_loss`). -/
def cLoss : ℕ := ⌈60 * D.b / D.k⌉₊

lemma depthLossInt_eq (n : ℕ) :
    D.depthLossInt n = (n - D.cLoss + 1).ascFactorial D.cLoss ^ 2 := rfl

lemma one_le_logQ : 1 ≤ D.logQ := by
  obtain ⟨s1, s2, -, -, -, s6⟩ := D.scale
  have hc := P.c_ge.1
  linarith

lemma hpack_mem : D.logQ ≤ D.hpack ∧ (D.hpack : ℝ) < D.logQ + 1 :=
  ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (by linarith [D.one_le_logQ])⟩

lemma two_mul_hpack_le : 2 * D.hpack ≤ D.harc := by
  have h1 := D.harc_mem.1
  have h2 := D.hpack_mem.2
  have h3 := D.one_le_logQ
  have : ((2 * D.hpack : ℕ) : ℝ) ≤ D.harc := by push_cast; linarith
  exact_mod_cast this

variable {p : ℕ} [hp : Fact p.Prime]

lemma padicValNat_mono_dvd {a b : ℕ} (hb : b ≠ 0) (h : a ∣ b) :
    padicValNat p a ≤ padicValNat p b :=
  (padicValNat_dvd_iff_le hb).1 (pow_padicValNat_dvd.trans h)

lemma padicValNat_factorial_eq (m : ℕ) :
    padicValNat p m ! = padicValNat p (m / p)! + m / p := by
  rw [← padicValNat_mul_div_factorial, padicValNat_factorial_mul]

/-- `v_p(m!) ≤ ⌊(m − c)/p⌋ + v_p(A²)` when `⌊(m − c)/p⌋ ≤ c` (readable (10.18): `v_p(l!) = q +
v_p(q!)`, `q! ∣ c! ∣ A`). -/
lemma padicValNat_factorial_le (m : ℕ) (hm : (m - D.cLoss) / p ≤ D.cLoss) :
    padicValNat p m ! ≤ (m - D.cLoss) / p + padicValNat p (D.depthLossInt m) := by
  set c := D.cLoss
  set A := (m - c + 1).ascFactorial c with hA
  have hA0 : A ≠ 0 := (Nat.ascFactorial_pos _ _).ne'
  have h1 : m ! ∣ (m - c)! * A := by
    rw [hA, Nat.factorial_mul_ascFactorial]
    exact Nat.factorial_dvd_factorial le_tsub_add
  have h2 := padicValNat_mono_dvd (p := p) (mul_ne_zero (Nat.factorial_ne_zero _) hA0) h1
  rw [padicValNat.mul (Nat.factorial_ne_zero _) hA0] at h2
  have h3 := padicValNat_factorial_eq (p := p) (m - c)
  have h4 : padicValNat p ((m - c) / p)! ≤ padicValNat p A :=
    padicValNat_mono_dvd hA0
      ((Nat.factorial_dvd_factorial hm).trans (Nat.factorial_dvd_ascFactorial _ _))
  have h5 : padicValNat p (D.depthLossInt m) = 2 * padicValNat p A := by
    rw [depthLossInt_eq, padicValNat.pow]
  omega

/-- `2 ⌊c/p⌋ ≤ v_p(A²)` (Legendre: `v_p(c!) ≥ ⌊c/p⌋`, `c! ∣ A`). -/
lemma div_le_padicValNat_depthLossInt (m : ℕ) :
    2 * (D.cLoss / p) ≤ padicValNat p (D.depthLossInt m) := by
  rw [depthLossInt_eq, padicValNat.pow]
  have h1 := padicValNat_mono_dvd (p := p) (Nat.ascFactorial_pos (m - D.cLoss) D.cLoss).ne'
    (Nat.factorial_dvd_ascFactorial (m - D.cLoss + 1) D.cLoss)
  have h2 := padicValNat_factorial_eq (p := p) D.cLoss
  omega

variable [PadicPlace p]

lemma pk_one (σ : D.Φ) : D.pk p 1 σ = D.u p * σ := rfl

/-- The `C`-component of `uⁱ σ` is `T(p)₁ⁱ σ₁` (`C` is commutative). -/
lemma fst_placeEquiv_u_pow_mul (i : ℕ) (σ : D.Φ) :
    (D.placeEquiv (D.u p ^ i * σ)).1 = (D.T p).1 ^ i * (D.placeEquiv σ).1 := by
  have hc : ∀ a b : D.C, a * b * a⁻¹ = b := fun a b ↦ by rw [mul_comm a b, mul_inv_cancel_right]
  rw [map_mul, map_pow, placeEquiv_u, Prod.fst_mul, Prod.pow_fst, Prod.fst_mul, Prod.fst_mul,
    Prod.fst_inv, hc]

lemma coprime_N₁_of (h : chiK P.d p ≠ 1) : p.Coprime D.N₁ :=
  (Nat.coprime_or_dvd_of_prime hp.out _).resolve_right fun h' ↦
    D.not_dvd_N₀_mul_A hp.out h (dvd_N₀_mul_A_of_dvd_N₁ hp.out h')

/-- The `q`-coordinate of `T(p) = c_M F_p` is `−p`. -/
lemma val_T_fst_q (h : chiK P.d p ≠ 1) :
    (((D.T p).1.1.1 : (ZMod (P.q ^ D.S))ˣ) : ZMod (P.q ^ D.S)) = -(p : ZMod (P.q ^ D.S)) := by
  have h1 := frobC_q_val (D := D) (D.coprime_N₁_of h)
  simp only [T, frob, cM, KParams.cM, KParams.negC, Prod.fst_mul, Units.val_mul, Units.val_neg,
    Units.val_one, h1, neg_one_mul]

/-- **No three thick places on a short Frobenius arc** (readable §10.5: "three thick places in the
core projection within length `2 h_pack`"): for `(p/d) ≠ 1`, `p ≤ κ`, `0 < i < j ≤ 2 h_pack`, the
places `σ, uⁱσ, uʲσ` are not all thick. The three-term exclusion (7.10) on the `q`-component gives
`(−p)ⁱ ≡ 1 mod q^S`, and lifting the exponent (7.14) excludes it. -/
lemma not_three_thick (h : chiK P.d p ≠ 1) (hpk : p ≤ D.k) {i j : ℕ} (hi : 0 < i) (hij : i < j)
    (hj : j ≤ 2 * D.hpack) {s : D.Φ} (h0 : s ∈ D.thickΦ) (h1 : D.u p ^ i * s ∈ D.thickΦ)
    (h2 : D.u p ^ j * s ∈ D.thickΦ) : False := by
  rw [mem_thickΦ, mem_thickΓ_iff'] at h0 h1 h2
  rw [fst_placeEquiv_u_pow_mul] at h1 h2
  have hjh := D.two_mul_hpack_le
  set g := (D.T p).1 with hg
  set σ := (D.placeEquiv s).1
  have key := D.three_term i j hi hij (by omega) σ h0.1 (g ^ i * σ) h1.1 (g ^ j * σ) h2.1 (by
    simp only [mul_div_cancel_right, Prod.pow_fst, ← pow_mul, mul_comm i j])
  simp only [mul_div_cancel_right, Prod.pow_fst] at key
  have h3 : (p : ZMod (P.q ^ D.S)) ^ (2 * i) = 1 := by
    have e1 := congrArg (fun x : (ZMod (P.q ^ D.S))ˣ ↦ (x : ZMod (P.q ^ D.S)) ^ 2) key
    simp only [Units.val_pow_eq_pow_val, hg, val_T_fst_q D h, Units.val_one, one_pow] at e1
    rw [pow_mul, ← neg_sq, ← pow_mul, mul_comm 2 i, pow_mul]
    exact e1
  have hdvd : P.q ^ D.S ∣ p ^ (2 * i) - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hp.out.pos), Nat.cast_pow,
      Nat.cast_one, h3, sub_self]
  have hpq : ¬P.q ∣ p := fun hd ↦ by
    have e := (Nat.prime_dvd_prime_iff_eq P.q_prime hp.out).1 hd
    exact D.not_dvd_N₀_mul_A hp.out h (by rw [← e]; exact P.q_dvd_N₀.mul_right _)
  have hle := pow_le_of_dvd_pow_sub_one P.q_prime P.q_odd hp.out.one_lt hpq (by omega) hdvd
  have hlt := pow_mul_lt_q_pow D (l := p) (i := i)
    (hpk.trans (Nat.le_mul_of_pos_right _ D.t_odd.pos)) (by omega)
  exact lt_irrefl _ (hle.trans_lt hlt)

variable (p) in
/-- `σ` is thick with a thick partner `uᵉ σ`, `e` odd, `e < h_pack`, `p ≠ d` (readable §10.5). -/
def IsThickReturn (s : D.Φ) (e : ℕ) : Prop :=
  e < D.hpack ∧ Odd e ∧ p ≠ P.d ∧ s ∈ D.thickΦ ∧ D.u p ^ e * s ∈ D.thickΦ

/-- **Frobenius packing** (compact `Data.exists_isFrobPacking`; readable §10.5, (10.18)–(10.20)): let
`w(σ) ≤ n_σ ≤ w(σ) + J`, `(p/d) ≠ 1`, `L = F(p) + ∑ v_p(A_σ²)` (`KData.depthLossInt`). Some `i, y`,
admissible for the partners `pk p j` (`IsFrobPacking`), have `(p/d) = −1`, `i = 1`,
`∑ (v_p(n_σ!) − y_σ) ≤ L`, or else `∑ ((1/(p−1) − ρ_p) n_σ + 4 b₂ − y_σ) ≤ L`. -/
lemma exists_isFrobPacking {n : D.Φ → ℕ}
    (hn : ∀ σ : D.Φ, D.nominalWeight σ ≤ n σ ∧ (n σ : ℝ) ≤ D.nominalWeight σ + D.J)
    (h : chiK P.d p ≠ 1) : ∃ i y : D.Φ → ℕ,
    IsFrobPacking P.d p (fun j v ↦ D.pk p j v) n i y ∧
    let L := D.forcedPart p + ∑ s, (padicValNat p (D.depthLossInt (n s)) : ℝ)
    (chiK P.d p = -1 ∧ i = 1 ∧ ∑ s, ((padicValNat p (n s)! : ℝ) - y s) ≤ L) ∨
      ∑ s, ((1 / (p - 1) - nonsplitWeight P.d p) * n s + D.b₂ * 4 - y s) ≤ L := by
  have hp13 : 13 ≤ p := P.thirteen_le_of_chiK_ne_one hp.out h
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp13' : (13 : ℝ) ≤ p := by exact_mod_cast hp13
  have hk0 : (0 : ℝ) < D.k := by exact_mod_cast D.k_pos
  have hb0 : (0 : ℝ) < D.b := exp_pos _
  have hc60 : 60 * D.b / D.k ≤ D.cLoss := Nat.le_ceil _
  have hJc : D.J ≤ D.cLoss := (D.le_of_hasLogBound : D.J ≤ 60 * D.b / D.k).trans hc60
  have hJa : D.J + 1 ≤ D.a / D.x₁ := D.le_of_hasLogBound
  have hJ0 : 0 ≤ D.J := (exp_pos _).le
  have hn2 : ∀ σ : D.Φ, (n σ : ℝ) ≤ 2 * D.b := fun σ ↦ (hn σ).2.trans (D.nominalWeight_add_le _)
  have hnc : ∀ σ : D.Φ, ((n σ - D.cLoss : ℕ) : ℝ) ≤ D.nominalWeight σ := by
    intro σ
    rcases le_or_gt D.cLoss (n σ) with hcs | hcs
    · rw [Nat.cast_sub hcs]; linarith [(hn σ).2]
    · rw [Nat.sub_eq_zero_of_le hcs.le, Nat.cast_zero]; exact D.nominalWeight_nonneg _
  simp only [forcedPart_eq (p := p)]
  by_cases hkp : D.k < p
  · /- `p > κ` (readable (10.18)) -/
    have hχ : chiK P.d p = -1 := by
      rcases chiK_cases P.d p with ⟨hpd, -⟩ | ⟨-, h1 | h1⟩
      · exfalso
        have hd : (P.d : ℝ) ≤ D.k := P.c_ge.2.2.2.1.trans D.le_of_hasLogBound
        have hd' : P.d ≤ D.k := by exact_mod_cast hd
        omega
      · exact absurd h1 h
      · exact h1
    have h0 : ∀ s, (n s - D.cLoss) / p ≤ D.cLoss := by
      intro s
      have h1 : (((n s - D.cLoss) / p : ℕ) : ℝ) ≤ (n s : ℝ) / p :=
        Nat.cast_div_le.trans (div_le_div_of_nonneg_right
          (by exact_mod_cast Nat.sub_le _ _) hp0.le)
      have hkp' : (D.k : ℝ) < p := by exact_mod_cast hkp
      have h2 : (n s : ℝ) / p ≤ 2 * D.b / D.k := by
        rw [div_le_div_iff₀ hp0 hk0]
        nlinarith [mul_le_mul_of_nonneg_right (hn2 s) hk0.le,
          mul_le_mul_of_nonneg_left hkp'.le (by positivity : (0 : ℝ) ≤ 2 * D.b)]
      have h3 : 2 * D.b / D.k ≤ 60 * D.b / D.k := by gcongr <;> norm_num
      exact_mod_cast h1.trans (h2.trans (h3.trans hc60))
    refine ⟨fun _ ↦ 1, fun s ↦ min (n (D.pk p 1 s)) ((n s - D.cLoss) / p), ⟨?_, ?_, ?_⟩,
      .inl ⟨hχ, rfl, ?_⟩⟩
    · intro σ _; exact ⟨odd_one, hχ⟩
    · intro σ t j hj _ _ hodd
      obtain rfl : j = 0 := by simpa using hj
      exact absurd hodd (by simp)
    · intro t
      simp only [pow_one]
      rw [Finset.sum_filter, Finset.sum_eq_single ((D.u p)⁻¹ * t)]
      · have e1 : D.pk p 1 ((D.u p)⁻¹ * t) = t := by rw [pk_one, mul_inv_cancel_left]
        rw [if_pos e1, e1]
        have a1 : p * min (n (D.pk p 1 t)) ((n t - D.cLoss) / p) ≤ n t - D.cLoss :=
          (Nat.mul_le_mul_left _ (min_le_right _ _)).trans (Nat.mul_div_le _ _)
        have a2 := min_le_left (n t) ((n ((D.u p)⁻¹ * t) - D.cLoss) / p)
        have a3 := (min_le_right (n t) ((n ((D.u p)⁻¹ * t) - D.cLoss) / p)).trans
          (h0 ((D.u p)⁻¹ * t))
        generalize p * min (n (D.pk p 1 t)) ((n t - D.cLoss) / p) = X at a1 ⊢
        generalize min (n t) ((n ((D.u p)⁻¹ * t) - D.cLoss) / p) = Y at a2 a3 ⊢
        omega
      · intro σ _ hσ
        rw [if_neg]
        intro hσ'
        apply hσ
        rw [← hσ', pk_one, inv_mul_cancel_left]
      · simp
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      have hB : (((n s - D.cLoss) / p : ℕ) : ℝ) ≤ D.nominalWeight s / p :=
        Nat.cast_div_le.trans (div_le_div_of_nonneg_right (hnc s) hp0.le)
      have hA : D.nominalWeight (D.pk p 1 s) ≤ n (D.pk p 1 s) := (hn _).1
      have hv : (padicValNat p (n s)! : ℝ) ≤
          (((n s - D.cLoss) / p : ℕ) : ℝ) + (padicValNat p (D.depthLossInt (n s)) : ℝ) := by
        exact_mod_cast D.padicValNat_factorial_le (n s) (h0 s)
      have hask : max (D.nominalWeight s / p - D.nominalWeight (D.pk p 1 s)) 0 ≤
          D.localAskK p (D.nominalWeight s) s := by
        have hle := (D.summable_localAskK h (D.nominalWeight s) s).le_tsum 1 (fun e _ ↦ by
          by_cases he : 0 < e ∧ (Odd e ∨ p = P.d) <;> simp [he])
        simp only [zero_lt_one, odd_one, true_or, and_self, ↓reduceIte, pow_one] at hle
        have e1 : D.localAskK p (D.nominalWeight s) s = ∑' e : ℕ, ite (0 < e ∧ (Odd e ∨ p = P.d))
            (max (D.nominalWeight s / p ^ e - D.nominalWeight (D.pk p e s)) 0) 0 := by
          rw [localAskK, hχ]; norm_num
        rw [e1]
        exact hle
      have hmin : (((n s - D.cLoss) / p : ℕ) : ℝ) -
          ((min (n (D.pk p 1 s)) ((n s - D.cLoss) / p) : ℕ) : ℝ) ≤
          max (D.nominalWeight s / p - D.nominalWeight (D.pk p 1 s)) 0 := by
        rcases le_total (n (D.pk p 1 s)) ((n s - D.cLoss) / p) with hle | hle
        · rw [min_eq_left hle]; exact (by linarith : _ ≤ _).trans (le_max_left _ _)
        · rw [min_eq_right hle, sub_self]; exact le_max_right _ _
      linarith
  · /- `p ≤ κ` (readable (10.19)–(10.20)) -/
    push_neg at hkp
    classical
    have hχ' : p ≠ P.d → chiK P.d p = -1 := fun hpd ↦ by
      rcases chiK_cases P.d p with ⟨hpd', -⟩ | ⟨-, h1 | h1⟩
      · exact absurd hpd' hpd
      · exact absurd h1 h
      · exact h1
    have hQ : ∀ s e e', D.IsThickReturn p s e → D.IsThickReturn p s e' → e = e' := by
      intro s e e' h1 h2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact D.not_three_thick h hkp h1.2.1.pos hlt (by have := h2.1; omega) h1.2.2.2.1
          h1.2.2.2.2 h2.2.2.2.2
      · exact D.not_three_thick h hkp h2.2.1.pos hlt (by have := h1.1; omega) h1.2.2.2.1
          h2.2.2.2.2 h1.2.2.2.2
    obtain ⟨i, y, hy0, hyQ, hyle⟩ : ∃ i y : D.Φ → ℕ,
        (∀ s, y s ≠ 0 → D.IsThickReturn p s (i s)) ∧
        (∀ s e, D.IsThickReturn p s e → i s = e ∧ y s = n s / p ^ e) ∧
        (∀ s, p ^ i s * y s ≤ n s) := by
      refine ⟨fun s ↦ if hs : ∃ e, D.IsThickReturn p s e then hs.choose else 0,
        fun s ↦ if ∃ e, D.IsThickReturn p s e then
          n s / p ^ (if hs : ∃ e, D.IsThickReturn p s e then hs.choose else 0) else 0,
        ?_, ?_, ?_⟩
      · intro s hs
        by_cases he : ∃ e, D.IsThickReturn p s e
        · simp only [dif_pos he]; exact he.choose_spec
        · simp [he] at hs
      · intro s e hse
        have he : ∃ e, D.IsThickReturn p s e := ⟨e, hse⟩
        have hie : he.choose = e := hQ s _ _ he.choose_spec hse
        simp only [dif_pos he, if_pos he, hie, and_self]
      · intro s
        by_cases he : ∃ e, D.IsThickReturn p s e
        · simp only [if_pos he]; exact Nat.mul_div_le _ _
        · simp [he]
    have hb : ∀ σ t, ∀ j < i σ, y σ ≠ 0 → y t ≠ 0 → Odd j → D.pk p j t ≠ D.pk p (i σ) σ := by
      intro σ t j hj hσ ht hodd heq
      have Qσ := hy0 σ hσ
      have Qt := hy0 t ht
      rw [D.pk_odd hodd, D.pk_odd Qσ.2.1] at heq
      have ht' : t = D.u p ^ (i σ - j) * σ := by
        have e1 : D.u p ^ i σ = D.u p ^ j * D.u p ^ (i σ - j) := by
          rw [← pow_add, Nat.add_sub_cancel' hj.le]
        rw [e1, mul_assoc] at heq
        exact mul_left_cancel heq
      exact D.not_three_thick h hkp (by omega) (Nat.sub_lt Qσ.2.1.pos hodd.pos)
        (by have := Qσ.1; omega) Qσ.2.2.2.1 (by rw [← ht']; exact Qt.2.2.2.1) Qσ.2.2.2.2
    refine ⟨i, y, ⟨fun σ hσ ↦ ⟨(hy0 σ hσ).2.1, hχ' (hy0 σ hσ).2.2.1⟩,
      fun σ t j hj hσ ht hodd ↦ hb σ t j hj hσ ht hodd, ?_⟩, .inr ?_⟩
    · intro t
      by_cases hall : ∀ σ, D.pk p (i σ) σ = t → y σ = 0
      · rw [Finset.sum_eq_zero (fun σ hσ ↦ hall σ (Finset.mem_filter.1 hσ).2), add_zero]
        exact hyle t
      · push_neg at hall
        obtain ⟨s, hst, hs⟩ := hall
        have Qs := hy0 s hs
        have hst' : D.u p ^ i s * s = t := by rw [← D.pk_odd Qs.2.1]; exact hst
        have hyt : y t = 0 := by
          by_contra hyt
          have Qt := hy0 t hyt
          have h3 : D.u p ^ (i t + i s) * s ∈ D.thickΦ := by
            rw [pow_add, mul_assoc, hst']; exact Qt.2.2.2.2
          exact D.not_three_thick h hkp Qs.2.1.pos (by have := Qt.2.1.pos; omega)
            (by have := Qs.1; have := Qt.1; omega) Qs.2.2.2.1
            (by rw [hst']; exact Qt.2.2.2.1) h3
        rw [hyt, mul_zero, zero_add, Finset.sum_eq_single_of_mem s
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, hst⟩)]
        · have hts : t ∈ D.thickΦ := by rw [← hst']; exact Qs.2.2.2.2
          have h1 : (y s : ℝ) ≤ n s / p := by
            rw [(hyQ s (i s) Qs).2]
            have hpi : (p : ℝ) ≤ (p : ℝ) ^ i s := le_self_pow₀ hp1.le Qs.2.1.pos.ne'
            calc ((n s / p ^ i s : ℕ) : ℝ) ≤ (n s : ℝ) / ((p ^ i s : ℕ) : ℝ) := Nat.cast_div_le
              _ = (n s : ℝ) / (p : ℝ) ^ i s := by rw [Nat.cast_pow]
              _ ≤ n s / p := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hp0 hpi
          have h2 : (n s : ℝ) / p ≤ D.b := by
            rw [div_le_iff₀ hp0]
            nlinarith [hn2 s, mul_le_mul_of_nonneg_left hp13' hb0.le]
          have h3 : D.b ≤ D.nominalWeight t := by
            rw [mem_thickΦ] at hts
            simp only [nominalWeight, scaleAt, if_pos hts]
            rw [le_div_iff₀ (exp_pos _), mul_comm]
            exact D.xb_le_a
          have h4 := (hn t).1
          exact_mod_cast h1.trans (h2.trans (h3.trans h4))
        · intro σ hσ hne
          by_contra hyσ
          have Qσ := hy0 σ hyσ
          have hσt : D.pk p (i σ) σ = t := (Finset.mem_filter.1 hσ).2
          rcases lt_trichotomy (i σ) (i s) with hlt | heq | hgt
          · exact hb s σ (i σ) hlt hs hyσ Qσ.2.1 (hσt.trans hst.symm)
          · apply hne
            rw [D.pk_odd Qσ.2.1, heq, ← hst'] at hσt
            exact mul_left_cancel hσt
          · exact hb σ s (i s) hgt hyσ hs Qs.2.1 (hst.trans hσt.symm)
    · /- the numerical bound (10.19)–(10.20) -/
      have hθ : ∀ e ≤ D.hpack, 2 * (D.b₂ + D.a / D.x₁) ≤ D.cLoss / p / 2 / 2 ^ e := by
        intro e he
        have hG : 2 * (D.b₂ + D.a / D.x₁) ≤ 60 * D.b / D.k / D.k / 2 / exp (D.logQ + 1) :=
          D.le_of_hasLogBound
        have h2e : (2 : ℝ) ^ e ≤ exp (D.logQ + 1) := by
          have e1 : (2 : ℝ) ^ e ≤ 2 ^ D.hpack := pow_le_pow_right₀ (by norm_num) he
          have e2 : (2 : ℝ) ^ D.hpack ≤ exp 1 ^ D.hpack :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
          rw [Real.exp_one_pow] at e2
          exact e1.trans (e2.trans (exp_le_exp.2 D.hpack_mem.2.le))
        have hkp' : (p : ℝ) ≤ D.k := by exact_mod_cast hkp
        refine hG.trans ?_
        gcongr
      have hk' : (D.k : ℝ) ≤ exp (D.logQ - 1) := D.le_of_hasLogBound
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      set c := D.cLoss
      have hax : 1 ≤ D.a / D.x₁ := by linarith
      have hb₂ : (0 : ℝ) ≤ D.b₂ := Nat.cast_nonneg _
      -- the termwise comparison
      have hterm : ∀ e : ℕ, ite (0 < e ∧ (Odd e ∨ p = P.d)) ((n s : ℝ) / p ^ e) 0 ≤
          ite (0 < e ∧ (Odd e ∨ p = P.d))
            (max (D.nominalWeight s / p ^ e - D.nominalWeight (D.pk p e s)) 0) 0 +
            (if e = i s then (y s : ℝ) else 0) + (c : ℝ) / p / 2 / 2 ^ e := by
        intro e
        have hg : 0 ≤ (c : ℝ) / p / 2 / 2 ^ e := by positivity
        have hy' : 0 ≤ (if e = i s then (y s : ℝ) else 0) := by split_ifs <;> positivity
        by_cases hlive : 0 < e ∧ (Odd e ∨ p = P.d)
        swap
        · simp only [if_neg hlive]; linarith
        simp only [if_pos hlive]
        have hmax := le_max_right (D.nominalWeight s / p ^ e - D.nominalWeight (D.pk p e s)) 0
        have hpe : (1 : ℝ) ≤ (p : ℝ) ^ e := one_le_pow₀ hp1.le
        by_cases he : D.hpack ≤ e
        · -- the tail beyond the horizon
          have he1 : 1 ≤ e := hlive.1
          have hpe' : (D.k : ℝ) * 2 ^ (e - 1) ≤ (p : ℝ) ^ (e - 1) := by
            have e1 : exp ((e - 1 : ℕ) : ℝ) ≤ ((p : ℝ) / 2) ^ (e - 1) := by
              rw [← Real.exp_one_pow]
              exact pow_le_pow_left₀ (exp_pos _).le
                (by linarith [Real.exp_one_lt_d9]) _
            have e2 : D.logQ - 1 ≤ ((e - 1 : ℕ) : ℝ) := by
              rw [Nat.cast_sub he1, Nat.cast_one]
              have : (D.hpack : ℝ) ≤ e := by exact_mod_cast he
              linarith [D.hpack_mem.1]
            have e3 := hk'.trans ((exp_le_exp.2 e2).trans e1)
            rw [div_pow, le_div_iff₀ (by positivity)] at e3
            exact e3
          have hc' : 60 * D.b ≤ c * D.k := by
            rw [div_le_iff₀ hk0] at hc60; linarith
          have hpow : (p : ℝ) ^ e = (p : ℝ) ^ (e - 1) * p := by
            rw [← pow_succ, Nat.sub_add_cancel he1]
          have h2pow : (2 : ℝ) ^ e = 2 ^ (e - 1) * 2 := by
            rw [← pow_succ, Nat.sub_add_cancel he1]
          have key : (n s : ℝ) * (4 * 2 ^ (e - 1)) ≤ c * (p : ℝ) ^ (e - 1) := by
            calc (n s : ℝ) * (4 * 2 ^ (e - 1)) ≤ 2 * D.b * (4 * 2 ^ (e - 1)) := by
                  gcongr; exact hn2 s
              _ = 8 * D.b * 2 ^ (e - 1) := by ring
              _ ≤ c * D.k * 2 ^ (e - 1) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              _ = c * (D.k * 2 ^ (e - 1)) := by ring
              _ ≤ c * (p : ℝ) ^ (e - 1) := by gcongr
          have htail : (n s : ℝ) / p ^ e ≤ (c : ℝ) / p / 2 / 2 ^ e := by
            rw [hpow, h2pow, div_le_iff₀ (by positivity)]
            have e4 : (c : ℝ) / p / 2 / (2 ^ (e - 1) * 2) * ((p : ℝ) ^ (e - 1) * p) =
                c * (p : ℝ) ^ (e - 1) / (4 * 2 ^ (e - 1)) := by
              field_simp
              ring
            rw [e4, le_div_iff₀ (by positivity)]
            exact key
          linarith
        push_neg at he
        have hθe := hθ e he.le
        by_cases hth : s ∈ D.thickΦ ∧ D.pk p e s ∈ D.thickΦ
        · -- a thick return: `e = i_σ` and `y_σ = ⌊n_σ/p^e⌋`
          have hpd : p ≠ P.d := by
            apply D.ne_d_of_snd_eq (e := e) (σ := s)
            have a1 := hth.1
            have a2 := hth.2
            rw [mem_thickΦ, mem_thickΓ_iff'] at a1 a2
            rw [a1.2, a2.2]
          have hodd : Odd e := hlive.2.resolve_right hpd
          have Qse : D.IsThickReturn p s e :=
            ⟨he, hodd, hpd, hth.1, by rw [← D.pk_odd hodd]; exact hth.2⟩
          obtain ⟨hie, hye⟩ := hyQ s e Qse
          rw [if_pos hie.symm, hye]
          have hfl := Nat.sub_one_lt_floor ((n s : ℝ) / ((p ^ e : ℕ) : ℝ))
          rw [Nat.floor_div_eq_div] at hfl
          push_cast at hfl
          linarith
        · -- otherwise `n_σ/p^e ≤ max(w(σ)/p^e − w(T_e σ), 0) + a/x₁ + J`
          have hw : D.nominalWeight s / p ^ e ≤
              max (D.nominalWeight s / p ^ e - D.nominalWeight (D.pk p e s)) 0 + D.a / D.x₁ := by
            rcases not_and_or.1 hth with hs | hs
            · rw [D.nominalWeight_of_not_thick hs]
              have e1 : D.a / D.x₁ / (p : ℝ) ^ e ≤ D.a / D.x₁ := div_le_self (by linarith) hpe
              have e2 := le_max_right (D.a / D.x₁ / (p : ℝ) ^ e - D.nominalWeight (D.pk p e s)) 0
              linarith
            · rw [D.nominalWeight_of_not_thick hs]
              linarith [le_max_left (D.nominalWeight s / p ^ e - D.a / D.x₁) 0]
          have hns : (n s : ℝ) / p ^ e ≤ D.nominalWeight s / p ^ e + D.J := by
            have e1 : (n s : ℝ) / p ^ e ≤ (D.nominalWeight s + D.J) / p ^ e :=
              div_le_div_of_nonneg_right (hn s).2 (by positivity)
            have e2 : D.J / (p : ℝ) ^ e ≤ D.J := div_le_self hJ0 hpe
            rw [add_div] at e1
            linarith
          linarith
      have S0 : HasSum (fun e : ℕ ↦ ite (0 < e ∧ (Odd e ∨ p = P.d)) ((n s : ℝ) / p ^ e) 0)
          (2 / (1 - chiK P.d p) * n s * (1 / (p - 1) - nonsplitWeight P.d p)) :=
        hasSum_live_inv_pow h _
      have S1 : HasSum (fun e : ℕ ↦ ite (0 < e ∧ (Odd e ∨ p = P.d))
          (max (D.nominalWeight s / p ^ e - D.nominalWeight (D.pk p e s)) 0) 0)
          (∑' e : ℕ, ite (0 < e ∧ (Odd e ∨ p = P.d))
            (max (D.nominalWeight s / p ^ e - D.nominalWeight (D.pk p e s)) 0) 0) :=
        (D.summable_localAskK h _ s).hasSum
      have S2 : HasSum (fun e : ℕ ↦ if e = i s then (y s : ℝ) else 0) (y s : ℝ) :=
        hasSum_ite_eq _ _
      have S3 : HasSum (fun e : ℕ ↦ (c : ℝ) / p / 2 / 2 ^ e) ((c : ℝ) / p) :=
        hasSum_geometric_two' _
      have hsum := hasSum_le hterm S0 ((S1.add S2).add S3)
      have hv' : 2 * ((c : ℝ) / p - 1) ≤ (padicValNat p (D.depthLossInt (n s)) : ℝ) := by
        have hfl := Nat.sub_one_lt_floor ((c : ℝ) / (p : ℝ))
        rw [Nat.floor_div_eq_div] at hfl
        have hv : (2 * (c / p) : ℕ) ≤ padicValNat p (D.depthLossInt (n s)) :=
          D.div_le_padicValNat_depthLossInt (n s)
        have hv2 : ((2 * (c / p) : ℕ) : ℝ) ≤ (padicValNat p (D.depthLossInt (n s)) : ℝ) := by
          exact_mod_cast hv
        push_cast at hv2
        linarith
      have hθ0 := hθ 0 (Nat.zero_le _)
      rw [pow_zero, div_one] at hθ0
      have hy0' : (0 : ℝ) ≤ y s := Nat.cast_nonneg _
      simp only [localAskK]
      rcases chiK_cases P.d p with ⟨-, hχ⟩ | ⟨-, hχ | hχ⟩
      · rw [hχ] at hsum ⊢; norm_num at hsum ⊢; linarith
      · exact absurd hχ h
      · rw [hχ] at hsum ⊢; norm_num at hsum ⊢; linarith

end KData

end RealQuadraticHecke
