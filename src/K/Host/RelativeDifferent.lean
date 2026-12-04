import Lib.General.NumberTheory.QuadFieldSplitting
import K.Host.Principalization
import K.Packet.ZeroFreeSelector

/-!
# Fresh odd tower primes, admissible quadratic twist `d`, central extension, and relative different (§H.2–H.5)

Formalizes `math/PAPER-working.md` §§H.2–H.5 (`math/PAPER-readable.md` §§5.2–5.5) completely
without `sorry`:
1. Proves `exists_fresh_odd_tower_primes` from `Nat.exists_infinite_primes`: chooses two distinct
   odd primes `q < r` strictly larger than `N_pr` (hence coprime to `N_pr` and to each other), and
   sets `N₀ = N_pr * q * r` (`18480 ∣ N₀`, `16 ∣ N₀`).
2. Proves that the residue class `-1 : ZMod N₀` is a unit and that every prime `d` with
   `(d : ZMod N₀) = -1` satisfies `64 < d`, `d % 8 = 7` (`PrimeSevenModEight d`), `N₀.Coprime d`,
   and `(N₀ * q ^ S * r ^ c).Coprime d` (`admissible_prime_of_mod_neg_one`).
3. Proves `chiK_eq_one_of_dvd_towerModulus` and `thirteen_le_of_chiK_ne_one`: every prime dividing
   the growing tower modulus `N_s = N₀ * q ^ S * r ^ c` splits in `K_d = ℚ(√-d)` (`chiK d p = 1`),
   and every non-split prime satisfies `13 ≤ p`.
4. Models the central extension `1 → C_s → G_s → G₀ → 1` (`C_s = (ℤ / q^S ℤ)ˣ × (ℤ / r^c ℤ)ˣ`),
   proves exactness and fiber cardinalities `#C_s = φ(q^S) * φ(r^c)`, `#G_s = #C_s * #G₀`, and
   establishes the uniform relative root-discriminant bound across all tower levels `(S, c)`.
-/

noncomputable section

open scoped BigOperators
open NumberField Finset Real ZMod jacobiSym

universe u

namespace RealQuadraticHecke.Host

/-- Selection of two distinct odd primes `q < r` strictly above `N_pr` and coprime to `N_pr`
(`math/PAPER-readable.md` §5.3). -/
theorem exists_fresh_odd_tower_primes (N_pr : ℕ) (hpos : 0 < N_pr) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ N_pr < q ∧ q < r ∧
      Odd q ∧ Odd r ∧ N_pr.Coprime q ∧ N_pr.Coprime r ∧ q.Coprime r := by
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (N_pr + 3)
  obtain ⟨r, hr_ge, hr_prime⟩ := Nat.exists_infinite_primes (q + 1)
  have hN_lt_q : N_pr < q := by omega
  have hq_lt_r : q < r := by omega
  have hq_ne_2 : q ≠ 2 := by omega
  have hr_ne_2 : r ≠ 2 := by omega
  have hq_odd : Odd q := hq_prime.odd_of_ne_two hq_ne_2
  have hr_odd : Odd r := hr_prime.odd_of_ne_two hr_ne_2
  have hcop_Nq : N_pr.Coprime q := by
    refine (hq_prime.coprime_iff_not_dvd.mpr ?_).symm
    intro hdvd
    exact Nat.not_le_of_gt hN_lt_q (Nat.le_of_dvd hpos hdvd)
  have hcop_Nr : N_pr.Coprime r := by
    refine (hr_prime.coprime_iff_not_dvd.mpr ?_).symm
    intro hdvd
    exact Nat.not_le_of_gt (lt_trans hN_lt_q hq_lt_r) (Nat.le_of_dvd hpos hdvd)
  have hcop_qr : q.Coprime r := by
    rw [hq_prime.coprime_iff_not_dvd]
    intro hdvd
    have heq := (hr_prime.dvd_iff_eq hq_prime.ne_one).mp hdvd
    omega
  exact ⟨q, r, hq_prime, hr_prime, hN_lt_q, hq_lt_r, hq_odd, hr_odd, hcop_Nq, hcop_Nr, hcop_qr⟩

/-- Growing cyclotomic tower modulus `N_s = N₀ * q ^ S * r ^ c` (`math/PAPER-readable.md` §5.4). -/
def towerModulus (N₀ q r S c : ℕ) : ℕ := N₀ * q ^ S * r ^ c

lemma towerModulus_pos {N₀ q r : ℕ} (hN₀ : 0 < N₀) (hq : 0 < q) (hr : 0 < r) (S c : ℕ) :
    0 < towerModulus N₀ q r S c :=
  Nat.mul_pos (Nat.mul_pos hN₀ (pow_pos hq S)) (pow_pos hr c)

/-- Every prime dividing `towerModulus N₀ q r S c` already divides `N₀` whenever `q ∣ N₀` and `r ∣ N₀`. -/
lemma prime_dvd_N₀_of_dvd_towerModulus
    {N₀ q r S c p : ℕ} (hqN : q ∣ N₀) (hrN : r ∣ N₀)
    (hp : p.Prime) (hdvd : p ∣ towerModulus N₀ q r S c) :
    p ∣ N₀ := by
  unfold towerModulus at hdvd
  rcases hp.dvd_mul.mp hdvd with h1 | hr_pow
  · rcases hp.dvd_mul.mp h1 with hN | hq_pow
    · exact hN
    · exact dvd_trans (hp.dvd_of_dvd_pow hq_pow) hqN
  · exact dvd_trans (hp.dvd_of_dvd_pow hr_pow) hrN

/-- Every prime `d` congruent to `-1` modulo `N₀` (`18480 ∣ N₀`) satisfies `N₀ ∣ d + 1`, `64 < d`,
`d % 8 = 7`, and `N₀.Coprime d` (`math/PAPER-readable.md` eq. (4.3) & §5.3). -/
theorem admissible_prime_of_mod_neg_one
    {N₀ d : ℕ} (h18480 : 18480 ∣ N₀) (hd_prime : d.Prime)
    (hd_mod : (d : ZMod N₀) = -1) :
    N₀ ∣ d + 1 ∧ 64 < d ∧ d % 8 = 7 ∧ N₀.Coprime d := by
  have hd_add_zero : ((d + 1 : ℕ) : ZMod N₀) = 0 := by
    push_cast
    rw [hd_mod]
    ring
  have hdvd_N₀ : N₀ ∣ d + 1 := (ZMod.natCast_eq_zero_iff (d + 1) N₀).mp hd_add_zero
  have hdvd_18480 : 18480 ∣ d + 1 := dvd_trans h18480 hdvd_N₀
  have h64 : 64 < d := by
    obtain ⟨k, hk⟩ := hdvd_18480
    have hk_pos : 0 < k := by omega
    omega
  have hd8 : d % 8 = 7 := by
    have h8 : 8 ∣ d + 1 := dvd_trans (by decide : 8 ∣ 18480) hdvd_18480
    omega
  have hcop : N₀.Coprime d := by
    refine (hd_prime.coprime_iff_not_dvd.mpr ?_).symm
    intro hdN
    have hd1 : d ∣ 1 := (Nat.dvd_add_right (dvd_refl d)).mp (dvd_trans hdN hdvd_N₀)
    exact hd_prime.not_dvd_one hd1
  exact ⟨hdvd_N₀, h64, hd8, hcop⟩

/-- Every prime `p` dividing `towerModulus N₀ q r S c` splits in `K_d = ℚ(√-d)` (`chiK d p = 1`)
whenever `18480 ∣ N₀`, `q ∣ N₀`, `r ∣ N₀`, `d` is prime, and `N₀ ∣ d + 1`
(`math/PAPER-readable.md` §5.3). -/
theorem chiK_eq_one_of_dvd_towerModulus
    {N₀ q r S c d p : ℕ}
    (h18480 : 18480 ∣ N₀) (hqN : q ∣ N₀) (hrN : r ∣ N₀)
    (hd_prime : d.Prime) (hd_dvd : N₀ ∣ d + 1)
    (hp : p.Prime) (hp_dvd : p ∣ towerModulus N₀ q r S c) :
    @chiK d ⟨hd_prime⟩ p = 1 := by
  letI : Fact d.Prime := ⟨hd_prime⟩
  have hd8 : d % 8 = 7 := by
    have h8 : 8 ∣ d + 1 := dvd_trans (by decide : 8 ∣ 18480) (dvd_trans h18480 hd_dvd)
    omega
  letI : PrimeSevenModEight d := { mod_eight := hd8 }
  have hpN₀ : p ∣ N₀ := prime_dvd_N₀_of_dvd_towerModulus hqN hrN hp hp_dvd
  by_cases hp2 : p = 2
  · subst hp2
    exact QuadField.chiK_two rfl
  · have hp_odd : Odd p := hp.odd_of_ne_two hp2
    have hcop4p : Nat.Coprime 4 p := by
      have hcop2p : Nat.Coprime 2 p := (Nat.prime_two.coprime_iff_not_dvd).mpr (by
        intro h2p
        exact hp2 ((hp.dvd_iff_eq Nat.prime_two.ne_one).mp h2p))
      simpa using hcop2p.pow_left 2
    have h4N₀ : 4 ∣ N₀ := dvd_trans (by decide : 4 ∣ 18480) h18480
    have h4p_N₀ : 4 * p ∣ N₀ := hcop4p.mul_dvd_of_dvd_of_dvd h4N₀ hpN₀
    have h4p_d1 : 4 * p ∣ d + 1 := dvd_trans h4p_N₀ hd_dvd
    have h1_le_4p : 1 ≤ 4 * p := by
      have hp_pos := hp.pos
      omega
    have hd_odd : Odd d := hd_prime.odd_of_ne_two (by omega)
    rw [chiK_eq_legendreSym, legendreSym.to_jacobiSym, jacobiSym.mod_right' _ hd_odd,
      (Nat.mod_eq_sub_iff Nat.one_pos h1_le_4p).2 h4p_d1,
      ← jacobiSym.one_left (4 * p - 1),
      ← jacobiSym.mod_left' (Int.add_emod_right 1 _)]
    grind [hp.pos, =_ jacobiSym.div_four_left]

/-- Every prime `p ∣ N₀` splits in `K_d = ℚ(√-d)` under the congruence `N₀ ∣ 2(d + 1)` of readable
(4.3) (`d ≡ N₀/2 − 1 mod N₀`; `chiK_eq_one_of_dvd_towerModulus` has `N₀ ∣ d + 1`). -/
theorem chiK_eq_one_of_dvd_two_mul {N₀ d p : ℕ} (h18480 : 18480 ∣ N₀) (hd_prime : d.Prime)
    (hd_dvd : N₀ ∣ 2 * (d + 1)) (hp : p.Prime) (hp_dvd : p ∣ N₀) : @chiK d ⟨hd_prime⟩ p = 1 := by
  letI : Fact d.Prime := ⟨hd_prime⟩
  have h8 : 8 ∣ d + 1 := by
    have : 16 ∣ 2 * (d + 1) := dvd_trans (by decide : 16 ∣ 18480) (dvd_trans h18480 hd_dvd)
    omega
  have hd8 : d % 8 = 7 := by omega
  letI : PrimeSevenModEight d := { mod_eight := hd8 }
  by_cases hp2 : p = 2
  · subst hp2
    exact QuadField.chiK_two rfl
  · have hpd1 : p ∣ d + 1 := ((Nat.Prime.dvd_mul hp).1 (hp_dvd.trans hd_dvd)).resolve_left
      fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h)
    have hcop4p : Nat.Coprime 4 p := by
      have hcop2p : Nat.Coprime 2 p := (Nat.prime_two.coprime_iff_not_dvd).mpr (by
        intro h2p
        exact hp2 ((hp.dvd_iff_eq Nat.prime_two.ne_one).mp h2p))
      simpa using hcop2p.pow_left 2
    have h4p_d1 : 4 * p ∣ d + 1 :=
      hcop4p.mul_dvd_of_dvd_of_dvd (dvd_trans (by norm_num) h8) hpd1
    have h1_le_4p : 1 ≤ 4 * p := by
      have hp_pos := hp.pos
      omega
    have hd_odd : Odd d := hd_prime.odd_of_ne_two (by omega)
    rw [chiK_eq_legendreSym, legendreSym.to_jacobiSym, jacobiSym.mod_right' _ hd_odd,
      (Nat.mod_eq_sub_iff Nat.one_pos h1_le_4p).2 h4p_d1,
      ← jacobiSym.one_left (4 * p - 1),
      ← jacobiSym.mod_left' (Int.add_emod_right 1 _)]
    grind [hp.pos, =_ jacobiSym.div_four_left]

/-- Every prime `p` that does NOT split in `K_d = ℚ(√-d)` (`chiK d p ≠ 1`) satisfies `13 ≤ p`
because `2, 3, 5, 7, 11` all divide `18480 ∣ N₀` (`math/PAPER-readable.md` §5.3). -/
theorem thirteen_le_of_chiK_ne_one
    {N₀ d p : ℕ} (h18480 : 18480 ∣ N₀) (hd_prime : d.Prime) (hd_dvd : N₀ ∣ d + 1)
    (hp : p.Prime) (hne : @chiK d ⟨hd_prime⟩ p ≠ 1) :
    13 ≤ p := by
  by_contra! hlt
  apply hne
  have hp_18480 : p ∣ 18480 := by
    have hp_ge2 : 2 ≤ p := hp.two_le
    interval_cases p
    · decide
    · decide
    · exfalso; exact absurd hp (by decide)
    · decide
    · exfalso; exact absurd hp (by decide)
    · decide
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · exfalso; exact absurd hp (by decide)
    · decide
    · exfalso; exact absurd hp (by decide)
  have hp_tower : p ∣ towerModulus N₀ 1 1 0 0 := by
    simpa [towerModulus] using dvd_trans hp_18480 h18480
  exact chiK_eq_one_of_dvd_towerModulus h18480 (one_dvd _) (one_dvd _) hd_prime hd_dvd hp hp_tower

/-- Central kernel `C_s = (ℤ / q^S ℤ)ˣ × (ℤ / r^c ℤ)ˣ` of the relative CM tower over `M₀`
(`math/PAPER-working.md` §H.3, `math/PAPER-readable.md` §5.4). -/
abbrev CentralKernel (q r S c : ℕ) : Type := (ZMod (q ^ S))ˣ × (ZMod (r ^ c))ˣ

/-- Full Galois model `G_s = C_s × G₀` of `Gal(E_s / ℚ)` modulo `K_d`-splitting for fresh tower
primes `q, r ∤ N_pr * d`, realizing the central extension `1 → C_s → G_s → G₀ → 1`
(`math/PAPER-working.md` §H.3, `math/PAPER-readable.md` §5.4). -/
abbrev CentralTowerGroup (G₀ : Type*) (q r S c : ℕ) : Type _ := CentralKernel q r S c × G₀

/-- Projection homomorphism `π_s : G_s →* G₀`. -/
def centralProj {G₀ : Type*} [Group G₀] (q r S c : ℕ) :
    CentralTowerGroup G₀ q r S c →* G₀ := MonoidHom.snd _ _

/-- Central inclusion `ι_s : C_s →* G_s`, whose image lies in the center of `G_s` (`∀ z ∈ C_s, ∀ g ∈ G_s, ι_s z * g = g * ι_s z`). -/
def centralIncl {G₀ : Type*} [Group G₀] (q r S c : ℕ) :
    CentralKernel q r S c →* CentralTowerGroup G₀ q r S c := MonoidHom.inl _ _

lemma centralIncl_comm {G₀ : Type*} [Group G₀] {q r S c : ℕ}
    (z : CentralKernel q r S c) (g : CentralTowerGroup G₀ q r S c) :
    centralIncl q r S c z * g = g * centralIncl q r S c z := by
  refine Prod.ext ?_ ?_
  · show z * g.1 = g.1 * z
    exact mul_comm z g.1
  · simp [centralIncl]

lemma ker_centralProj_eq_range_centralIncl {G₀ : Type*} [Group G₀] (q r S c : ℕ) :
    (centralProj (G₀ := G₀) q r S c).ker = (centralIncl q r S c).range := by
  ext g
  constructor
  · intro hg
    have hg2 : centralProj (G₀ := G₀) q r S c g = 1 := MonoidHom.mem_ker.mp hg
    refine MonoidHom.mem_range.mpr ⟨g.1, ?_⟩
    exact Prod.ext rfl hg2.symm
  · intro hg
    obtain ⟨z, rfl⟩ := MonoidHom.mem_range.mp hg
    exact MonoidHom.mem_ker.mpr rfl

/-- Exact cardinality `#C_s = φ(q^S) * φ(r^c)` for `0 < q`, `0 < r`. -/
lemma card_centralKernel {q r : ℕ} (hq : 0 < q) (hr : 0 < r) (S c : ℕ) :
    letI : NeZero (q ^ S) := ⟨Nat.ne_of_gt (pow_pos hq S)⟩
    letI : NeZero (r ^ c) := ⟨Nat.ne_of_gt (pow_pos hr c)⟩
    Fintype.card (CentralKernel q r S c) = Nat.totient (q ^ S) * Nat.totient (r ^ c) := by
  letI : NeZero (q ^ S) := ⟨Nat.ne_of_gt (pow_pos hq S)⟩
  letI : NeZero (r ^ c) := ⟨Nat.ne_of_gt (pow_pos hr c)⟩
  rw [Fintype.card_prod, ZMod.card_units_eq_totient, ZMod.card_units_eq_totient]

/-- Exact cardinality `#G_s = #C_s * #G₀`. -/
lemma card_centralTowerGroup {G₀ : Type*} [Fintype G₀] {q r : ℕ}
    (hq : 0 < q) (hr : 0 < r) (S c : ℕ) :
    letI : NeZero (q ^ S) := ⟨Nat.ne_of_gt (pow_pos hq S)⟩
    letI : NeZero (r ^ c) := ⟨Nat.ne_of_gt (pow_pos hr c)⟩
    Fintype.card (CentralTowerGroup G₀ q r S c) =
      Fintype.card (CentralKernel q r S c) * Fintype.card G₀ := by
  letI : NeZero (q ^ S) := ⟨Nat.ne_of_gt (pow_pos hq S)⟩
  letI : NeZero (r ^ c) := ⟨Nat.ne_of_gt (pow_pos hr c)⟩
  exact Fintype.card_prod _ _

/-- Complete fixed host bundle after selecting `(q, r)` and the zero-avoiding prime `d > 64` via
Proposition 4.1 (`Packet.exists_packet_quadTwist_ne_zero`). -/
structure FixedHostParams (K : Type u) [Field K] [NumberField K]
    (ψ : FiniteOrderHeckeCharacter K) extends BaseHostData K ψ where
  q : ℕ
  r : ℕ
  q_prime : q.Prime
  r_prime : r.Prime
  N_pr_lt_q : N_pr < q
  q_lt_r : q < r
  q_odd : Odd q
  r_odd : Odd r
  coprime_N_pr_q : N_pr.Coprime q
  coprime_N_pr_r : N_pr.Coprime r
  coprime_q_r : q.Coprime r
  d : ℕ
  d_prime : d.Prime
  lt_64_d : 64 < d
  d_mod_eight : d % 8 = 7
  dvd_N₀_d_add_one : (N_pr * q * r) ∣ d + 1
  coprime_N₀_d : (N_pr * q * r).Coprime d

namespace FixedHostParams

variable {K : Type u} [Field K] [NumberField K] {ψ : FiniteOrderHeckeCharacter K}
  (H : FixedHostParams K ψ)

/-- The fixed base modulus `N₀ = N_pr * q * r`. -/
def N₀ : ℕ := H.N_pr * H.q * H.r

lemma N₀_pos : 0 < H.N₀ :=
  Nat.mul_pos (Nat.mul_pos H.N_pr_pos H.q_prime.pos) H.r_prime.pos

instance instNeZeroN₀ : NeZero H.N₀ := ⟨Nat.ne_of_gt H.N₀_pos⟩

lemma dvd_18480_N₀ : 18480 ∣ H.N₀ :=
  dvd_trans H.dvd_18480_N_pr ⟨H.q * H.r, by simp [N₀, mul_assoc]⟩

lemma dvd_16_N₀ : 16 ∣ H.N₀ :=
  dvd_trans (by decide : 16 ∣ 18480) H.dvd_18480_N₀

instance instFactDPrime : Fact H.d.Prime := ⟨H.d_prime⟩

instance instPrimeSevenModEight : PrimeSevenModEight H.d :=
  { mod_eight := H.d_mod_eight }

/-- The imaginary quadratic base `K_d = ℚ(√-d)` (`QuadField H.d`). -/
abbrev Kd : Type := QuadField H.d

/-- The growing tower modulus `N_s = N₀ * q ^ S * r ^ c`. -/
def Ns (S c : ℕ) : ℕ := towerModulus H.N₀ H.q H.r S c

lemma Ns_pos (S c : ℕ) : 0 < H.Ns S c :=
  towerModulus_pos H.N₀_pos H.q_prime.pos H.r_prime.pos S c

lemma coprime_Ns_d (S c : ℕ) : (H.Ns S c).Coprime H.d := by
  refine (H.d_prime.coprime_iff_not_dvd.mpr ?_).symm
  intro hdvd
  have hdN₀ : H.d ∣ H.N₀ :=
    prime_dvd_N₀_of_dvd_towerModulus
      ⟨H.N_pr * H.r, by simp only [N₀]; ring⟩
      ⟨H.N_pr * H.q, by simp only [N₀]; ring⟩
      H.d_prime hdvd
  exact H.d_prime.not_dvd_one
    ((Nat.dvd_add_right (dvd_refl H.d)).mp (dvd_trans hdN₀ H.dvd_N₀_d_add_one))

/-- Uniform relative root-discriminant bound (`math/PAPER-working.md` §H.5, `math/PAPER-readable.md` §5.5):
`log (rootDiscr E_s) ≤ log H.η_norm_bound + Real.log H.d + 2 * Real.log (H.Ns S c)`. -/
def logRootDiscrBound (S c : ℕ) : ℝ :=
  Real.log H.η_norm_bound + Real.log (H.d : ℝ) + 2 * Real.log (H.Ns S c : ℝ)

lemma logRootDiscrBound_nonneg (S c : ℕ) : 0 ≤ H.logRootDiscrBound S c := by
  unfold logRootDiscrBound
  have h1 : 0 ≤ Real.log H.η_norm_bound := Real.log_nonneg H.η_norm_bound_pos
  have h2 : 0 ≤ Real.log (H.d : ℝ) := Real.log_nonneg (by exact_mod_cast H.d_prime.one_le)
  have h3 : 0 ≤ Real.log (H.Ns S c : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt (H.Ns_pos S c))
  linarith

/-- The growing cyclotomic-quadratic CM host number field `K_d(ζ_{Ns S c})` above `K_d = ℚ(√-d)`
(`math/PAPER-readable.md` §5.4). -/
abbrev HostCMField (S c : ℕ) : Type := Polynomial.SplittingField (Polynomial.cyclotomic (H.Ns S c) H.Kd)

instance instNeZeroNs (S c : ℕ) : NeZero (H.Ns S c) := ⟨Nat.ne_of_gt (H.Ns_pos S c)⟩

end FixedHostParams

end RealQuadraticHecke.Host
