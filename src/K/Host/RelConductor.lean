import K.Data.RelDataExist

/-!
# The new part of the conductor and the central group `C` (readable (5.6), (7.6))

For `n = q^S rt^c A`, `A = ∏ q_i` a product of admissible auxiliary primes:
`n` is prime to `N_pr d`, `N = N_pr n`, and `cycC : (ℤ/n)ˣ ≃ (ℤ/q^S)ˣ × (ℤ/rt^c)ˣ × (ℤ/A)ˣ = C`
(Chinese remainder theorem) sends the class of `k` to `frobC k` and `−1` to `negC`.
-/

noncomputable section

open NumberField IntermediateField

namespace RealQuadraticHecke

namespace KParams

variable (P : KParams)

lemma coprime_q_Npr_d : P.q.Coprime (P.Npr * P.d) :=
  Nat.Coprime.mul_right P.coprime_Npr_q.symm
    (Nat.Coprime.coprime_dvd_left P.q_dvd_N₀ P.coprime_N₀_d)

lemma coprime_rt_Npr_d : P.rt.Coprime (P.Npr * P.d) :=
  Nat.Coprime.mul_right P.coprime_Npr_rt.symm
    (Nat.Coprime.coprime_dvd_left P.rt_dvd_N₀ P.coprime_N₀_d)

lemma coprime_q_rt : P.q.Coprime P.rt :=
  (Nat.coprime_primes P.q_prime P.rt_prime).2 P.q_ne_rt

lemma AuxAdmissible.coprime {aux : Finset ℕ} (h : P.AuxAdmissible aux) :
    (∏ q ∈ aux, q).Coprime (P.N₀ * P.d) :=
  Nat.Coprime.prod_left fun q hq ↦ by
    have := (h q hq).2.gcd_eq
    rw [Nat.gcd_one_left] at this
    exact this

lemma N₀_eq' : P.N₀ = P.Npr * (P.q * P.rt) := by rw [P.N₀_eq]; ring

lemma AuxAdmissible.coprime_Npr_d {aux : Finset ℕ} (h : P.AuxAdmissible aux) :
    (∏ q ∈ aux, q).Coprime (P.Npr * P.d) :=
  Nat.Coprime.coprime_dvd_right (Nat.mul_dvd_mul_right ⟨P.q * P.rt, P.N₀_eq'⟩ _) h.coprime

lemma AuxAdmissible.coprime_q {aux : Finset ℕ} (h : P.AuxAdmissible aux) :
    (∏ q ∈ aux, q).Coprime P.q :=
  Nat.Coprime.coprime_dvd_right (P.q_dvd_N₀.trans (dvd_mul_right _ _)) h.coprime

lemma AuxAdmissible.coprime_rt {aux : Finset ℕ} (h : P.AuxAdmissible aux) :
    (∏ q ∈ aux, q).Coprime P.rt :=
  Nat.Coprime.coprime_dvd_right (P.rt_dvd_N₀.trans (dvd_mul_right _ _)) h.coprime

/-- The new part `n = q^S rt^c A` of the conductor. -/
def nNew (S c A : ℕ) : ℕ := P.q ^ S * P.rt ^ c * A

instance (S c A : ℕ) [NeZero A] : NeZero (P.nNew S c A) :=
  ⟨mul_ne_zero (mul_ne_zero (pow_ne_zero _ P.q_prime.ne_zero) (pow_ne_zero _ P.rt_prime.ne_zero))
    (NeZero.ne A)⟩

lemma Ns_eq (S c A : ℕ) : P.Ns S c A = P.Npr * P.nNew S c A := by
  unfold Ns nNew Host.towerModulus; ring

lemma coprime_nNew {S c : ℕ} {aux : Finset ℕ} (h : P.AuxAdmissible aux) :
    (P.nNew S c (∏ q ∈ aux, q)).Coprime (P.Npr * P.d) :=
  Nat.Coprime.mul_left
    (Nat.Coprime.mul_left (P.coprime_q_Npr_d.pow_left S) (P.coprime_rt_Npr_d.pow_left c))
    h.coprime_Npr_d

lemma coprime_tower {S c : ℕ} {aux : Finset ℕ} (h : P.AuxAdmissible aux) :
    (P.q ^ S * P.rt ^ c).Coprime (∏ q ∈ aux, q) :=
  Nat.Coprime.mul_left (h.coprime_q.symm.pow_left S) (h.coprime_rt.symm.pow_left c)

lemma q_pow_dvd_nNew (S c A : ℕ) : P.q ^ S ∣ P.nNew S c A := ⟨P.rt ^ c * A, by unfold nNew; ring⟩

lemma rt_pow_dvd_nNew (S c A : ℕ) : P.rt ^ c ∣ P.nNew S c A := ⟨P.q ^ S * A, by unfold nNew; ring⟩

lemma A_dvd_nNew (S c A : ℕ) : A ∣ P.nNew S c A := ⟨P.q ^ S * P.rt ^ c, by unfold nNew; ring⟩

/-- The Chinese remainder map `(ℤ/n)ˣ → C`. -/
def cycC (S c A : ℕ) : (ZMod (P.nNew S c A))ˣ →* P.C S c A :=
  MonoidHom.prod (MonoidHom.prod (ZMod.unitsMap (P.q_pow_dvd_nNew S c A))
    (ZMod.unitsMap (P.rt_pow_dvd_nNew S c A))) (ZMod.unitsMap (P.A_dvd_nNew S c A))

lemma unitsMap_neg_one {m n : ℕ} (h : m ∣ n) : ZMod.unitsMap h (-1) = -1 := by
  apply Units.ext
  rw [ZMod.unitsMap_val, Units.val_neg, Units.val_one, Units.val_neg, Units.val_one,
    ZMod.cast_neg h, ZMod.cast_one h]

lemma cycC_injective {S c : ℕ} {aux : Finset ℕ} (h : P.AuxAdmissible aux) :
    Function.Injective (P.cycC S c (∏ q ∈ aux, q)) := by
  have : NeZero (∏ q ∈ aux, q) := ⟨(h.prod_pos).ne'⟩
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro u hu
  rw [MonoidHom.mem_ker] at hu
  simp only [cycC, MonoidHom.prod_apply, Prod.mk_eq_one] at hu
  obtain ⟨⟨h1, h2⟩, h3⟩ := hu
  have key : ∀ {m : ℕ} (hm : m ∣ P.nNew S c (∏ q ∈ aux, q)), ZMod.unitsMap hm u = 1 →
      (u : ZMod (P.nNew S c (∏ q ∈ aux, q))).val ≡ 1 [MOD m] := by
    intro m hm hu1
    have := congrArg (fun v : (ZMod m)ˣ ↦ (v : ZMod m)) hu1
    simp only [ZMod.unitsMap_val, Units.val_one] at this
    rw [← ZMod.natCast_zmod_val (u : ZMod (P.nNew S c (∏ q ∈ aux, q))),
      ZMod.cast_natCast hm] at this
    exact (ZMod.natCast_eq_natCast_iff _ _ _).1 (by rw [this, Nat.cast_one])
  have e1 := key _ h1
  have e2 := key _ h2
  have e3 := key _ h3
  have e12 := (Nat.modEq_and_modEq_iff_modEq_mul
    ((P.coprime_q_rt).pow S c)).1 ⟨e1, e2⟩
  have e123 := (Nat.modEq_and_modEq_iff_modEq_mul (P.coprime_tower h)).1 ⟨e12, e3⟩
  rw [Subgroup.mem_bot]
  apply Units.ext
  rw [Units.val_one, ← ZMod.natCast_zmod_val (u : ZMod (P.nNew S c (∏ q ∈ aux, q)))]
  have : ((u : ZMod (P.nNew S c (∏ q ∈ aux, q))).val : ZMod (P.nNew S c (∏ q ∈ aux, q))) =
      ((1 : ℕ) : ZMod _) := (ZMod.natCast_eq_natCast_iff _ _ _).2 e123
  rw [this, Nat.cast_one]

lemma card_C (S c A : ℕ) [NeZero A] {aux : Finset ℕ} (hA : A = ∏ q ∈ aux, q)
    (h : P.AuxAdmissible aux) :
    Fintype.card (P.C S c A) = (P.nNew S c A).totient := by
  subst hA
  rw [Fintype.card_prod, Fintype.card_prod, ZMod.card_units_eq_totient,
    ZMod.card_units_eq_totient, ZMod.card_units_eq_totient, nNew,
    Nat.totient_mul (P.coprime_tower h), Nat.totient_mul ((P.coprime_q_rt).pow S c)]

lemma cycC_bijective {S c : ℕ} {aux : Finset ℕ} (h : P.AuxAdmissible aux) :
    Function.Bijective (P.cycC S c (∏ q ∈ aux, q)) := by
  have : NeZero (∏ q ∈ aux, q) := ⟨(h.prod_pos).ne'⟩
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨P.cycC_injective h, ?_⟩
  rw [ZMod.card_units_eq_totient, P.card_C S c _ rfl h]

lemma cycC_neg_one (S c A : ℕ) : P.cycC S c A (-1) = P.negC S c A := by
  simp only [cycC, negC, MonoidHom.prod_apply, unitsMap_neg_one]

/-- The image of the class of `k` under `cycC` is `frobC k`. -/
lemma cycC_natCast (S c A : ℕ) (u : (ZMod (P.nNew S c A))ˣ) (k : ℕ)
    (hk : (u : ZMod (P.nNew S c A)) = k) : P.cycC S c A u = P.frobC S c A k := by
  have hcomp : ∀ {m : ℕ} (hm : m ∣ P.nNew S c A), ∃ h : IsUnit (k : ZMod m),
      ZMod.unitsMap hm u = h.unit := by
    intro m hm
    have hv : ((ZMod.unitsMap hm u : (ZMod m)ˣ) : ZMod m) = k := by
      rw [ZMod.unitsMap_val, hk, ZMod.cast_natCast hm]
    have hku : IsUnit (k : ZMod m) := hv ▸ (ZMod.unitsMap hm u).isUnit
    refine ⟨hku, ?_⟩
    apply Units.ext
    rw [IsUnit.unit_spec]
    exact hv
  simp only [cycC, frobC, MonoidHom.prod_apply]
  obtain ⟨h1, e1⟩ := hcomp (P.q_pow_dvd_nNew S c A)
  obtain ⟨h2, e2⟩ := hcomp (P.rt_pow_dvd_nNew S c A)
  obtain ⟨h3, e3⟩ := hcomp (P.A_dvd_nNew S c A)
  rw [dif_pos h1, dif_pos h2, dif_pos h3, e1, e2, e3]

end KParams

end RealQuadraticHecke
