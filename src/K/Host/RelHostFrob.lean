import K.Host.RelHostGal
import K.Host.RelCompDiff
import K.ClassField.QuadDecomp
import Mathlib.RingTheory.RootsOfUnity.Lemmas

/-!
# Frobenius elements of the host (readable §12.1, (12.3); §7.6, §8.5)

* `E_n` is unramified outside `n N_pr d` (`prime_dvd_of_dvd_discr_Eint`);
* roots of unity of order prime to `p` stay distinct modulo primes above `p`
  (`Host.modEq_of_pow_sub_pow_mem`);
* `resM_frob`: an arithmetic Frobenius `Fr` at `w ∣ p`, `p ∤ N₀ d A`, has
  `resM Fr = (p mod q^S, rt^c, A; a conjugate of frob₀ p)`;
* `Host.eq_one_of_stab`: if `p` is unramified at `w` and `N w = p`, the only automorphism of `E`
  stabilizing `w` is the identity.
-/

noncomputable section

open NumberField IntermediateField Polynomial

namespace RealQuadraticHecke

namespace Host

/-- Distinct powers of a primitive `m`-th root of unity stay distinct modulo a prime not
containing `m`. -/
lemma modEq_of_pow_sub_pow_mem {S : Type*} [CommRing S] [IsDomain S] {Q : Ideal S} [Q.IsPrime]
    {ζ : S} {m : ℕ} (hζ : IsPrimitiveRoot ζ m) (hm : (m : S) ∉ Q) {a b : ℕ}
    (h : ζ ^ a - ζ ^ b ∈ Q) : a ≡ b [MOD m] := by
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (by simp)
  have hunit : ∀ c : ℕ, ζ ^ c ∉ Q := fun c hc ↦ by
    have hu : IsUnit (ζ ^ c) := (hζ.isUnit hm0).pow c
    exact Ideal.IsPrime.ne_top ‹_› (Ideal.eq_top_of_isUnit_mem _ hc hu)
  -- reduce to `ζ^j - 1 ∈ Q`
  have key : ∀ a b : ℕ, b ≤ a → ζ ^ a - ζ ^ b ∈ Q → a ≡ b [MOD m] := by
    intro a b hba hab
    have h1 : ζ ^ (a - b) - 1 ∈ Q := by
      have : ζ ^ a - ζ ^ b = ζ ^ b * (ζ ^ (a - b) - 1) := by
        rw [mul_sub, ← pow_add, Nat.add_sub_cancel' hba, mul_one]
      rw [this] at hab
      exact ((Ideal.IsPrime.mem_or_mem ‹_› hab).resolve_left (hunit b))
    set j := (a - b) % m with hj
    have hζj : ζ ^ (a - b) = ζ ^ j := by
      rw [hj, ← pow_mod_orderOf, ← hζ.eq_orderOf]
    rw [hζj] at h1
    by_cases hj0 : j = 0
    · have : m ∣ a - b := Nat.dvd_of_mod_eq_zero hj0
      exact ((Nat.modEq_iff_dvd' hba).2 this).symm
    · exfalso
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, (Nat.succ_pred_eq_of_pos
        (Nat.pos_of_ne_zero hm0)).symm⟩
      have hjlt : j < m' + 1 := Nat.mod_lt _ (Nat.succ_pos _)
      have hprod := hζ.prod_one_sub_pow_eq_order
      have hmem : (j - 1) ∈ Finset.range m' := Finset.mem_range.2 (by omega)
      have hdvd : (1 - ζ ^ (j - 1 + 1)) ∣ ((m' : S) + 1) :=
        hprod ▸ Finset.dvd_prod_of_mem _ hmem
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)] at hdvd
      have h2 : 1 - ζ ^ j ∈ Q := by
        have := Q.neg_mem h1; rwa [neg_sub] at this
      apply hm
      push_cast
      exact Q.mem_of_dvd hdvd h2
  rcases le_total b a with hba | hab
  · exact key a b hba h
  · exact (key b a hab (by have := Q.neg_mem h; rwa [neg_sub] at this)).symm

variable {E : Type*} [Field E] [NumberField E] [IsGalois ℚ E]

/-- If `N w = p`, every integer of `E` is congruent to a natural number modulo `w`. -/
lemma exists_natCast_sub_mem (w : FinPlace E) {p : ℕ} [Fact p.Prime] (hw : (p : 𝓞 E) ∈ w.1)
    (hq : w.q = p) (x : 𝓞 E) : ∃ k : ℕ, x - k ∈ w.1 := by
  have hmax : w.1.IsMaximal := w.isMaximal
  letI := Ideal.Quotient.field w.1
  have := w.charP_quotient hw
  have hcard : Nat.card (𝓞 E ⧸ w.1) = p := by
    rw [← hq, FinPlace.q, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hfin : Finite (𝓞 E ⧸ w.1) := Nat.finite_of_card_ne_zero (by rw [hcard]; exact
    (Fact.out : p.Prime).ne_zero)
  let f : ZMod p →+* 𝓞 E ⧸ w.1 := ZMod.castHom (dvd_refl p) _
  have hbij : Function.Bijective f :=
    (Nat.bijective_iff_injective_and_card f).2 ⟨f.injective, by rw [Nat.card_zmod, hcard]⟩
  obtain ⟨k, hk⟩ := hbij.2 (Ideal.Quotient.mk w.1 x)
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine ⟨k.val, ?_⟩
  rw [← Ideal.Quotient.eq, ← hk, map_natCast]
  exact ZMod.cast_eq_val k

/-- An automorphism stabilizing `w` with `N w = p` is an arithmetic Frobenius at `w`. -/
lemma sub_pow_mem_of_stab (w : FinPlace E) {p : ℕ} [Fact p.Prime] (hw : (p : 𝓞 E) ∈ w.1)
    (hq : w.q = p) (τ : E ≃ₐ[ℚ] E) (hτ : ∀ y : 𝓞 E, y ∈ w.1 → τ • y ∈ w.1) (x : 𝓞 E) :
    τ • x - x ^ p ∈ w.1 := by
  have hmax : w.1.IsMaximal := w.isMaximal
  obtain ⟨k, hk⟩ := exists_natCast_sub_mem w hw hq x
  have h1 : τ • (x - k) ∈ w.1 := hτ _ hk
  have h2 : x ^ p - (k : 𝓞 E) ^ p ∈ w.1 := w.1.mem_of_dvd (sub_dvd_pow_sub_pow _ _ _) hk
  have h3 : ((k : 𝓞 E) - (k : 𝓞 E) ^ p) ∈ w.1 := by
    have hz : (((k ^ p : ℕ) : ℤ) : ZMod p) = ((k : ℤ) : ZMod p) := by
      push_cast; exact ZMod.pow_card _
    have hd : (p : ℤ) ∣ (k : ℤ) - ((k ^ p : ℕ) : ℤ) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hz
    have := (ClassField.intCast_mem_iff (Q := w.1) (Fact.out : p.Prime) hw _).2 hd
    push_cast at this
    exact this
  have hsmul : τ • ((k : ℕ) : 𝓞 E) = k := map_natCast (MulSemiringAction.toRingHom _ (𝓞 E) τ) k
  have : τ • x - x ^ p = τ • (x - k) + ((k : 𝓞 E) - (k : 𝓞 E) ^ p) - (x ^ p - (k : 𝓞 E) ^ p) := by
    rw [smul_sub, hsmul]; ring
  rw [this]
  exact w.1.sub_mem (w.1.add_mem h1 h3) h2

/-- If `p` is unramified at `w` and `N w = p`, the decomposition group of `w` is trivial. -/
lemma eq_one_of_stab (w : FinPlace E) {p : ℕ} [Fact p.Prime] (hw : (p : 𝓞 E) ∈ w.1)
    (hq : w.q = p) [Algebra.IsUnramifiedAt ℤ w.1] (τ : E ≃ₐ[ℚ] E)
    (hτ : ∀ y : 𝓞 E, y ∈ w.1 → τ • y ∈ w.1) : τ = 1 := by
  have hmax : w.1.IsMaximal := w.isMaximal
  have hcard : Nat.card (ℤ ⧸ w.1.under ℤ) = p := by
    rw [ClassField.under_eq_span_of_mem (Fact.out : p.Prime) hw, Int.card_ideal_quot]
  have H : (MulSemiringAction.toAlgHom ℤ (𝓞 E) τ).IsArithFrobAt w.1 := fun x ↦ by
    rw [hcard]; exact sub_pow_mem_of_stab w hw hq τ hτ x
  have H' : (MulSemiringAction.toAlgHom ℤ (𝓞 E) (1 : E ≃ₐ[ℚ] E)).IsArithFrobAt w.1 := fun x ↦ by
    rw [hcard]; exact sub_pow_mem_of_stab w hw hq 1 (fun y hy ↦ by rwa [one_smul]) x
  have h := H.eq_of_isUnramifiedAt H' w.1.primeCompl_le_nonZeroDivisors
  apply (galRestrict ℤ ℚ E (𝓞 E)).injective
  ext x
  have := congrArg (fun φ : 𝓞 E →ₐ[ℤ] 𝓞 E ↦ φ x) h
  simp only [MulSemiringAction.toAlgHom_apply, one_smul] at this
  rw [← ClassField.smul_eq_galRestrict_int, this, map_one]
  rfl

end Host

namespace KFixedField

variable {P : KParams} (X : KFixedField P)

section

variable {n : ℕ} [NeZero n]

/-- `E_n` is unramified outside `n N_pr d`. -/
lemma prime_dvd_of_dvd_discr_Eint (hn : n.Coprime (P.Npr * P.d)) {p : ℕ} (hp : p.Prime)
    (h : (p : ℤ) ∣ discr (X.Eint n)) : p ∣ n ∨ p ∣ P.Npr * P.d := by
  rcases Host.prime_dvd_discr_sup (X.isCoprime_discr hn) hp h with h1 | h1
  · exact Or.inr (X.prime_dvd_of_dvd_discr p hp h1)
  · exact Or.inl (Host.prime_dvd_of_dvd_discr_cycloC n hp h1)

lemma isUnramifiedAt (hn : n.Coprime (P.Npr * P.d)) {p : ℕ} (hp : p.Prime) (hpn : ¬p ∣ n)
    (hpd : ¬p ∣ P.Npr * P.d) (Q : Ideal (𝓞 (X.Eint n))) [Q.IsPrime]
    (hQ : (p : 𝓞 (X.Eint n)) ∈ Q) : Algebra.IsUnramifiedAt ℤ Q := by
  have hnd : ¬(p : ℤ) ∣ discr (X.Eint n) := fun h ↦
    (X.prime_dvd_of_dvd_discr_Eint hn hp h).elim hpn hpd
  exact (NumberField.not_dvd_discr_iff_forall_mem (X.Eint n) (𝓞 (X.Eint n))
    (Nat.prime_iff_prime_int.1 hp)).1 hnd Q ‹_› (by simpa using hQ)

end

section Host

variable (S c : ℕ) (aux : Finset ℕ)

local notation "nA" => P.nNew S c (∏ q ∈ aux, q)
local notation "AA" => ∏ q ∈ aux, q

variable [NeZero (∏ q ∈ aux, q)]

lemma not_dvd_nNew {p : ℕ} (hp : p.Prime) (hpN : ¬p ∣ P.N₀ * AA) : ¬p ∣ nA := by
  intro h
  apply hpN
  unfold KParams.nNew at h
  rcases (Nat.Prime.dvd_mul hp).1 h with h1 | h1
  · rcases (Nat.Prime.dvd_mul hp).1 h1 with h2 | h2
    · exact dvd_mul_of_dvd_left ((hp.dvd_of_dvd_pow h2).trans P.q_dvd_N₀) _
    · exact dvd_mul_of_dvd_left ((hp.dvd_of_dvd_pow h2).trans P.rt_dvd_N₀) _
  · exact dvd_mul_of_dvd_right h1 _

lemma not_dvd_Npr {p : ℕ} (hpN : ¬p ∣ P.N₀ * AA) : ¬p ∣ P.Npr := fun h ↦
  hpN (dvd_mul_of_dvd_left (h.trans P.Npr_dvd_N₀) _)

lemma not_dvd_N₀_A {p : ℕ} (hpN : ¬p ∣ P.N₀ * P.d * AA) : ¬p ∣ P.N₀ * AA := fun h ↦
  hpN (by rw [mul_right_comm]; exact dvd_mul_of_dvd_left h _)

/-- **Frobenius compatibility** (readable §12.1, (12.3); field `KHost.frob_spec`; here also for
`p = d`). -/
theorem resM_frob {p : ℕ} (hp : p.Prime) (hpn : ¬p ∣ nA) (hpNd : ¬p ∣ P.Npr)
    (w : FinPlace (X.Eint nA)) (hw : (p : 𝓞 (X.Eint nA)) ∈ w.1)
    (Fr : X.Eint nA ≃ₐ[ℚ] X.Eint nA) (hFr : ∀ x : 𝓞 (X.Eint nA), Fr • x - x ^ p ∈ w.1) :
    ∃ τ : P.G₀, X.resM S c aux Fr = (P.frobC S c AA p, τ * P.frob₀ p * τ⁻¹) := by
  have : Fact p.Prime := ⟨hp⟩
  -- the root `ζ_n` as an integer of `E`
  have hζE : IsPrimitiveRoot (inclusion (X.cyclo_le nA) (ζB nA)) nA :=
    (isPrimitiveRoot_ζB nA).map_of_injective (inclusion (X.cyclo_le nA)).injective
  set ξ : 𝓞 (X.Eint nA) := hζE.toInteger
  have hξ : IsPrimitiveRoot ξ nA := hζE.toInteger_isPrimitiveRoot
  have hnw : (nA : 𝓞 (X.Eint nA)) ∉ w.1 := fun h ↦ hpn ((w.natCast_mem_iff_dvd hw).1 h)
  -- `Fr ξ = ξ ^ χ(Fr)`
  have hFrξ : Fr • ξ = ξ ^ ((χ nA (X.ρ nA Fr).2 : ZMod nA).val) := by
    apply RingOfIntegers.ext
    apply Subtype.val_injective
    change ((Fr (inclusion (X.cyclo_le nA) (ζB nA)) : X.Eint nA) : ℂ) =
      (((inclusion (X.cyclo_le nA) (ζB nA)) ^ ((χ nA (X.ρ nA Fr).2 : ZMod nA).val) :
        X.Eint nA) : ℂ)
    rw [← ρ_snd_apply, χ_spec]
    rfl
  have hmod := Host.modEq_of_pow_sub_pow_mem hξ hnw (hFrξ ▸ hFr ξ)
  have hχ : (χ nA (X.ρ nA Fr).2 : ZMod nA) = p := by
    apply χ_eq_of_apply
    rw [χ_spec]
    apply Subtype.val_injective
    simp only [IntermediateField.coe_pow]
    change Host.zetaC nA ^ _ = Host.zetaC nA ^ p
    rw [((Host.isPrimitiveRoot_zetaC nA).isOfFinOrder (NeZero.ne _)).pow_inj_mod,
      ← (Host.isPrimitiveRoot_zetaC nA).eq_orderOf]
    exact hmod
  -- the `G₀`-component
  set Q : Ideal (𝓞 X.L) := w.1.comap (Host.intIncl (X.L_le nA)) with hQ
  have hQp : (p : 𝓞 X.L) ∈ Q := by rw [hQ, Ideal.mem_comap, map_natCast]; exact hw
  have hσ : ∀ x : 𝓞 X.L, (X.ρ nA Fr).1 • x - x ^ p ∈ Q := by
    intro x
    rw [hQ, Ideal.mem_comap, map_sub, map_pow]
    have : Host.intIncl (X.L_le nA) ((X.ρ nA Fr).1 • x) = Fr • Host.intIncl (X.L_le nA) x := by
      apply RingOfIntegers.ext
      apply Subtype.val_injective
      exact ρ_fst_apply X nA Fr (x : X.L)
    rw [this]
    exact hFr _
  obtain ⟨τ, hτ⟩ := X.res_frob p hp hpNd Q inferInstance hQp _ hσ
  refine ⟨τ, Prod.ext ?_ hτ⟩
  exact P.cycC_natCast S c AA _ p hχ

end Host

end KFixedField

end RealQuadraticHecke
