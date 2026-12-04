import K.ClassField.Twist

/-!
# Infinity type and primitivity of the quadratic twist

* `hasInfinityType_twist`: if `χ` has infinity type `e`, the twist has infinity type `e + 1`.
* `twist_isPrimitive`: if `χ` is primitive, `d ≡ 3 mod 4` is a prime not dividing `disc K`, and the
  conductor of `χ` is prime to `d`, then the twist is primitive (its conductor is `𝔣 · (d)`).
* `twist_not_isPrincipal`.
-/

noncomputable section

open NumberField
open scoped Pointwise

universe u

namespace RealQuadraticHecke.ClassField

open FiniteOrderHeckeCharacter

variable {K : Type u} [Field K] [NumberField K]

/-! ### Values of a character on principal ideals in the same class -/

/-- `χ((a)) = χ((a'))` when `a' ≡ a mod 𝔣`, `(a)` is prime to `𝔣`, and `a, a'` are positive at the
infinite part of the modulus. -/
lemma coeff_span_eq_of_sub_mem (χ : FiniteOrderHeckeCharacter K) {a a' : 𝓞 K} (ha : a ≠ 0)
    (ha' : a' ≠ 0) (hcop : IsCoprime (Ideal.span {a}) χ.conductor)
    (hsub : a' - a ∈ χ.conductor)
    (hpa : ∀ v ∈ χ.infiniteConductor, 0 < (v.embedding (a : K)).re)
    (hpa' : ∀ v ∈ χ.infiniteConductor, 0 < (v.embedding (a' : K)).re) :
    χ.coeff (Ideal.span {a}) = χ.coeff (Ideal.span {a'}) := by
  have hS := χ.infiniteConductor_isReal
  obtain ⟨i, hi, j, hj, hij⟩ := hcop.exists
  obtain ⟨c₀, rfl⟩ := Ideal.mem_span_singleton'.mp hi
  obtain ⟨k, hk⟩ := exists_isTotPos_add c₀ (absNorm_pos_of_ne_bot χ.conductor_ne_bot)
  set c : 𝓞 K := c₀ + ((k * Ideal.absNorm χ.conductor : ℕ) : 𝓞 K) with hc
  have hNmem : ((k * Ideal.absNorm χ.conductor : ℕ) : 𝓞 K) ∈ χ.conductor := by
    rw [Nat.cast_mul]; exact χ.conductor.mul_mem_left _ (Ideal.absNorm_mem _)
  have hca : c * a - 1 ∈ χ.conductor := by
    have : c * a - 1 = -j + ((k * Ideal.absNorm χ.conductor : ℕ) : 𝓞 K) * a := by
      rw [hc]; linear_combination hij
    rw [this]; exact χ.conductor.add_mem (χ.conductor.neg_mem hj) (χ.conductor.mul_mem_right _ hNmem)
  have hca' : c * a' - 1 ∈ χ.conductor := by
    have : c * a' - 1 = (c * a - 1) + c * (a' - a) := by ring
    rw [this]; exact χ.conductor.add_mem hca (χ.conductor.mul_mem_left _ hsub)
  have h1 : χ.coeff (Ideal.span {c * a}) = 1 :=
    χ.principal_trivial _ (mul_ne_zero hk.1 ha) hca
      (fun v hv ↦ re_embedding_mul_pos (hS v hv) (hk.2 v (hS v hv)) (hpa v hv))
  have h2 : χ.coeff (Ideal.span {c * a'}) = 1 :=
    χ.principal_trivial _ (mul_ne_zero hk.1 ha') hca'
      (fun v hv ↦ re_embedding_mul_pos (hS v hv) (hk.2 v (hS v hv)) (hpa' v hv))
  have hccop : IsCoprime (Ideal.span {c}) χ.conductor :=
    isCoprime_of_le (isCoprime_span_of_sub_one_mem hca)
      ((Ideal.span_singleton_le_span_singleton).mpr (dvd_mul_right c a))
  rw [← Ideal.span_singleton_mul_span_singleton, χ.coeff_mul] at h1 h2
  exact mul_left_cancel₀ (coeff_ne_zero χ (span_singleton_ne_bot hk.1) hccop) (h1.trans h2.symm)

/-! ### Infinity type -/

lemma hasInfinityType_twist (hK : IsRealQuadraticField K) (χ : FiniteOrderHeckeCharacter K)
    (d : ℕ) [hd : Fact d.Prime] (hd4 : d % 4 = 3) {e : InfinitePlace K → ℕ}
    (he : χ.HasInfinityType e) : (twist hK χ d).HasInfinityType (fun v ↦ e v + 1) := by
  classical
  intro a ha hmod
  obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace K))
  obtain ⟨w, hwv, hall⟩ := exists_other_place hK v
  have huniv : (Finset.univ : Finset (InfinitePlace K)) = {v, w} := by
    ext u; simpa using hall u
  have h1 : a - 1 ∈ χ.conductor := Ideal.mul_le_left hmod
  have h2 : a - 1 ∈ Ideal.span {(d : 𝓞 K)} := Ideal.mul_le_right hmod
  rw [twist_coeff, he a ha h1, huniv, Finset.prod_pair hwv.symm, Finset.prod_pair hwv.symm]
  simp only [re_embedding_eq_rv hK, pow_succ]
  -- the Legendre symbol of the absolute norm is the sign of the norm
  have hN : ((Algebra.norm ℤ a : ℤ) : ℝ) = rv hK v a * rv hK w a := by
    rw [← norm_eq_mul_rv hK hwv hall (a : K), ← Algebra.coe_norm_int]; push_cast; rfl
  have hcong := norm_congr_of_sub_mem hK hd.out (x := a) (y := 1) h2
  rw [map_one, Int.cast_one] at hcong
  have hva : rv hK v a ≠ 0 := rv_ne_zero hK v (by exact_mod_cast ha)
  have hwa : rv hK w a ≠ 0 := rv_ne_zero hK w (by exact_mod_cast ha)
  rw [Ideal.absNorm_span_singleton]
  rcases lt_or_gt_of_ne hva with hv | hv <;> rcases lt_or_gt_of_ne hwa with hw | hw
  · -- both negative: the norm is positive
    have hpos : 0 < Algebra.norm ℤ a := by
      have : (0 : ℝ) < ((Algebra.norm ℤ a : ℤ) : ℝ) := by rw [hN]; exact mul_pos_of_neg_of_neg hv hw
      exact_mod_cast this
    rw [Int.natAbs_of_nonneg hpos.le, legendreSym_congr d (b := 1) (by simpa using hcong),
      legendreSym.at_one, if_neg (not_lt.mpr hv.le), if_neg (not_lt.mpr hw.le)]
    push_cast; ring
  · have hneg : Algebra.norm ℤ a < 0 := by
      have : ((Algebra.norm ℤ a : ℤ) : ℝ) < 0 := by rw [hN]; exact mul_neg_of_neg_of_pos hv hw
      exact_mod_cast this
    rw [Int.ofNat_natAbs_of_nonpos hneg.le, legendreSym_congr d (b := -1) (by
        rw [Int.cast_neg, hcong, Int.cast_neg, Int.cast_one]), legendreSym_neg_one_of_mod_four d hd4,
      if_neg (not_lt.mpr hv.le), if_pos hw]
    push_cast; ring
  · have hneg : Algebra.norm ℤ a < 0 := by
      have : ((Algebra.norm ℤ a : ℤ) : ℝ) < 0 := by rw [hN]; exact mul_neg_of_pos_of_neg hv hw
      exact_mod_cast this
    rw [Int.ofNat_natAbs_of_nonpos hneg.le, legendreSym_congr d (b := -1) (by
        rw [Int.cast_neg, hcong, Int.cast_neg, Int.cast_one]), legendreSym_neg_one_of_mod_four d hd4,
      if_pos hv, if_neg (not_lt.mpr hw.le)]
    push_cast; ring
  · have hpos : 0 < Algebra.norm ℤ a := by
      have : (0 : ℝ) < ((Algebra.norm ℤ a : ℤ) : ℝ) := by rw [hN]; exact mul_pos hv hw
      exact_mod_cast this
    rw [Int.natAbs_of_nonneg hpos.le, legendreSym_congr d (b := 1) (by simpa using hcong),
      legendreSym.at_one, if_pos hv, if_pos hw]
    push_cast; ring

/-- Infinity types only matter modulo `2`. -/
lemma HasInfinityType.congr {ψ : FiniteOrderHeckeCharacter K} {e e' : InfinitePlace K → ℕ}
    (he : ψ.HasInfinityType e) (h : ∀ v, e v % 2 = e' v % 2) : ψ.HasInfinityType e' := by
  intro a ha hmod
  rw [he a ha hmod]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  split_ifs
  · simp
  · rw [← Nat.mod_add_div (e v) 2, ← Nat.mod_add_div (e' v) 2, pow_add, pow_add, pow_mul, pow_mul,
      h v]
    simp

/-! ### Norms that are quadratic non-residues -/

/-- Split case: with `σ P' = P` distinct primes over `d`, some `b ≡ 1 mod P'` has `(N b / d) = -1`. -/
lemma exists_norm_neg_one_split (hK : IsRealQuadraticField K) (d : ℕ) [hd : Fact d.Prime]
    (hd4 : d % 4 = 3) {P P' : Ideal (𝓞 K)} [P.IsMaximal] [P'.IsMaximal] (hdP : (d : 𝓞 K) ∈ P)
    (hne : P ≠ P') (hσ : conjK hK • P' = P) :
    ∃ b : 𝓞 K, b - 1 ∈ P' ∧ legendreSym d (Algebra.norm ℤ b) = -1 := by
  haveI := isGalois_of_quadratic hK
  obtain ⟨p, hp, q, hq, hpq⟩ := (Ideal.isCoprime_of_isMaximal hne).exists
  refine ⟨p - q, ?_, ?_⟩
  · have : p - q - 1 = -(2 * q) := by linear_combination hpq
    rw [this]; exact P'.neg_mem (P'.mul_mem_left _ hq)
  · set b := p - q with hb
    have hb1 : b + 1 ∈ P := by
      have : b + 1 = 2 * p := by rw [hb]; linear_combination -hpq
      rw [this]; exact P.mul_mem_left _ hp
    have hσb : conjK hK • b - 1 ∈ P := by
      have hb1' : b - 1 ∈ P' := by
        have : b - 1 = -(2 * q) := by rw [hb]; linear_combination hpq
        rw [this]; exact P'.neg_mem (P'.mul_mem_left _ hq)
      have := Ideal.smul_mem_pointwise_smul (conjK hK) _ P' hb1'
      rw [hσ, smul_sub, smul_one] at this
      exact this
    have hmem : ((Algebra.norm ℤ b + 1 : ℤ) : 𝓞 K) ∈ P := by
      have e : ((Algebra.norm ℤ b + 1 : ℤ) : 𝓞 K) =
          (b + 1) * (conjK hK • b) - (conjK hK • b - 1) := by
        have h1 := algebraMap_norm_eq_mul_conj hK b
        simp only [algebraMap_int_eq, eq_intCast] at h1
        push_cast; rw [h1]; ring
      rw [e]; exact P.sub_mem (P.mul_mem_right _ hb1) hσb
    have hdvd := (intCast_mem_iff hd.out hdP _).mp hmem
    rw [legendreSym_congr d (b := -1) (by
      rw [Int.cast_neg, Int.cast_one, eq_neg_iff_add_eq_zero, ← Int.cast_one, ← Int.cast_add,
        ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hdvd)]
    exact legendreSym_neg_one_of_mod_four d hd4

/-- Inert case: if `(d)` is prime, some `b` has `(N b / d) = -1`. -/
lemma exists_norm_neg_one_inert (hK : IsRealQuadraticField K) (d : ℕ) [hd : Fact d.Prime]
    (hd4 : d % 4 = 3) (hdisc : ¬ (d : ℤ) ∣ discr K) {P : Ideal (𝓞 K)} [hPm : P.IsMaximal]
    (hdP : (d : 𝓞 K) ∈ P) (hs : conjK hK • P = P) :
    ∃ b : 𝓞 K, legendreSym d (Algebra.norm ℤ b) = -1 := by
  classical
  haveI := isGalois_of_quadratic hK
  obtain ⟨-, hN, hfrob⟩ := quad_inert hK hd.out hdisc hdP hs
  letI := Ideal.Quotient.field P
  letI : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _
  have hcard : Fintype.card (𝓞 K ⧸ P) = d ^ 2 := by
    rw [← hN, Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (𝓞 K ⧸ P)ˣ)
  have hord : orderOf g = d ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units,
      hcard]
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (g : 𝓞 K ⧸ P)
  refine ⟨b, ?_⟩
  set N : ℤ := Algebra.norm ℤ b with hNdef
  have hNmk : Ideal.Quotient.mk P (N : 𝓞 K) = (g : 𝓞 K ⧸ P) ^ (d + 1) := by
    have h1 := algebraMap_norm_eq_mul_conj hK b
    simp only [algebraMap_int_eq, eq_intCast] at h1
    rw [← hNdef] at h1
    rw [h1, map_mul, hb, pow_succ']
    congr 1
    rw [← hb, ← map_pow, Ideal.Quotient.eq]
    exact hfrob b
  have hN0 : (N : ZMod d) ≠ 0 := by
    intro h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    have hmem : (N : 𝓞 K) ∈ P := (intCast_mem_iff hd.out hdP N).mpr h0
    rw [← Ideal.Quotient.eq_zero_iff_mem, hNmk] at hmem
    exact (g ^ (d + 1)).ne_zero (by rw [Units.val_pow_eq_pow_val]; exact hmem)
  rcases legendreSym.eq_one_or_neg_one d hN0 with h1 | h1
  · exfalso
    obtain ⟨r, hr⟩ := (legendreSym.eq_one_iff d hN0).mp h1
    set y : ℤ := (r.val : ℤ) with hy
    have hyr : (y : ZMod d) = r := by rw [hy]; simp
    have hdvd : (d : ℤ) ∣ y * y - N := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul, hyr, hr, sub_self]
    have hmk : Ideal.Quotient.mk P (N : 𝓞 K) = Ideal.Quotient.mk P (y : 𝓞 K) ^ 2 := by
      rw [sq, ← map_mul, Ideal.Quotient.eq]
      have := (intCast_mem_iff hd.out hdP (y * y - N)).mpr hdvd
      have h2 : ((N : 𝓞 K) - (y : 𝓞 K) * (y : 𝓞 K)) = -(((y * y - N : ℤ)) : 𝓞 K) := by
        push_cast; ring
      rw [h2]; exact P.neg_mem this
    have hy0 : (y : ZMod d) ≠ 0 := by
      intro h0
      apply hN0
      rw [hr, ← hyr, h0, mul_zero]
    have hyferm : Ideal.Quotient.mk P (y : 𝓞 K) ^ (d - 1) = 1 := by
      have hf : ((y ^ (d - 1) : ℤ) : ZMod d) = 1 := by
        rw [Int.cast_pow]; exact ZMod.pow_card_sub_one_eq_one hy0
      have hdvd' : (d : ℤ) ∣ y ^ (d - 1) - 1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hf, Int.cast_one, sub_self]
      have := (intCast_mem_iff hd.out hdP _).mpr hdvd'
      rw [← map_pow, ← map_one (Ideal.Quotient.mk P), Ideal.Quotient.eq]
      exact_mod_cast this
    have hgpow : g ^ ((d + 1) * ((d - 1) / 2)) = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, pow_mul, ← hNmk, hmk, ← pow_mul, Units.val_one]
      have : 2 * ((d - 1) / 2) = d - 1 := by omega
      rw [this, hyferm]
    have hdv := orderOf_dvd_of_pow_eq_one hgpow
    rw [hord] at hdv
    have h3 : 3 ≤ d := by have := hd.out.two_le; omega
    have hpos : 0 < (d + 1) * ((d - 1) / 2) := Nat.mul_pos (by omega) (by omega)
    have hle := Nat.le_of_dvd hpos hdv
    have hlt : (d + 1) * ((d - 1) / 2) < d ^ 2 - 1 := by
      have h5 : (d - 1) / 2 < d - 1 := by omega
      have h6 : (d + 1) * (d - 1) = d ^ 2 - 1 := by
        rw [sq, Nat.mul_sub_one, Nat.add_mul, one_mul]; omega
      calc (d + 1) * ((d - 1) / 2) < (d + 1) * (d - 1) := Nat.mul_lt_mul_of_pos_left h5 (by omega)
        _ = d ^ 2 - 1 := h6
    omega
  · exact h1

/-- For a divisor `J₂ ⊋ (d)` of `(d)` there is `b ≡ 1 mod J₂` whose norm is a non-residue mod `d`. -/
lemma exists_norm_neg_one (hK : IsRealQuadraticField K) (d : ℕ) [hd : Fact d.Prime]
    (hd4 : d % 4 = 3) (hdisc : ¬ (d : ℤ) ∣ discr K) {J₂ : Ideal (𝓞 K)}
    (hJ₂ : Ideal.span {(d : 𝓞 K)} < J₂) :
    ∃ b : 𝓞 K, b - 1 ∈ J₂ ∧ legendreSym d (Algebra.norm ℤ b) = -1 := by
  haveI := isGalois_of_quadratic hK
  obtain ⟨P₀, hP₀m, hP₀⟩ := Ideal.exists_le_maximal _ (span_natCast_ne_top hK hd.out)
  have hdP₀ : (d : 𝓞 K) ∈ P₀ := hP₀ (Ideal.mem_span_singleton_self _)
  haveI := isMaximal_smul (conjK hK) P₀
  by_cases hs : conjK hK • P₀ = P₀
  · obtain ⟨hspan, -, -⟩ := quad_inert hK hd.out hdisc hdP₀ hs
    obtain ⟨b, hb⟩ := exists_norm_neg_one_inert hK d hd4 hdisc hdP₀ hs
    refine ⟨b, ?_, hb⟩
    have hJtop : J₂ = ⊤ := by
      by_contra htop
      have h1 : P₀ ≤ J₂ := hspan ▸ hJ₂.le
      have := hP₀m.eq_of_le htop h1
      rw [← hspan] at this
      exact hJ₂.ne this
    rw [hJtop]; exact Submodule.mem_top
  · obtain ⟨-, hspan, -⟩ := quad_split hK hd.out hdisc hdP₀ hs
    have hσσ : conjK hK • (conjK hK • P₀) = P₀ := by rw [smul_smul, conjK_mul_self, one_smul]
    have hdP₁ : (d : 𝓞 K) ∈ conjK hK • P₀ := natCast_mem_smul _ hdP₀
    have key : ∀ (P P' : Ideal (𝓞 K)) [P.IsMaximal] [P'.IsMaximal], (d : 𝓞 K) ∈ P → P ≠ P' →
        conjK hK • P' = P → P * P' = Ideal.span {(d : 𝓞 K)} → ¬ J₂ ≤ P →
        ∃ b : 𝓞 K, b - 1 ∈ J₂ ∧ legendreSym d (Algebra.norm ℤ b) = -1 := by
      intro P P' hPm hP'm hdP hne hσ hPP' hJP
      obtain ⟨b, hb1, hb⟩ := exists_norm_neg_one_split hK d hd4 hdP hne hσ
      refine ⟨b, ?_, hb⟩
      have hJP' : J₂ ⊔ P = ⊤ := by
        by_contra htop
        obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal _ htop
        have hPM : P = M := hPm.eq_of_le hM.ne_top (le_sup_right.trans hJM)
        exact hJP (le_sup_left.trans (hJM.trans hPM.symm.le))
      have hP'J : P' ≤ J₂ := by
        calc P' = P' * (J₂ ⊔ P) := by rw [hJP', Ideal.mul_top]
          _ = P' * J₂ ⊔ P' * P := Ideal.mul_sup _ _ _
          _ ≤ J₂ := sup_le Ideal.mul_le_right (by rw [mul_comm, hPP']; exact hJ₂.le)
      exact hP'J hb1
    by_cases hJP₀ : J₂ ≤ P₀
    · have hJP₁ : ¬ J₂ ≤ conjK hK • P₀ := by
        intro hJP₁
        have : J₂ ≤ P₀ * (conjK hK • P₀) := by
          rw [Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_of_isMaximal (Ne.symm hs))]
          exact le_inf hJP₀ hJP₁
        rw [← hspan] at this
        exact hJ₂.not_ge this
      exact key (conjK hK • P₀) P₀ hdP₁ hs rfl (by rw [mul_comm, hspan]) hJP₁
    · exact key P₀ (conjK hK • P₀) hdP₀ (Ne.symm hs) hσσ hspan.symm hJP₀

/-! ### Primitivity of the twist -/

omit [NumberField K] in
lemma isCoprime_span_of_sub_mem {I : Ideal (𝓞 K)} {a a' : 𝓞 K}
    (h : IsCoprime (Ideal.span {a}) I) (hsub : a' - a ∈ I) : IsCoprime (Ideal.span {a'}) I := by
  rw [Ideal.isCoprime_iff_sup_eq] at h ⊢
  refine top_unique (h ▸ sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ?_) le_sup_right)
  have : a = a' - (a' - a) := by ring
  rw [this]
  exact Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
    (Ideal.mem_sup_right hsub)

theorem twist_isPrimitive (hK : IsRealQuadraticField K) (χ : FiniteOrderHeckeCharacter K)
    (hχ : χ.IsPrimitive) (d : ℕ) [hd : Fact d.Prime] (hd4 : d % 4 = 3)
    (hdisc : ¬ (d : ℤ) ∣ discr K) (hcop : IsCoprime χ.conductor (Ideal.span {(d : 𝓞 K)})) :
    (twist hK χ d).IsPrimitive := by
  intro J hJ
  rw [twist_conductor] at hJ
  set 𝔣 := χ.conductor with h𝔣
  set D := Ideal.span {(d : 𝓞 K)} with hD
  set J₁ := J ⊔ 𝔣 with hJ₁def
  set J₂ := J ⊔ D with hJ₂def
  have hc12 : IsCoprime J₁ J₂ :=
    isCoprime_of_le (isCoprime_of_le_right hcop le_sup_right) le_sup_right
  have hJeq : J = J₁ ⊓ J₂ := by
    refine le_antisymm (le_inf le_sup_left le_sup_left) ?_
    rw [← Ideal.mul_eq_inf_of_isCoprime hc12, Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
    exact sup_le (sup_le Ideal.mul_le_left Ideal.mul_le_left) (sup_le Ideal.mul_le_right hJ.le)
  obtain ⟨p, hp, q, hq, hpq⟩ := hcop.exists
  have hND : 𝔣 * D ≠ ⊥ := mul_ne_zero χ.conductor_ne_bot (span_natCast_ne_bot hd.out)
  have hM : ((Ideal.absNorm (𝔣 * D) : ℕ) : 𝓞 K) ∈ 𝔣 * D := Ideal.absNorm_mem _
  by_cases hA : 𝔣 < J₁
  · obtain ⟨a, ha0, ha1, hacop, hapos, hane⟩ := hχ J₁ hA
    obtain ⟨k, hk⟩ := exists_isTotPos_add (a * q + p) (absNorm_pos_of_ne_bot hND)
    set n : 𝓞 K := ((k * Ideal.absNorm (𝔣 * D) : ℕ) : 𝓞 K) with hn
    have hnM : n ∈ 𝔣 * D := by rw [hn, Nat.cast_mul]; exact Ideal.mul_mem_left _ _ hM
    set a' := a * q + p + n with ha'
    have ha'a : a' - a ∈ 𝔣 := by
      have : a' - a = (1 - a) * p + n := by rw [ha']; linear_combination a * hpq
      rw [this]; exact 𝔣.add_mem (𝔣.mul_mem_left _ hp) (Ideal.mul_le_left hnM)
    have ha'1 : a' - 1 ∈ D := by
      have : a' - 1 = (a - 1) * q + n := by rw [ha']; linear_combination hpq
      rw [this]; exact D.add_mem (D.mul_mem_left _ hq) (Ideal.mul_le_right hnM)
    refine ⟨a', hk.1, ?_, ?_, fun v _ ↦ hk.2 v (hK.2 v), ?_⟩
    · rw [hJeq]
      refine ⟨?_, (le_sup_right : D ≤ J₂) ha'1⟩
      have : a' - 1 = (a' - a) + (a - 1) := by ring
      rw [this]
      exact J₁.add_mem ((le_sup_right : 𝔣 ≤ J₁) ha'a) ha1
    · rw [twist_conductor]
      exact IsCoprime.mul_right (isCoprime_span_of_sub_mem hacop ha'a)
        (isCoprime_span_of_sub_one_mem ha'1)
    · rw [twist_coeff, ← coeff_span_eq_of_sub_mem χ ha0 hk.1 hacop ha'a hapos
        (fun v _ ↦ hk.2 v (hK.2 v))]
      have hpos : 0 < Algebra.norm ℤ a' := norm_pos_of_isTotPos hK (fun v ↦ hk.2 v (hK.2 v))
      rw [Ideal.absNorm_span_singleton, Int.natAbs_of_nonneg hpos.le,
        legendreSym_congr d (norm_congr_of_sub_mem hK hd.out (x := a') (y := 1) ha'1),
        map_one, legendreSym.at_one, Int.cast_one, mul_one]
      exact hane
  · have hJ₁ : J₁ = 𝔣 := ((le_sup_right : 𝔣 ≤ J₁).lt_or_eq.resolve_left hA).symm
    have hD2 : D < J₂ := by
      refine lt_of_le_of_ne le_sup_right fun h ↦ hJ.ne ?_
      rw [hJeq, hJ₁, ← h, Ideal.mul_eq_inf_of_isCoprime hcop]
    obtain ⟨b, hb1, hbleg⟩ := exists_norm_neg_one hK d hd4 hdisc hD2
    obtain ⟨k, hk⟩ := exists_isTotPos_add (p * b + q) (absNorm_pos_of_ne_bot hND)
    set n : 𝓞 K := ((k * Ideal.absNorm (𝔣 * D) : ℕ) : 𝓞 K) with hn
    have hnM : n ∈ 𝔣 * D := by rw [hn, Nat.cast_mul]; exact Ideal.mul_mem_left _ _ hM
    set a := p * b + q + n with ha
    have ha1 : a - 1 ∈ 𝔣 := by
      have : a - 1 = p * (b - 1) + n := by rw [ha]; linear_combination hpq
      rw [this]; exact 𝔣.add_mem (𝔣.mul_mem_right _ hp) (Ideal.mul_le_left hnM)
    have hab : a - b ∈ D := by
      have : a - b = q * (1 - b) + n := by rw [ha]; linear_combination b * hpq
      rw [this]; exact D.add_mem (D.mul_mem_right _ hq) (Ideal.mul_le_right hnM)
    have hpos : 0 < Algebra.norm ℤ a := norm_pos_of_isTotPos hK (fun v ↦ hk.2 v (hK.2 v))
    have hval : legendreSym d (Ideal.absNorm (Ideal.span {a}) : ℤ) = -1 := by
      rw [Ideal.absNorm_span_singleton, Int.natAbs_of_nonneg hpos.le,
        legendreSym_congr d (norm_congr_of_sub_mem hK hd.out hab), hbleg]
    refine ⟨a, hk.1, ?_, ?_, fun v _ ↦ hk.2 v (hK.2 v), ?_⟩
    · rw [hJeq, hJ₁]
      refine ⟨ha1, ?_⟩
      have : a - 1 = (a - b) + (b - 1) := by ring
      rw [this]
      exact J₂.add_mem ((le_sup_right : D ≤ J₂) hab) hb1
    · rw [twist_conductor]
      refine IsCoprime.mul_right (isCoprime_span_of_sub_one_mem ha1) ?_
      by_contra hnc
      have := (legendreSym_absNorm_eq_zero_iff hK).mpr hnc
      rw [hval] at this
      norm_num at this
    · rw [twist_coeff, χ.principal_trivial a hk.1 ha1 (fun v _ ↦ hk.2 v (hK.2 v)), hval]
      norm_num

theorem twist_not_isPrincipal (hK : IsRealQuadraticField K) (χ : FiniteOrderHeckeCharacter K)
    (hχ : χ.IsPrimitive) (d : ℕ) [hd : Fact d.Prime] (hd4 : d % 4 = 3)
    (hdisc : ¬ (d : ℤ) ∣ discr K) (hcop : IsCoprime χ.conductor (Ideal.span {(d : 𝓞 K)})) :
    ¬ (twist hK χ d).IsPrincipal := by
  intro hP
  have hlt : (twist hK χ d).conductor < χ.conductor := by
    rw [twist_conductor]
    refine lt_of_le_of_ne Ideal.mul_le_left fun h ↦ span_natCast_ne_top hK hd.out ?_
    have h' : χ.conductor * Ideal.span {(d : 𝓞 K)} = χ.conductor * ⊤ := by rw [Ideal.mul_top]; exact h
    exact mul_left_cancel₀ (show χ.conductor ≠ 0 from χ.conductor_ne_bot) h'
  obtain ⟨a, ha0, -, hacop, -, hane⟩ :=
    twist_isPrimitive hK χ hχ d hd4 hdisc hcop χ.conductor hlt
  exact hane (hP _ (span_singleton_ne_bot ha0) hacop)

end RealQuadraticHecke.ClassField
