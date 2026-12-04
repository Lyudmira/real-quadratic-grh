import K.Imported

/-!
# Ray classes and the conductor of a finite-order Hecke character

Elementary facts about ray class characters of a number field `K` (no class field theory):

* `ClassField.exists_isTotPos_add`: adding a large multiple of a positive integer makes an
  integer of `K` positive at every infinite place.
* `ClassField.exists_mover`: every ideal prime to `J` is equivalent, modulo the ray of `J`, to an
  ideal prime to a given multiple `𝔪` of `J`.
* `ClassField.descend`: a ray class character modulo `𝔪` that is trivial on the principal
  ideals of the ray of a divisor `J` of `𝔪` is induced from a character modulo `J`.
* `ClassField.exists_isPrimitive`: every finite-order Hecke character is induced from a primitive
  one (its conductor divides the given modulus, the infinite part is kept).
-/

noncomputable section

open NumberField

universe u

namespace RealQuadraticHecke.ClassField

open FiniteOrderHeckeCharacter

variable {K : Type u} [Field K] [NumberField K]

/-! ### Signs at the infinite places -/

/-- `a` is nonzero and positive at every real place. -/
def IsTotPos (a : 𝓞 K) : Prop :=
  a ≠ 0 ∧ ∀ v : InfinitePlace K, v.IsReal → 0 < (v.embedding (a : K)).re

omit [NumberField K] in
lemma re_embedding_mul {v : InfinitePlace K} (hv : v.IsReal) (x y : K) :
    (v.embedding (x * y)).re = (v.embedding x).re * (v.embedding y).re := by
  simp only [← InfinitePlace.embedding_of_isReal_apply hv, map_mul, Complex.ofReal_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

omit [NumberField K] in
lemma re_embedding_mul_pos {v : InfinitePlace K} (hv : v.IsReal) {x y : K}
    (hx : 0 < (v.embedding x).re) (hy : 0 < (v.embedding y).re) :
    0 < (v.embedding (x * y)).re := by
  rw [re_embedding_mul hv]; exact mul_pos hx hy

lemma IsTotPos.mul {a b : 𝓞 K} (ha : IsTotPos a) (hb : IsTotPos b) : IsTotPos (a * b) :=
  ⟨mul_ne_zero ha.1 hb.1, fun v hv ↦ re_embedding_mul_pos hv (ha.2 v hv) (hb.2 v hv)⟩

lemma isTotPos_one : IsTotPos (1 : 𝓞 K) :=
  ⟨one_ne_zero, fun v _ ↦ by simp⟩

/-- Adding a large multiple of a positive integer `n` to `x` makes it positive at every infinite
place. -/
lemma exists_isTotPos_add (x : 𝓞 K) {n : ℕ} (hn : 0 < n) :
    ∃ m : ℕ, IsTotPos (x + ((m * n : ℕ) : 𝓞 K)) := by
  classical
  let B : ℝ := ∑ v : InfinitePlace K, |(v.embedding (x : K)).re|
  obtain ⟨m, hm⟩ := exists_nat_gt B
  have hpos : ∀ v : InfinitePlace K,
      0 < (v.embedding ((x + ((m * n : ℕ) : 𝓞 K) : 𝓞 K) : K)).re := by
    intro v
    have hv : |(v.embedding (x : K)).re| ≤ B :=
      Finset.single_le_sum (f := fun v : InfinitePlace K ↦ |(v.embedding (x : K)).re|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ v)
    have hcoe : ((x + ((m * n : ℕ) : 𝓞 K) : 𝓞 K) : K) = (x : K) + ((m * n : ℕ) : K) := by
      push_cast; ring
    rw [hcoe, map_add, map_natCast, Complex.add_re, Complex.natCast_re]
    have h1 : (m : ℝ) ≤ ((m * n : ℕ) : ℝ) := by
      push_cast
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    linarith [neg_abs_le ((v.embedding (x : K)).re)]
  refine ⟨m, ?_, fun v _ ↦ hpos v⟩
  intro h0
  obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have := hpos v
  rw [h0] at this
  simp at this

/-! ### Rays -/

/-- `a` lies in the ray modulo `J` and the real places `S`: it is nonzero, `≡ 1 mod J`, and
positive at the places of `S`. -/
def InRay (J : Ideal (𝓞 K)) (S : Set (InfinitePlace K)) (a : 𝓞 K) : Prop :=
  a ≠ 0 ∧ a - 1 ∈ J ∧ ∀ v ∈ S, 0 < (v.embedding (a : K)).re

lemma inRay_one (J : Ideal (𝓞 K)) (S : Set (InfinitePlace K)) : InRay J S 1 :=
  ⟨one_ne_zero, by simp, fun v _ ↦ by simp⟩

lemma InRay.mul {J : Ideal (𝓞 K)} {S : Set (InfinitePlace K)} (hS : ∀ v ∈ S, v.IsReal)
    {a b : 𝓞 K} (ha : InRay J S a) (hb : InRay J S b) : InRay J S (a * b) := by
  refine ⟨mul_ne_zero ha.1 hb.1, ?_, fun v hv ↦ ?_⟩
  · have : a * b - 1 = a * (b - 1) + (a - 1) := by ring
    rw [this]; exact J.add_mem (J.mul_mem_left _ hb.2.1) ha.2.1
  · exact re_embedding_mul_pos (hS v hv) (ha.2.2 v hv) (hb.2.2 v hv)

omit [NumberField K] in
lemma InRay.mono {J J' : Ideal (𝓞 K)} {S : Set (InfinitePlace K)} (h : J ≤ J') {a : 𝓞 K}
    (ha : InRay J S a) : InRay J' S a :=
  ⟨ha.1, h ha.2.1, ha.2.2⟩

omit [NumberField K] in
lemma inRay_of_isTotPos {J : Ideal (𝓞 K)} {S : Set (InfinitePlace K)} (hS : ∀ v ∈ S, v.IsReal)
    {a : 𝓞 K} (ha : IsTotPos a) (h1 : a - 1 ∈ J) : InRay J S a :=
  ⟨ha.1, h1, fun v hv ↦ ha.2 v (hS v hv)⟩

omit [NumberField K] in
lemma isCoprime_span_of_sub_one_mem {J : Ideal (𝓞 K)} {a : 𝓞 K} (ha : a - 1 ∈ J) :
    IsCoprime (Ideal.span {a}) J := by
  rw [Ideal.isCoprime_iff_exists]
  refine ⟨a, Ideal.mem_span_singleton_self a, 1 - a, ?_, by ring⟩
  have : 1 - a = -(a - 1) := by ring
  rw [this]; exact J.neg_mem ha

omit [NumberField K] in
lemma isCoprime_of_le {I I' J : Ideal (𝓞 K)} (h : IsCoprime I J) (hle : I ≤ I') :
    IsCoprime I' J := by
  rw [Ideal.isCoprime_iff_sup_eq] at h ⊢
  exact top_unique (h ▸ sup_le_sup_right hle J)

omit [NumberField K] in
lemma isCoprime_of_le_right {I J J' : Ideal (𝓞 K)} (h : IsCoprime I J) (hle : J ≤ J') :
    IsCoprime I J' :=
  (isCoprime_of_le h.symm hle).symm

omit [NumberField K] in
lemma isCoprime_top_left (J : Ideal (𝓞 K)) : IsCoprime (⊤ : Ideal (𝓞 K)) J := by
  rw [← Ideal.one_eq_top]; exact isCoprime_one_left

lemma absNorm_pos_of_ne_bot {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) : 0 < Ideal.absNorm I :=
  Nat.pos_of_ne_zero (fun h ↦ hI (Ideal.absNorm_eq_zero_iff.mp h))

omit [NumberField K] in
lemma span_singleton_ne_bot {x : 𝓞 K} (hx : x ≠ 0) : Ideal.span {x} ≠ ⊥ := by
  rwa [Ne, Ideal.span_singleton_eq_bot]

/-- An element of a nonzero ideal `C` coprime to `𝔪` that is `≡ 1 mod 𝔪` and totally positive. -/
lemma exists_mem_sub_one_mem_isTotPos {C 𝔪 : Ideal (𝓞 K)} (hC : C ≠ ⊥) (h𝔪 : 𝔪 ≠ ⊥)
    (hcop : IsCoprime C 𝔪) : ∃ w ∈ C, w - 1 ∈ 𝔪 ∧ IsTotPos w := by
  obtain ⟨c, hc, m, hm, hcm⟩ := hcop.exists
  have hne : C * 𝔪 ≠ ⊥ := mul_ne_zero hC h𝔪
  obtain ⟨k, hk⟩ := exists_isTotPos_add c (absNorm_pos_of_ne_bot hne)
  set n : 𝓞 K := ((k * Ideal.absNorm (C * 𝔪) : ℕ) : 𝓞 K) with hn
  have hmem : n ∈ C * 𝔪 := by
    rw [hn, Nat.cast_mul]; exact (C * 𝔪).mul_mem_left _ (Ideal.absNorm_mem _)
  refine ⟨c + n, C.add_mem hc (Ideal.mul_le_left hmem), ?_, hk⟩
  have : c + n - 1 = -m + n := by linear_combination hcm
  rw [this]; exact 𝔪.add_mem (𝔪.neg_mem hm) (Ideal.mul_le_right hmem)

/-- Every ideal `I ≠ 0` prime to `J` is equivalent modulo the ray of `J` to an ideal prime to a
given multiple `𝔪` of `J`: `I (z) = I' (y)` with `z ≡ 1 mod 𝔪`, `y ≡ 1 mod J`, both totally
positive, and `I'` prime to `𝔪`. -/
lemma exists_mover {𝔪 J : Ideal (𝓞 K)} (h𝔪 : 𝔪 ≠ ⊥) (hJ : 𝔪 ≤ J)
    {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hIJ : IsCoprime I J) :
    ∃ (I' : Ideal (𝓞 K)) (z y : 𝓞 K), I' ≠ ⊥ ∧ IsCoprime I' 𝔪 ∧ IsTotPos z ∧ z - 1 ∈ 𝔪 ∧
      IsTotPos y ∧ y - 1 ∈ J ∧ I * Ideal.span {z} = I' * Ideal.span {y} := by
  classical
  have hJne : J ≠ ⊥ := ne_bot_of_le_ne_bot h𝔪 hJ
  -- the primes of `𝔪` not containing `J`
  obtain ⟨T, hT⟩ : ∃ T : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)),
      ∀ v, v ∈ T ↔ v.asIdeal ∣ 𝔪 ∧ ¬ J ≤ v.asIdeal :=
    ⟨(Ideal.finite_factors (show 𝔪 ≠ 0 from h𝔪)).toFinset.filter (fun v ↦ ¬ J ≤ v.asIdeal),
      fun v ↦ by simp⟩
  obtain ⟨𝔫, h𝔫def⟩ : ∃ 𝔫 : Ideal (𝓞 K), 𝔫 = ∏ v ∈ T, v.asIdeal := ⟨_, rfl⟩
  have h𝔫 : 𝔫 ≠ ⊥ := by
    rw [← Submodule.zero_eq_bot, h𝔫def]
    exact Finset.prod_ne_zero_iff.mpr fun v _ ↦ v.ne_bot
  have h𝔫J : IsCoprime 𝔫 J := by
    rw [h𝔫def]
    refine IsCoprime.prod_left fun v hv ↦ ?_
    have hv' := ((hT v).mp hv).2
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hne
    exact hv' (le_sup_right.trans ((v.isMaximal.eq_of_le hne le_sup_left).symm.le))
  have hI𝔫 : I * 𝔫 ≠ ⊥ := mul_ne_zero hI h𝔫
  obtain ⟨a, ha⟩ := IsDedekindDomain.exists_sup_span_eq (Ideal.mul_le_left : I * 𝔫 ≤ I)
    (show I * 𝔫 ≠ 0 from hI𝔫)
  obtain ⟨p, hp, q, hq, hpq⟩ := (hIJ.mul_left h𝔫J).exists
  have hN : I * 𝔫 * J ≠ ⊥ := mul_ne_zero hI𝔫 hJne
  obtain ⟨k, hk⟩ := exists_isTotPos_add (a * q + p) (absNorm_pos_of_ne_bot hN)
  set n : 𝓞 K := ((k * Ideal.absNorm (I * 𝔫 * J) : ℕ) : 𝓞 K) with hn
  have hnmem : n ∈ I * 𝔫 * J := by
    rw [hn, Nat.cast_mul]; exact (I * 𝔫 * J).mul_mem_left _ (Ideal.absNorm_mem _)
  set y : 𝓞 K := a * q + p + n with hy
  have hya : y - a ∈ I * 𝔫 := by
    have : y - a = (1 - a) * p + n := by rw [hy]; linear_combination a * hpq
    rw [this]; exact (I * 𝔫).add_mem ((I * 𝔫).mul_mem_left _ hp) (Ideal.mul_le_left hnmem)
  have hy1 : y - 1 ∈ J := by
    have : y - 1 = (a - 1) * q + n := by rw [hy]; linear_combination hpq
    rw [this]; exact J.add_mem (J.mul_mem_left _ hq) (Ideal.mul_le_right hnmem)
  have hsup : I * 𝔫 ⊔ Ideal.span {y} = I := by
    refine Eq.trans ?_ ha
    apply le_antisymm
    · refine sup_le le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
      have : y = (y - a) + a := by ring
      rw [this]
      exact Ideal.add_mem _ (Ideal.mem_sup_left hya)
        (Ideal.mem_sup_right (Ideal.mem_span_singleton_self a))
    · refine sup_le le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
      have : a = y - (y - a) := by ring
      rw [this]
      exact Ideal.sub_mem _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self y))
        (Ideal.mem_sup_left hya)
  have hyI : y ∈ I := hsup ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self y)
  obtain ⟨E, hE⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem I).mpr hyI)
  have h𝔫E : 𝔫 ⊔ E = ⊤ := by
    have h1 : I * (𝔫 ⊔ E) = I * ⊤ := by rw [Ideal.mul_sup, ← hE, hsup, Ideal.mul_top]
    exact mul_left_cancel₀ (show I ≠ 0 from hI) h1
  have hEJ : IsCoprime E J :=
    isCoprime_of_le (isCoprime_span_of_sub_one_mem hy1) (by rw [hE]; exact Ideal.mul_le_right)
  have hE𝔪 : IsCoprime E 𝔪 := by
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hne
    obtain ⟨P, hPmax, hP⟩ := Ideal.exists_le_maximal _ hne
    have hEP : E ≤ P := le_sup_left.trans hP
    have h𝔪P : 𝔪 ≤ P := le_sup_right.trans hP
    by_cases hJP : J ≤ P
    · exact hPmax.ne_top (top_unique (Ideal.isCoprime_iff_sup_eq.mp hEJ ▸ sup_le hEP hJP))
    · have hvT : (⟨P, hPmax.isPrime, ne_bot_of_le_ne_bot h𝔪 h𝔪P⟩ :
          IsDedekindDomain.HeightOneSpectrum (𝓞 K)) ∈ T :=
        (hT _).mpr ⟨Ideal.dvd_iff_le.mpr h𝔪P, hJP⟩
      have hdvd := Finset.dvd_prod_of_mem
        (fun w : IsDedekindDomain.HeightOneSpectrum (𝓞 K) ↦ w.asIdeal) hvT
      have h𝔫P : 𝔫 ≤ P := by rw [h𝔫def]; exact Ideal.le_of_dvd hdvd
      have htop : 𝔫 ⊔ E ≤ P := sup_le h𝔫P hEP
      rw [h𝔫E] at htop
      exact hPmax.ne_top (top_unique htop)
  have hyne : y ≠ 0 := hk.1
  have hEne : E ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot] at hE
    exact span_singleton_ne_bot hyne hE
  obtain ⟨z, hzE, hz1, hzpos⟩ := exists_mem_sub_one_mem_isTotPos hEne h𝔪 hE𝔪
  obtain ⟨I', hI'⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem E).mpr hzE)
  have hI'𝔪 : IsCoprime I' 𝔪 :=
    isCoprime_of_le (isCoprime_span_of_sub_one_mem hz1) (by rw [hI']; exact Ideal.mul_le_right)
  have hI'ne : I' ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot] at hI'
    exact span_singleton_ne_bot hzpos.1 hI'
  refine ⟨I', z, y, hI'ne, hI'𝔪, hzpos, hz1, hk, hy1, ?_⟩
  rw [hI', ← mul_assoc, ← hE, mul_comm]

/-! ### Descent to a divisor of the modulus -/

/-- `ψ` is trivial on the principal ideals of the ray of `J` (with the infinite part of its
modulus) that are prime to its modulus. -/
def Descends (ψ : FiniteOrderHeckeCharacter K) (J : Ideal (𝓞 K)) : Prop :=
  ψ.conductor ≤ J ∧ ∀ a : 𝓞 K, InRay J ψ.infiniteConductor a →
    IsCoprime (Ideal.span {a}) ψ.conductor → ψ.coeff (Ideal.span {a}) = 1

lemma descends_conductor (ψ : FiniteOrderHeckeCharacter K) : Descends ψ ψ.conductor :=
  ⟨le_rfl, fun a ha _ ↦ ψ.principal_trivial a ha.1 ha.2.1 ha.2.2⟩

lemma coeff_ne_zero (ψ : FiniteOrderHeckeCharacter K) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥)
    (hc : IsCoprime I ψ.conductor) : ψ.coeff I ≠ 0 :=
  fun h ↦ ((ψ.coeff_eq_zero_iff I).mp h).elim hI (· hc)

lemma coeff_bot (ψ : FiniteOrderHeckeCharacter K) : ψ.coeff ⊥ = 0 :=
  (ψ.coeff_eq_zero_iff ⊥).mpr (Or.inl rfl)

/-- Well-definedness of the descended character: if `C (u) = C' (v)` with `u, v` in the ray of `J`
and `C, C'` prime to the modulus, then `ψ(C) = ψ(C')`. -/
lemma Descends.coeff_eq {ψ : FiniteOrderHeckeCharacter K} {J : Ideal (𝓞 K)} (hd : Descends ψ J)
    {C C' : Ideal (𝓞 K)} (hC : IsCoprime C ψ.conductor) (hC' : IsCoprime C' ψ.conductor)
    {u v : 𝓞 K} (hu : InRay J ψ.infiniteConductor u) (hv : InRay J ψ.infiniteConductor v)
    (h : C * Ideal.span {u} = C' * Ideal.span {v}) : ψ.coeff C = ψ.coeff C' := by
  have hS := ψ.infiniteConductor_isReal
  by_cases hCb : C = ⊥
  · have : C' = ⊥ := by
      rw [hCb, Ideal.bot_mul] at h
      exact (mul_eq_zero.mp (show C' * Ideal.span {v} = 0 from h.symm)).resolve_right
        (span_singleton_ne_bot hv.1)
    rw [hCb, this]
  obtain ⟨w, hwC, hw1, hwpos⟩ := exists_mem_sub_one_mem_isTotPos hCb ψ.conductor_ne_bot hC
  obtain ⟨E, hE⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem C).mpr hwC)
  have hE𝔪 : IsCoprime E ψ.conductor :=
    isCoprime_of_le (isCoprime_span_of_sub_one_mem hw1) (by rw [hE]; exact Ideal.mul_le_right)
  have hEne : E ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot] at hE
    exact span_singleton_ne_bot hwpos.1 hE
  have hwu : Ideal.span {w * u} = Ideal.span {v} * (E * C') := by
    rw [← Ideal.span_singleton_mul_span_singleton, hE]
    calc C * E * Ideal.span {u} = E * (C * Ideal.span {u}) := by ring
      _ = E * (C' * Ideal.span {v}) := by rw [h]
      _ = Ideal.span {v} * (E * C') := by ring
  have hmem : w * u ∈ Ideal.span {v} :=
    Ideal.mul_le_left (hwu ▸ Ideal.mem_span_singleton_self (w * u))
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hmem
  have hspan_t : Ideal.span {t} = E * C' := by
    refine mul_left_cancel₀ (show Ideal.span {v} ≠ 0 from span_singleton_ne_bot hv.1) ?_
    rw [Ideal.span_singleton_mul_span_singleton, mul_comm v t, ht, hwu]
  have ht_ray : InRay J ψ.infiniteConductor t := by
    refine ⟨?_, ?_, fun s hs ↦ ?_⟩
    · rintro rfl
      rw [zero_mul] at ht
      exact mul_ne_zero hwpos.1 hu.1 ht.symm
    · have : t - 1 = t * (-(v - 1)) + (w * (u - 1) + (w - 1)) := by linear_combination ht
      rw [this]
      exact J.add_mem (J.mul_mem_left _ (J.neg_mem hv.2.1))
        (J.add_mem (J.mul_mem_left _ hu.2.1) (hd.1 hw1))
    · have hreal := hS s hs
      have h1 : 0 < (s.embedding ((t : K) * (v : K))).re := by
        have e : (t : K) * (v : K) = (w : K) * (u : K) := by exact_mod_cast ht
        rw [e]
        exact re_embedding_mul_pos hreal (hwpos.2 s hreal) (hu.2.2 s hs)
      rw [re_embedding_mul hreal] at h1
      exact (mul_pos_iff_of_pos_right (hv.2.2 s hs)).mp h1
  have hψt : ψ.coeff (Ideal.span {t}) = 1 := hd.2 t ht_ray (hspan_t ▸ hE𝔪.mul_left hC')
  have hψw : ψ.coeff (Ideal.span {w}) = 1 :=
    ψ.principal_trivial w hwpos.1 hw1 (fun s hs ↦ hwpos.2 s (hS s hs))
  rw [hE, ψ.coeff_mul] at hψw
  rw [hspan_t, ψ.coeff_mul] at hψt
  exact mul_right_cancel₀ (coeff_ne_zero ψ hEne hE𝔪) (hψw.trans (hψt.symm.trans (mul_comm _ _)))

lemma Descends.exists_mover {ψ : FiniteOrderHeckeCharacter K} {J : Ideal (𝓞 K)}
    (hd : Descends ψ J) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hIJ : IsCoprime I J) :
    ∃ (I' : Ideal (𝓞 K)) (z y : 𝓞 K), I' ≠ ⊥ ∧ IsCoprime I' ψ.conductor ∧
      InRay J ψ.infiniteConductor z ∧ InRay J ψ.infiniteConductor y ∧
      I * Ideal.span {z} = I' * Ideal.span {y} := by
  obtain ⟨I', z, y, hI', hcop, hz, hz1, hy, hy1, e⟩ :=
    ClassField.exists_mover ψ.conductor_ne_bot hd.1 hI hIJ
  exact ⟨I', z, y, hI', hcop, inRay_of_isTotPos ψ.infiniteConductor_isReal hz (hd.1 hz1),
    inRay_of_isTotPos ψ.infiniteConductor_isReal hy hy1, e⟩

lemma Descends.coeff_eq_of_mover {ψ : FiniteOrderHeckeCharacter K} {J : Ideal (𝓞 K)}
    (hd : Descends ψ J) {I I₁ I₂ : Ideal (𝓞 K)} {z₁ y₁ z₂ y₂ : 𝓞 K}
    (h₁ : IsCoprime I₁ ψ.conductor) (h₂ : IsCoprime I₂ ψ.conductor)
    (hz₁ : InRay J ψ.infiniteConductor z₁) (hy₁ : InRay J ψ.infiniteConductor y₁)
    (hz₂ : InRay J ψ.infiniteConductor z₂) (hy₂ : InRay J ψ.infiniteConductor y₂)
    (e₁ : I * Ideal.span {z₁} = I₁ * Ideal.span {y₁})
    (e₂ : I * Ideal.span {z₂} = I₂ * Ideal.span {y₂}) : ψ.coeff I₁ = ψ.coeff I₂ := by
  have hS := ψ.infiniteConductor_isReal
  refine hd.coeff_eq h₁ h₂ (hy₁.mul hS hz₂) (hy₂.mul hS hz₁) ?_
  rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
    ← mul_assoc, ← mul_assoc, ← e₁, ← e₂]
  ring

open Classical in
/-- The values of the descended character. -/
def descCoeff (ψ : FiniteOrderHeckeCharacter K) {J : Ideal (𝓞 K)} (hd : Descends ψ J)
    (I : Ideal (𝓞 K)) : ℂ :=
  if h : I ≠ ⊥ ∧ IsCoprime I J then ψ.coeff (hd.exists_mover h.1 h.2).choose else 0

lemma descCoeff_eq {ψ : FiniteOrderHeckeCharacter K} {J : Ideal (𝓞 K)} (hd : Descends ψ J)
    {I I' : Ideal (𝓞 K)} {z y : 𝓞 K} (hI : I ≠ ⊥) (hIJ : IsCoprime I J)
    (hI' : IsCoprime I' ψ.conductor) (hz : InRay J ψ.infiniteConductor z)
    (hy : InRay J ψ.infiniteConductor y) (e : I * Ideal.span {z} = I' * Ideal.span {y}) :
    descCoeff ψ hd I = ψ.coeff I' := by
  classical
  rw [descCoeff, dif_pos ⟨hI, hIJ⟩]
  obtain ⟨z₀, y₀, -, h₀cop, hz₀, hy₀, e₀⟩ := (hd.exists_mover hI hIJ).choose_spec
  exact hd.coeff_eq_of_mover h₀cop hI' hz₀ hy₀ hz hy e₀ e

lemma descCoeff_eq_zero {ψ : FiniteOrderHeckeCharacter K} {J : Ideal (𝓞 K)} (hd : Descends ψ J)
    {I : Ideal (𝓞 K)} (h : ¬(I ≠ ⊥ ∧ IsCoprime I J)) : descCoeff ψ hd I = 0 := by
  classical
  rw [descCoeff, dif_neg h]

/-- The character modulo `J` (with the same infinite part) inducing `ψ`. -/
def descend (ψ : FiniteOrderHeckeCharacter K) {J : Ideal (𝓞 K)} (hd : Descends ψ J) :
    FiniteOrderHeckeCharacter K where
  conductor := J
  conductor_ne_bot := ne_bot_of_le_ne_bot ψ.conductor_ne_bot hd.1
  infiniteConductor := ψ.infiniteConductor
  infiniteConductor_isReal := ψ.infiniteConductor_isReal
  coeff := descCoeff ψ hd
  coeff_top := by
    rw [descCoeff_eq hd (I' := ⊤) (z := 1) (y := 1) top_ne_bot (isCoprime_top_left J)
      (isCoprime_top_left _) (inRay_one _ _) (inRay_one _ _) rfl, ψ.coeff_top]
  coeff_mul I₁ I₂ := by
    have hS := ψ.infiniteConductor_isReal
    by_cases h₁ : I₁ ≠ ⊥ ∧ IsCoprime I₁ J
    · by_cases h₂ : I₂ ≠ ⊥ ∧ IsCoprime I₂ J
      · obtain ⟨I₁', z₁, y₁, -, c₁, hz₁, hy₁, e₁⟩ := hd.exists_mover h₁.1 h₁.2
        obtain ⟨I₂', z₂, y₂, -, c₂, hz₂, hy₂, e₂⟩ := hd.exists_mover h₂.1 h₂.2
        rw [descCoeff_eq hd h₁.1 h₁.2 c₁ hz₁ hy₁ e₁, descCoeff_eq hd h₂.1 h₂.2 c₂ hz₂ hy₂ e₂,
          descCoeff_eq hd (I' := I₁' * I₂') (z := z₁ * z₂) (y := y₁ * y₂)
            (mul_ne_zero h₁.1 h₂.1) (h₁.2.mul_left h₂.2) (c₁.mul_left c₂) (hz₁.mul hS hz₂)
            (hy₁.mul hS hy₂), ψ.coeff_mul]
        rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton]
        calc I₁ * I₂ * (Ideal.span {z₁} * Ideal.span {z₂})
            = (I₁ * Ideal.span {z₁}) * (I₂ * Ideal.span {z₂}) := by ring
          _ = (I₁' * Ideal.span {y₁}) * (I₂' * Ideal.span {y₂}) := by rw [e₁, e₂]
          _ = I₁' * I₂' * (Ideal.span {y₁} * Ideal.span {y₂}) := by ring
      · have h12 : ¬(I₁ * I₂ ≠ ⊥ ∧ IsCoprime (I₁ * I₂) J) := fun h ↦
          h₂ ⟨right_ne_zero_of_mul h.1, (IsCoprime.mul_left_iff.mp h.2).2⟩
        rw [descCoeff_eq_zero hd h12, descCoeff_eq_zero hd h₂, mul_zero]
    · have h12 : ¬(I₁ * I₂ ≠ ⊥ ∧ IsCoprime (I₁ * I₂) J) := fun h ↦
        h₁ ⟨left_ne_zero_of_mul h.1, (IsCoprime.mul_left_iff.mp h.2).1⟩
      rw [descCoeff_eq_zero hd h12, descCoeff_eq_zero hd h₁, zero_mul]
  coeff_eq_zero_iff I := by
    by_cases h : I ≠ ⊥ ∧ IsCoprime I J
    · obtain ⟨I', z, y, hI'ne, c, hz, hy, e⟩ := hd.exists_mover h.1 h.2
      rw [descCoeff_eq hd h.1 h.2 c hz hy e]
      constructor
      · intro h0; exact absurd h0 (coeff_ne_zero ψ hI'ne c)
      · rintro (h' | h')
        · exact absurd h' h.1
        · exact absurd h.2 h'
    · rw [descCoeff_eq_zero hd h]
      simp only [true_iff]
      by_contra h'
      push_neg at h'
      exact h ⟨h'.1, h'.2⟩
  principal_trivial a ha hmod hpos := by
    rw [descCoeff_eq hd (I' := ⊤) (z := 1) (y := a) (span_singleton_ne_bot ha)
      (isCoprime_span_of_sub_one_mem hmod) (isCoprime_top_left _) (inRay_one _ _)
      ⟨ha, hmod, hpos⟩ (by rw [Ideal.span_singleton_one, Ideal.mul_top, Ideal.top_mul]),
      ψ.coeff_top]
  finite_order := by
    obtain ⟨n, hn, hpow⟩ := ψ.finite_order
    refine ⟨n, hn, fun I hI hc ↦ ?_⟩
    obtain ⟨I', z, y, hI'ne, c, hz, hy, e⟩ := hd.exists_mover hI hc
    rw [descCoeff_eq hd hI hc c hz hy e]
    exact hpow I' hI'ne c

lemma descend_conductor (ψ : FiniteOrderHeckeCharacter K) {J : Ideal (𝓞 K)} (hd : Descends ψ J) :
    (descend ψ hd).conductor = J := rfl

lemma descend_coeff_of_isCoprime {ψ : FiniteOrderHeckeCharacter K} {J : Ideal (𝓞 K)}
    (hd : Descends ψ J) {I : Ideal (𝓞 K)} (hc : IsCoprime I ψ.conductor) :
    (descend ψ hd).coeff I = ψ.coeff I := by
  by_cases hI : I = ⊥
  · subst hI
    rw [coeff_bot, coeff_bot]
  · exact descCoeff_eq hd hI (isCoprime_of_le_right hc hd.1) hc (inRay_one _ _) (inRay_one _ _) rfl

lemma descend_coeff_exists {ψ : FiniteOrderHeckeCharacter K} {J : Ideal (𝓞 K)}
    (hd : Descends ψ J) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hc : IsCoprime I J) :
    ∃ I' : Ideal (𝓞 K), I' ≠ ⊥ ∧ IsCoprime I' ψ.conductor ∧
      (descend ψ hd).coeff I = ψ.coeff I' := by
  obtain ⟨I', z, y, hI'ne, c, hz, hy, e⟩ := hd.exists_mover hI hc
  exact ⟨I', hI'ne, c, descCoeff_eq hd hI hc c hz hy e⟩

/-- Every finite-order Hecke character is induced from a primitive one: its conductor divides the
given modulus, it has the same infinite part, it agrees with `ψ` on the ideals prime to the
modulus of `ψ`, and each of its values is a value of `ψ` at an ideal prime to that modulus. -/
theorem exists_isPrimitive (ψ : FiniteOrderHeckeCharacter K) :
    ∃ χ : FiniteOrderHeckeCharacter K, χ.IsPrimitive ∧ ψ.conductor ≤ χ.conductor ∧
      χ.infiniteConductor = ψ.infiniteConductor ∧
      (∀ I, IsCoprime I ψ.conductor → χ.coeff I = ψ.coeff I) ∧
      (∀ I, I ≠ ⊥ → IsCoprime I χ.conductor →
        ∃ I', I' ≠ ⊥ ∧ IsCoprime I' ψ.conductor ∧ χ.coeff I = ψ.coeff I') := by
  obtain ⟨J, hJ, hmax⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian (𝓞 K) (𝓞 K))
      {J : Ideal (𝓞 K) | Descends ψ J} ⟨_, descends_conductor ψ⟩
  refine ⟨descend ψ hJ, ?_, hJ.1, rfl, fun I hI ↦ descend_coeff_of_isCoprime hJ hI,
    fun I hI hc ↦ descend_coeff_exists hJ hI hc⟩
  intro J' hJJ'
  by_contra hcon
  push_neg at hcon
  refine hmax J' ⟨hJ.1.trans hJJ'.le, fun a ha hcop ↦ ?_⟩ hJJ'
  have h1 := hcon a ha.1 ha.2.1 (isCoprime_of_le_right hcop hJ.1) ha.2.2
  rwa [descend_coeff_of_isCoprime hJ hcop] at h1

end RealQuadraticHecke.ClassField
