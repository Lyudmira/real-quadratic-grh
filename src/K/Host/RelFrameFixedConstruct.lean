import K.Host.RelFrameCross
import K.Host.RelFrameCoprime
import K.Host.RelFrameCompleteIntegral
import K.Host.RelFrameTraceOne
import K.Host.RelFrameFixedHalf
import K.Host.RelFrameDualIntegral
import K.Host.RelFrameFixedData

/-! The fixed relative frames of `L = M(√-d)` (readable §10.1): a frame of scalar `Q`
containing an integral basis of `M`, the conjugated trace dual multiplied by `c̄₀ᵐ`, the
vector `1` and the reserve `c̄₀ᵐ/γ`, completed by integral vectors; and a second frame of
scalar `1 + (1 + N(β)) Q`, coprime to `Q`, obtained by merging with a trace-one multiplier. -/

noncomputable section
open Algebra NumberField IntermediateField Finset ComplexConjugate

namespace RealQuadraticHecke.Host

variable (d : ℕ) [PrimeSevenModEight d]
variable (M : IntermediateField ℚ ℂ) [NumberField M] [IsGalois ℚ M]

local notation "L" => fixedQuad d M
local notation "f" => AlgHom.toRingHom (inclusion (le_sup_left : M ≤ L))
local notation "k" => AlgHom.toRingHom (inclusion (le_sup_right : QuadField d ≤ L))
local notation "B" => Module.Free.ChooseBasisIndex ℤ (𝓞 M)

/-- Any two automorphisms of `ℚ(√-d)` commute (its automorphism group has order two). -/
lemma quadField_aut_comm (g h : QuadField d ≃ₐ[ℚ] QuadField d) : g * h = h * g := by
  have hc : Nat.card (QuadField d ≃ₐ[ℚ] QuadField d) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, QuadField.finrank_K]
  haveI : IsCyclic (QuadField d ≃ₐ[ℚ] QuadField d) := isCyclic_of_prime_card hc
  exact (IsCyclic.commGroup (α := QuadField d ≃ₐ[ℚ] QuadField d)).mul_comm g h

/-- Complex conjugation is central on `L = M(√-d)` when it is central on `M`. -/
lemma fixedQuad_conj_central (hcentral : ∀ g : M ≃ₐ[ℚ] M,
    conjQ.restrictNormal M * g = g * conjQ.restrictNormal M) (g : L ≃ₐ[ℚ] L) :
    conjQ.restrictNormal L * g = g * conjQ.restrictNormal L := by
  apply quadRes_injective d M
  rw [map_mul, map_mul]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_mul]
    rw [fixedQuad_res_conj]
    exact hcentral _
  · simp only [Prod.snd_mul]
    exact quadField_aut_comm d _ _

lemma fixedQuad_integral_map (x : M) (hx : IsIntegral ℤ x) : IsIntegral ℤ (f x) :=
  IsIntegral.map_of_comp_eq (RingHom.id ℤ) f (by ext; simp) hx

lemma fixedQuad_integral_mapK (x : QuadField d) (hx : IsIntegral ℤ x) : IsIntegral ℤ (k x) :=
  IsIntegral.map_of_comp_eq (RingHom.id ℤ) k (by ext; simp) hx

omit [IsGalois ℚ M] in
lemma integralBasis_isIntegral (i : B) : IsIntegral ℤ (integralBasis M i) := by
  rw [integralBasis_apply]
  exact (RingOfIntegers.basis M i).2

lemma fixedQuad_dual_conj_integral (γ : 𝓞 M) (hγ : γ ∈ differentIdeal ℤ (𝓞 M))
    (hr : conj ((γ : M) : ℂ) = ((γ : M) : ℂ)) (i : B) :
    IsIntegral ℤ ((γ : M) * conjQ.restrictNormal M ((integralBasis M).traceDual i)) := by
  have h := traceDual_integral_mul M γ hγ i
  have h' := IsIntegral.map_of_comp_eq (RingHom.id ℤ) (conjQ.restrictNormal M).toRingHom
    (by ext; simp) h
  have he : conjQ.restrictNormal M (γ : M) = (γ : M) := by
    apply Subtype.val_injective
    exact (AlgEquiv.restrictNormal_commutes conjQ M (γ : M)).trans hr
  change IsIntegral ℤ (conjQ.restrictNormal M ((γ : M) * (integralBasis M).traceDual i)) at h'
  rwa [map_mul, he] at h'

/-- `(β : ℂ) * conj β` is the absolute norm of `β`, a natural number. -/
lemma quad_mul_conj_eq_absNorm (β : 𝓞 (QuadField d)) :
    (((β : QuadField d) : ℂ)) * conj (((β : QuadField d) : ℂ)) =
      ((Ideal.span {β}).absNorm : ℂ) := by
  have h2 := congrArg (fun x : 𝓞 (QuadField d) ↦ (((x : QuadField d) : ℂ)))
    (QuadField.absNorm_span_eq_mul_star d β)
  have hn : ((Ideal.span {β}).absNorm : ℂ) =
      (((((Ideal.span {β}).absNorm : 𝓞 (QuadField d)) : QuadField d)) : ℂ) := by simp
  rw [hn, show (((((Ideal.span {β}).absNorm : 𝓞 (QuadField d)) : QuadField d)) : ℂ) = _ from h2,
    ← QuadField.coe_star_eq_conj]
  rfl

omit [PrimeSevenModEight d] in
/-- Every prime of a modulus dividing `2(d + 1)` divides `(d + 1)/4` when `d ≡ 7 mod 8`. -/
lemma prime_dvd_quarter {n p : ℕ} (hd8 : d % 8 = 7) (hn : n ∣ 2 * (d + 1)) (hp : p.Prime)
    (hpn : p ∣ n) : p ∣ (d + 1) / 4 := by
  obtain ⟨t, ht⟩ : 8 ∣ d + 1 := by omega
  have hq : (d + 1) / 4 = 2 * t := by omega
  rw [hq]
  rcases hp.eq_two_or_odd' with rfl | hodd
  · exact dvd_mul_right 2 t
  · have h1 : p ∣ 2 ^ 4 * t := by
      have := hpn.trans hn
      rw [ht] at this
      rw [show 2 ^ 4 * t = 2 * (8 * t) by ring]
      exact this
    have hne : p ≠ 2 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr hodd) even_two
    have hcop : p.Coprime (2 ^ 4) := ((Nat.coprime_primes hp Nat.prime_two).2 hne).pow_right 4
    exact (hcop.dvd_of_dvd_mul_left h1).mul_left 2

/-- **The fixed relative frames of `L = M(√-d)`** (readable §10.1): for a real generator `γ`
of the different of `M` dividing an integer `m` all of whose primes divide `(d + 1)/4`. -/
theorem exists_fixedQuad_relativeFrames
    (hcentral : ∀ g : M ≃ₐ[ℚ] M, conjQ.restrictNormal M * g = g * conjQ.restrictNormal M)
    (γ : 𝓞 M) (hγD : γ ∈ differentIdeal ℤ (𝓞 M)) (hγr : conj ((γ : M) : ℂ) = ((γ : M) : ℂ))
    (hγ0 : γ ≠ 0) {m : ℕ} (hγm : γ ∣ (m : 𝓞 M)) (hm : 0 < m)
    (hs : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ (d + 1) / 4) :
    Nonempty (FixedRelativeFrames d L le_sup_right (intIncl le_sup_left γ) m) := by
  classical
  -- the selector `c₀ = (1 + √-d)/2`, its conjugate, and conjugation on `L`
  set c₀ : QuadField d := ((QuadField.c₀ d : 𝓞 (QuadField d)) : QuadField d) with hc₀
  set c₀' : QuadField d := ((star (QuadField.c₀ d) : 𝓞 (QuadField d)) : QuadField d) with hc₀'
  have hc₀i : IsIntegral ℤ (k c₀) := fixedQuad_integral_mapK d M _ (QuadField.c₀ d).2
  have hc₀'i : IsIntegral ℤ (k c₀') := fixedQuad_integral_mapK d M _ (star (QuadField.c₀ d)).2
  set cL := conjQ.restrictNormal L with hcL
  have hcLσ : ∀ (σ : L →ₐ[ℚ] ℂ) (x : L), σ (cL x) = conj (σ x) :=
    fun σ x ↦ embedding_conj_of_central L (fixedQuad_conj_central d M hcentral) σ x
  have hfγ : f (γ : M) ≠ 0 := by
    intro h
    apply hγ0
    have : (γ : M) = 0 := (f).injective (h.trans (map_zero f).symm)
    exact RingOfIntegers.coe_eq_zero_iff.mp this
  -- the families
  let td : B → M := fun i ↦ conjQ.restrictNormal M ((integralBasis M).traceDual i)
  let e : B → L := fun i ↦ f (integralBasis M i)
  let g : B → L := fun i ↦ k c₀' ^ m * f (td i)
  let ρ : L := k c₀' ^ m / f (γ : M)
  let r0 : Fin 2 → L := ![1, ρ]
  let rr : B ⊕ B ⊕ Fin 2 → L := Sum.elim e (Sum.elim g r0)
  obtain ⟨Q, J, hJ, v, hQ, hvint, hgram⟩ := exists_integral_completion rr cL hcLσ
  letI := hJ
  obtain ⟨β, hβ⟩ := selector_trace_one d m
  let b : L := k (β : QuadField d)
  have hbi : IsIntegral ℤ b := fixedQuad_integral_mapK d M _ β.2
  let N : ℕ := (Ideal.span {β}).absNorm
  let a : QuadField d := ((star (QuadField.c₀ d) ^ m * β : 𝓞 (QuadField d)) : QuadField d)
  have ha : ((a : QuadField d) : ℂ) + conj ((a : QuadField d) : ℂ) = 1 := by
    rw [← QuadField.coe_star_eq_conj]
    have h1 : ((star (QuadField.c₀ d) ^ m * β + star (star (QuadField.c₀ d) ^ m * β) :
        𝓞 (QuadField d)) : QuadField d) = 1 := by
      rw [hβ]; rfl
    have h2 : (a : QuadField d) + star a = 1 := h1
    exact_mod_cast congrArg (fun x : QuadField d ↦ (x : ℂ)) h2
  -- the "good" predicate: both integrality tests of the frame
  let Good : L → Prop := fun x ↦ IsIntegral ℤ (f (γ : M) * x) ∧ IsIntegral ℤ (k c₀ ^ m * x)
  have good_of_int : ∀ x, IsIntegral ℤ x → Good x := fun x hx ↦
    ⟨(fixedQuad_integral_map d M _ γ.2).mul hx, (hc₀i.pow m).mul hx⟩
  have good_add : ∀ x y, Good x → Good y → Good (x + y) := fun x y hx hy ↦
    ⟨by rw [mul_add]; exact hx.1.add hy.1, by rw [mul_add]; exact hx.2.add hy.2⟩
  have good_mul : ∀ x y, IsIntegral ℤ x → Good y → Good (x * y) := fun x y hx hy ↦
    ⟨by rw [mul_left_comm]; exact hx.mul hy.1, by rw [mul_left_comm]; exact hx.mul hy.2⟩
  have good_e : ∀ i, Good (e i) := fun i ↦
    good_of_int _ (fixedQuad_integral_map d M _ (integralBasis_isIntegral M i))
  have good_g : ∀ i, Good (g i) := by
    intro i
    refine ⟨?_, ?_⟩
    · have h1 := fixedQuad_integral_map d M _ (fixedQuad_dual_conj_integral M γ hγD hγr i)
      rw [map_mul] at h1
      have : f (γ : M) * g i = k c₀' ^ m * (f (γ : M) * f (td i)) := by ring
      rw [this]
      exact (hc₀'i.pow m).mul h1
    · exact fixedHalf_integral d M hγm hm hs (td i) (fixedQuad_dual_conj_integral M γ hγD hγr i)
  have good_ρ : Good ρ := by
    refine ⟨?_, ?_⟩
    · have : f (γ : M) * ρ = k c₀' ^ m := by
        simp only [ρ]; field_simp
      rw [this]; exact hc₀'i.pow m
    · obtain ⟨t, ht⟩ : γ ∣ ((((d + 1) / 4) ^ m : ℕ) : 𝓞 M) := by
        obtain ⟨s, hs'⟩ := fixedHalf_clear_nat d hm hs
        rw [hs', Nat.cast_mul]
        exact hγm.mul_right _
      have hsel := fixedHalf_selector_product d M m
      have h2 : ((((d + 1) / 4) ^ m : ℕ) : M) = (γ : M) * (t : M) := by
        exact_mod_cast congrArg (fun y : 𝓞 M ↦ (y : M)) ht
      have h3 := congrArg f h2
      rw [map_mul, map_natCast] at h3
      push_cast at h3
      have : k c₀ ^ m * ρ = f (t : M) := by
        simp only [ρ]
        rw [← mul_div_assoc, hsel, div_eq_iff hfγ, h3, mul_comm]
      rw [this]
      exact fixedQuad_integral_map d M _ t.2
  have good_r0 : ∀ i, Good (r0 i) := by
    intro i
    fin_cases i
    · exact good_of_int _ isIntegral_one
    · exact good_ρ
  have good_rr : ∀ a, Good (rr a) := by
    rintro (i | i | i)
    · exact good_e i
    · exact good_g i
    · exact good_r0 i
  have good_v : ∀ j, Good (v j) := by
    intro j
    rcases hvint j with h | ⟨a, ha⟩
    · exact good_of_int _ h
    · rw [ha]; exact good_rr a
  -- Gram identities over all embeddings of `L`
  have hgram' : ∀ φ ψ : L →+* ℂ,
      (∑ x, φ (rr x) * conj (ψ (rr x))) + (∑ j, φ (v j) * conj (ψ (v j))) =
        if φ = ψ then (Q : ℂ) else 0 := by
    intro φ ψ
    have h := hgram φ.toRatAlgHom ψ.toRatAlgHom
    have hiff : φ.toRatAlgHom = ψ.toRatAlgHom ↔ φ = ψ :=
      ⟨fun h ↦ by ext x; exact congrArg (fun F : L →ₐ[ℚ] ℂ ↦ F x) h, fun h ↦ h ▸ rfl⟩
    change (∑ x, φ (rr x) * conj (ψ (rr x))) + (∑ j, φ (v j) * conj (ψ (v j))) =
      (if φ.toRatAlgHom = ψ.toRatAlgHom then (Q : ℂ) else 0) at h
    simpa only [hiff] using h
  let u : (B ⊕ B ⊕ Fin 2) ⊕ J → L := Sum.elim rr v
  let vv : B ⊕ B ⊕ B ⊕ Fin 2 ⊕ Fin 2 ⊕ J ⊕ J → L :=
    Sum.elim (fun i ↦ e i + b * g i) (Sum.elim g (Sum.elim (fun i ↦ b * e i)
      (Sum.elim r0 (Sum.elim (fun i ↦ b * r0 i) (Sum.elim v (fun j ↦ b * v j))))))
  have good_u : ∀ i, Good (u i) := by
    rintro (x | j)
    · exact good_rr x
    · exact good_v j
  have good_vv : ∀ i, Good (vv i) := by
    rintro (i | i | i | i | i | j | j)
    · exact good_add _ _ (good_e i) (good_mul _ _ hbi (good_g i))
    · exact good_g i
    · exact good_mul _ _ hbi (good_e i)
    · exact good_r0 i
    · exact good_mul _ _ hbi (good_r0 i)
    · exact good_v j
    · exact good_mul _ _ hbi (good_v j)
  have hγL : (((intIncl le_sup_left γ : 𝓞 L) : L)) = f (γ : M) := rfl
  -- size bound
  let S : ℕ := Q * Fintype.card ((B ⊕ B ⊕ Fin 2) ⊕ J) +
    ∑ i, ∑ φ : L →+* ℂ, ⌈‖φ (u i)‖⌉₊
  refine ⟨{
    Q := Q
    R := 1 + (1 + N) * Q
    one_lt_Q := hQ
    coprime := (Nat.coprime_add_mul_right_right Q 1 (1 + N)).2 (Nat.coprime_one_right Q)
    I := (B ⊕ B ⊕ Fin 2) ⊕ J
    J := B ⊕ B ⊕ B ⊕ Fin 2 ⊕ Fin 2 ⊕ J ⊕ J
    u := u
    v := vv
    clearPower := m
    integral_u := fun i ↦ by rw [hγL]; exact (good_u i).1
    integral_v := fun i ↦ by rw [hγL]; exact (good_vv i).1
    clear_u := fun i ↦ (good_u i).2
    clear_v := fun i ↦ (good_vv i).2
    gram_u := ?_
    gram_v := ?_
    one_mem := ⟨Sum.inl (Sum.inr (Sum.inr 0)), rfl⟩
    reserve_mem := ⟨Sum.inl (Sum.inr (Sum.inr 1)), by rw [hγL]; rfl⟩
    sizeBound := S
    card_le := Nat.le_add_right _ _
    norm_le := ?_ }⟩
  · intro φ ψ _ _
    have h := hgram' φ ψ
    simpa only [u, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using h
  · intro σ τ hσ hτ
    have hb : σ b * conj (τ b) = N := by
      rw [show σ b = (((β : QuadField d) : ℂ)) from hσ β,
        show τ b = (((β : QuadField d) : ℂ)) from hτ β]
      exact quad_mul_conj_eq_absNorm d β
    have hsplit := hgram' σ τ
    simp only [rr, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at hsplit
    have hh : (∑ i, σ (e i) * conj (τ (e i))) + (∑ i, σ (g i) * conj (τ (g i))) +
        (∑ i, σ (r0 i) * conj (τ (r0 i))) + (∑ j, σ (v j) * conj (τ (v j))) =
        if σ = τ then (Q : ℂ) else 0 := by
      rw [← hsplit]; ring
    have ha' : a = c₀' ^ m * (β : QuadField d) := by
      simp only [a, c₀']
      push_cast
      rfl
    have hbg : ∀ i, b * g i = k a * f (td i) := by
      intro i
      rw [ha', map_mul, map_pow]
      simp only [b, g]
      ring
    have hcross : ∑ i, (σ (e i) * conj (τ (b * g i)) + σ (b * g i) * conj (τ (e i))) =
        if σ = τ then 1 else 0 := by
      simp only [hbg]
      exact fixed_cross_gram d M hcentral a ha σ τ hσ hτ
    have hmerge := merge_dual_gram e g r0 v σ τ Q b N hb hh hcross
    simp only [vv, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [show (((1 + (1 + N) * Q : ℕ)) : ℂ) = 1 + (1 + (N : ℂ)) * Q by push_cast; ring]
    rw [← hmerge]
    ring
  · intro i φ
    have h1 : ‖φ (u i)‖ ≤ (⌈‖φ (u i)‖⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈‖φ (u i)‖⌉₊ : ℕ) ≤ ∑ i, ∑ φ : L →+* ℂ, ⌈‖φ (u i)‖⌉₊ := by
      calc (⌈‖φ (u i)‖⌉₊ : ℕ) ≤ ∑ φ' : L →+* ℂ, ⌈‖φ' (u i)‖⌉₊ := by
            apply Finset.single_le_sum _ (Finset.mem_univ φ)
            intro _ _; exact Nat.zero_le _
        _ ≤ ∑ i, ∑ φ : L →+* ℂ, ⌈‖φ (u i)‖⌉₊ := by
            apply Finset.single_le_sum _ (Finset.mem_univ i)
            intro _ _; exact Nat.zero_le _
    have h3 : (∑ i, ∑ φ : L →+* ℂ, ⌈‖φ (u i)‖⌉₊) ≤ S := Nat.le_add_left _ _
    calc ‖φ (u i)‖ ≤ (⌈‖φ (u i)‖⌉₊ : ℝ) := h1
      _ ≤ (S : ℝ) := by exact_mod_cast h2.trans h3

end RealQuadraticHecke.Host
