import K.Selmer.RelShaDefs
import Lib.ClassField.HeckeL.EulerProduct

/-!
# Elementary properties of `artinL` and `partialZeta`

For the Dirichlet series over the ideals of `𝓞 F` defined in `K.Selmer.RelShaDefs`:

* `charIdeal` is completely multiplicative, `artinSymbol` is multiplicative on nonzero ideals and
  `‖charIdeal‖ ≤ 1`;
* the series defining `artinL` and `partialZeta` converge absolutely for `re s > 1`;
* `L_S(χ, s) = ∑_σ χ(σ) ζ_S(σ, s)` when every place outside `S` is unramified in `H`;
* removing the Euler factor at `v ∉ S`: `L_{S ∪ {v}}(χ, s) = L_S(χ, s) (1 - χ(v) N v^{-s})`;
* compatibility of the partial zeta functions with a projection `G → G'` of Galois groups.
-/

noncomputable section

open NumberField IsDedekindDomain

namespace RealQuadraticHecke

namespace RelSha

section Aux

lemma norm_multiset_prod_map_le_one {α : Type*} (m : Multiset α) (f : α → ℂ)
    (h : ∀ a ∈ m, ‖f a‖ ≤ 1) : ‖(m.map f).prod‖ ≤ 1 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h a (Multiset.mem_cons_self a m))).trans
      (ih fun b hb ↦ h b (Multiset.mem_cons_of_mem hb))

/-- The values of a character of a finite group are roots of unity. -/
lemma norm_coe_char {G : Type*} [Group G] [Fintype G] (χ : G →* ℂˣ) (g : G) :
    ‖((χ g : ℂˣ) : ℂ)‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one (n := Fintype.card G)
    (by rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one])
    Fintype.card_ne_zero

lemma norm_absNorm_cpow {F : Type*} [Field F] [NumberField F] (𝔞 : Ideal (𝓞 F)) {s : ℂ}
    (hs : 1 < s.re) :
    ‖((Ideal.absNorm 𝔞 : ℕ) : ℂ) ^ (-s)‖ = ((Ideal.absNorm 𝔞 : ℕ) : ℝ) ^ (-s.re) := by
  have h0 : (-s).re ≠ 0 := by
    rw [Complex.neg_re]
    exact neg_ne_zero.2 (by linarith : (0 : ℝ) < s.re).ne'
  rw [Complex.norm_natCast_cpow_of_re_ne_zero _ h0, Complex.neg_re]

end Aux

section Galois

variable (F H : Type) [Field F] [NumberField F] [Field H] [Algebra F H]
  [Algebra F Ω] [Algebra H Ω] [IsScalarTower F H Ω] [Normal F H]
  (G : Type) [CommGroup G] [Fintype G] (e : G ≃* Gal(H/F))

open Classical

/-! ### Multiplicativity -/

omit [Fintype G] in
lemma charIdeal_bot (χ : G →* ℂˣ) (S : Set (FinPlace F)) : charIdeal F H G e χ S ⊥ = 0 := by
  rw [charIdeal, ite_eq_left rfl]

omit [Fintype G] in
/-- `charIdeal` is completely multiplicative (the zero ideal included). -/
theorem charIdeal_mul (χ : G →* ℂˣ) (S : Set (FinPlace F)) (I J : Ideal (𝓞 F)) :
    charIdeal F H G e χ S (I * J) = charIdeal F H G e χ S I * charIdeal F H G e χ S J := by
  by_cases hI : I = ⊥
  · subst hI
    rw [Ideal.bot_mul, charIdeal_bot, zero_mul]
  by_cases hJ : J = ⊥
  · subst hJ
    rw [Ideal.mul_bot, charIdeal_bot, mul_zero]
  have hIJ : I * J ≠ ⊥ := fun h ↦ (Ideal.mul_eq_bot.1 h).elim hI hJ
  unfold charIdeal
  rw [ite_eq_right hIJ, ite_eq_right hI, ite_eq_right hJ, UniqueFactorizationMonoid.normalizedFactors_mul hI hJ,
    Multiset.map_add, Multiset.prod_add]

omit [Fintype G] in
/-- The Artin symbol is multiplicative on nonzero ideals. -/
theorem artinSymbol_mul (I J : Ideal (𝓞 F)) (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    artinSymbol F H G e (I * J) = artinSymbol F H G e I * artinSymbol F H G e J := by
  unfold artinSymbol
  rw [UniqueFactorizationMonoid.normalizedFactors_mul hI hJ, Multiset.map_add, Multiset.prod_add]

/-! ### Bounds and convergence -/

theorem norm_charAt_le_one (χ : G →* ℂˣ) (v : FinPlace F) : ‖charAt F H G e χ v‖ ≤ 1 := by
  unfold charAt
  split_ifs
  · exact (norm_coe_char χ _).le
  · simp

theorem norm_charAtIdeal_le_one (χ : G →* ℂˣ) (S : Set (FinPlace F)) (P : Ideal (𝓞 F)) :
    ‖charAtIdeal F H G e χ S P‖ ≤ 1 := by
  unfold charAtIdeal
  split_ifs
  · simp
  · exact norm_charAt_le_one F H G e χ _
  · simp

/-- `|χ(𝔞)| ≤ 1`: the values of `χ` are roots of unity (`G` is finite). -/
theorem norm_charIdeal_le_one (χ : G →* ℂˣ) (S : Set (FinPlace F)) (I : Ideal (𝓞 F)) :
    ‖charIdeal F H G e χ S I‖ ≤ 1 := by
  unfold charIdeal
  split_ifs
  · simp
  · exact norm_multiset_prod_map_le_one _ _ fun P _ ↦ norm_charAtIdeal_le_one F H G e χ S P

/-- The series of `artinL` converges absolutely for `re s > 1`. -/
theorem summable_charIdeal (χ : G →* ℂˣ) (S : Set (FinPlace F)) {s : ℂ} (hs : 1 < s.re) :
    Summable fun I : Ideal (𝓞 F) ↦
      charIdeal F H G e χ S I * ((Ideal.absNorm I : ℕ) : ℂ) ^ (-s) := by
  refine (summable_absNorm_rpow (K := F) hs).of_norm_bounded fun I ↦ ?_
  rw [norm_mul, norm_absNorm_cpow I hs]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (norm_charIdeal_le_one F H G e χ S I)

omit [Fintype G] in
/-- The series of `partialZeta` converges absolutely for `re s > 1`. -/
theorem summable_partialZeta (S : Set (FinPlace F)) (σ : G) {s : ℂ} (hs : 1 < s.re) :
    Summable fun 𝔞 : Ideal (𝓞 F) ↦
      if IdealPrimeTo F S 𝔞 ∧ artinSymbol F H G e 𝔞 = σ then ((Ideal.absNorm 𝔞 : ℕ) : ℂ) ^ (-s)
      else 0 := by
  refine (summable_absNorm_rpow (K := F) hs).of_norm_bounded fun 𝔞 ↦ ?_
  split_ifs
  · exact (norm_absNorm_cpow 𝔞 hs).le
  · rw [norm_zero]
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _

/-! ### `artinL` as a combination of partial zeta functions -/

omit [Fintype G] in
theorem charIdeal_of_not_idealPrimeTo (χ : G →* ℂˣ) (S : Set (FinPlace F))
    {𝔞 : Ideal (𝓞 F)} (h : ¬ IdealPrimeTo F S 𝔞) : charIdeal F H G e χ S 𝔞 = 0 := by
  unfold IdealPrimeTo at h
  by_cases h0 : 𝔞 = ⊥
  · subst h0
    exact charIdeal_bot F H G e χ S
  obtain ⟨v, hv, hle⟩ : ∃ v ∈ S, 𝔞 ≤ v.asIdeal := by
    by_contra hc
    exact h ⟨h0, fun v hv hle ↦ hc ⟨v, hv, hle⟩⟩
  rw [charIdeal, ite_eq_right h0]
  apply Multiset.prod_eq_zero
  rw [Multiset.mem_map]
  refine ⟨v.asIdeal, (Ideal.mem_normalizedFactors_iff h0).2 ⟨v.isPrime, hle⟩, ?_⟩
  rw [charAtIdeal, dite_eq_left (And.intro v.isPrime v.ne_bot),
    ite_eq_left (show (⟨v.asIdeal, v.isPrime, v.ne_bot⟩ : FinPlace F) ∈ S from hv)]

omit [Fintype G] in
/-- On an ideal prime to `S`, all of whose prime factors are unramified in `H`,
`χ(𝔞) = χ(σ_𝔞)`. -/
theorem charIdeal_of_idealPrimeTo (χ : G →* ℂˣ) (S : Set (FinPlace F))
    (hS : ∀ v ∉ S, IsUnramifiedIn F H v) {𝔞 : Ideal (𝓞 F)} (h : IdealPrimeTo F S 𝔞) :
    charIdeal F H G e χ S 𝔞 = (χ (artinSymbol F H G e 𝔞) : ℂ) := by
  unfold IdealPrimeTo at h
  obtain ⟨h0, hS'⟩ := h
  rw [charIdeal, ite_eq_right h0,
    show ((χ (artinSymbol F H G e 𝔞) : ℂˣ) : ℂ) =
      ((Units.coeHom ℂ).comp χ) (artinSymbol F H G e 𝔞) from rfl,
    artinSymbol, map_multiset_prod ((Units.coeHom ℂ).comp χ), Multiset.map_map]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun P hP ↦ ?_)
  have hprime : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
  have hPb : P ≠ ⊥ := hprime.ne_zero
  have hPp : P.IsPrime := Ideal.isPrime_of_prime hprime
  have hP2 : P.IsPrime ∧ P ≠ ⊥ := ⟨hPp, hPb⟩
  have hle : 𝔞 ≤ P :=
    Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP)
  have hnS : (⟨P, hPp, hPb⟩ : FinPlace F) ∉ S := fun hv ↦ hS' _ hv hle
  have hcu : CharUnramifiedAt F H G e χ ⟨P, hPp, hPb⟩ := by
    intro σ hσ
    have h1 := hS _ hnS (placeOver ⟨P, hPp, hPb⟩) (FinPlace.isPlaceOver_placeOver _) σ hσ
    simp only [resG, MonoidHom.comp_apply, h1, map_one]
  rw [charAtIdeal, dite_eq_left hP2, ite_eq_right hnS, charAt, ite_eq_left hcu, Function.comp_apply,
    MonoidHom.comp_apply, Units.coeHom_apply, frobIdeal, dite_eq_left hP2]

/-- If every place outside `S` is unramified in `H`, then for `re s > 1`
`L_S(χ, s) = ∑_σ χ(σ) ζ_S(σ, s)`. -/
theorem artinL_eq_sum_partialZeta (χ : G →* ℂˣ) (S : Set (FinPlace F))
    (hS : ∀ v ∉ S, IsUnramifiedIn F H v) {s : ℂ} (hs : 1 < s.re) :
    artinL F H G e χ S s = ∑ σ, (χ σ : ℂ) * partialZeta F H G e S σ s := by
  have hterm : ∀ 𝔞 : Ideal (𝓞 F),
      charIdeal F H G e χ S 𝔞 * ((Ideal.absNorm 𝔞 : ℕ) : ℂ) ^ (-s) =
        ∑ σ, (χ σ : ℂ) * (if IdealPrimeTo F S 𝔞 ∧ artinSymbol F H G e 𝔞 = σ then
          ((Ideal.absNorm 𝔞 : ℕ) : ℂ) ^ (-s) else 0) := by
    intro 𝔞
    by_cases hP : IdealPrimeTo F S 𝔞
    · rw [charIdeal_of_idealPrimeTo F H G e χ S hS hP,
        Finset.sum_eq_single (artinSymbol F H G e 𝔞)]
      · rw [ite_eq_left (show IdealPrimeTo F S 𝔞 ∧ artinSymbol F H G e 𝔞 = artinSymbol F H G e 𝔞
          from ⟨hP, rfl⟩)]
      · intro b _ hb
        rw [ite_eq_right (show ¬ (IdealPrimeTo F S 𝔞 ∧ artinSymbol F H G e 𝔞 = b) from
          fun h ↦ hb h.2.symm), mul_zero]
      · intro h
        exact (h (Finset.mem_univ _)).elim
    · rw [charIdeal_of_not_idealPrimeTo F H G e χ S hP, zero_mul]
      refine (Finset.sum_eq_zero fun σ _ ↦ ?_).symm
      rw [ite_eq_right (show ¬ (IdealPrimeTo F S 𝔞 ∧ artinSymbol F H G e 𝔞 = σ) from
        fun h ↦ hP h.1), mul_zero]
  have hsum : ∀ σ : G, Summable fun 𝔞 : Ideal (𝓞 F) ↦ (χ σ : ℂ) *
      (if IdealPrimeTo F S 𝔞 ∧ artinSymbol F H G e 𝔞 = σ then
        ((Ideal.absNorm 𝔞 : ℕ) : ℂ) ^ (-s) else 0) :=
    fun σ ↦ (summable_partialZeta F H G e S σ hs).mul_left _
  calc artinL F H G e χ S s
      = ∑' 𝔞 : Ideal (𝓞 F), ∑ σ, (χ σ : ℂ) *
          (if IdealPrimeTo F S 𝔞 ∧ artinSymbol F H G e 𝔞 = σ then
            ((Ideal.absNorm 𝔞 : ℕ) : ℂ) ^ (-s) else 0) := tsum_congr hterm
    _ = ∑ σ, ∑' 𝔞 : Ideal (𝓞 F), (χ σ : ℂ) *
          (if IdealPrimeTo F S 𝔞 ∧ artinSymbol F H G e 𝔞 = σ then
            ((Ideal.absNorm 𝔞 : ℕ) : ℂ) ^ (-s) else 0) :=
        Summable.tsum_finsetSum fun σ _ ↦ hsum σ
    _ = ∑ σ, (χ σ : ℂ) * partialZeta F H G e S σ s :=
        Finset.sum_congr rfl fun σ _ ↦ tsum_mul_left

/-! ### Removing an Euler factor -/

omit [Fintype G] in
theorem charIdeal_asIdeal (χ : G →* ℂˣ) (S : Set (FinPlace F)) (v : FinPlace F) (hv : v ∉ S) :
    charIdeal F H G e χ S v.asIdeal = charAt F H G e χ v := by
  rw [charIdeal, ite_eq_right v.ne_bot,
    UniqueFactorizationMonoid.normalizedFactors_irreducible v.irreducible,
    associated_iff_eq.1 (normalize_associated v.asIdeal), Multiset.map_singleton,
    Multiset.prod_singleton, charAtIdeal, dite_eq_left (And.intro v.isPrime v.ne_bot)]
  exact ite_eq_right (show (⟨v.asIdeal, v.isPrime, v.ne_bot⟩ : FinPlace F) ∉ S from hv)

omit [Fintype G] in
theorem charIdeal_insert_of_dvd (χ : G →* ℂˣ) (S : Set (FinPlace F)) (v : FinPlace F)
    {𝔞 : Ideal (𝓞 F)} (hd : v.asIdeal ∣ 𝔞) : charIdeal F H G e χ (insert v S) 𝔞 = 0 := by
  by_cases h0 : 𝔞 = ⊥
  · subst h0
    exact charIdeal_bot F H G e χ _
  rw [charIdeal, ite_eq_right h0]
  apply Multiset.prod_eq_zero
  rw [Multiset.mem_map]
  refine ⟨v.asIdeal, (Ideal.mem_normalizedFactors_iff h0).2 ⟨v.isPrime, Ideal.le_of_dvd hd⟩, ?_⟩
  rw [charAtIdeal, dite_eq_left (And.intro v.isPrime v.ne_bot),
    ite_eq_left (show (⟨v.asIdeal, v.isPrime, v.ne_bot⟩ : FinPlace F) ∈ insert v S from
      Set.mem_insert v S)]

omit [Fintype G] in
theorem charIdeal_insert_of_not_dvd (χ : G →* ℂˣ) (S : Set (FinPlace F)) (v : FinPlace F)
    {𝔞 : Ideal (𝓞 F)} (hd : ¬ v.asIdeal ∣ 𝔞) :
    charIdeal F H G e χ (insert v S) 𝔞 = charIdeal F H G e χ S 𝔞 := by
  by_cases h0 : 𝔞 = ⊥
  · subst h0
    rw [charIdeal_bot, charIdeal_bot]
  unfold charIdeal
  rw [ite_eq_right h0, ite_eq_right h0]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun P hP ↦ ?_)
  unfold charAtIdeal
  by_cases h1 : P.IsPrime ∧ P ≠ ⊥
  · rw [dite_eq_left h1, dite_eq_left h1]
    have hne : (⟨P, h1.1, h1.2⟩ : FinPlace F) ≠ v := by
      intro h
      apply hd
      rw [← h]
      exact UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP
    by_cases hm : (⟨P, h1.1, h1.2⟩ : FinPlace F) ∈ S
    · rw [ite_eq_left (Set.mem_insert_of_mem v hm), ite_eq_left hm]
    · rw [ite_eq_right (show (⟨P, h1.1, h1.2⟩ : FinPlace F) ∉ insert v S from
        fun h ↦ (Set.mem_insert_iff.1 h).elim hne hm), ite_eq_right hm]
  · rw [dite_eq_right h1, dite_eq_right h1]

/-- Removing the Euler factor at `v ∉ S`: for `re s > 1`,
`L_{S ∪ {v}}(χ, s) = L_S(χ, s) (1 - χ(v) N v^{-s})`. -/
theorem artinL_insert (χ : G →* ℂˣ) (S : Set (FinPlace F)) (v : FinPlace F) (hv : v ∉ S)
    {s : ℂ} (hs : 1 < s.re) :
    artinL F H G e χ (insert v S) s =
      artinL F H G e χ S s * (1 - charAt F H G e χ v * (v.q : ℂ) ^ (-s)) := by
  change artinL F H G e χ (insert v S) s =
    artinL F H G e χ S s * (1 - charAt F H G e χ v * ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))
  have hf : HasSum (fun 𝔞 : Ideal (𝓞 F) ↦
      charIdeal F H G e χ S 𝔞 * ((Ideal.absNorm 𝔞 : ℕ) : ℂ) ^ (-s)) (artinL F H G e χ S s) :=
    (summable_charIdeal F H G e χ S hs).hasSum
  have hmul : ∀ 𝔟 : Ideal (𝓞 F),
      charIdeal F H G e χ S (v.asIdeal * 𝔟) * ((Ideal.absNorm (v.asIdeal * 𝔟) : ℕ) : ℂ) ^ (-s) =
        (charAt F H G e χ v * ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)) *
          (charIdeal F H G e χ S 𝔟 * ((Ideal.absNorm 𝔟 : ℕ) : ℂ) ^ (-s)) := by
    intro 𝔟
    rw [charIdeal_mul, charIdeal_asIdeal F H G e χ S v hv, map_mul, Nat.cast_mul,
      Complex.natCast_mul_natCast_cpow]
    ring
  have hinj : Function.Injective (fun 𝔟 : Ideal (𝓞 F) ↦ v.asIdeal * 𝔟) :=
    mul_right_injective₀ v.ne_bot
  have hg : HasSum (fun 𝔞 : Ideal (𝓞 F) ↦ if v.asIdeal ∣ 𝔞 then
      charIdeal F H G e χ S 𝔞 * ((Ideal.absNorm 𝔞 : ℕ) : ℂ) ^ (-s) else 0)
      ((charAt F H G e χ v * ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)) *
        artinL F H G e χ S s) := by
    refine (hinj.hasSum_iff ?_).1 ?_
    · intro 𝔞 h𝔞
      refine ite_eq_right ?_
      rintro ⟨𝔟, rfl⟩
      exact h𝔞 (Set.mem_range.2 ⟨𝔟, rfl⟩)
    · refine (hf.mul_left _).congr_fun fun 𝔟 ↦ ?_
      simp only [Function.comp_apply]
      rw [ite_eq_left (dvd_mul_right v.asIdeal 𝔟), hmul]
  have key : ∀ 𝔞 : Ideal (𝓞 F),
      charIdeal F H G e χ (insert v S) 𝔞 * ((Ideal.absNorm 𝔞 : ℕ) : ℂ) ^ (-s) =
        charIdeal F H G e χ S 𝔞 * ((Ideal.absNorm 𝔞 : ℕ) : ℂ) ^ (-s) -
          (if v.asIdeal ∣ 𝔞 then
            charIdeal F H G e χ S 𝔞 * ((Ideal.absNorm 𝔞 : ℕ) : ℂ) ^ (-s) else 0) := by
    intro 𝔞
    by_cases hd : v.asIdeal ∣ 𝔞
    · rw [ite_eq_left hd, sub_self, charIdeal_insert_of_dvd F H G e χ S v hd, zero_mul]
    · rw [ite_eq_right hd, sub_zero, charIdeal_insert_of_not_dvd F H G e χ S v hd]
  have hsum := (hf.sub hg).congr_fun key
  calc artinL F H G e χ (insert v S) s
      = artinL F H G e χ S s -
          (charAt F H G e χ v * ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)) *
            artinL F H G e χ S s := hsum.tsum_eq
    _ = artinL F H G e χ S s *
          (1 - charAt F H G e χ v * ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)) := by ring

/-! ### Compatibility with a projection of Galois groups -/

omit [Fintype G] in
theorem frobIdeal_proj (E' : Type) [Field E'] [Algebra F E'] [Algebra E' Ω]
    [IsScalarTower F E' Ω] [Normal F E'] (G' : Type) [CommGroup G'] (e' : G' ≃* Gal(E'/F))
    (π : G →* G') (hπ : ∀ σ : Gal(Ω/F), π (resG F H G e σ) = resG F E' G' e' σ)
    (P : Ideal (𝓞 F)) : frobIdeal F E' G' e' P = π (frobIdeal F H G e P) := by
  unfold frobIdeal
  split_ifs with h
  · exact (hπ _).symm
  · exact (map_one π).symm

omit [Fintype G] in
theorem artinSymbol_proj (E' : Type) [Field E'] [Algebra F E'] [Algebra E' Ω]
    [IsScalarTower F E' Ω] [Normal F E'] (G' : Type) [CommGroup G'] (e' : G' ≃* Gal(E'/F))
    (π : G →* G') (hπ : ∀ σ : Gal(Ω/F), π (resG F H G e σ) = resG F E' G' e' σ)
    (𝔞 : Ideal (𝓞 F)) : artinSymbol F E' G' e' 𝔞 = π (artinSymbol F H G e 𝔞) := by
  unfold artinSymbol
  rw [map_multiset_prod π, Multiset.map_map]
  exact congrArg Multiset.prod
    (Multiset.map_congr rfl fun P _ ↦ frobIdeal_proj F H G e E' G' e' π hπ P)

/-- For `F ⊆ E' ⊆ H` with `π : G → G'` compatible with the restrictions, the partial zeta
function of `E'/F` at `μ` is the sum of those of `H/F` over the fibre `π⁻¹(μ)`. -/
theorem partialZeta_proj (E' : Type) [Field E'] [Algebra F E'] [Algebra E' Ω]
    [IsScalarTower F E' Ω] [Normal F E'] (G' : Type) [CommGroup G'] (e' : G' ≃* Gal(E'/F))
    (π : G →* G') (hπ : ∀ σ : Gal(Ω/F), π (resG F H G e σ) = resG F E' G' e' σ)
    (S : Set (FinPlace F)) (μ : G') {s : ℂ} (hs : 1 < s.re) :
    partialZeta F E' G' e' S μ s =
      ∑ τ ∈ Finset.univ.filter (fun τ ↦ π τ = μ), partialZeta F H G e S τ s := by
  have hterm : ∀ 𝔞 : Ideal (𝓞 F),
      (if IdealPrimeTo F S 𝔞 ∧ artinSymbol F E' G' e' 𝔞 = μ then
        ((Ideal.absNorm 𝔞 : ℕ) : ℂ) ^ (-s) else 0) =
      ∑ τ ∈ Finset.univ.filter (fun τ ↦ π τ = μ),
        (if IdealPrimeTo F S 𝔞 ∧ artinSymbol F H G e 𝔞 = τ then
          ((Ideal.absNorm 𝔞 : ℕ) : ℂ) ^ (-s) else 0) := by
    intro 𝔞
    rw [artinSymbol_proj F H G e E' G' e' π hπ 𝔞]
    by_cases hP : IdealPrimeTo F S 𝔞
    · by_cases hμ : π (artinSymbol F H G e 𝔞) = μ
      · rw [ite_eq_left (show IdealPrimeTo F S 𝔞 ∧ π (artinSymbol F H G e 𝔞) = μ from ⟨hP, hμ⟩),
          Finset.sum_eq_single (artinSymbol F H G e 𝔞)]
        · rw [ite_eq_left (show IdealPrimeTo F S 𝔞 ∧ artinSymbol F H G e 𝔞 = artinSymbol F H G e 𝔞
            from ⟨hP, rfl⟩)]
        · intro b _ hb
          exact ite_eq_right (show ¬ (IdealPrimeTo F S 𝔞 ∧ artinSymbol F H G e 𝔞 = b) from
            fun h ↦ hb h.2.symm)
        · intro h
          exact (h (Finset.mem_filter.2 ⟨Finset.mem_univ _, hμ⟩)).elim
      · rw [ite_eq_right (show ¬ (IdealPrimeTo F S 𝔞 ∧ π (artinSymbol F H G e 𝔞) = μ) from
          fun h ↦ hμ h.2)]
        refine (Finset.sum_eq_zero fun τ hτ ↦ ?_).symm
        refine ite_eq_right (show ¬ (IdealPrimeTo F S 𝔞 ∧ artinSymbol F H G e 𝔞 = τ) from
          fun h ↦ hμ ?_)
        rw [h.2]
        exact (Finset.mem_filter.1 hτ).2
    · rw [ite_eq_right (show ¬ (IdealPrimeTo F S 𝔞 ∧ π (artinSymbol F H G e 𝔞) = μ) from
        fun h ↦ hP h.1)]
      refine (Finset.sum_eq_zero fun τ _ ↦ ?_).symm
      exact ite_eq_right (show ¬ (IdealPrimeTo F S 𝔞 ∧ artinSymbol F H G e 𝔞 = τ) from
        fun h ↦ hP h.1)
  calc partialZeta F E' G' e' S μ s
      = ∑' 𝔞 : Ideal (𝓞 F), ∑ τ ∈ Finset.univ.filter (fun τ ↦ π τ = μ),
          (if IdealPrimeTo F S 𝔞 ∧ artinSymbol F H G e 𝔞 = τ then
            ((Ideal.absNorm 𝔞 : ℕ) : ℂ) ^ (-s) else 0) := tsum_congr hterm
    _ = ∑ τ ∈ Finset.univ.filter (fun τ ↦ π τ = μ), partialZeta F H G e S τ s :=
        Summable.tsum_finsetSum fun τ _ ↦ summable_partialZeta F H G e S τ hs

end Galois

end RelSha

end RealQuadraticHecke
