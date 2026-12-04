import K.Data.RelWeil

/-!
# Places of the host above a rational prime (port of compact `New/Data/WeilDataOfE.lean:22–32,
103–110, 149–183`)

Field-generic part of the decomposition of primes in the host. The group of infinite places
`Φ ≅ Gal(E/K)` acts on the finite places by `v • w = σ_v⁻¹(w)` (compact: the `SMul (P.Φ s)
(FinPlace (P.E s))` instance). For a Galois host over `ℚ`:
* `CMHost.exists_smul_eq_or_star` (compact `Parameters.exists_smul_eq_or_star`): two places above
  the same prime differ by an element of `Φ`, possibly followed by complex conjugation. Compact
  proves this through `Gal(E/ℚ)` and the CM type; the proof here is the same, without
  commutativity;
* `CMHost.star_mem_iff_of_mul_star` (compact `Parameters.star_mem_iff`): if `a ā = p c`, `p ∤ c`,
  and `p` is unramified at `w`, exactly one of `a, ā` lies in `w`;
* `CMHost.nonempty_equiv_finPlace` (compact `Parameters.nonempty_infinitePlace_equiv_finPlace`):
  if moreover `Φ` acts freely on the places above `p` and no `v` sends `w` to `w̄` (`p` split in
  `K`), the infinite places are in bijection with the places containing `a` and `p`.
For compact these hypotheses follow from `p ≡ 1 mod N₁d` (the Frobenius `frobElem` is trivial);
for the relative host they are the complete splitting of the chosen primes `g₀, g₁` in `E_s`
(readable §5.7, §9.2).
-/

noncomputable section

open NumberField Ideal IsDedekindDomain
open scoped Pointwise

namespace RealQuadraticHecke

namespace CMHost

variable {d : ℕ} [Fact d.Prime] [Fact (d % 4 = 3)] {Γ : Type} [Group Γ] (H : CMHost d Γ)

/-! `galOfPlaceInt`, the action `instSMulFinPlace` and `mem_smul` are in `K/Data/RelHost.lean`. -/

lemma galOfPlaceInt_mul (u v : H.Φ) (x : 𝓞 H.E) :
    H.galOfPlaceInt (u * v) x = H.galOfPlaceInt u (H.galOfPlaceInt v x) := by
  apply RingOfIntegers.ext
  simp [map_mul]

lemma galOfPlaceInt_one (x : 𝓞 H.E) : H.galOfPlaceInt 1 x = x := by
  apply RingOfIntegers.ext
  simp [map_one]

lemma mul_smul' (u v : H.Φ) (w : FinPlace H.E) : (u * v) • w = v • u • w := by
  ext x
  simp [galOfPlaceInt_mul]

lemma one_smul' (w : FinPlace H.E) : (1 : H.Φ) • w = w := by
  ext x
  simp [galOfPlaceInt_one]

/-- An element of `Gal(E/ℚ)` sends a prime `P` to `Q` iff `g⁻¹ Q ⊆ P` pointwise. -/
lemma mem_smul_ideal_iff (g : H.E ≃ₐ[ℚ] H.E) (P : Ideal (𝓞 H.E)) (y : 𝓞 H.E) :
    y ∈ g • P ↔ g⁻¹ • y ∈ P := Ideal.mem_pointwise_smul_iff_inv_smul_mem

lemma coe_galQ_smul (g : H.E ≃ₐ[ℚ] H.E) (y : 𝓞 H.E) : ((g • y : 𝓞 H.E) : H.E) = g (y : H.E) := rfl

lemma inv_apply_eq_of_apply_eq {e : H.E ≃ₐ[QuadField d] H.E} {g : H.E ≃ₐ[ℚ] H.E}
    (h : ∀ x, e x = g x) (z : H.E) : e⁻¹ z = g⁻¹ z := by
  have h1 : e (g⁻¹ z) = z := by rw [h]; exact g.apply_symm_apply z
  calc e⁻¹ z = e⁻¹ (e (g⁻¹ z)) := by rw [h1]
    _ = g⁻¹ z := e.symm_apply_apply _

lemma inv_apply_eq_of_apply_eq_star {e : H.E ≃ₐ[QuadField d] H.E} {g : H.E ≃ₐ[ℚ] H.E}
    (h : ∀ x, star (e x) = g x) (z : H.E) : e⁻¹ (star z) = g⁻¹ z := by
  have h1 : g (e⁻¹ (star z)) = z := by
    rw [← h]
    have : e (e⁻¹ (star z)) = star z := e.apply_symm_apply _
    rw [this, star_star]
  calc e⁻¹ (star z) = g⁻¹ (g (e⁻¹ (star z))) := (g.symm_apply_apply _).symm
    _ = g⁻¹ z := by rw [h1]

variable [IsGalois ℚ H.E]

/-- Two places above the same prime `p` differ by an element of `Φ` possibly followed by complex
conjugation (compact `Parameters.exists_smul_eq_or_star`). -/
lemma exists_smul_eq_or_star {p : ℕ} [Fact p.Prime] {w w' : FinPlace H.E}
    (hw : (p : 𝓞 H.E) ∈ w.1) (hw' : (p : 𝓞 H.E) ∈ w'.1) :
    ∃ v : H.Φ, v • w = w' ∨ star (v • w) = w' := by
  have hunder : w.1.under ℤ = w'.1.under ℤ := by
    ext n
    rcases n with n | n
    · simp only [Ideal.under, Ideal.mem_comap, Int.ofNat_eq_natCast, map_natCast]
      rw [w.natCast_mem_iff_dvd hw, w'.natCast_mem_iff_dvd hw']
    · simp only [Ideal.under, Ideal.mem_comap, Int.negSucc_eq, map_neg, map_add, map_natCast,
        map_one, neg_mem_iff]
      rw [← Nat.cast_succ, w.natCast_mem_iff_dvd hw, w'.natCast_mem_iff_dvd hw']
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq ℤ (𝓞 H.E) (H.E ≃ₐ[ℚ] H.E)
    w.1 w'.1 hunder
  set φ : H.E →+* ℂ := (H.lift : H.E →+* ℂ).comp (g : H.E →+* H.E) with hφ
  set u : H.Φ := InfinitePlace.mk φ
  refine ⟨u⁻¹, ?_⟩
  rcases Φ_eq_or φ with h | h
  · left
    have hx : ∀ x : H.E, H.galOfPlace u x = g x := fun x ↦ H.lift.injective (by
      have := congrArg (· x) h
      simpa [H.phi_def, φ] using this)
    ext y
    rw [mem_smul, hg, mem_smul_ideal_iff]
    have : H.galOfPlaceInt u⁻¹ y = g⁻¹ • y := by
      apply RingOfIntegers.ext
      rw [coe_galOfPlaceInt, map_inv, coe_galQ_smul, H.inv_apply_eq_of_apply_eq hx]
    rw [this]
  · right
    have hpt : ∀ x, star (Φ u x) = φ x := fun x ↦ by rw [← h]; rfl
    have hx : ∀ x : H.E, star (H.galOfPlace u x) = g x := fun x ↦ H.lift.injective (by
      calc H.lift (star (H.galOfPlace u x)) = star (H.lift (H.galOfPlace u x)) :=
            map_star_complex (H.lift : H.E →+* ℂ) _
        _ = star (Φ u x) := rfl
        _ = φ x := hpt x
        _ = H.lift (g x) := rfl)
    ext y
    rw [mem_star_place, mem_smul, hg, mem_smul_ideal_iff]
    have : H.galOfPlaceInt u⁻¹ (star y) = g⁻¹ • y := by
      apply RingOfIntegers.ext
      rw [coe_galOfPlaceInt, coe_star_ringOfIntegers, map_inv, coe_galQ_smul,
        H.inv_apply_eq_of_apply_eq_star hx]
    rw [this]

lemma natCast_mem_smul {p : ℕ} {v : H.Φ} {w : FinPlace H.E} (hw : (p : 𝓞 H.E) ∈ w.1) :
    (p : 𝓞 H.E) ∈ (v • w).1 := by
  rw [mem_smul, map_natCast]; exact hw

lemma natCast_mem_star {p : ℕ} {w : FinPlace H.E} (hw : (p : 𝓞 H.E) ∈ w.1) :
    (p : 𝓞 H.E) ∈ (star w).1 := by
  rw [mem_star_place, star_natCast]; exact hw

/-- If `a ā = p c` with `p ∤ c`, and `p` is unramified at a place `w` above it, exactly one of `a`,
`ā` lies in `w` (compact `Parameters.star_mem_iff`). -/
lemma star_mem_iff_of_mul_star {p : ℕ} [Fact p.Prime] {w : FinPlace H.E}
    (hw : (p : 𝓞 H.E) ∈ w.1) (hunr : (p : 𝓞 H.E) ∉ w.1 ^ 2) {a : 𝓞 H.E} {c : ℕ}
    (ha : a * star a = p * c) (hc : p.Coprime c) : star a ∈ w.1 ↔ a ∉ w.1 := by
  have hcw : (c : 𝓞 H.E) ∉ w.1 := fun h ↦ by
    rw [w.natCast_mem_iff_dvd hw] at h
    exact ((Nat.Prime.coprime_iff_not_dvd Fact.out).1 hc) h
  haveI := w.isPrime
  constructor
  · intro hs ha'
    have : a * star a ∈ w.1 ^ 2 := by rw [sq]; exact Ideal.mul_mem_mul ha' hs
    rw [ha, mul_comm] at this
    rcases Ideal.IsPrime.mul_mem_pow w.1 this with h | h
    · exact hcw h
    · exact hunr h
  · intro hna
    have : a * star a ∈ w.1 := by rw [ha]; exact w.1.mul_mem_right _ hw
    rcases w.isPrime.mem_or_mem this with h | h
    · exact absurd h hna
    · exact h

/-- The infinite places are in bijection with the places containing `a` and `p`, if `a ā = p c`,
`p ∤ c`, `p` is unramified, `Φ` acts freely on the places above `p` and sends none of them to its
conjugate (compact `Parameters.nonempty_infinitePlace_equiv_finPlace`, where these hypotheses come
from `p ≡ 1 mod N₁ d`). -/
lemma nonempty_equiv_finPlace {p : ℕ} [Fact p.Prime] {a : 𝓞 H.E} {c : ℕ}
    (ha : a * star a = p * c) (hc : p.Coprime c)
    (hunr : ∀ w : FinPlace H.E, (p : 𝓞 H.E) ∈ w.1 → (p : 𝓞 H.E) ∉ w.1 ^ 2)
    (hfree : ∀ (v : H.Φ) (w : FinPlace H.E), (p : 𝓞 H.E) ∈ w.1 → v • w = w → v = 1)
    (hnstar : ∀ (v : H.Φ) (w : FinPlace H.E), (p : 𝓞 H.E) ∈ w.1 → v • w ≠ star w) :
    Nonempty (H.Φ ≃ {w : FinPlace H.E // a ∈ w.1 ∧ (p : 𝓞 H.E) ∈ w.1}) := by
  classical
  obtain ⟨w₀, hw₀⟩ := FinPlace.exists_natCast_mem H.E p
  have hsm : ∀ v : H.Φ, star a ∈ (v • w₀).1 ↔ a ∉ (v • w₀).1 := fun v ↦
    H.star_mem_iff_of_mul_star (H.natCast_mem_smul hw₀) (hunr _ (H.natCast_mem_smul hw₀)) ha hc
  let F : H.Φ → FinPlace H.E := fun v ↦ if a ∈ (v • w₀).1 then v • w₀ else star (v • w₀)
  have hF : ∀ v, a ∈ (F v).1 ∧ (p : 𝓞 H.E) ∈ (F v).1 := fun v ↦ by
    by_cases h : a ∈ (v • w₀).1
    · simp only [F, if_pos h]; exact ⟨h, H.natCast_mem_smul hw₀⟩
    · simp only [F, if_neg h]
      exact ⟨by rw [mem_star_place]; exact (hsm v).2 h,
        H.natCast_mem_star (H.natCast_mem_smul hw₀)⟩
  -- moving between translates
  have hmove : ∀ u v : H.Φ, (v⁻¹ * u) • (v • w₀) = u • w₀ := fun u v ↦ by
    rw [← mul_smul', mul_inv_cancel_left]
  have hcase1 : ∀ u v : H.Φ, u • w₀ = v • w₀ → u = v := fun u v h ↦ by
    have := hfree (v⁻¹ * u) (v • w₀) (H.natCast_mem_smul hw₀) ((hmove u v).trans h)
    rw [inv_mul_eq_one] at this
    exact this.symm
  have hcase2 : ∀ u v : H.Φ, u • w₀ ≠ star (v • w₀) := fun u v h ↦
    hnstar (v⁻¹ * u) (v • w₀) (H.natCast_mem_smul hw₀) ((hmove u v).trans h)
  refine ⟨Equiv.ofBijective (fun v ↦ ⟨F v, hF v⟩) ⟨fun u v huv ↦ ?_, fun ⟨w', ha', hp'⟩ ↦ ?_⟩⟩
  · have huv' : F u = F v := congrArg Subtype.val huv
    by_cases hu : a ∈ (u • w₀).1 <;> by_cases hv : a ∈ (v • w₀).1 <;>
      simp only [F, hu, hv, if_true, if_false] at huv'
    · exact hcase1 u v huv'
    · exact absurd huv' (hcase2 u v)
    · exact absurd huv'.symm (hcase2 v u)
    · exact hcase1 u v (star_injective huv')
  · obtain ⟨v, hv | hv⟩ := H.exists_smul_eq_or_star hw₀ hp'
    · refine ⟨v, Subtype.ext ?_⟩
      have : a ∈ (v • w₀).1 := hv ▸ ha'
      simp only [F, if_pos this, hv]
    · refine ⟨v, Subtype.ext ?_⟩
      have h1 : star a ∈ (v • w₀).1 := by rw [← mem_star_place, hv]; exact ha'
      have : a ∉ (v • w₀).1 := (hsm v).1 h1
      simp only [F, if_neg this, hv]

end CMHost

end RealQuadraticHecke
namespace RealQuadraticHecke

namespace KHost

variable {P : KParams} {S c A : ℕ} [NeZero A] (H : KHost P S c A)

lemma sqrtNegDInE_mul_self : H.sqrtNegDInE * H.sqrtNegDInE = -(P.d : 𝓞 H.E) := by
  have h := congrArg (algebraMap (𝓞 (QuadField P.d)) (𝓞 H.E)) (QuadField.sqrtNegDInt_sq P.d)
  rw [map_pow, map_neg, map_natCast] at h
  rw [← sq]
  exact h

/-- A prime `p ∤ N₀ d A` is unramified in the host: `𝔇_{E/ℚ} = (γ √-d)` is supported above the
primes of `N₀ d A` (compact `Parameters.natCast_notMem_sq`, from `N₁ d ∈ 𝔇`). -/
lemma natCast_notMem_sq {p : ℕ} [Fact p.Prime] (hp : ¬p ∣ P.N₀ * P.d * A) {w : FinPlace H.E}
    (hw : (p : 𝓞 H.E) ∈ w.1) : (p : 𝓞 H.E) ∉ w.1 ^ 2 := by
  intro h
  have hdvd := dvd_differentIdeal_of_mem_sq (P := w.1) h
  rw [H.different_eq_span_γ_mul, Ideal.dvd_span_singleton] at hdvd
  rcases w.isPrime.mem_or_mem hdvd with hγ | hs
  · obtain ⟨M, -, hMp, hγM⟩ := H.γ_dvd
    have hM : (M : 𝓞 H.E) ∈ w.1 := w.1.mem_of_dvd hγM hγ
    rw [w.natCast_mem_iff_dvd hw] at hM
    have h1 := hMp p Fact.out hM
    exact hp (by
      rw [mul_comm P.N₀ P.d, mul_assoc]
      exact dvd_mul_of_dvd_right h1 _)
  · have hd : (P.d : 𝓞 H.E) ∈ w.1 := by
      have := w.1.mul_mem_left H.sqrtNegDInE hs
      rw [H.sqrtNegDInE_mul_self, neg_mem_iff] at this
      exact this
    rw [w.natCast_mem_iff_dvd hw] at hd
    exact hp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _)

end KHost

end RealQuadraticHecke