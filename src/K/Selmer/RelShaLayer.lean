import K.Selmer.RelShaCocycle
import K.Selmer.RelShaClassGroup

/-!
# Simultaneous finite-layer local conditions

A raw positive-weight cocycle is split at all primes over the coefficient
prime after restricting to a sufficiently deep finite cyclotomic layer.
-/

noncomputable section

open NumberField Pointwise

namespace RealQuadraticHecke.RelSha

variable (E : Type) [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]
variable (l : ℕ) [ThePrime l] (O : Type) [CommRing O] [PadicIntegerRing O l]
variable {e n : ℕ}

lemma cycCharMod_ofE {M : ℕ} [NeZero M] (g : Gal(Ω/E)) :
    cycCharMod Ω M (ofE E g) = cycCharMod Ω M g :=
  cycCharMod_eq_of_equivariant (j := RingHom.id Ω) (fun _ ↦ rfl)

/-- There is one layer, of depth at least the coefficient depth, at which
the local splitting condition holds at every place above the coefficient
prime, including conjugate places. -/
theorem exists_pow_cycloKer_vanish_on_all_decomp
    {z : Gal(Ω/E) → Unit → QuotSpan (l ^ n : O)}
    (hz : z ∈ shaOdd l E O e n) (he : e ≠ 0) :
    ∃ M : ℕ, n ≤ M ∧ ∀ (A : ClosurePlace), A.valuation l < 1 →
      ∀ g ∈ decompGroup Gal(Ω/E) A,
        cycCharMod Ω (l ^ M) g = 1 → z g = 0 := by
  classical
  have hloc (v : placesDividing E l) :
      ∃ m : ℕ, ∀ g ∈ decompGroup Gal(Ω/E) (placeOver v.1),
        cycCharMod Ω (l ^ m) g = 1 → z g = 0 :=
    exists_pow_cycloKer_vanish_on_decomp E l O hz he _ 
      (v.1.isPlaceOver_placeOver.valuation_natCast_lt_one_iff.2 v.2)
  choose m hm using hloc
  let M := max n (Finset.univ.sup m)
  refine ⟨M, le_max_left _ _, fun A hA g hg hmg ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_isPlaceOver_of_val_ne_one (A := A) E
    (x := (l : Ω)) (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero) hA.ne
  let w : placesDividing E l := ⟨v, hv.valuation_natCast_lt_one_iff.1 hA⟩
  obtain ⟨u, hu⟩ := v.isPlaceOver_placeOver.exists_smul Gal(Ω/E) hv
  let g' := u⁻¹ * g * u
  have hg' : g' ∈ decompGroup Gal(Ω/E) (placeOver v) := by
    have h := conj_mem_decompGroup_smul (g := u⁻¹) hg
    have hplace : u⁻¹ • A = placeOver v := by rw [← hu, inv_smul_smul]
    rw [hplace] at h
    simpa [g'] using h
  have hm' : cycCharMod Ω (l ^ M) g' = 1 := by
    simp [g', hmg]
  have hmw : m w ≤ M := le_trans (Finset.le_sup (Finset.mem_univ w)) (le_max_right _ _)
  have hz' : z g' = 0 := hm w g' hg'
    (cycCharMod_eq_one_of_dvd (pow_dvd_pow l hmw) hm')
  let κ := extendOdd E (fun a ↦ z a ())
  have hκ := (extendOdd_shaOdd E l O hz he).2
  have hψ : shaOddChar E l O e n (ofE E g') = 1 := by
    apply shaOddChar_eq_one_of_mem_UM E l O (le_max_left n (Finset.univ.sup m))
    exact (mem_UM_iff E l M _).2 ⟨ofE_mem_GE E _, by rwa [cycCharMod_ofE]⟩
  have h := cocycle_restrict_equivariant (shaOddChar E l O e n) κ hκ
    (g := ofE E u) hψ
  have hg'' : ofE E u * ofE E g' * (ofE E u)⁻¹ = ofE E g := by
    rw [← map_inv, ← map_mul, ← map_mul]
    congr 1
    dsimp [g']
    group
  rw [hg''] at h
  simp only [κ, extendOdd_ofE, hz', Pi.zero_apply, mul_zero] at h
  ext a
  cases a
  exact h

end RealQuadraticHecke.RelSha
