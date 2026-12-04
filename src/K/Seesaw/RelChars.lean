import K.Seesaw.RelChosen

/-!
# Global weight characters, tame characters and lifts (port of compact
`New/Seesaw/IndexTypes.lean:87–122, 184–225, 301–315`)

For the relative datum `KData` (readable §9.2):
* `KData.exists_char_hasWeight` (compact `Data.exists_char_hasWeight`): characters of `U(1)(𝔸)`
  trivial on rational points, of weight `σ ↦ −a w₀(σ)` and tame part `ω^n`. The proof is compact's:
  an integral norm-one `u` is a root of unity, hence `u = ζ^k` (`KHost.exists_pow_eq`, readable
  (5.14) `μ(E) = μ_N`); `N_s ∣ b₁, b₂` kills the rounded part of the weight, the rest is a power of
  `N_{E/K}(ζ^k) = 1` (`KHost.norm_ζ`, through `K(ζ)`), and `ω_w(ζ^k mod w) = 1` since `N_s ∣ M_ω`;
* `muFlat`, `χ`, `Pair`, `TameChar`, `Twist`, `μ₀`, `liftChar`, `liftTamePart` (compact names);
* the finite group `G = ∏_w GL_r(𝔽_w)` over the chosen places, `goodTupleFamilies`, `e₀`.
Weights on the places are read through the place group `placeEquiv : InfinitePlace E_s ≃* Γ`:
`wΦ j v = w_j(placeEquiv v)`.
-/

noncomputable section

open Real Set Finset NumberField Ideal

namespace RealQuadraticHecke

namespace KHost

variable {P : KParams} {S c A : ℕ} [NeZero A] (H : KHost P S c A)

/-- `N_{E/K}(ζ) = 1` (compact: `isPrimitiveRoot_zeta.norm_eq_one` in `K(ζ)`; here through the
intermediate field `K(ζ)`, as in `KHost.norm_u`). -/
lemma norm_ζ : Algebra.norm (QuadField P.d) H.ζ = 1 := by
  set K := QuadField P.d
  let L := IntermediateField.adjoin K {H.ζ}
  set ζL : L := IntermediateField.AdjoinSimple.gen K H.ζ
  have hζL : IsPrimitiveRoot ζL (P.Ns S c A) :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap L H.E)
      (by rw [IntermediateField.AdjoinSimple.algebraMap_gen]; exact H.isPrimitiveRoot_ζ)
      (algebraMap L H.E).injective
  have hL : IsCyclotomicExtension {P.Ns S c A} K L :=
    H.isPrimitiveRoot_ζ.intermediateField_adjoin_isCyclotomicExtension K
  have hN2 : P.Ns S c A ≠ 2 := by
    have h4 := (two_three_dvd_Ns (P := P) (S := S) (c := c) (A := A)).1
    intro h; rw [h] at h4; omega
  have h1 : Algebra.norm K ζL = 1 := hζL.norm_eq_one hN2 H.irreducible_cyclotomic
  have hz : H.ζ = algebraMap L H.E ζL := by
    rw [IntermediateField.AdjoinSimple.algebraMap_gen]
  rw [hz, ← Algebra.norm_norm (S := L), Algebra.norm_algebraMap, map_pow, h1, one_pow]

/-- `Φ_v(ζ)^{N_s} = 1`. -/
lemma phi_ζ_pow_Ns (v : InfinitePlace H.E) : Φ v H.ζ ^ P.Ns S c A = 1 := by
  rw [← map_pow, H.isPrimitiveRoot_ζ.pow_eq_one, map_one]

end KHost

namespace KData

variable {P : KParams} (D : KData P)

/-- The weights read on the infinite places of the host: `wΦ j v = w_j(placeEquiv v)` (compact:
`Data.w` is indexed by the places directly). -/
def wΦ (j : ℕ) (v : InfinitePlace D.E) : ℕ := D.w j (D.placeEquiv v)

/-- `N_s ∣ b₁, b₂` (they are rounded up to multiples of `N_s`). -/
lemma N₁_dvd_ite (σ : D.Γ) : D.N₁ ∣ ite (σ ∈ D.thickΓ) D.b₁ D.b₂ := by
  split_ifs <;> exact dvd_mul_right _ _

lemma zpow_eq_one_of_dvd {y : ℂ} {N : ℕ} (hy : y ^ N = 1) {m : ℤ} (hm : (N : ℤ) ∣ m) :
    y ^ m = 1 := by
  obtain ⟨t, rfl⟩ := hm
  rw [zpow_mul, zpow_natCast, hy, one_zpow]

/-- A residue `x` with `x^{N_s} = 1` is killed by `ω_w`, since `N_s ∣ M_ω`. -/
lemma omega_apply_eq_one {w : FinPlace D.E} {x : ResField w} (hx : x ^ D.N₁ = 1) :
    D.ω w x = 1 := by
  by_cases hc : D.IsChosen w
  · rw [ω, dif_pos hc, MulChar.pow_apply' _ (NeZero.ne _), ← map_pow]
    have hdvd : D.N₁ ∣ P.Mω D.S D.cr D.A := (dvd_mul_right _ _).trans (P.Ns_mul_d_dvd_Mω _ _ _)
    have hxM : x ^ P.Mω D.S D.cr D.A = 1 := by
      obtain ⟨t, ht⟩ := hdvd
      rw [ht, pow_mul, hx, one_pow]
    rw [hxM, MulChar.map_one]
  · have hu : IsUnit x := IsUnit.of_pow_eq_one hx (NeZero.ne _)
    rw [D.omega_eq_one_of_not_isChosen hc, MulChar.one_apply hu]

/-- For all natural `a, n` there is a unitary automorphic character of `U(1)(𝔸)` of weight
`v ↦ −a w₀(v)` and tame part `ω^n` (compact `Data.exists_char_hasWeight`). -/
lemma exists_char_hasWeight (a n : ℕ) :
    ∃ μ : AutChar D.E, μ.HasWeight (fun v ↦ -(a : ℤ) * D.wΦ 0 v) (D.ω ^ n) := by
  refine AutChar.exists_hasWeight_of_prod_eq_one (S := D.finite_isChosen.toFinset)
    (fun w hw ↦ ?_) (fun u hu ↦ ?_)
  · have hc : ¬D.IsChosen w := by simpa using hw
    rw [Pi.pow_apply, D.omega_eq_one_of_not_isChosen hc, one_pow]
  · -- `u` is a root of unity, hence a power of `ζ`
    have hint : IsIntegral ℤ (u : D.E) := algebraMap_mem_Ô.1 hu
    have hfin : IsOfFinOrder (u : D.E) := by
      refine IsOfFinOrder.of_pow (n := Units.torsionOrder D.E) ?_ (NeZero.ne _)
      rw [pow_torsionOrder_eq_one u hint]
      exact IsOfFinOrder.one
    obtain ⟨k, -, hk⟩ := D.host.exists_pow_eq _ hfin
    have hN : (u : D.E) ^ D.N₁ = 1 := by
      rw [← hk, ← pow_mul, mul_comm, pow_mul, D.host.isPrimitiveRoot_ζ.pow_eq_one, one_pow]
    -- the tame part is `1`
    have htame : ∏ w ∈ D.finite_isChosen.toFinset, (D.ω ^ n) w (reduceAt w ⟨_, hu⟩) = 1 := by
      refine Finset.prod_eq_one fun w _ ↦ ?_
      have hx : (reduceAt w ⟨_, hu⟩) ^ D.N₁ = 1 := by
        rw [← map_pow]
        have : (⟨_, hu⟩ : Ô D.E) ^ D.N₁ = 1 := by
          apply Subtype.ext
          simp only [SubmonoidClass.coe_pow, OneMemClass.coe_one]
          rw [← map_pow, hN, map_one]
        rw [this, map_one]
      rw [Pi.pow_apply]
      by_cases hn : n = 0
      · subst hn
        rw [pow_zero, MulChar.one_apply (IsUnit.of_pow_eq_one hx (NeZero.ne _))]
      · rw [MulChar.pow_apply' _ hn, D.omega_apply_eq_one hx, one_pow]
    -- the infinite part: `N_s ∣ b`, and `∏_v Φ_v(u)^{-a h₂} = N(u)^{-a h₂} = 1`
    have hne : ∀ v : InfinitePlace D.E, Φ v (u : D.E) ≠ 0 := fun v h ↦ by
      have := congrArg (· ^ D.N₁) h
      simp only [← map_pow, hN, map_one, ne_eq, D.N₁_pos.ne', not_false_eq_true, zero_pow] at this
      exact one_ne_zero this
    have hpow : ∀ v : InfinitePlace D.E, Φ v (u : D.E) ^ D.N₁ = 1 := fun v ↦ by
      rw [← map_pow, hN, map_one]
    have hsplit : ∀ v : InfinitePlace D.E, Φ v (u : D.E) ^ (-(a : ℤ) * D.wΦ 0 v) =
        Φ v (u : D.E) ^ (-(a : ℤ) * D.h₂) := fun v ↦ by
      have hw : (D.wΦ 0 v : ℤ) = ite (D.placeEquiv v ∈ D.thickΓ) D.b₁ D.b₂ + D.h₂ := by
        simp [wΦ, w]
      rw [hw, mul_add, zpow_add₀ (hne v)]
      have h1 : Φ v (u : D.E) ^ (-(a : ℤ) * (ite (D.placeEquiv v ∈ D.thickΓ) D.b₁ D.b₂ : ℕ)) = 1 := by
        refine zpow_eq_one_of_dvd (hpow v) ?_
        exact Dvd.dvd.mul_left (Int.natCast_dvd_natCast.2 (D.N₁_dvd_ite _)) _
      rw [h1, one_mul]
    have hnorm : ∏ v : InfinitePlace D.E, Φ v (u : D.E) = 1 := by
      rw [CMHost.prod_phi_eq_norm, ← hk, map_pow, D.host.norm_ζ, one_pow]
      simp
    rw [htame, mul_one, Finset.prod_congr rfl (fun v _ ↦ hsplit v), Finset.prod_zpow, hnorm,
      one_zpow]

/-- A fixed character of `U(1)(𝔸)`, trivial on rational points, of weight `−w₀` and trivial tame
part (compact `Data.muFlat`). -/
def muFlat : AutChar D.E := (D.exists_char_hasWeight 1 0).choose

/-- A fixed character of `U(1)(𝔸)`, trivial on rational points, of weight `0` and tame part `ω`
(compact `Data.χ`). -/
def χ : AutChar D.E := (D.exists_char_hasWeight 0 1).choose

lemma muFlat_hasWeight : D.muFlat.HasWeight (fun v ↦ -(D.wΦ 0 v : ℤ)) 1 := by
  have h := (D.exists_char_hasWeight 1 0).choose_spec
  unfold muFlat
  convert h using 1
  · funext v; simp
  · exact (pow_zero _).symm

lemma chi_hasWeight : D.χ.HasWeight 0 D.ω := by
  have h := (D.exists_char_hasWeight 0 1).choose_spec
  unfold χ
  convert h using 1
  · funext v; simp
  · exact (pow_one _).symm

/-- A pair: an integer `1 ≤ z ≤ t` and a character `ν` of `U(1)(𝔸)` of weight `−c`,
`z ≤ c(v) ≤ 4b`, with tame part supported on the chosen places (compact `Data.Pair`). -/
structure Pair where
  ν : AutChar D.E
  c : InfinitePlace D.E → ℕ
  ψ : ∀ w : FinPlace D.E, MulChar (ResField w) ℂ
  z : ℕ
  hasWeight : ν.HasWeight (fun v ↦ -(c v : ℤ)) ψ
  ψ_eq_one : ∀ w, ¬D.IsChosen w → ψ w = 1
  z_mem : z ∈ Set.Icc 1 D.t
  le_c : ∀ v, z ≤ c v
  c_le : ∀ v, (c v : ℝ) ≤ 4 * D.b

/-- A character of `U(1)(𝔸)` of weight `0` with tame part supported on a finite set `Q` of places
of norm prime to `gN`, `Q` disjoint from its conjugate (compact `Data.TameChar`). -/
structure TameChar where
  toAutChar : AutChar D.E
  Q : Finset (FinPlace D.E)
  ψ : ∀ w : FinPlace D.E, MulChar (ResField w) ℂ
  hasWeight : toAutChar.HasWeight 0 ψ
  ψ_eq_one : ∀ w ∉ Q, ψ w = 1
  star_notMem : ∀ w ∈ Q, star w ∉ Q
  coprime : (D.gProd * D.N).Coprime (∏ w ∈ Q, w.q)

/-- The product of the norms of the places of `Q` (compact `Data.TameChar.levelNorm`). -/
abbrev TameChar.levelNorm {D : KData P} (ϑ : D.TameChar) := ∏ w ∈ ϑ.Q, w.q

/-- A twist: a tame character whose tame part is non-trivial at every place of `Q` (compact
`Data.Twist`). -/
structure Twist extends D.TameChar where
  psi_ne_one : ∀ w ∈ Q, ψ w ≠ 1

instance : One D.Twist :=
  ⟨⟨⟨1, ∅, 1, AutChar.HasWeight.one, fun _ _ ↦ rfl, by simp, by simp⟩, by simp⟩⟩

instance : Coe D.Twist D.TameChar := ⟨Twist.toTameChar⟩

/-- The trivial tame character (compact `Data.TameChar.one`). -/
abbrev TameChar.one {D : KData P} : D.TameChar := Twist.toTameChar 1

/-- The character `μ_j⁰ = μ♭ (υ^{−h} χ)^j` of `U(1)(𝔸)` (compact `Data.μ₀`). -/
def μ₀ (j : ℕ) : AutChar D.E := D.muFlat * (WeilData.upsilonU1 ^ (-D.h : ℤ) * D.χ) ^ j

/-- `μ_j⁰` has weight `−w_j` and tame part `ω^j` (compact `Data.mu₀_hasWeight`). -/
lemma mu₀_hasWeight (j : ℕ) : (D.μ₀ j).HasWeight (fun v ↦ -(D.wΦ j v : ℤ)) (D.ω ^ (j : ℤ)) := by
  have h := D.muFlat_hasWeight.mul
    (((WeilData.hasWeight_upsilonU1_zpow (-D.h : ℤ)).mul D.chi_hasWeight).zpow j)
  have he : (fun v ↦ -(D.wΦ 0 v : ℤ)) + (j : ℤ) • ((fun _ ↦ (-D.h : ℤ)) + 0) =
      fun v ↦ -(D.wΦ j v : ℤ) := by
    funext v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, add_zero, wΦ, w]
    push_cast
    ring
  have hψ : (1 : ∀ w : FinPlace D.E, MulChar (ResField w) ℂ) * (1 * D.ω) ^ (j : ℤ) =
      D.ω ^ (j : ℤ) := by
    rw [one_mul, one_mul]
  rw [he, hψ] at h
  simpa [μ₀, zpow_natCast] using h

/-- For a tame character `ϑ` and `j`, the character `μ_j⁰ ϑ` (compact `Data.liftChar`). -/
def liftChar (ϑ : D.TameChar) (j : ℕ) : AutChar D.E := D.μ₀ j * ϑ.toAutChar

/-- The tame part `ω^j ϑ_w` of `μ_j⁰ ϑ` (compact `Data.liftTamePart`). -/
def liftTamePart (ϑ : D.TameChar) (j : ℕ) : ∀ w : FinPlace D.E, MulChar (ResField w) ℂ :=
  D.ω ^ (j : ℤ) * ϑ.ψ

instance hasWeight_liftChar {ϑ : D.TameChar} {j : ℕ} :
    (D.liftChar ϑ j).HasWeight (fun v ↦ -(D.wΦ j v : ℤ)) (D.liftTamePart ϑ j) := by
  have h := (D.mu₀_hasWeight j).mul ϑ.hasWeight
  simpa [liftChar, liftTamePart] using h

/-! ### The finite group of the chosen places and the good idempotent -/

/-- The finite group `𝖦 = ∏ GL_r(𝔽_w)` over the chosen places (compact `Data.G`). -/
abbrev G := ∀ x, GL D.RowIndex (ResField (D.chosen x))

/-- The families of monic polynomials of degree `r` over the residue fields of the chosen places
that are good tuples over each `g_i` (compact `Data.goodTupleFamilies`). -/
def goodTupleFamilies :=
  (Fintype.piFinset fun _ ↦ goodTuples (P.Mω D.S D.cr D.A) (Fintype.card D.RowIndex)).map
  (Equiv.piCurry fun i w ↦ Polynomial (ResField (D.chosen ⟨i, w⟩))).symm.toEmbedding

/-- The element `e₀ ∈ ℂ[𝖦]`, the sum of `tupleIdem c` over the good tuple families (compact
`Data.e₀`). -/
def e₀ := ∑ c ∈ D.goodTupleFamilies, tupleIdem D.RowIndex c

end KData

end RealQuadraticHecke
