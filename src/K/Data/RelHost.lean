import Lib.General.NumberTheory.QuadField
import Lib.Adelic.Adeles.CoprimeValuation

/-!
# The relative CM host `E_s` (readable PAPER.md §5, pro6-full PAPER.md section H)

The host of the relative endgame is the CM field `E = F · ℚ(ζ_N) · K`, `K = ℚ(√-d)`, Galois over
`K` with group `Gal(E/K) ≅ Gal(F ℚ(ζ_N)/ℚ) ≅ C_s × G₀` (readable §5.3–5.4, (5.6), (5.12)–(5.13)).
This group is not commutative. Compact (`New/Data/Different.lean:116–148`) puts a `CommGroup`
structure on the infinite places of its cyclotomic host `K(ζ_{N₁})`, transported from
`Gal(K(ζ_{N₁})/K)`; the same transport works for every Galois extension `E/K` and gives a `Group`.

This file is the field-generic part of compact `New/Data/Different.lean`:
* `CMHost d Γ`: a number field `E`, Galois and finite over `K = ℚ(√-d)`, CM, with an isomorphism
  `Gal(E/K) ≃* Γ` (for the relative endgame `Γ = C_s × G₀`);
* `CMHost.algHom_eq_of_mk_eq` (compact `Parameters.algHom_eq_of_mk_eq`), the bijection
  `Gal(E/K) ≃ InfinitePlace E`, `g ↦ [lift ∘ g]` (compact: the `CommGroup (P.Φ s)` instance), the
  group structure on the places, `galOfPlace` (compact `Parameters.galOfPlace`), the place group
  `placeEquiv : InfinitePlace E ≃* Γ`, the CM type (compact `instance : CMType (P.E s)`),
  `phi_algebraMap`, `phi_mul`, `prod_phi_eq_norm` (compact `Parameters.prod_phi_eq_norm`),
  `placePerm`, `placePerm_spec` (compact `Parameters.placePerm`, `placePerm_spec`), and
  `card_places` (`#InfinitePlace E = #Γ`, compact `Parameters.card_infinitePlace_E`);
* `prod_apply_eq_rootDiscr_pow` (compact `Parameters.prod_varpi_eq_rootDiscr_pow`): for a generator
  `ϖ` of the different of a totally complex number field, `∏_v |ϖ|_v = rd^f`.
-/

noncomputable section

open NumberField InfinitePlace

namespace RealQuadraticHecke

/-- A CM host over `K = ℚ(√-d)` with place group `Γ`: a CM number field `E`, finite and Galois
over `K`, with an isomorphism `Gal(E/K) ≃* Γ`. -/
structure CMHost (d : ℕ) (Γ : Type) [Group Γ] where
  /-- The host field. -/
  E : Type
  [instField : Field E]
  [instNumberField : NumberField E]
  [instAlgebra : Algebra (QuadField d) E]
  [instFD : FiniteDimensional (QuadField d) E]
  [instIsGalois : IsGalois (QuadField d) E]
  [instCM : IsCMField E]
  /-- The Galois group over `K` (readable (5.12)–(5.13)). -/
  galEquiv : (E ≃ₐ[QuadField d] E) ≃* Γ

attribute [instance] CMHost.instField CMHost.instNumberField CMHost.instAlgebra CMHost.instFD
  CMHost.instIsGalois CMHost.instCM

namespace CMHost

variable {d : ℕ} {Γ : Type} [Group Γ] (H : CMHost d Γ)

/-- The infinite places of the host (compact `Parameters.Φ`). -/
protected abbrev Φ := InfinitePlace H.E

instance [Fact (d % 4 = 3)] : IsTotallyComplex H.E := isTotallyComplex_of_algebra (QuadField d) H.E

/-- A fixed embedding of `E` into `ℂ` over `K` (compact: `IsAlgClosed.lift`). -/
def lift : H.E →ₐ[QuadField d] ℂ := IsAlgClosed.lift

variable [Fact d.Prime]

/-- Two `K`-embeddings of `E` into `ℂ` with the same place are equal: complex conjugation does not
fix `√-d` (compact `Parameters.algHom_eq_of_mk_eq`). -/
lemma algHom_eq_of_mk_eq {φ ψ : H.E →ₐ[QuadField d] ℂ}
    (h : InfinitePlace.mk (φ : H.E →+* ℂ) = .mk (ψ : H.E →+* ℂ)) : φ = ψ := by
  rcases mk_eq_iff.1 h with h | h
  · exact AlgHom.toRingHom_injective h
  · exfalso
    have e := congrArg (fun f : H.E →+* ℂ ↦ f (algebraMap (QuadField d) H.E
      (QuadField.sqrtNegD d))) h
    simp only [ComplexEmbedding.conjugate_coe_eq, RingHom.coe_coe,
      AlgHom.commutes, IntermediateField.algebraMap_apply, QuadField.sqrtNegD_coe] at e
    have hd : (0 : ℝ) < √(d : ℝ) :=
      Real.sqrt_pos.2 (by exact_mod_cast (Fact.out : d.Prime).pos)
    have := congrArg Complex.im e
    simp at this
    linarith

omit [Fact d.Prime] in
/-- Every infinite place of `E` is `[lift ∘ g]` for some `g ∈ Gal(E/K)`. -/
lemma exists_mk_lift_comp [Fact (d % 4 = 3)] (w : H.Φ) :
    ∃ g : H.E ≃ₐ[QuadField d] H.E,
      InfinitePlace.mk ((H.lift.comp (g : H.E →ₐ[QuadField d] H.E)) : H.E →+* ℂ) = w := by
  obtain ⟨σ, hσ⟩ := exists_smul_eq_of_comap_eq (k := QuadField d)
    (w := InfinitePlace.mk (H.lift : H.E →+* ℂ)) (w' := w) (Subsingleton.elim _ _)
  refine ⟨σ.symm, ?_⟩
  rw [← hσ, smul_mk]
  rfl

/-- The map `g ↦ [lift ∘ g]` from `Gal(E/K)` to the infinite places of `E`. -/
def placeOfGal (g : H.E ≃ₐ[QuadField d] H.E) : H.Φ :=
  InfinitePlace.mk ((H.lift.comp (g : H.E →ₐ[QuadField d] H.E)) : H.E →+* ℂ)

lemma placeOfGal_bijective [Fact (d % 4 = 3)] : Function.Bijective H.placeOfGal := by
  refine ⟨fun g g' e ↦ ?_, fun w ↦ H.exists_mk_lift_comp w⟩
  have := H.algHom_eq_of_mk_eq e
  ext x
  exact H.lift.injective (congrArg (fun f : H.E →ₐ[QuadField d] ℂ ↦ f x) this)

variable [Fact (d % 4 = 3)]

/-- `Gal(E/K)` acts simply transitively on the infinite places: the bijection
`InfinitePlace E ≃ Gal(E/K)`, inverse of `g ↦ [lift ∘ g]`. -/
def placeEquivGal : H.Φ ≃ (H.E ≃ₐ[QuadField d] H.E) :=
  (Equiv.ofBijective _ H.placeOfGal_bijective).symm

/-- The group structure on the infinite places of `E`, transported from `Gal(E/K)` (compact: the
`CommGroup (P.Φ s)` instance; here `Gal(E/K)` is not commutative). -/
instance instGroupΦ : Group H.Φ := H.placeEquivGal.group

/-- The isomorphism `v ↦ σ_v` from the group of infinite places to `Gal(E/K)` (compact
`Parameters.galOfPlace`). -/
def galOfPlace : H.Φ ≃* (H.E ≃ₐ[QuadField d] H.E) := H.placeEquivGal.mulEquiv

lemma placeOfGal_galOfPlace (v : H.Φ) : H.placeOfGal (H.galOfPlace v) = v :=
  (Equiv.ofBijective _ H.placeOfGal_bijective).apply_symm_apply v

lemma galOfPlace_placeOfGal (g : H.E ≃ₐ[QuadField d] H.E) : H.galOfPlace (H.placeOfGal g) = g :=
  (Equiv.ofBijective _ H.placeOfGal_bijective).symm_apply_apply g

/-- The group of infinite places is `Γ` (for the relative endgame `Γ = C_s × G₀`). -/
def placeEquiv : H.Φ ≃* Γ := H.galOfPlace.trans H.galEquiv

/-- The CM type: the embedding at the place `v` is `lift ∘ σ_v` (compact
`instance : CMType (P.E s)`). -/
instance instCMType : CMType H.E where
  Φ v := ((H.lift.comp (H.galOfPlace v : H.E →ₐ[QuadField d] H.E)) : H.E →+* ℂ)
  mk_Φ v := H.placeOfGal_galOfPlace v

lemma phi_def (v : H.Φ) (x : H.E) : Φ v x = H.lift (H.galOfPlace v x) := rfl

@[simp] lemma phi_algebraMap (v : H.Φ) (x : QuadField d) :
    Φ v (algebraMap (QuadField d) H.E x) = (x : ℂ) := by
  rw [phi_def, AlgEquiv.commutes, AlgHom.commutes]
  rfl

lemma phi_mul (v v' : H.Φ) (x : H.E) : Φ (v * v') x = Φ v (H.galOfPlace v' x) := by
  rw [phi_def, phi_def, map_mul, AlgEquiv.mul_apply]

/-- The product of the embeddings at all places is the norm to `K` (compact
`Parameters.prod_phi_eq_norm`). -/
lemma prod_phi_eq_norm (y : H.E) : ∏ v : H.Φ, Φ v y = (Algebra.norm (QuadField d) y : ℂ) := by
  have h1 : ∏ v : H.Φ, Φ v y = ∏ g : H.E ≃ₐ[QuadField d] H.E, H.lift (g y) := by
    simp_rw [phi_def]
    exact Fintype.prod_equiv H.galOfPlace.toEquiv _ _ (fun _ ↦ rfl)
  rw [h1, ← map_prod, ← Algebra.norm_eq_prod_automorphisms, AlgHom.commutes]
  rfl

/-- The number of infinite places of `E` is `#Γ`. -/
lemma card_places [Fintype Γ] : Fintype.card H.Φ = Fintype.card Γ :=
  Fintype.card_congr H.placeEquiv.toEquiv

/-- For an automorphism `σ` of `ℂ` over `K`, the permutation of the places given by left
multiplication with the place of `σ ∘ Φ₁` (compact `Parameters.placePerm`). -/
def placePerm (σ : ℂ ≃ₐ[QuadField d] ℂ) : Equiv.Perm H.Φ :=
  Equiv.mulLeft (InfinitePlace.mk ((σ : ℂ →+* ℂ).comp (Φ (1 : H.Φ))))

lemma galOfPlace_one_apply (x : H.E) : H.galOfPlace 1 x = x := by
  rw [map_one]; rfl

/-- `σ(Φ_v x) = Φ_{v'} x`, `v'` the image of `v` under `placePerm σ` (compact
`Parameters.placePerm_spec`). -/
lemma placePerm_spec (σ : ℂ ≃ₐ[QuadField d] ℂ) (v : H.Φ) (x : H.E) :
    σ (Φ v x) = Φ (H.placePerm σ v) x := by
  set u : H.Φ := InfinitePlace.mk ((σ : ℂ →+* ℂ).comp (Φ (1 : H.Φ)))
  -- the `K`-embedding `σ ∘ lift` has the place `u`, so it is `lift ∘ σ_u`
  have key : (σ.toAlgHom.comp H.lift) = H.lift.comp (H.galOfPlace u : H.E →ₐ[QuadField d] H.E) := by
    apply H.algHom_eq_of_mk_eq
    have hu : InfinitePlace.mk ((H.lift.comp (H.galOfPlace u : H.E →ₐ[QuadField d] H.E)) :
        H.E →+* ℂ) = u := H.placeOfGal_galOfPlace u
    rw [hu]
    show _ = InfinitePlace.mk ((σ : ℂ →+* ℂ).comp (Φ (1 : H.Φ)))
    congr 1
    ext y
    simp [phi_def, galOfPlace_one_apply]
  have e := congrArg (fun f : H.E →ₐ[QuadField d] ℂ ↦ f (H.galOfPlace v x)) key
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at e
  rw [phi_def, phi_def, placePerm, Equiv.coe_mulLeft, map_mul, AlgEquiv.mul_apply]
  exact e

/-! ### The action on finite places and complete splitting

(Moved here from `K/Data/RelSplit.lean`, which keeps the lemmas about the action: the predicate
`SplitsAt` is a field of the relative datum `KData`, `K/Data/RelData.lean`.) -/

/-- The ring endomorphism of `𝓞_E` given by `σ_v` (compact `Parameters.galOfPlaceInt`). -/
def galOfPlaceInt (v : H.Φ) : 𝓞 H.E →+* 𝓞 H.E :=
  MulSemiringAction.toRingHom _ (𝓞 H.E) (H.galOfPlace v)

@[simp] lemma coe_galOfPlaceInt (v : H.Φ) (x : 𝓞 H.E) :
    (H.galOfPlaceInt v x : H.E) = H.galOfPlace v x := rfl

/-- `Φ` acts on the finite places: `x ∈ v • w ↔ σ_v x ∈ w` (compact: `SMul (P.Φ s) (FinPlace _)`). -/
instance instSMulFinPlace : SMul H.Φ (FinPlace H.E) :=
  ⟨fun v w ↦ w.comap (H.galOfPlace v : H.E →+* H.E)⟩

@[simp] lemma mem_smul {v : H.Φ} {w : FinPlace H.E} {x : 𝓞 H.E} :
    x ∈ (v • w).1 ↔ H.galOfPlaceInt v x ∈ w.1 := .rfl

/-- The rational prime `p` splits completely in `E` (readable §5.8, §7.6, §9.1: the chosen primes
`g₀, g₁` and the fixing prime): every place `w` above `p` has absolute norm `p`, and its
decomposition group in `Gal(E/ℚ) = {σ_v} ⊔ {c σ_v}` is trivial, i.e. no `σ_v ≠ 1` fixes `w` and no
`c σ_v` does (`v • w ≠ w̄`). For compact's cyclotomic host these three facts are
`Parameters.q_eq_of_modEq_one`, `smul_eq_self_iff_eq_one`, `smul_ne_star` for `p ≡ 1 mod N₁ d`. -/
structure SplitsAt (p : ℕ) : Prop where
  q_eq : ∀ w : FinPlace H.E, (p : 𝓞 H.E) ∈ w.1 → w.q = p
  eq_one_of_smul_eq : ∀ (v : H.Φ) (w : FinPlace H.E), (p : 𝓞 H.E) ∈ w.1 → v • w = w → v = 1
  smul_ne_star : ∀ (v : H.Φ) (w : FinPlace H.E), (p : 𝓞 H.E) ∈ w.1 → v • w ≠ star w

end CMHost

/-! ### The different generator and the root discriminant -/

/-- If `ϖ` generates the different of a totally complex number field `E` over `ℚ`, then
`∏_v |ϖ|_v = rd_E ^ f`, `f` the number of infinite places (compact
`Parameters.prod_varpi_eq_rootDiscr_pow`). -/
lemma prod_apply_eq_rootDiscr_pow {E : Type*} [Field E] [NumberField E] [IsTotallyComplex E]
    (ϖ : 𝓞 E) (h : differentIdeal ℤ (𝓞 E) = Ideal.span {ϖ}) :
    ∏ v : InfinitePlace E, v (ϖ : E) = rootDiscr E ^ numInfPlaces E := by
  have hprod := prod_eq_abs_norm (ϖ : E)
  simp only [IsTotallyComplex.mult_eq] at hprod
  have hnorm : ((|Algebra.norm ℚ (ϖ : E)| : ℚ) : ℝ) = (|discr E| : ℝ) := by
    have h1 := congrArg Ideal.absNorm h
    rw [absNorm_differentIdeal E (𝓞 E), Ideal.absNorm_span_singleton] at h1
    have h3 : |((discr E : ℤ) : ℝ)| = |((Algebra.norm ℤ ϖ : ℤ) : ℝ)| := by
      have := congrArg (fun n : ℕ ↦ (n : ℝ)) h1
      simpa [Nat.cast_natAbs, Int.cast_abs] using this
    rw [h3, ← Algebra.coe_norm_int, Rat.cast_abs, Rat.cast_intCast]
  rw [Finset.prod_pow, hnorm, abs_discr_eq_rootDiscr_pow] at hprod
  have hpos : 0 ≤ ∏ v : InfinitePlace E, v (ϖ : E) := Finset.prod_nonneg fun v _ ↦ apply_nonneg v _
  have hr : 0 ≤ rootDiscr E ^ numInfPlaces E := pow_nonneg (rootDiscr_pos E).le _
  exact (pow_left_inj₀ hpos hr two_ne_zero).1 hprod

/-- The root discriminant of a number field is at least `1`. -/
lemma one_le_rootDiscr (E : Type*) [Field E] [NumberField E] : 1 ≤ rootDiscr E := by
  unfold rootDiscr
  have h1 : (1 : ℝ) ≤ ((|discr E| : ℤ) : ℝ) := by
    have := discr_ne_zero E
    have : 1 ≤ |discr E| := Int.one_le_abs this
    exact_mod_cast this
  exact Real.one_le_rpow h1 (by positivity)

end RealQuadraticHecke
