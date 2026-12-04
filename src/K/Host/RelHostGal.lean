import K.Host.RelHostField
import K.Host.RelConductor

/-!
# The Galois group of the host of level `(S, c, A)` (readable §5.4, (5.12)–(5.13), §12.1)

For `n = q^S rt^c A` (`KParams.nNew`) and `E = E_n = L ℚ(ζ_n)`:
* `resM : Gal(E/ℚ) → C × G₀`, `g ↦ (cycC χ(g|ℚ(ζ_n)), res(g|L))`;
* `galEquiv : Gal(E/K) ≃* C × G₀` (`resM` is injective on `Gal(E/K)`, and both sides have
  `φ(n) #G₀` elements);
* the `C`-component is the cyclotomic character on `ζ_N` (`galEquiv_fst`), complex conjugation
  maps to `c_M = (−1, c₀)` (`resM_complexConj`);
* `Φ_N` is irreducible over `K` (`Host.irreducible_cyclotomic_quad`).
-/

noncomputable section

open NumberField IntermediateField Polynomial

namespace RealQuadraticHecke

namespace Host

/-- For `N` prime to `d`, the `N`-th cyclotomic polynomial is irreducible over `K = ℚ(√-d)`
(compact `Parameters.irreducible_cyclotomic`): `K ⊆ ℚ(ζ_d)` and `[ℚ(ζ_d, ζ_N) : ℚ] ≥ φ(d) φ(N)`. -/
lemma irreducible_cyclotomic_quad (d N : ℕ) [Fact d.Prime] [Fact (d % 4 = 3)] [NeZero N]
    (h : N.Coprime d) : Irreducible (cyclotomic N (QuadField d)) := by
  have hd0 : NeZero d := ⟨(Fact.out : d.Prime).ne_zero⟩
  let M := cycloC d
  have hx : IsPrimitiveRoot (⟨zetaC d, zetaC_mem_cycloC d⟩ : M) d :=
    IsPrimitiveRoot.coe_submonoidClass_iff.1 (isPrimitiveRoot_zetaC d)
  let f : QuadField d →ₐ[ℚ] M := QuadField.nonempty_algHom_of_isPrimitiveRoot d hx
  refine (cyclotomic.monic N _).irreducible_of_irreducible_map (f : QuadField d →+* M) _ ?_
  rw [map_cyclotomic]
  let F := CyclotomicField N M
  have : NumberField F := { to_finiteDimensional := Module.Finite.trans M F }
  have hζ := IsCyclotomicExtension.zeta_spec N M F
  have hmin : minpoly M (IsCyclotomicExtension.zeta N M F) ∣ cyclotomic N M :=
    minpoly.dvd _ _ (by rw [aeval_def, ← eval_map, map_cyclotomic]; exact
      (hζ.isRoot_cyclotomic (NeZero.pos N)))
  have hfr : Module.finrank M F = (minpoly M (IsCyclotomicExtension.zeta N M F)).natDegree := by
    rw [(hζ.powerBasis M).finrank, ← (hζ.powerBasis M).natDegree_minpoly, hζ.powerBasis_gen M]
  have hle := totient_mul_totient_le_finrank (M := F) d N h hζ
    (hx.map_of_injective (algebraMap M F).injective)
  rw [← Module.finrank_mul_finrank ℚ M F, finrank_cycloC, hfr] at hle
  have hdeg : (cyclotomic N M).natDegree ≤ (minpoly M (IsCyclotomicExtension.zeta N M F)).natDegree := by
    rw [natDegree_cyclotomic]
    exact Nat.le_of_mul_le_mul_left hle (Nat.totient_pos.2 (NeZero.pos d))
  exact ((associated_of_dvd_of_natDegree_le hmin (cyclotomic_ne_zero N M) hdeg).irreducible
    (minpoly.irreducible ((hζ.isIntegral (NeZero.pos N)).tower_top)))

end Host

namespace KFixedField

variable {P : KParams} (X : KFixedField P)

section Level

variable (n : ℕ) [NeZero n]

/-- `E_n` is an algebra over `K = ℚ(√-d)`. -/
instance algK : Algebra (QuadField P.d) (X.Eint n) := (inclusion (X.K_le_E n)).toAlgebra

instance : IsCMField (X.Eint n) := X.isCMField n

instance : FiniteDimensional (QuadField P.d) (X.Eint n) :=
  Module.Finite.of_restrictScalars_finite ℚ _ _

instance : IsGalois (QuadField P.d) (X.Eint n) :=
  IsGalois.tower_top_of_isGalois ℚ (QuadField P.d) (X.Eint n)

lemma complexConj_eq :
    (IsCMField.complexConj (X.Eint n)).restrictScalars ℚ = X.σc n := by
  refine AlgEquiv.ext fun x ↦ Subtype.val_injective ?_
  have h := IsCMField.complexEmbedding_complexConj (X.Eint n)
    ((X.Eint n).val : X.Eint n →+* ℂ) x
  rw [X.coe_σc]
  exact h

/-- The element `√-d` of `E_n` is that of `L`. -/
lemma inclusion_sL : inclusion (X.L_le n) (X.sL : X.L) =
    algebraMap (QuadField P.d) (X.Eint n) (QuadField.sqrtNegD P.d) := by
  apply Subtype.val_injective
  change ((X.sL : X.L) : ℂ) = ((QuadField.sqrtNegD P.d : QuadField P.d) : ℂ)
  rw [X.coe_sL, QuadField.sqrtNegD_coe]

lemma ρ_fst_sL (g : X.Eint n ≃ₐ[QuadField P.d] X.Eint n) :
    (X.ρ n (g.restrictScalars ℚ)).1 (X.sL : X.L) = X.sL := by
  apply Subtype.val_injective
  rw [ρ_fst_apply, inclusion_sL, AlgEquiv.restrictScalars_apply, AlgEquiv.commutes,
    ← inclusion_sL]
  try rfl

end Level

section Host

variable (S c : ℕ) (aux : Finset ℕ)

local notation "nA" => P.nNew S c (∏ q ∈ aux, q)
local notation "AA" => ∏ q ∈ aux, q

variable [NeZero (∏ q ∈ aux, q)]

/-- Restriction to `M = M₀' ℚ(ζ_N)`: `Gal(E/ℚ) → C × G₀`. -/
def resM : (X.Eint nA ≃ₐ[ℚ] X.Eint nA) →* P.C S c AA × P.G₀ :=
  MonoidHom.prod ((P.cycC S c AA).comp ((χ nA).comp ((MonoidHom.snd _ _).comp (X.ρ nA))))
    (X.res.comp ((MonoidHom.fst _ _).comp (X.ρ nA)))

/-- `resM` on `Gal(E/K)`. -/
def galHom : (X.Eint nA ≃ₐ[QuadField P.d] X.Eint nA) →* P.C S c AA × P.G₀ :=
  (X.resM S c aux).comp (AlgEquiv.restrictScalarsHom ℚ)

variable {S c aux}

lemma galHom_injective (hA : P.AuxAdmissible aux) : Function.Injective (X.galHom S c aux) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro g hg
  rw [MonoidHom.mem_ker] at hg
  simp only [galHom, resM, MonoidHom.comp_apply, MonoidHom.prod_apply, Prod.mk_eq_one,
    AlgEquiv.restrictScalarsHom_apply, MonoidHom.coe_fst, MonoidHom.coe_snd] at hg
  obtain ⟨h1, h2⟩ := hg
  have h1' : (X.ρ nA (g.restrictScalars ℚ)).2 = 1 := by
    apply χ_injective nA
    apply P.cycC_injective hA
    rw [map_one, map_one]
    exact h1
  have h2' : (X.ρ nA (g.restrictScalars ℚ)).1 = 1 := X.res_injOn _ h2 (X.ρ_fst_sL nA g)
  have h3 : g.restrictScalars ℚ = 1 := X.ρ_injective nA (by rw [map_one]; exact Prod.ext h2' h1')
  rw [Subgroup.mem_bot]
  exact AlgEquiv.restrictScalars_injective ℚ (by rw [h3]; rfl)

lemma finrank_K_Eint (hA : P.AuxAdmissible aux) :
    Module.finrank (QuadField P.d) (X.Eint nA) = Fintype.card P.G₀ * Nat.totient nA := by
  have : Fact (P.d % 4 = 3) := ⟨by have := P.d_mod_eight; omega⟩
  have h := Module.finrank_mul_finrank ℚ (QuadField P.d) (X.Eint nA)
  rw [QuadField.finrank_K, X.finrank_Eint (P.coprime_nNew hA), X.finrank_eq, mul_assoc] at h
  exact Nat.eq_of_mul_eq_mul_left two_pos h

lemma galHom_bijective (hA : P.AuxAdmissible aux) : Function.Bijective (X.galHom S c aux) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨X.galHom_injective hA, ?_⟩
  rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, X.finrank_K_Eint hA,
    Fintype.card_prod, P.card_C S c _ rfl hA, mul_comm]

/-- `Gal(E/K) ≃* C × G₀` (readable (5.12)–(5.13)). -/
def galEquiv (hA : P.AuxAdmissible aux) :
    (X.Eint nA ≃ₐ[QuadField P.d] X.Eint nA) ≃* P.C S c AA × P.G₀ :=
  MulEquiv.ofBijective (X.galHom S c aux) (X.galHom_bijective hA)

lemma galEquiv_apply (hA : P.AuxAdmissible aux) (g : X.Eint nA ≃ₐ[QuadField P.d] X.Eint nA) :
    X.galEquiv hA g = X.resM S c aux (g.restrictScalars ℚ) := rfl

lemma resM_complexConj :
    X.resM S c aux ((IsCMField.complexConj (X.Eint nA)).restrictScalars ℚ) = P.cM S c AA := by
  rw [complexConj_eq]
  simp only [resM, MonoidHom.prod_apply, MonoidHom.comp_apply, MonoidHom.coe_snd,
    MonoidHom.coe_fst, ρ_σc, χ_conjB, P.cycC_neg_one, res_conjL]
  rfl

/-- The primitive `N`-th root of unity `ζ_N = exp(2πi/N)` of the host. -/
def ζN (hA : P.AuxAdmissible aux) : X.Eint nA :=
  ⟨Host.zetaC (P.Ns S c AA), by rw [P.Ns_eq]; exact X.zetaC_mem (P.coprime_nNew hA)⟩

lemma isPrimitiveRoot_ζN (hA : P.AuxAdmissible aux) :
    IsPrimitiveRoot (X.ζN (S := S) (c := c) hA) (P.Ns S c AA) :=
  IsPrimitiveRoot.coe_submonoidClass_iff.1 (Host.isPrimitiveRoot_zetaC _)

lemma ζN_pow (hA : P.AuxAdmissible aux) :
    X.ζN hA ^ P.Npr = inclusion (X.cyclo_le nA) (ζB nA) := by
  apply Subtype.val_injective
  change Host.zetaC (P.Ns S c AA) ^ P.Npr = Host.zetaC nA
  rw [P.Ns_eq]
  exact Host.zetaC_mul_pow _ _

lemma galEquiv_fst (hA : P.AuxAdmissible aux) (g : X.Eint nA ≃ₐ[QuadField P.d] X.Eint nA)
    (k : ℕ) (hk : g (X.ζN hA) = X.ζN hA ^ k) : (X.galEquiv hA g).1 = P.frobC S c AA k := by
  rw [galEquiv_apply]
  simp only [resM, MonoidHom.prod_apply, MonoidHom.comp_apply, MonoidHom.coe_snd]
  apply P.cycC_natCast
  apply χ_eq_of_apply
  apply Subtype.val_injective
  rw [ρ_snd_apply, ← X.ζN_pow hA, AlgEquiv.restrictScalars_apply, map_pow, hk, ← pow_mul,
    mul_comm, pow_mul, X.ζN_pow hA]
  rfl

end Host

end KFixedField

end RealQuadraticHecke
