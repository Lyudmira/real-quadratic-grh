import K.Host.RelFixedAssemble
import K.Host.RelFrameReserve
import K.Endgame.RelMainTheorem

/-! Completion of the relative main-theorem inputs from the actual fixed quotient.
The two frame constants can be selected after constructing the fixed host. -/

noncomputable section

open NumberField IntermediateField Filter

universe u

namespace RealQuadraticHecke

/-- Changing the two numerical frame constants does not change the fixed field. -/
def KParams.withFrameConstants (P : KParams) (C Q : ℕ) : KParams :=
  { P with Cfr := C, Qfr := Q }

/-- Preserve all arithmetic data when choosing the frame constants. -/
def KFixedField.withFrameConstants {P : KParams} (X : KFixedField P) (C Q : ℕ) :
    KFixedField (P.withFrameConstants C Q) where
  L := X.L
  instNF := X.instNF
  instGal := X.instGal
  K_le := X.K_le
  zeta_mem := X.zeta_mem
  prime_dvd_of_dvd_discr := X.prime_dvd_of_dvd_discr
  torsion := X.torsion
  sL := X.sL
  coe_sL := X.coe_sL
  res := X.res
  res_injOn := X.res_injOn
  finrank_eq := X.finrank_eq
  res_conj := X.res_conj
  res_frob := X.res_frob
  jL := X.jL
  res_jL := X.res_jL
  jL_sL := X.jL_sL
  j_inertia := X.j_inertia
  γ₀ := X.γ₀
  γ₀_real := X.γ₀_real
  different₀ := X.different₀
  M₀ := X.M₀
  M₀_pos := X.M₀_pos
  M₀_prime := X.M₀_prime
  γ₀_dvd_M₀ := X.γ₀_dvd_M₀
  M₀_le := X.M₀_le
  γ₀_le := X.γ₀_le
  le_γ₀ := X.le_γ₀
  rootDiscr_le := X.rootDiscr_le

namespace Host

/-- This is the remaining arithmetic input: the actual principalized quotient,
its analytic packet, and compatible identifications of its Galois group and
Frobenius. No frame or Selmer estimate is part of this structure. -/
structure FixedPacket {K : Type u} [Field K] [NumberField K]
    (ψ : FiniteOrderHeckeCharacter K) where
  B : BaseHostData K ψ
  F : IntermediateField ℚ ℂ
  [instNF : NumberField F]
  [instGal : IsGalois ℚ F]
  [instNeZero : NeZero B.N_pr]
  divisible : 5040 ∣ B.N_pr
  central : ∀ g : F ≃ₐ[ℚ] F, conjQ.restrictNormal F * g = g * conjQ.restrictNormal F
  abelian_le : (IntermediateField.fixedField (commutator (F ≃ₐ[ℚ] F))).map F.val ≤ cycloC B.N_pr
  quotient : PrincipalizedQuotient (fixedCyclo F B.N_pr) B.N_pr
  /-- The field represented by the analytic packet is the enlarged quotient. -/
  fieldEquiv : B.F ≃ₐ[ℚ] fixedCyclo F B.N_pr
  /-- The same chosen Frobenius is used in the analytic and fixed-field constructions. -/
  frob_eq : ∀ p, fieldEquiv.toAlgHom.comp (B.galEquiv (B.frob p)).toAlgHom =
    (ClassField.frobRat (fixedCyclo F B.N_pr) p).toAlgHom.comp fieldEquiv.toAlgHom

attribute [instance] FixedPacket.instNF FixedPacket.instGal FixedPacket.instNeZero

variable {K : Type u} [Field K] [NumberField K] {ψ : FiniteOrderHeckeCharacter K}
    (A : FixedPacket ψ)

/-- Transport from the fixed quotient's automorphism group to the packet's group. -/
def FixedPacket.groupEquiv : (fixedCyclo A.F A.B.N_pr ≃ₐ[ℚ] fixedCyclo A.F A.B.N_pr) ≃* A.B.G₀ where
  toFun g := A.B.galEquiv.symm ((A.fieldEquiv.trans g).trans A.fieldEquiv.symm)
  invFun g := (A.fieldEquiv.symm.trans (A.B.galEquiv g)).trans A.fieldEquiv
  left_inv g := by simp; ext x; simp
  right_inv g := by simp; apply A.B.galEquiv.injective; ext x; simp
  map_mul' g h := by
    apply A.B.galEquiv.injective
    rw [map_mul]
    simp only [MulEquiv.apply_symm_apply]
    ext x
    simp [AlgEquiv.mul_apply]

lemma FixedPacket.groupEquiv_frob (p : ℕ) :
    A.groupEquiv (ClassField.frobRat (fixedCyclo A.F A.B.N_pr) p) = A.B.frob p := by
  apply A.B.galEquiv.injective
  simp only [FixedPacket.groupEquiv, MulEquiv.coe_mk, Equiv.coe_fn_mk, MulEquiv.apply_symm_apply]
  ext x
  apply A.fieldEquiv.injective
  simpa using (DFunLike.congr_fun (A.frob_eq p) x).symm

lemma FixedPacket.primeWindow : Endgame.RelativePrimeWindow A.B := by
  letI : IsTotallyComplex (fixedCyclo A.F A.B.N_pr) :=
    fixedCyclo_totallyComplex A.F A.B.N_pr ((by decide : 4 ∣ 5040).trans A.divisible)
  intro D δ hδ
  filter_upwards [fixed_frob_supply (fixedCyclo A.F A.B.N_pr) D δ hδ] with v hv
  intro M hM hlog U hU
  obtain ⟨p, hp, hf, hm, hl⟩ := hv M hM hlog U hU
  refine ⟨p, hp, ?_, hm, hl⟩
  rw [← A.groupEquiv_frob p, hf, map_one]

def FixedPacket.c : A.B.G₀ := A.groupEquiv (conjQ.restrictNormal (fixedCyclo A.F A.B.N_pr))

lemma FixedPacket.c_spec : A.c * A.c = 1 ∧ A.c ≠ 1 ∧ ∀ g : A.B.G₀, A.c * g = g * A.c := by
  refine ⟨?_, ?_, ?_⟩
  · rw [FixedPacket.c, ← map_mul, conjQ_sq, map_one]
  · intro h
    apply fixedCyclo_conj_ne_one A.F A.B.N_pr ((by decide : 4 ∣ 5040).trans A.divisible)
    exact A.groupEquiv.injective (h.trans A.groupEquiv.map_one.symm)
  · intro g
    obtain ⟨h, rfl⟩ := A.groupEquiv.surjective g
    rw [FixedPacket.c, ← map_mul, ← map_mul, fixedCyclo_central A.F A.B.N_pr A.central]

/-- The construction of `RelativeHostCompletion` from the fixed arithmetic data, given the
Selmer bound. The fixed relative frames come with the fixed host
(`exists_fixedHost_of_quotient`). -/
theorem FixedPacket.hostCompletion
    (hselmer : ∀ (P : KParams) (D : KData P), D.SelmerBound) :
    Endgame.RelativeHostCompletion A.B A.divisible A.c A.c_spec A.primeWindow := by
  classical
  intro q r d hq hr hqodd hrodd hqr hNq hNr N₀ hN₀ hqN hrN hNd hcop hd hd8 hd64 hS κ
  letI : PrimeSevenModEight d := { out := hd, mod_eight := hd8 }
  have hn : A.B.N_pr ∣ N₀ := ⟨q * r, by dsimp [N₀]; ring⟩
  have hdn : ¬d ∣ A.B.N_pr := fun h ↦ hd.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (h.trans hn) dvd_rfl)
  have hdodd : Odd d := ⟨d / 2, by omega⟩
  have hcongr : A.B.N_pr ∣ 2 * (d + 1) ∧ ¬A.B.N_pr ∣ d + 1 :=
    fixed_congr hqodd hrodd hNq hNr hNd
  have hdret : ∀ e : ℕ, A.B.frob d ^ e ≠ A.c := by
    intro e h
    apply fixed_frob_pow_ne (fixedCyclo A.F A.B.N_pr) hd hdn
      ((by decide : 16 ∣ 5040).trans A.divisible) hdodd hcongr
      (fixedZeta A.F A.B.N_pr) (fixedZeta_primitive A.F A.B.N_pr) _
      (fixedZeta_conj A.F A.B.N_pr) e
    apply A.groupEquiv.injective
    rw [map_pow, A.groupEquiv_frob, h]
    rfl
  obtain ⟨Crd, hCrd, ha, hb, hbi, hrd⟩ := A.quotient.exists_bounds d A.B.N_pr_pos
  let P₁ := KData.KParams.ofData N₀.primeFactors A.B.frob κ hq hr hqodd hrodd hqr hN₀ hqN hrN
    hNd hcop hd hd8 hd64 hS Crd hCrd 0 0 rfl hNq hNr A.divisible A.c A.c_spec hdret A.primeWindow
  have htors : ∀ x : ℂ, x ∈ fixedQuad d (fixedCyclo A.F A.B.N_pr) → IsOfFinOrder x → x ^ A.B.N_pr = 1 := by
    intro x hx hfin
    apply fixedCyclo_torsion A.F A.B.N_pr (even_iff_two_dvd.2 ((by decide : 2 ∣ 5040).trans A.divisible)) A.abelian_le x _ hfin
    apply fixedQuad_torsion_mem (fixedCyclo A.F A.B.N_pr) d (by omega) _ hx hfin
    exact fun h ↦ hdn (A.quotient.discr_support d hd h)
  obtain ⟨X, ⟨F⟩⟩ := exists_fixedHost_of_quotient P₁ A.quotient A.groupEquiv rfl
    A.groupEquiv_frob htors ha hb hbi hrd
  let Cfr := F.constant P₁.N₀
  let Qfr := F.Q
  refine ⟨Crd, hCrd, Cfr, Qfr, hdret, ?_⟩
  let X' := X.withFrameConstants Cfr Qfr
  exact ⟨⟨X'⟩, X'.hostFamily_of_relativeFrames F rfl le_rfl, hselmer _⟩

end Host

namespace Endgame

/-- `RelativeInputs` from the fixed packets (the fixed-field/analytic construction) and the
Selmer bound; the fixed relative frames are constructed with the fixed host. -/
theorem relativeInputs_of_fixedPackets
    (hpacket : ∀ (K : Type u) [Field K] [NumberField K], IsRealQuadraticField K →
      ∀ ψ : FiniteOrderHeckeCharacter K, ψ.HasParallelInfinityType → ¬IsGaloisInvariant ψ →
        Nonempty (Host.FixedPacket ψ))
    (hselmer : ∀ (P : KParams) (D : KData P), D.SelmerBound) : RelativeInputs.{u} := by
  intro K _ _ hK ψ hpar hninv
  obtain ⟨A⟩ := hpacket K hK ψ hpar hninv
  exact ⟨A.B, A.divisible, A.c, A.c_spec, A.primeWindow, A.hostCompletion hselmer⟩

end Endgame
end RealQuadraticHecke
