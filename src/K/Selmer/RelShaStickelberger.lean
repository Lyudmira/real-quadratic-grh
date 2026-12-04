import K.Selmer.RelShaModuleAction
import K.Selmer.RelShaLSeries

/-! The analytic continuation is kept explicit. In particular a `tsum` of a
Dirichlet series outside its convergence half-plane is not its special value.
The group-ring element below uses the involuted convention for the dual Selmer
module (Kurihara, §2.6). -/

noncomputable section
open NumberField
open scoped BigOperators

namespace RealQuadraticHecke.RelSha

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [Algebra F Ω] [Algebra H Ω] [IsScalarTower F H Ω] [Normal F H]
  (G : Type) [CommGroup G] [Fintype G] (e : G ≃* Gal(H/F))

/-- An analytic continuation of the imprimitive Artin L-function off its only
possible pole at 1. No particular value is prescribed at the pole. -/
def IsArtinContinuation (χ : G →* ℂˣ) (S : Set (FinPlace F)) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f ({1} : Set ℂ)ᶜ ∧
    ∀ s : ℂ, 1 < s.re → f s = artinL F H G e χ S s

/-- The character-evaluation identity of the involuted, S-truncated,
T-smoothed Stickelberger element at `s = 1 - n`. The T places are assumed
unramified in the application. The value is specified by continuation, not
by evaluating the original Dirichlet series. -/
def IsDualStickelberger (S T : Finset (FinPlace F)) (n : ℕ)
    (θ : MonoidAlgebra ℤ G) : Prop :=
  ∀ χ : G →* ℂˣ, ∃ f : ℂ → ℂ,
    IsArtinContinuation F H G e χ S f ∧
    ∑ g : G, (θ.coeff g : ℂ) * (χ g : ℂ) =
      (∏ v ∈ T, (1 - (χ (resG F H G e (frobAt F v)) : ℂ) * (v.q : ℂ) ^ n)) *
        f (1 - (n : ℂ))

/-- The field automorphism representation attached to a Galois group
identification. -/
def galoisRingAut : G →* RingAut H where
  toFun g := (e g).toRingEquiv
  map_one' := by ext x; simp
  map_mul' g h := by ext x; simp [AlgEquiv.mul_apply, RingAut.mul_apply]

/-- All finite places above a base set. -/
def placesAbove (U : Set (FinPlace F)) : Set (FinPlace H) :=
  {w | w.comap (algebraMap F H) ∈ U}

lemma placesAbove_invariant (U : Set (FinPlace F)) (g : G) (w : FinPlace H) :
    w.comap (galoisRingAut F H G e g).toRingHom ∈ placesAbove F H U ↔
      w ∈ placesAbove F H U := by
  change (w.comap (e g).toRingHom).comap (algebraMap F H) ∈ U ↔ _
  have h : (w.comap (e g).toRingHom).comap (algebraMap F H) = w.comap (algebraMap F H) := by
    ext x
    simp only [FinPlace.mem_comap]
    have he : RingOfIntegers.mapRingHom (e g).toRingHom
        (RingOfIntegers.mapRingHom (algebraMap F H) x) =
        RingOfIntegers.mapRingHom (algebraMap F H) x := by
      apply Subtype.ext
      exact (e g).commutes (x : F)
    rw [he]
  rw [h]
  rfl

end RealQuadraticHecke.RelSha
