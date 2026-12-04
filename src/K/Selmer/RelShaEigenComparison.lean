import K.Selmer.RelShaRayEigen

/-! Integral comparison for a finite raw module. The sign quotient is
formed before the cyclic kernel estimate; its kernel on the odd part is
killed by two even at the dyadic prime. -/

noncomputable section
open Function Module

namespace RealQuadraticHecke.RelSha

section

variable {G V X : Type} [CommGroup G] [AddCommGroup V]
  [Module (MonoidAlgebra ℤ G) V] [AddCommGroup X]

theorem two_nsmul_eq_zero_of_signProj (c : G) (hc : c * c = 1)
    (x : V) (hx : integralAct c x = -x) (hqx : signProj c x = 0) :
    (2 : ℕ) • x = 0 := by
  obtain ⟨y, hy⟩ := (QuotientAddGroup.eq_zero_iff x).1 hqx
  change integralAct c y + y = x at hy
  have hfix : integralAct c x = x := by
    rw [← hy, map_add, ← integralAct_mul, hc, integralAct_one, add_comm]
  calc
    (2 : ℕ) • x = x + x := two_nsmul x
    _ = integralAct c x + x := congrArg (fun y ↦ y + x) hfix.symm
    _ = 0 := by rw [hx, neg_add_cancel]

/-- A composite of restriction, the ray-dual injection and the integral
sign projection loses at most four on the original module. -/
theorem four_nsmul_eq_zero_of_sign_composite (c : G) (hc : c * c = 1)
    (f : X →+ V) (hf : ∀ x, integralAct c (f x) = -f x)
    (hk : ∀ x, f x = 0 → (2 : ℕ) • x = 0)
    (x : X) (hx : signProj c (f x) = 0) : (4 : ℕ) • x = 0 := by
  have h := two_nsmul_eq_zero_of_signProj c hc (f x) (hf x) hx
  have hz : f (2 • x) = 0 := by rw [map_nsmul, h]
  simpa only [← mul_nsmul, show (2 : ℕ) * 2 = 4 by decide] using hk (2 • x) hz

/-- The image of the composite sign projection lies in the integral
cyclic kernel, with no reduction of the target. -/
theorem cyclicOnSign_zero_of_eigen (c γ : G) (t : ℕ)
    (f : X →+ V) (hf : ∀ x, integralAct γ (f x) = t • f x)
    (x : X) : cyclicOnSign c γ t (signProj c (f x)) = 0 := by
  change signProj c (cyclicRelation γ t (f x)) = 0
  change signProj c (integralAct γ (f x) - t • f x) = 0
  rw [hf, sub_self, map_zero]

end

end RealQuadraticHecke.RelSha
