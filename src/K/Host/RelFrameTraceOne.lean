import K.Host.RelFrameCoprime

noncomputable section
open NumberField ComplexConjugate

namespace RealQuadraticHecke.Host

variable (d : ℕ) [PrimeSevenModEight d]

lemma selector_trace_one (m : ℕ) : ∃ b : 𝓞 (QuadField d),
    star (QuadField.c₀ d) ^ m * b + star (star (QuadField.c₀ d) ^ m * b) = 1 := by
  have hc : IsCoprime (star (QuadField.c₀ d)) (QuadField.c₀ d) := by
    refine ⟨1,1,?_⟩
    simp [QuadField.star_c₀]
  obtain ⟨a,b,hab⟩ := hc.pow (m := m) (n := m)
  have h : a * star (QuadField.c₀ d) ^ m + b * QuadField.c₀ d ^ m = 1 := hab
  -- Symmetrize using an integral element of trace one, rather than dividing by two.
  let z := QuadField.c₀ d
  refine ⟨z*a + star (z*b),?_⟩
  have h' := congrArg star (congrArg (fun x : 𝓞 (QuadField d) ↦ z*x) h)
  simp only [mul_add,mul_one,star_add,star_mul,star_pow,star_star] at h'
  have hz : z + star z = 1 := by simp [z,QuadField.star_c₀]
  calc
    _ = z * (a * star z ^ m + b * z ^ m) + star z * (star a * z ^ m + star b * star z ^ m) := by
      simp only [star_mul,star_add,star_pow,star_star]; ring
    _ = 1 := by rw [show a * star z ^ m + b * z ^ m = 1 from h]; rw [mul_one];
                rw [show star z * (star a * z ^ m + star b * star z ^ m) = star z by linear_combination h']; exact hz

end RealQuadraticHecke.Host
