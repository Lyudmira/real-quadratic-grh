import K.Host.RelFrameDualIntegral
import K.Host.RelFixedQuad

noncomputable section
open NumberField IntermediateField Algebra

namespace RealQuadraticHecke.Host

variable (d : ℕ) [PrimeSevenModEight d]
variable (M : IntermediateField ℚ ℂ) [NumberField M] [IsGalois ℚ M]

local notation "L" => fixedQuad d M
local notation "f" => AlgHom.toRingHom (inclusion (le_sup_left : M ≤ L))
local notation "k" => AlgHom.toRingHom (inclusion (le_sup_right : QuadField d ≤ L))

lemma fixedHalf_clear_nat {m : ℕ} (hm : 0 < m)
    (hs : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ (d + 1) / 4) :
    m ∣ ((d + 1) / 4) ^ m := by
  by_cases h : (d + 1) / 4 = 0
  · simp [h,hm.ne']
  · apply (Nat.dvd_pow_self_iff hm.ne' h).2
    intro p hp
    exact Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primeFactors hp,hs p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp),h⟩

lemma fixedHalf_selector_product (m : ℕ) :
    k (QuadField.c₀ d : QuadField d) ^ m *
      k ((star (QuadField.c₀ d) : 𝓞 (QuadField d)) : QuadField d) ^ m =
      (((d + 1) / 4 : ℕ) : L) ^ m := by
  rw [← mul_pow, ← map_mul]
  have h := congrArg (fun x : 𝓞 (QuadField d) ↦ (x : QuadField d)) (QuadField.c₀_mul_one_sub d)
  rw [← QuadField.star_c₀] at h
  push_cast at h
  change (QuadField.c₀ d : QuadField d) * ((star (QuadField.c₀ d) : 𝓞 (QuadField d)) : QuadField d) = _ at h
  rw [h,map_natCast]

lemma fixedHalf_integral {γ : 𝓞 M} {m : ℕ} (hγ : γ ∣ (m : 𝓞 M))
    (hm : 0 < m) (hs : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ (d + 1) / 4)
    (x : M) (hx : IsIntegral ℤ ((γ : M) * x)) :
    IsIntegral ℤ (k (QuadField.c₀ d : QuadField d) ^ m *
      (k ((star (QuadField.c₀ d) : 𝓞 (QuadField d)) : QuadField d) ^ m * f x)) := by
  obtain ⟨b,hb⟩ := hγ
  have hmx : IsIntegral ℤ ((m : M) * x) := by
    have h := congrArg (fun y : 𝓞 M ↦ (y : M)) hb
    push_cast at h
    rw [h,mul_comm (γ : M),mul_assoc]
    exact b.2.mul hx
  have hmap := IsIntegral.map_of_comp_eq (RingHom.id ℤ) f (by ext; simp) hmx
  rw [map_mul,map_natCast] at hmap
  obtain ⟨a,ha⟩ := fixedHalf_clear_nat d hm hs
  rw [← mul_assoc,fixedHalf_selector_product,← Nat.cast_pow,ha,Nat.cast_mul,mul_comm (m : L),mul_assoc]
  exact (isIntegral_natCast a).mul hmap

end RealQuadraticHecke.Host
