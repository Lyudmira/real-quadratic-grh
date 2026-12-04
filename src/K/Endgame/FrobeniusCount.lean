import K.Host.RelativeDifferent
import K.Packet.PolarPacket

/-!
# Exact Frobenius prime-power count on the central CM tower (§A4)

Formalizes `math/PAPER-working.md` §A4 (`math/PAPER-readable.md` §§12.1–12.3, eq. (12.13))
completely without `sorry`:
1. Proves `card_tops_hitting_thick`: on the product group `G_s = C_s × G₀` (`Tops = univ ×ˢ {1}`,
   `Thick = Θ ×ˢ {1}` for any thick subset `Θ : Finset C_s`), for EVERY central component `u_C : C_s`
   and base Frobenius power `g₀ : G₀`, the number of `τ ∈ Tops` satisfying `(u_C, g₀)⁻¹ * τ ∈ Thick`
   is **exactly** `if g₀ = 1 then Θ.card else 0`!
2. Defines `frobOnNat` extending a prime Frobenius map `frob : ℕ → G₀` to prime powers `p ^ e ↦ frob p ^ e`,
   and proves `frobOnNat_weight_eq`: filtering the unrestricted prime-power weight `w_1` by
   `frobOnNat frob n = 1` equals `Packet.packetPrimePowerWeight S₀ d frob n` for ALL `n : ℕ`.
3. Proves the pointwise two-scale piecewise-linear splitting `two_scale_posPart_split` and sums it
   over `τ ∈ Tops` and `n ∈ Finset.Icc 1 a` (`⌊x⌋₊ ≤ a`, `⌊x₁⌋₊ ≤ a`) to prove the **exact
   algebraic-to-analytic remainder identity** (`top_ask_remainder_eq`):
   subtracting the exact logarithmic main term + constant from the sum of `Ask(a, τ)` over `τ ∈ Tops`
   equals `a * (#Θ * (R_G0 x - R_G0 x₁) + #C_s * R_1 x₁)`!
-/

noncomputable section

open scoped BigOperators Classical
open Finset Real

namespace RealQuadraticHecke.Endgame

/-- Extension of a prime-indexed Frobenius assignment `frob : ℕ → G₀` to all `n : ℕ`:
maps prime powers `n = p ^ e` (`p = n.minFac`, `e = Nat.log p n`) to `frob p ^ e`, and
non-prime-powers to `1`. -/
def frobOnNat {G₀ : Type*} [Monoid G₀] (frob : ℕ → G₀) (n : ℕ) : G₀ :=
  if IsPrimePow n then frob n.minFac ^ Nat.log n.minFac n else 1

/-- On every prime power `p ^ e` (`p.Prime`, `1 ≤ e`), `frobOnNat frob (p ^ e) = frob p ^ e`. -/
lemma frobOnNat_prime_pow {G₀ : Type*} [Monoid G₀] (frob : ℕ → G₀)
    {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    frobOnNat frob (p ^ e) = frob p ^ e := by
  have hpp : IsPrimePow (p ^ e) := hp.prime.isPrimePow.pow (Nat.one_le_iff_ne_zero.mp he)
  have hmin : (p ^ e).minFac = p := hp.pow_minFac (Nat.one_le_iff_ne_zero.mp he)
  unfold frobOnNat
  rw [if_pos hpp, hmin, Nat.log_pow hp.one_lt e]

/-- Exact prime-power weight filtering identity: for every `n : ℕ`, gating the scalar prime-power
weight `w_1 n = Packet.packetPrimePowerWeight S₀ d (fun _ ↦ (1 : PUnit)) n` by `frobOnNat frob n = 1`
equals `Packet.packetPrimePowerWeight S₀ d frob n`. -/
theorem frobOnNat_weight_eq
    {G₀ : Type*} [Group G₀] [DecidableEq G₀]
    (S₀ : Finset ℕ) (d : ℕ) [Fact d.Prime] (frob : ℕ → G₀) (n : ℕ) :
    (if frobOnNat frob n = 1 then
      Packet.packetPrimePowerWeight S₀ d (fun _ ↦ (1 : PUnit)) n
    else 0) =
      Packet.packetPrimePowerWeight S₀ d frob n := by
  have hpush :
      (if frobOnNat frob n = 1 then
        Packet.packetPrimePowerWeight S₀ d (fun _ ↦ (1 : PUnit)) n
      else 0) =
      ∑ p ∈ (Finset.Icc 1 n).filter (fun p ↦ p.Prime ∧ p ∉ S₀),
        ∑ e ∈ (Finset.Icc 1 n).filter (fun e ↦ p ^ e = n),
          if frobOnNat frob n = 1 then
            Real.log p * (if p = d then 1 else (1 - (legendreSym d p : ℝ) ^ e))
          else 0 := by
    by_cases hf : frobOnNat frob n = 1 <;> simp [hf, Packet.packetPrimePowerWeight]
  rw [hpush]
  unfold Packet.packetPrimePowerWeight
  refine Finset.sum_congr rfl (fun p hp ↦ Finset.sum_congr rfl (fun e he ↦ ?_))
  simp only [Finset.mem_filter, Finset.mem_Icc] at hp he
  rw [← he.2, frobOnNat_prime_pow frob hp.2.1 he.1.1]

/-- **Exact top-fiber hit count (`math/PAPER-working.md` §A4.2, cf. `ShortAndEnough.lean:89`)**:
In `C_s × G₀`, let `Tops := univ ×ˢ {1}` and `Thick := Θ ×ˢ {1}`. For any `(u_C, g₀) : C_s × G₀`,
`#{τ ∈ Tops | (u_C, g₀)⁻¹ * τ ∈ Thick} = if g₀ = 1 then Θ.card else 0`. -/
theorem card_tops_hitting_thick
    {C_s G₀ : Type*} [Group C_s] [Fintype C_s] [DecidableEq C_s]
    [Group G₀] [DecidableEq G₀]
    (Θ : Finset C_s) (u_C : C_s) (g₀ : G₀) :
    let Tops : Finset (C_s × G₀) := (Finset.univ : Finset C_s) ×ˢ ({1} : Finset G₀)
    let Thick : Finset (C_s × G₀) := Θ ×ˢ ({1} : Finset G₀)
    (Tops.filter (fun τ ↦ (u_C, g₀)⁻¹ * τ ∈ Thick)).card =
      if g₀ = 1 then Θ.card else 0 := by
  intro Tops Thick
  by_cases hg1 : g₀ = 1
  · subst hg1
    rw [if_pos rfl]
    have himg : Tops.filter (fun τ ↦ (u_C, (1 : G₀))⁻¹ * τ ∈ Thick) =
        Θ.image (fun c : C_s ↦ (u_C * c, (1 : G₀))) := by
      ext ⟨c, g⟩
      simp only [Tops, Thick, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        Finset.mem_singleton, true_and, Prod.inv_mk, inv_one, Prod.mk_mul_mk, one_mul,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, hc_mem, _⟩
        exact ⟨u_C⁻¹ * c, hc_mem, mul_inv_cancel_left u_C c, rfl⟩
      · rintro ⟨c₀, hc₀, rfl, rfl⟩
        exact ⟨rfl, by simpa [inv_mul_cancel_left] using hc₀, rfl⟩
    rw [himg]
    refine Finset.card_image_of_injective Θ (fun c₁ c₂ heq ↦ ?_)
    have hmul : u_C * c₁ = u_C * c₂ := congrArg Prod.fst heq
    exact mul_left_cancel hmul
  · rw [if_neg hg1]
    have hempty : (Tops.filter (fun g : C_s × G₀ ↦ (u_C, g₀)⁻¹ * g ∈ Thick)) = ∅ := by
      ext ⟨c, g⟩
      simp only [Tops, Thick, Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨hg_top, hprod⟩
      have hg_eq1 : g = 1 := by
        first
        | exact (by simpa using hg_top : (1 : G₀) = g).symm
        | simpa using hg_top
      have hprod' := Finset.mem_product.mp hprod
      have hprod_eq1 : g₀⁻¹ * g = 1 := by simpa using hprod'.2
      rw [hg_eq1, mul_one, inv_eq_one] at hprod_eq1
      exact hg1 hprod_eq1
    rw [hempty, Finset.card_empty]

/-- Two-scale piecewise-linear decomposition at any `n : ℕ` and group element `σ`:
`max (1 / n - 1 / (if σ ∈ Thick then x else x₁)) 0 = max (1 / n - 1 / x₁) 0 + (if σ ∈ Thick then 1 else 0) * (max (1 / n - 1 / x) 0 - max (1 / n - 1 / x₁) 0)`. -/
lemma two_scale_posPart_split
    {α : Type*} (Thick : Finset α) [DecidablePred (· ∈ Thick)]
    (x x₁ : ℝ) (n : ℕ) (σ : α) :
    max (1 / (n : ℝ) - 1 / (if σ ∈ Thick then x else x₁)) 0 =
      max (1 / (n : ℝ) - 1 / x₁) 0 +
        (if σ ∈ Thick then (1 : ℝ) else 0) *
          (max (1 / (n : ℝ) - 1 / x) 0 - max (1 / (n : ℝ) - 1 / x₁) 0) := by
  by_cases hσ : σ ∈ Thick <;> simp [hσ]

/-- Truncation invariance: if `0 < y` and `⌊y⌋₊ ≤ a`, then summing `w n * max (1 / n - 1 / y) 0`
over `Finset.Icc 1 a` equals summing over `Finset.Icc 1 ⌊y⌋₊`. -/
lemma sum_posPart_Icc_eq_floor
    (w : ℕ → ℝ) {y : ℝ} {a : ℕ} (hy_pos : 0 < y) (hfloor_le : ⌊y⌋₊ ≤ a) :
    (∑ n ∈ Finset.Icc 1 a, w n * max (1 / (n : ℝ) - 1 / y) 0) =
      ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, w n * max (1 / (n : ℝ) - 1 / y) 0 := by
  symm
  refine Finset.sum_subset (fun n hn ↦ ?_) (fun n hn_a hn_not ↦ ?_)
  · rw [Finset.mem_Icc] at hn ⊢
    exact ⟨hn.1, hn.2.trans hfloor_le⟩
  · rw [Finset.mem_Icc] at hn_a hn_not
    have hgt_floor : ⌊y⌋₊ < n := by omega
    have hy_lt_n : y < (n : ℝ) := Nat.lt_of_floor_lt hgt_floor
    have hle0 : 1 / (n : ℝ) - 1 / y ≤ 0 := by
      have hdiv : 1 / (n : ℝ) ≤ 1 / y := by simpa only [one_div] using inv_anti₀ hy_pos hy_lt_n.le
      linarith
    rw [max_eq_right hle0, mul_zero]

/-- **Exact prime-power Frobenius remainder identity (`math/PAPER-working.md` §A4, eq. (12.13) / (A.46))**:
Let `G_s = C_s × G₀`, `Tops = univ ×ˢ {1}` (`#Tops = #C_s`), `Thick = Θ ×ˢ {1}` (`#Thick = #Θ`),
let `w_1 : ℕ → ℝ` be the unrestricted non-split prime-power weight, and let
`w_G0 n := if g₀_of n = 1 then w_1 n else 0` be the `G₀`-trivial Frobenius prime-power weight.
For any normalization `G_eff_real : ℝ`, `0 < x`, `0 < x₁`, and integer `a` with `⌊x⌋₊ ≤ a` and
`⌊x₁⌋₊ ≤ a`, summing the two-scale prime-power kernel over `τ ∈ Tops` and `n ∈ Icc 1 a` and
subtracting the exact logarithmic main terms and constants yields
`a * (#Θ * (R_G0 x - R_G0 x₁) + #C_s * R_1 x₁)`! -/
theorem top_ask_remainder_eq
    {C_s G₀ : Type*} [Group C_s] [Fintype C_s] [DecidableEq C_s]
    [Group G₀] [Fintype G₀] [DecidableEq G₀]
    (Θ : Finset C_s)
    (u_of : ℕ → C_s) (g₀_of : ℕ → G₀)
    (w_1 : ℕ → ℝ) (G_eff_real κ_G0 κ_1 : ℝ)
    {x x₁ : ℝ} {a : ℕ}
    (hx_pos : 0 < x) (hx₁_pos : 0 < x₁)
    (hxa : ⌊x⌋₊ ≤ a) (hx₁a : ⌊x₁⌋₊ ≤ a) :
    let Tops : Finset (C_s × G₀) := (Finset.univ : Finset C_s) ×ˢ ({1} : Finset G₀)
    let Thick : Finset (C_s × G₀) := Θ ×ˢ ({1} : Finset G₀)
    let w_G0 : ℕ → ℝ := fun n ↦ if g₀_of n = 1 then w_1 n else 0
    let R_G0 : ℝ → ℝ := fun y ↦
      (if y ≤ 0 then 0 else ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, w_G0 n * max (1 / (n : ℝ) - 1 / y) 0) -
        Real.log y / G_eff_real - κ_G0
    let R_1 : ℝ → ℝ := fun y ↦
      (if y ≤ 0 then 0 else ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, w_1 n * max (1 / (n : ℝ) - 1 / y) 0) -
        Real.log y - κ_1
    let AskSum : ℝ :=
      ∑ τ ∈ Tops, ∑ n ∈ Finset.Icc 1 a,
        (a : ℝ) * w_1 n *
          max (1 / (n : ℝ) - 1 / (if (u_of n, g₀_of n)⁻¹ * τ ∈ Thick then x else x₁)) 0
    let MainTerm : ℝ :=
      (a : ℝ) *
        ((Θ.card : ℝ) * ((Real.log x - Real.log x₁) / G_eff_real) +
          (Fintype.card C_s : ℝ) * (Real.log x₁ + κ_1))
    AskSum - MainTerm =
      (a : ℝ) * ((Θ.card : ℝ) * (R_G0 x - R_G0 x₁) + (Fintype.card C_s : ℝ) * R_1 x₁) := by
  intro Tops Thick w_G0 R_G0 R_1 AskSum MainTerm
  have hTops_card : Tops.card = Fintype.card C_s := by
    simp [Tops]
  have hsum_τ_each : ∀ n : ℕ,
      (∑ τ ∈ Tops,
        (a : ℝ) * w_1 n *
          max (1 / (n : ℝ) - 1 / (if (u_of n, g₀_of n)⁻¹ * τ ∈ Thick then x else x₁)) 0) =
      (a : ℝ) *
        ((Fintype.card C_s : ℝ) * (w_1 n * max (1 / (n : ℝ) - 1 / x₁) 0) +
          (Θ.card : ℝ) *
            (w_G0 n * max (1 / (n : ℝ) - 1 / x) 0 -
              w_G0 n * max (1 / (n : ℝ) - 1 / x₁) 0)) := by
    intro n
    simp_rw [two_scale_posPart_split Thick x x₁ n, mul_add]
    rw [Finset.sum_add_distrib]
    have hconst_term :
        (∑ _τ ∈ Tops, (a : ℝ) * w_1 n * max (1 / (n : ℝ) - 1 / x₁) 0) =
          (a : ℝ) * ((Fintype.card C_s : ℝ) * (w_1 n * max (1 / (n : ℝ) - 1 / x₁) 0)) := by
      rw [Finset.sum_const, hTops_card, nsmul_eq_mul]
      ring
    have hthick_count :
        (∑ τ ∈ Tops,
          (a : ℝ) * w_1 n *
            ((if (u_of n, g₀_of n)⁻¹ * τ ∈ Thick then (1 : ℝ) else 0) *
              (max (1 / (n : ℝ) - 1 / x) 0 - max (1 / (n : ℝ) - 1 / x₁) 0))) =
        (a : ℝ) * ((Θ.card : ℝ) *
          (w_G0 n * max (1 / (n : ℝ) - 1 / x) 0 -
            w_G0 n * max (1 / (n : ℝ) - 1 / x₁) 0)) := by
      have hind_nat :
          (∑ τ ∈ Tops, (if (u_of n, g₀_of n)⁻¹ * τ ∈ Thick then (1 : ℝ) else 0)) =
            (((Tops.filter (fun τ ↦ (u_of n, g₀_of n)⁻¹ * τ ∈ Thick)).card : ℕ) : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl (fun τ _ ↦ ?_)
        split_ifs <;> simp
      have hcard_hit := card_tops_hitting_thick Θ (u_of n) (g₀_of n)
      have hpull :
          (∑ τ ∈ Tops,
            (a : ℝ) * w_1 n *
              ((if (u_of n, g₀_of n)⁻¹ * τ ∈ Thick then (1 : ℝ) else 0) *
                (max (1 / (n : ℝ) - 1 / x) 0 - max (1 / (n : ℝ) - 1 / x₁) 0))) =
          ((a : ℝ) * w_1 n *
            (max (1 / (n : ℝ) - 1 / x) 0 - max (1 / (n : ℝ) - 1 / x₁) 0)) *
          ∑ τ ∈ Tops, (if (u_of n, g₀_of n)⁻¹ * τ ∈ Thick then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun τ _ ↦ by ring)
      rw [hpull, hind_nat, hcard_hit]
      unfold w_G0
      by_cases hg1 : g₀_of n = 1 <;> simp [hg1] <;> ring
    rw [hconst_term, hthick_count, ← mul_add]
  have hAsk_eq :
      AskSum =
        (a : ℝ) *
          ((Fintype.card C_s : ℝ) *
              (∑ n ∈ Finset.Icc 1 ⌊x₁⌋₊, w_1 n * max (1 / (n : ℝ) - 1 / x₁) 0) +
            (Θ.card : ℝ) *
              ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, w_G0 n * max (1 / (n : ℝ) - 1 / x) 0) -
                (∑ n ∈ Finset.Icc 1 ⌊x₁⌋₊, w_G0 n * max (1 / (n : ℝ) - 1 / x₁) 0))) := by
    unfold AskSum
    rw [Finset.sum_comm, Finset.sum_congr rfl (fun n _ ↦ hsum_τ_each n), ← Finset.mul_sum,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
      sum_posPart_Icc_eq_floor w_1 hx₁_pos hx₁a,
      sum_posPart_Icc_eq_floor w_G0 hx_pos hxa,
      sum_posPart_Icc_eq_floor w_G0 hx₁_pos hx₁a]
  rw [hAsk_eq]
  unfold MainTerm R_G0 R_1
  simp only [if_neg (not_le.mpr hx_pos), if_neg (not_le.mpr hx₁_pos)]
  ring

end RealQuadraticHecke.Endgame
