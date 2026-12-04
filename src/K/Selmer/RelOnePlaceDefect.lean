import New.Selmer.OnePlaceDefect
import K.Selmer.RelThickSpacing

/-!
# Crystalline defect at one place above `ℓ` (port of compact `New/Selmer/OnePlaceDefect.lean`)

Compact reads the field-fixing hypotheses of `crystalline_defect_le` off the cyclotomic generators of
its host (`fixes_emb_of_fixes_rootsOfUnity`). For the relative host (readable §5.8, §7.4–7.5):
* at the chosen primes `g_i` the host splits completely, and every local embedding is fixed by the
  whole local Galois group (`fixes_emb_of_splitsAt`);
* outside the ramification support `N₀ d A` absolute inertia fixes the embedded host
  (`fixes_emb_of_mem_inertiaGroup`); the ramified branch is `ℓ ∣ N₁ d` (compact: `ℓ ∣ N₁ d`, the
  cyclotomic conductor), and all such `ℓ` are below `k t` (`KData.le_kt_of_dvd_N₁_mul_d`: the fixed
  primes, and the auxiliary primes `q_i ≤ 2x⁴`; readable §7.5);
* the CM sign is constant on thick places of a local orbit at `ℓ ∣ N₁ d`
  (`cmSign_eq_of_thick_of_dvd`): at `ℓ ∣ N₁` by the half selector (`cmSign_eq_of_dvd`); at `ℓ = d` by
  readable (7.15): the ratio of two thick places has trivial `G₀`-component, so its automorphism fixes
  `ζ_{N_pr}` (`KHost.galEquiv_snd`); opposite signs would give `d^n ≡ −1 mod N_pr`
  (`KParams.not_Npr_dvd_d_pow_add_one`, from `d ≡ N₀/2 − 1 mod N₀`);
* the short-return horizon is `H_arc` (compact `27 s`), with `2 log_ℓ(h₂³) ≤ H_arc`.
-/

noncomputable section

open Lift CoeffRing Module Nat Classical NeZero NumberField Finset

namespace RealQuadraticHecke

/-! ### `d^n ≢ −1 mod N_pr` (readable (7.15)) -/

lemma KParams.odd_geom_sum {x : ℤ} (hx : Odd x) (n : ℕ) :
    Odd (∑ i ∈ Finset.range n, x ^ i) ↔ Odd n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Int.odd_add, Nat.odd_add_one, ← ih]
    have : ¬Even (x ^ n) := Int.not_even_iff_odd.2 (hx.pow)
    tauto

/-- No power of `d` is `−1` modulo `N_pr` (readable (7.15): `d ≡ N₀/2 − 1 mod N₀`, so
`d^j ≢ −1 mod N₀`; the obstruction is `2`-adic, and `v₂(N_pr) = v₂(N₀)`). -/
lemma KParams.not_Npr_dvd_d_pow_add_one (P : KParams) (n : ℕ) : ¬P.Npr ∣ P.d ^ n + 1 := by
  intro h
  have hd8 := P.d_mod_eight
  have h4 : 4 ∣ P.Npr := (by norm_num : 4 ∣ 5040).trans P.dvd_5040
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | hn
  · have h1 : (P.d ^ (k + k) + 1) % 4 = 2 := by
      rw [← two_mul, pow_mul, Nat.add_mod, Nat.pow_mod]
      have : P.d ^ 2 % 4 = 1 := by
        have : P.d % 4 = 3 := by omega
        rw [Nat.pow_mod, this]
      rw [this, one_pow]; norm_num
    have := h4.trans h
    omega
  · obtain ⟨w, hw⟩ := P.d_congr.1
    have hwodd : Odd w := by
      rcases Nat.even_or_odd w with ⟨w', rfl⟩ | h
      · exact absurd ⟨w', by rw [show w' + w' = 2 * w' by ring, mul_left_comm] at hw; omega⟩
          P.d_congr.2
      · exact h
    obtain ⟨k, hk⟩ := h
    set S : ℤ := ∑ i ∈ Finset.range n, (-(P.d : ℤ)) ^ i with hSdef
    have hS : (P.d : ℤ) ^ n + 1 = ((P.d : ℤ) + 1) * S := by
      have := geom_sum_mul (-(P.d : ℤ)) n
      rw [Odd.neg_pow hn] at this
      linear_combination this
    have hdodd : Odd (P.d : ℤ) := by
      have : Odd P.d := Nat.odd_iff.2 (by omega)
      exact_mod_cast this
    have hSodd : Odd S := (KParams.odd_geom_sum hdodd.neg n).2 hn
    have hN0 : (P.N₀ : ℤ) = P.Npr * P.q * P.rt := by exact_mod_cast P.N₀_eq
    have hw' : 2 * ((P.d : ℤ) + 1) = P.Npr * (P.q * P.rt * w) := by
      have : ((2 * (P.d + 1) : ℕ) : ℤ) = ((P.N₀ * w : ℕ) : ℤ) := by rw [hw]
      push_cast at this
      rw [this, hN0]; ring
    have hk' : (P.d : ℤ) ^ n + 1 = P.Npr * k := by exact_mod_cast hk
    have hNpr : (P.Npr : ℤ) ≠ 0 := by exact_mod_cast P.Npr_pos.ne'
    have key : (P.Npr : ℤ) * (2 * k) = P.Npr * (P.q * P.rt * w * S) := by
      have e2 : (2 : ℤ) * ((P.d : ℤ) ^ n + 1) = 2 * (((P.d : ℤ) + 1) * S) := by rw [hS]
      rw [hk'] at e2
      linear_combination e2 + S * hw'
    have key' := mul_left_cancel₀ hNpr key
    have hodd : Odd ((P.q : ℤ) * P.rt * w * S) := by
      have hq : Odd (P.q : ℤ) := by exact_mod_cast P.q_odd
      have hr : Odd (P.rt : ℤ) := by exact_mod_cast P.rt_odd
      have hw2 : Odd (w : ℤ) := by exact_mod_cast hwodd
      exact ((hq.mul hr).mul hw2).mul hSodd
    rw [← key'] at hodd
    exact (Int.not_even_iff_odd.2 hodd) ⟨k, by ring⟩

variable {P : KParams} {D : KData P}

/-! ### The ramified primes are small -/

/-- Every prime of the ramification support `N₁ d` is at most `k t` (readable §7.5: the fixed primes
eventually, and the auxiliary primes `q_i ≤ 2x⁴`, while `k t ≍ x^{10}`). -/
lemma KData.le_kt_of_dvd_N₁_mul_d {ℓ : ℕ} (hℓ : ℓ.Prime) (h : ℓ ∣ D.N₁ * P.d) : ℓ ≤ D.k * D.t := by
  have hc : (P.c : ℝ) ≤ D.k * D.t := D.le_of_hasLogBound
  have hA : 2 * Real.exp (4 * D.logX) ≤ (D.k * D.t : ℝ) := D.le_of_hasLogBound
  have hc' := P.c_ge
  rcases (Nat.Prime.dvd_mul hℓ).1 h with h | h
  · rcases (Nat.Prime.dvd_mul hℓ).1 (dvd_N₀_mul_A_of_dvd_N₁ hℓ h) with h | h
    · have h1 : (ℓ : ℝ) ≤ P.N₀ := by exact_mod_cast Nat.le_of_dvd P.N₀_pos h
      exact_mod_cast (h1.trans hc'.2.2.1).trans hc
    · obtain ⟨q, hq, hlq⟩ := (Prime.dvd_finset_prod_iff hℓ.prime _).1 h
      have := (Nat.prime_dvd_prime_iff_eq hℓ (D.aux_prime q hq)).1 hlq
      subst this
      have h1 := (D.aux_mem _ hq).2
      exact_mod_cast h1.trans hA
  · have h1 : (ℓ : ℝ) ≤ P.d := by exact_mod_cast Nat.le_of_dvd P.d_prime.pos h
    exact_mod_cast (h1.trans hc'.2.2.2.1).trans hc

lemma KData.N₀_dvd_N₁ : P.N₀ ∣ D.N₁ := by
  have hS := D.one_le_S
  have hc := D.one_le_cr
  obtain ⟨S', hS'⟩ : ∃ S', D.S = S' + 1 := ⟨D.S - 1, by omega⟩
  obtain ⟨c', hc'⟩ : ∃ c', D.cr = c' + 1 := ⟨D.cr - 1, by omega⟩
  refine ⟨P.q ^ S' * P.rt ^ c' * D.A, ?_⟩
  simp only [KData.N₁, KParams.Ns, Host.towerModulus, P.N₀_eq, hS', hc', pow_succ]
  ring

lemma KData.primorial_seven_dvd : primorial 7 ∣ D.N₁ * P.d :=
  ((by decide : primorial 7 ∣ 18480).trans (P.dvd_N₀.trans D.N₀_dvd_N₁)).mul_right _
/-! ### The CM sign on thick places of a local orbit at a ramified prime -/

section Sign

variable {ℓ : ℕ} [hp : Fact ℓ.Prime] [PadicIso ℓ] {e : D.E →+* PadicAlgCl ℓ} {g g' : Gp ℓ}

/-- **The CM sign at a prime prime to `N_pr` without returns `ℓ^n ≡ −1 mod N_pr`** (readable (7.15),
the case `ℓ = d`): two thick places of a local orbit have the same CM sign. Their ratio has trivial
`G₀`-component, so its automorphism fixes `ξ = ζ^{N/N_pr}` (`KHost.galEquiv_snd`); with opposite
signs `σ(ξ) σ'(ξ) = 1`, so `g'g⁻¹` inverts `e(ξ)`, while it raises it to a power `ℓ^n`. -/
lemma cmSign_eq_of_thick_of_not_dvd (hℓ : ¬ℓ ∣ P.Npr) (hpow : ∀ n : ℕ, ¬P.Npr ∣ ℓ ^ n + 1)
    (t : D.placeEquiv (.mk (complexEmbOf e g)) ∈ D.thickΓ)
    (t' : D.placeEquiv (.mk (complexEmbOf e g')) ∈ D.thickΓ) :
    cmSign (complexEmbOf e g) = cmSign (complexEmbOf e g') := by
  by_contra hne
  set σ := complexEmbOf e g
  set σ' := complexEmbOf e g'
  set v := InfinitePlace.mk σ
  set v' := InfinitePlace.mk σ'
  set y := v'⁻¹ * v
  have hy : v' * y = v := mul_inv_cancel_left _ _
  rw [mem_thickΓ_iff] at t t'
  have hy2 : (D.host.galEquiv (D.host.galOfPlace y)).2 = 1 := by
    change (D.placeEquiv y).2 = 1
    rw [map_mul, map_inv, Prod.snd_mul, Prod.snd_inv, t.2, t'.2, inv_mul_cancel]
  set x : D.E := D.host.ζ ^ (D.N₁ / P.Npr) with hxdef
  have hx : D.host.galOfPlace y x = x := D.host.galEquiv_snd _ hy2
  have hΦ (τ : D.E →+* ℂ) : Φ (InfinitePlace.mk τ) x = τ x ^ ((cmSign τ : ℤˣ) : ℤ) := by
    rw [hxdef, map_pow, (cmSign_spec τ).2, map_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul,
      ← zpow_mul, mul_comm]
  have E1 : Φ v x = Φ v' x := by rw [← hy, CMHost.phi_mul, hx]
  rw [hΦ σ, hΦ σ'] at E1
  have hs : ((cmSign σ' : ℤˣ) : ℤ) = -((cmSign σ : ℤˣ) : ℤ) := by
    rcases cmSign_eq_one_or σ with h | h <;> rcases cmSign_eq_one_or σ' with h' | h' <;>
      simp_all
  rw [hs, zpow_neg] at E1
  have h1 : x ≠ 0 := pow_ne_zero _ (D.host.isPrimitiveRoot_ζ.ne_zero (NeZero.ne _))
  have hσx : σ x ≠ 0 := fun h0 ↦ h1 (σ.injective (h0.trans (map_zero σ).symm))
  have hσ'x : σ' x ≠ 0 := fun h0 ↦ h1 (σ'.injective (h0.trans (map_zero σ').symm))
  have E3 : σ x * σ' x = 1 := by
    rcases Int.units_eq_one_or (cmSign σ) with h | h <;>
      simp only [h, Units.val_one, Units.val_neg, zpow_one, zpow_neg, inv_inv] at E1
    · rw [E1, inv_mul_cancel₀ hσ'x]
    · rw [← E1, mul_inv_cancel₀ hσx]
  -- in `ℚ̄_ℓ`: `g⁻¹ ξ · g'⁻¹ ξ = 1`
  set ξ := e x with hξdef
  have E4 : g⁻¹ ξ * g'⁻¹ ξ = 1 := by
    have := congrArg ιℓ E3
    simpa [σ, σ', complexEmbOf_apply] using this
  have hprim : IsPrimitiveRoot ξ P.Npr := by
    have hdvdN : P.Npr ∣ D.N₁ := KHost.Npr_dvd_Ns
    have hN₁ : D.N₁ ≠ 0 := D.N₁_pos.ne'
    have h2 : IsPrimitiveRoot (D.host.ζ ^ (D.N₁ / P.Npr)) (D.N₁ / (D.N₁ / P.Npr)) :=
      D.host.isPrimitiveRoot_ζ.pow_of_dvd
        (Nat.div_pos (Nat.le_of_dvd D.N₁_pos hdvdN) P.Npr_pos).ne' (Nat.div_dvd_of_dvd hdvdN)
    rw [Nat.div_div_self hdvdN hN₁] at h2
    exact h2.map_of_injective e.injective
  obtain ⟨n, hn⟩ := exists_apply_eq_pow hℓ hprim.pow_eq_one (g' * g⁻¹)
  have E5 : ξ ^ (ℓ ^ n + 1) = 1 := by
    have := congrArg g' E4
    rw [map_mul, map_one, gp_inv_apply_eq] at this
    rw [pow_succ, ← hn, AlgEquiv.mul_apply]
    exact this
  exact hpow n ((hprim.pow_eq_one_iff_dvd _).1 E5)

/-- **The CM sign is constant on thick places of a local orbit at a ramified prime** (compact
`cmSign_eq_of_thick`; readable §7.4): `ℓ ∣ N₁` by the half selector, `ℓ = d` by (7.15). -/
lemma cmSign_eq_of_thick_of_dvd (c : ℓ ∣ D.N₁ * P.d)
    (t : D.placeEquiv (.mk (complexEmbOf e g)) ∈ D.thickΓ)
    (t' : D.placeEquiv (.mk (complexEmbOf e g')) ∈ D.thickΓ) :
    cmSign (complexEmbOf e g) = cmSign (complexEmbOf e g') := by
  rcases (Nat.Prime.dvd_mul hp.out).1 c with c | c
  · exact cmSign_eq_of_dvd c
  · have hd : ℓ = P.d := (Nat.prime_dvd_prime_iff_eq hp.out P.d_prime).1 c
    subst hd
    refine cmSign_eq_of_thick_of_not_dvd (fun h ↦ ?_) P.not_Npr_dvd_d_pow_add_one t t'
    exact P.d_prime.one_lt.ne'
      ((Nat.Coprime.coprime_dvd_left P.Npr_dvd_N₀ P.coprime_N₀_d).symm.eq_one_of_dvd h)

end Sign

/-! ### The one-place defect -/

/-- `2 log_ℓ(h₂³) ≤ H_arc` (compact: `log_ℓ(h₂³) ≤ 12 s`, against the horizon `27 s`). -/
lemma KData.two_mul_log_h₂_le_harc {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : 2 * ℓ.log (D.h₂ ^ 3) ≤ D.harc := by
  have h1 : ℓ.log (D.h₂ ^ 3) ≤ Nat.log 2 (D.h₂ ^ 3) := Nat.log_anti_left (by norm_num) hℓ
  set L := Nat.log 2 (D.h₂ ^ 3)
  have h2 : 2 ^ L ≤ D.h₂ ^ 3 := Nat.pow_log_le_self 2 (pow_ne_zero _ (by
    have := D.k_add_t_add_one_le_h₂; omega))
  have h3 : (L : ℝ) * Real.log 2 ≤ 3 * Real.log D.h₂ := by
    have := Real.log_le_log (by positivity) (by exact_mod_cast h2 : ((2 ^ L : ℕ) : ℝ) ≤
      ((D.h₂ ^ 3 : ℕ) : ℝ))
    push_cast at this
    rwa [Real.log_pow, Real.log_pow] at this
  have h4 : Real.log D.h₂ ≤ 100 * D.logQ + 1 := by
    have : (D.h₂ : ℝ) ≤ Real.exp (100 * D.logQ + 1) := by
      simpa using (HasLogBound.out (D := D) (u := true) (F := (D.h₂ : ℝ)))
    have hpos : (0 : ℝ) < D.h₂ := by
      have := D.k_add_t_add_one_le_h₂; exact_mod_cast (show 0 < D.h₂ by omega)
    calc Real.log D.h₂ ≤ Real.log (Real.exp (100 * D.logQ + 1)) := Real.log_le_log hpos this
      _ = _ := Real.log_exp _
  have hl2 : (0.69 : ℝ) < Real.log 2 := Real.log_two_gt_d9.trans' (by norm_num)
  have hQ := D.logQ_pos
  have hharc := D.harc_mem.1
  have hQ1 : (1 : ℝ) ≤ D.logQ := by
    have := D.scale; have := D.scale_pos; nlinarith [P.c_ge.1]
  have : (2 * L : ℝ) ≤ D.harc := by nlinarith
  have h5 : 2 * L ≤ D.harc := by exact_mod_cast this
  omega

/-- **Local loss at one place above `ℓ`** (compact `block_defect_le_at_place`; readable Fact B.14 for
the relative host): for `O` large, a row of rank `r` with jumps `J`, rank-one strings with a single
jump `c ∈ [0, t)`, and a class `Lift.InClass` with jumps among theirs, crystalline or tame at
`ℓ = g_n`: `Z_f(L^∨(1))` modulo `Lift.cupOrthogonal` has normalised length at most
`[G_ℓ : j(Γ)]·rk L·loss/x`, `x = 1` for the row and `t` for the strings. -/
lemma block_defect_le_at_placeK {ℓ Γ} [hp : ThePrime ℓ] [PadicIso ℓ] [Group Γ] [𝒥 :
    OverGp Γ ℓ] [TopologicalSpace Γ] {e r t J} (hJ : IsRowType D r t J) (hj :
    IsCompletionGroup e 𝒥.toGp) : ∀ᶠ O : CoeffRing ℓ in .atTop, ∀ {L : _ → GalLattice O Γ} {F K U},
    (∃ n, ℓ = D.g n ∧ ∀ s, IsWeilPair (toGp s) 0 → Lift.IsTameType ℓ D.r ((D.r + D.t) * D.r)
      (K s)) ∨ F = ⊤ ∧ K = ⊥ → (∀ g, ∀ a ∈ U g, ∃ i, jump (L i).ρ g a ≠ 0) →
    (∀ i g, HasJumps (L i).ρ (coeffEmb O g) (i.elim (J (complexEmbOf e g)) fun c : Fin t ↦ {↑c})) →
    finrank O (L none) = r → ∀ c, let x := ite (c = none) 1 D.t; InClass F K U (L c) →
      O.normLength (relLength (crysCocycles (L c).tateDual.ρ) (cupOrthogonal (InClass F K U) _)) ≤
      𝒥.toGp.range.index * ↑(finrank O (L c) * (loss D ℓ / x)) := by
  obtain ⟨⟨k, -, he, un, y, A, hy⟩, N, ⟨i, a, m⟩⟩ := exists_kummer_chart Γ,
    fun h : ℓ ∣ D.N₁ * P.d ↦ D.le_kt_of_dvd_N₁_mul_d hp.out h, hJ.low_or_high,
    D.t_odd.pos, D.k_pos, hJ.t_le, (D.nat_le_of_hasLogBound : 3 * D.t ≤ D.h₂), D.h₂.le_mul_self
  filter_upwards [eventually_primitiveRoot (ℓ ^ k.f.val - 1)] with O ⟨ζ, z⟩ L F K U Y B T rfl c x H
  choose r R using @coeffEmb_surjective _ _ O; replace T i g a := R g ▸ T i _ a
  simp [T, Option.exists, Fin.exists_iff] at B
  have W g : let σ := complexEmbOf e (r g)
    let v := (IsInJumpWindow (D.h₂ ^ 2 + 1) · (ite (id (D.placeEquiv (.mk σ) ∈ D.thickΓ)) D.b₁ D.b₂ +
      (i * D.h + D.h₂ - 2 * D.t)) (4 * D.t)); v (-cmSign σ) (U g) ∧
      v (cmSign σ) ((U g).image (-· - 1)) := by
    intro σ; simpa [IsInJumpWindow, ← forall_and] using
      fun u h ↦ by obtain ⟨h, ⟨⟩⟩ := (B g u h).imp_left (m σ u),
      Int.units_eq_one_or (cmSign σ) <;> simp [*, KData.wΦ, KData.w, abs_le] at h ⊢ <;> lia
  obtain ⟨hD, ⟨X⟩, ⟨n, ⟨⟩, Y⟩ | ⟨⟨⟩, ⟨⟩⟩⟩ := H.dual, (by lia : x ≤ D.t ∧ 0 < x), Y
  · haveI : NeZero D.gProd := ⟨D.gProd_pos.ne'⟩
    have G g := (hj.2 g).2 (fixes_emb_of_splitsAt e (D.g_split n) g)
    refine normLength_defect_le hD.isPotCrys ?_ (tame_types_exponent (Γ :=
      ⟨Γ⟩) hj.1 G hD Y (hj.complexEmbOf_eq_iff.2
      (G (_ / 1)) ▸ W ·) (by grw [sub_le, a]; split <;> use D.nat_lt_of_hasLogBound))
    grw [finrank_linearMap_self, loss, ← one_le_padicValNat_of_dvd out, ← le_self_add, X]
    gcongr; rify; use D.le_of_hasLogBound
    clear * -; revert n; simp [KData.gProd]
  let F := (coeffEmb O · ζ)
  have C {g g' k} (this : F g' = F g ^ k) :=
    cycCharMod_eq_iff.1 (cycCharMod_eq_of_isPrimitiveRoot (g := g' * g⁻¹) (.map_of_injective
    (.coe_submonoidClass_iff.2 z) g.injective) (by simpa [coeffEmb, F, ← map_pow]))
  let w z g := ite (ℓ ∣ D.N₁ * P.d) (D.placeEquiv (.mk (complexEmbOf e g)) ∈ D.thickΓ) (F g = z)
  have hA (h : ¬ℓ ∣ D.N₁ * P.d) : ¬ℓ ∣ P.N₀ * P.d * D.A := fun h' ↦
    h (D.dvd_N₁_mul_d_of_dvd hp.out h')
  have u h := un fun g hg ↦ (hj.2 g).2 (fixes_emb_of_mem_inertiaGroup e (hA h) hg)
  have σ h g g' (H : F g = F g' ^ 1) :=
    hj.complexEmbOf_eq_iff.2 (k.chart_isChartOf _ ⟨(fixes_roots_iff_fixesLambda (g * g'⁻¹)).1
    (by simpa using C H), sub_eq_iff_eq_add.2 (u h).1 ▸ by simp [k.theta_E]⟩)
  refine crystalline_defect_le (Γ := ⟨Γ⟩) (D.k * D.t) D.m D.h₂ (finrank O (L c) * D.m / (D.k * x))
    D.nat_le_of_hasLogBound D.nat_le_of_hasLogBound D.nat_le_of_hasLogBound
    D.nat_le_of_hasLogBound D.lt_of_hasLogBound (by grw [sub_le, a]; use D.nat_lt_of_hasLogBound)
    D.nat_le_of_hasLogBound (W · |>.1) (fun g _ h ↦ (W g).2 _
    (filter_subset (jump (L c).tateDual.ρ g · ≠ 0) _ h)) (hD.imp_right (by simp +contextual)) ?_ (by
    simp [loss, finrank_linearMap]; grw [cast_div_le, cast_div_le, ← X]; field
    norm_cast; clear * -
    lia) k ⟨ζ, by erw [card_units, card_flatFq, z.1]⟩ (∃ g,
    D.placeEquiv (.mk (complexEmbOf e g)) ∈ D.thickΓ ∧ F g = ·)
    (cmSign ∘ complexEmbOf e ∘ epsilon ∘ w) hj.1 he (by
    grw [Nat.le_mul_of_pos_right k.e k.f.pos, he, hj.index_eq_card_range, Finite.card_subtype_le]
    simpa [Embeddings.card, finrank_eq_two_mul_card_infinitePlace] using D.nat_le_of_hasLogBound)
    (fun g H ↦ by clear * - R σ H N C; grind [cmSign_eq_of_thick_of_dvd,
      @epsilon_spec _ (w (g ζ)) (by grind)])
    (if h : ℓ ∣ D.N₁ * P.d then .inr ⟨N h, by simp [w, h]⟩ else .inl ⟨u h, le_of_not_ge
      (h ∘ (dvd_trans · D.primorial_seven_dvd) ∘ hp.out.dvd_primorial_iff.2)⟩) ?_
  · have hw0 : ∀ j v, D.h₂ ≤ D.wΦ j v := fun j v ↦ by simp [KData.wΦ, KData.w]
    cases c <;> [left; right] <;> simp [jump_tateDual H.isPotCrys, x,
      le_div_iff_mul_le, *] <;> clear W T H hD C σ u hA
    exact fun g ↦ ⟨by grind [Int.units_natAbs], (hJ.card_low_le _).trans' (by
      gcongr; induction J _ using Multiset.induction <;> simp [Multiset.count_cons,
      Multiset.countP_cons, sub_eq_iff_eq_add, neg_eq_iff_eq_neg]; lia)⟩
    grind
  · -- the short-return hypothesis, with horizon `H_arc`
    rintro hl z₀ a₁ p₁ b₁ q₁ ⟨g, c₁, rfl⟩ ⟨g', c', E⟩ ⟨g₁, v, B⟩
    have hN₁ : D.N₁ ≠ 0 := D.N₁_pos.ne'
    set a₀ := D.N₁.factorization ℓ
    set ξ := e D.host.ζ ^ ℓ ^ a₀ with hξ
    have hord : ξ ^ ordCompl[ℓ] D.N₁ = 1 := by
      rw [hξ, ← pow_mul, Nat.ordProj_mul_ordCompl_eq_self, ← map_pow,
        D.host.isPrimitiveRoot_ζ.pow_eq_one, map_one]
    have hyξ : y ξ = ξ := by
      rw [hξ, ← map_pow]
      exact (hj.2 y).1 A _
    have hyξ' := apply_eq_pow_of_isFrob hy (Nat.not_dvd_ordCompl hp.out hN₁) hord
    have hξ0 : ξ ≠ 0 := pow_ne_zero _ ((D.host.isPrimitiveRoot_ζ.map_of_injective
      e.injective).ne_zero hN₁)
    have X : ξ ^ (ℓ ^ k.f.val - 1) = 1 := by
      have h1 : ξ ^ (ℓ ^ k.f.val - 1) * ξ = 1 * ξ := by
        rw [one_mul, pow_sub_one_mul (pow_ne_zero _ hp.out.ne_zero), ← hyξ', hyξ]
      exact mul_right_cancel₀ hξ0 h1
    have h1 := C B ξ X
    have h2 := C (show F g₁ = F g' ^ ℓ ^ b₁ by rw [B, E, ← pow_mul, ← pow_add]) ξ X
    have hH := D.two_mul_log_h₂_le_harc hp.out.two_le
    simp only [Finset.mem_Icc] at p₁ q₁
    exact not_thick_of_short_arc c₁ v h1 h2 hl (by omega) (by omega) (by omega) c'

end RealQuadraticHecke