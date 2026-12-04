import K.Host.RelFrameFamily

noncomputable section
open NumberField Finset ComplexConjugate IntermediateField

namespace RealQuadraticHecke.KFixedField

variable {P : KParams} (X : KFixedField P)
variable {S c : ℕ} {aux : Finset ℕ} [NeZero (∏ q ∈ aux, q)]
variable (hA : P.AuxAdmissible aux)

local notation "AA" => ∏ q ∈ aux, q
local notation "nA" => P.nNew S c AA
local notation "H" => X.host (S := S) (c := c) hA

variable {p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- Divisors of rational integers prime to the coefficient prime have norm one. -/
lemma norm_of_dvd_nat {m : ℕ} (hm : ¬ p ∣ m) (φ : (H).E →+* ℂ_[p])
    (b : 𝓞 (H).E) (hb : b ∣ (m : 𝓞 (H).E)) : ‖φ (b : (H).E)‖ = 1 := by
  obtain ⟨v,hv⟩ := hb
  let ψ : 𝓞 (H).E →+* ℂ_[p] := φ.comp (algebraMap _ _)
  have h1 : ‖ψ (m : 𝓞 (H).E)‖ = 1 := by
    rw [map_natCast]; exact ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hm).norm_natCast_eq_one _
  rw [hv,map_mul,norm_mul] at h1
  exact le_antisymm (norm_ringOfIntegers_le φ b) (by
    have hb' := norm_ringOfIntegers_le φ b
    have hv' := norm_ringOfIntegers_le φ v
    change ‖ψ b‖ ≤ 1 at hb'
    change ‖ψ v‖ ≤ 1 at hv'
    change 1 ≤ ‖ψ b‖
    calc
      1 = ‖ψ b‖ * ‖ψ v‖ := h1.symm
      _ ≤ ‖ψ b‖ * 1 := mul_le_mul_of_nonneg_left hv' (norm_nonneg _)
      _ = _ := mul_one _)

lemma reserve_one (F : Host.FixedRelativeFrames P.d X.L X.K_le X.γ₀ X.M₀)
    (a z : ℕ) (h : ∀ τ : (H).Φ,
      (H).cNInE ∉ (placeOfEmb (weightEmbedding (ιₚ : ℂ →+* ℂ_[p]) τ)).1 ∨
      ‖weightEmbedding (ιₚ : ℂ →+* ℂ_[p]) τ ((H).γ : (H).E)‖ = 1) :
    X.ReserveProperty (S := S) (c := c) hA F p a z := by
  obtain ⟨i,hi⟩ := F.one_mem
  let j : Fin nA := ⟨0,NeZero.pos nA⟩
  left
  refine ⟨i,j,fun τ ↦ ?_⟩
  have hx : X.fixedVector hA (F.u i) * X.newRoot hA ^ j.val = (1 : (H).E) := by
    rw [hi]
    let f : X.L →+* (H).E := (inclusion (X.L_le nA)).toRingHom
    change f 1 * X.newRoot hA ^ 0 = 1
    rw [map_one,pow_zero,mul_one]
  rw [hx,(H).norm_iota_periodFactor_mul]
  rcases h τ with hn | hn
  · simp [hn]
  · split_ifs
    · rw [mul_one]; exact hn
    · rw [map_one,norm_one]

lemma reserve_one_outside (F : Host.FixedRelativeFrames P.d X.L X.K_le X.γ₀ X.M₀)
    (a z : ℕ) (hp : ¬p ∣ nA * X.M₀) :
    X.ReserveProperty (S := S) (c := c) hA F p a z := by
  apply X.reserve_one hA F a z
  intro τ
  right
  exact X.norm_of_dvd_nat hA hp _ _ X.γE_dvd

lemma norm_unit_int (φ : (H).E →+* ℂ_[p]) (b : 𝓞 (H).E) (hb : IsUnit b) :
    ‖φ (b : (H).E)‖ = 1 :=
  (H).norm_eq_one_of_notMem φ (fun hm ↦ (placeOfEmb φ).isPrime.ne_top
    (Ideal.eq_top_of_isUnit_mem _ hm hb))

lemma γ₀E_dvd : (X.γ₀E (n := nA) : 𝓞 (H).E) ∣ (X.M₀ : 𝓞 (H).E) := by
  have h := map_dvd (Host.intIncl (X.L_le nA)) X.γ₀_dvd_M₀
  rwa [map_natCast] at h

set_option maxHeartbeats 12000000 in
lemma reserve_old (F : Host.FixedRelativeFrames P.d X.L X.K_le X.γ₀ X.M₀)
    (a z : ℕ) (hp : p ∣ X.M₀) (hn : ¬p ∣ nA)
    (hc : (H).cNInE ∈ (placeOfEmb (weightEmbedding (ιₚ : ℂ →+* ℂ_[p]) (1 : (H).Φ))).1) :
    X.ReserveProperty (S := S) (c := c) hA F p a z := by
  obtain ⟨i,hi⟩ := F.reserve_mem
  let j : Fin nA := ⟨0,NeZero.pos nA⟩
  left
  refine ⟨i,j,fun τ ↦ ?_⟩
  let φ := weightEmbedding (ιₚ : ℂ →+* ℂ_[p]) τ
  let w := placeOfEmb φ
  have hct : (H).cNInE ∈ w.1 := ((H).cNInE_mem_placeOfEmb_iff ιₚ τ).2 hc
  have hpw : (p : 𝓞 (H).E) ∈ w.1 := natCast_mem_placeOfEmb φ
  obtain ⟨b, _, _, _, hres⟩ := X.host_selector_spec (S := S) (c := c) hA
  obtain ⟨y, hy⟩ := hres p Fact.out ((X.M₀_prime p Fact.out hp).trans P.Npr_dvd_N₀)
  have hy' := congrArg (algebraMap (𝓞 (QuadField P.d)) (𝓞 (H).E)) hy
  rw [map_sub, map_mul, map_natCast] at hy'
  change (H).cNInE - _ = _ at hy'
  rw [← X.oldSelector_eq hA] at hy'
  have hdiff : (H).cNInE - X.oldSelector hA ∈ w.1 := by
    rw [hy']; exact w.1.mul_mem_right _ hpw
  have hOld : X.oldSelector hA ∈ w.1 := by
    simpa using w.1.sub_mem hct hdiff
  have hB : 1 - X.oldSelector hA ∉ w.1 := by
    intro h
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using w.1.add_mem hOld h))
  have hBnorm := (H).norm_eq_one_of_notMem φ hB
  have hθ := X.norm_of_dvd_nat hA hn φ (X.θE (n := nA)) X.θE_dvd
  let g : 𝓞 (H).E := X.γ₀E (n := nA)
  have hg : (g : (H).E) ≠ 0 := by
    have hd : g ∣ (X.M₀ : 𝓞 (H).E) := X.γ₀E_dvd (S := S) (c := c) hA
    obtain ⟨u,hu⟩ := hd
    intro h
    have h' : g = 0 := by exact_mod_cast h
    rw [h', zero_mul] at hu
    exact X.M₀_pos.ne' (Nat.cast_eq_zero.mp hu)
  have hvec : X.fixedVector hA (F.u i) * X.newRoot hA ^ j.val =
      ((1 - X.oldSelector hA : 𝓞 (H).E) : (H).E) ^ X.M₀ / (g : (H).E) := by
    rw [hi]
    let f : X.L →+* (H).E := (inclusion (X.L_le nA)).toRingHom
    change f (_ ^ X.M₀ / (X.γ₀ : X.L)) * X.newRoot hA ^ 0 = _
    rw [pow_zero,mul_one,map_div₀,map_pow]
    have hs : f (inclusion X.K_le ((star (QuadField.c₀ P.d) : 𝓞 (QuadField P.d)) : QuadField P.d)) =
        ((1 - X.oldSelector hA : 𝓞 (H).E) : (H).E) := by
      have hstar := congrArg (algebraMap (𝓞 (QuadField P.d)) (𝓞 (H).E)) (QuadField.star_c₀ (d := P.d))
      rw [map_sub,map_one,← X.oldSelector_eq hA] at hstar
      exact congrArg (fun x : 𝓞 (H).E ↦ (x : (H).E)) hstar
    rw [hs]
    rfl
  rw [(H).norm_iota_periodFactor_mul,if_pos hct,hvec]
  let θ : 𝓞 (H).E := X.θE (n := nA)
  change ‖φ ((θ : (H).E) * (g : (H).E) *
    (((1 - X.oldSelector hA : 𝓞 (H).E) : (H).E) ^ X.M₀ / (g : (H).E)))‖ = 1
  rw [show (θ : (H).E) * (g : (H).E) *
      (((1 - X.oldSelector hA : 𝓞 (H).E) : (H).E) ^ X.M₀ / (g : (H).E)) =
      (θ : (H).E) * ((1 - X.oldSelector hA : 𝓞 (H).E) : (H).E) ^ X.M₀ by field_simp]
  change ‖φ (θ : (H).E)‖ = 1 at hθ
  rw [map_mul,norm_mul,map_pow,norm_pow,hθ,hBnorm,one_pow,mul_one]

set_option maxHeartbeats 12000000 in
lemma reserve_new (F : Host.FixedRelativeFrames P.d X.L X.K_le X.γ₀ X.M₀)
    (a z : ℕ) (ha : (H).cN * star (H).cN = a)
    (hp : p ∣ nA) (hn : ¬p ∣ X.M₀)
    (hc : (H).cNInE ∈ (placeOfEmb (weightEmbedding (ιₚ : ℂ →+* ℂ_[p]) (1 : (H).Φ))).1) :
    X.ReserveProperty (S := S) (c := c) hA F p a z := by
  classical
  obtain ⟨i,hi⟩ := F.one_mem
  have hprime : p.Prime := Fact.out
  let l : (nA).primeFactors := ⟨p,Nat.mem_primeFactors.2 ⟨hprime,hp,NeZero.ne nA⟩⟩
  let j : cycloIndex nA := ⟨l,⟨0,(Nat.div_pos (Nat.le_of_dvd (NeZero.pos nA) hp) hprime.pos)⟩,
    ⟨1,hprime.one_lt⟩,⟨0,hprime.pos⟩⟩
  right
  refine ⟨i,j,fun τ ↦ ?_⟩
  let φ := weightEmbedding (ιₚ : ℂ →+* ℂ_[p]) τ
  let w := placeOfEmb φ
  have hct : (H).cNInE ∈ w.1 := ((H).cNInE_mem_placeOfEmb_iff ιₚ τ).2 hc
  have hpw : (p : 𝓞 (H).E) ∈ w.1 := natCast_mem_placeOfEmb φ
  obtain ⟨b,hb,hdiv,_,_⟩ := X.host_selector_spec (S := S) (c := c) hA
  have hab : a = b := Nat.cast_injective (ha.symm.trans hb)
  have hpa : p ∣ a := hab ▸ hdiv p hprime (X.nA_primes (S := S) (c := c) (aux := aux) hprime (dvd_mul_of_dvd_left hp _))
  have haw : (a : 𝓞 (H).E) ∈ w.1 := by
    obtain ⟨v,hv⟩ := hpa
    rw [hv,Nat.cast_mul]; exact w.1.mul_mem_right _ hpw
  let β := X.cycloBetaInt (S := S) (c := c) hA a z
  have hβ : β ∉ w.1 := by
    intro h
    have h' := w.1.sub_mem (w.1.add_mem h hct) (w.1.mul_mem_right (z : 𝓞 (H).E) haw)
    apply w.isPrime.ne_top
    apply (Ideal.eq_top_iff_one _).2
    convert h' using 1
    dsimp [β,cycloBetaInt]
    ring
  have hβnorm := (H).norm_eq_one_of_notMem φ hβ
  let δ := X.cycloDelta (S := S) (c := c) hA
  let ζ := X.newRootInt (S := S) (c := c) hA
  obtain ⟨V,hV,hfac⟩ := Host.exists_framePrimeV (NeZero.ne nA) ζ δ
    (X.newRootInt_primitive hA) (X.cycloDelta_mul_prod hA) l
  have hVnorm := X.norm_of_dvd_nat hA (fun h ↦ (Host.dvd_framePrimeM_iff l l).1 h rfl) φ V hV
  let g : 𝓞 (H).E := X.γ₀E (n := nA)
  let u : 𝓞 (H).E := X.uE (n := nA)
  have hgnorm := X.norm_of_dvd_nat hA hn φ g (X.γ₀E_dvd hA)
  have hunorm := X.norm_unit_int hA φ u X.isUnit_uE
  have hfac' := congrArg (fun x : 𝓞 (H).E ↦ (x : (H).E)) hfac
  push_cast at hfac'
  change (δ : (H).E) * (X.newRoot hA ^ (nA / l.val) - 1) *
    (Host.framePrimeM nA l : (H).E) = (nA : (H).E) * (V : (H).E) at hfac'
  have hn' : (nA : (H).E) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne nA)
  have hvec : ((H).γ : (H).E) * (X.fixedVector hA (F.u i) * X.cycloVector hA a z j) =
      -(u : (H).E) * (g : (H).E) * (β : (H).E) * (V : (H).E) := by
    rw [hi]
    let f : X.L →+* (H).E := (inclusion (X.L_le nA)).toRingHom
    have hf : X.fixedVector (S := S) (c := c) hA 1 = 1 := f.map_one
    rw [hf,one_mul]
    have hγ : (H).γ = u * δ * g := rfl
    rw [hγ]
    push_cast
    simp only [cycloVector,j,l,Fin.val_mk,pow_zero,pow_one,one_ne_zero,if_false,zero_add,one_mul]
    change _ * (X.cycloBeta hA a z * _ / _ * (1 - X.newRoot hA ^ (nA / p))) = _
    rw [← X.cycloBetaInt_coe hA a z]
    change _ * ((β : (H).E) * _ / _ * _) = _
    field_simp [hn']
    linear_combination -(u : (H).E) * (g : (H).E) * (β : (H).E) * hfac'
  rw [(H).norm_iota_periodFactor_mul,if_pos hct,hvec]
  rw [map_mul,map_mul,map_mul,map_neg,norm_mul,norm_mul,norm_mul,norm_neg,hunorm,hgnorm,hβnorm,hVnorm]
  norm_num

lemma reserve_all (F : Host.FixedRelativeFrames P.d X.L X.K_le X.γ₀ X.M₀)
    (a z : ℕ) (ha : (H).cN * star (H).cN = a) :
    X.ReserveProperty (S := S) (c := c) hA F p a z := by
  classical
  by_cases hc : (H).cNInE ∈ (placeOfEmb (weightEmbedding (ιₚ : ℂ →+* ℂ_[p]) (1 : (H).Φ))).1
  · have hcop : (nA).Coprime (P.Npr * P.d) := P.coprime_nNew hA
    have hsep (hp : p ∣ nA) (hm : p ∣ X.M₀) : False := by
      have hd := Nat.dvd_gcd hp ((X.M₀_prime p Fact.out hm).trans (dvd_mul_right P.Npr P.d))
      rw [hcop] at hd
      exact (Fact.out : p.Prime).not_dvd_one hd
    by_cases hp : p ∣ nA
    · exact X.reserve_new hA F a z ha hp (hsep hp) hc
    · by_cases hm : p ∣ X.M₀
      · exact X.reserve_old hA F a z hm hp hc
      · exact X.reserve_one_outside hA F a z (fun h ↦ ((Fact.out : p.Prime).dvd_mul.1 h).elim hp hm)
  · apply X.reserve_one hA F a z
    intro τ
    exact Or.inl (fun h ↦ hc (((H).cNInE_mem_placeOfEmb_iff ιₚ τ).1 h))

/-- The varying-host construction is unconditional once the fixed relative
frames and their compatible numerical constants have been supplied. -/
theorem hostFamily_of_relativeFrames (F : Host.FixedRelativeFrames P.d X.L X.K_le X.γ₀ X.M₀)
    (hQ : F.Q = P.Qfr) (hC : F.constant P.N₀ ≤ P.Cfr) : P.HostFamily := by
  apply X.hostFamily_of_fixed F hQ hC
  intro S c aux hA
  letI : NeZero (∏ q ∈ aux, q) := ⟨(hA.prod_pos P).ne'⟩
  intro p _ _ a z e ha he
  exact X.reserve_all (S := S) (c := c) hA F a z ha

end RealQuadraticHecke.KFixedField
