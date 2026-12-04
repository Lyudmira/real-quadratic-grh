import New.Selmer.RowBalanced
import K.Selmer.RelValueFamilies

/-!
# Rows are balanced (port of the datum part of compact `New/Selmer/RowBalanced.lean`)

The generic lemmas of the compact file (`isTameType_of_roots`, `relLength_obeyingCocycles_le`) are
used by import; the lattice lemmas are those of the host (`IsLatticeIn.exists_algHomK`, ...).
-/

namespace RealQuadraticHecke

open Lift Polynomial Multiset minpoly Pi Filter Function
variable {P : KParams} {D : KData P} {ℓ} [ThePrime ℓ] {O : CoeffRing ℓ} {n} [Fintype n]

variable [PadicIso ℓ] {τ} {u : AbsGal D →* Matrix n n O}

lemma IsColumn.eq_one_of_mem_inertiaAbove {t S R} (h : IsColumn (n := n) D t τ S R) :
  ∀ g ∈ inertiaAbove (placesDividing _ ℓ ∪ placesAboveG D ∪ S)ᶜ, R g = 1 := by grind [IsColumn,
  IsGoodAt, IsPlaceOver.valuation_natCast_eq_one_iff, placesDividing, inertiaAbove]

/-- Let u be a lattice in a column R ∈ 𝓡, and w ∣ ℓ. At w, u has jumps τ and is potentially
crystalline, crystalline unless w ∣ g; if w ∣ g, inertial s is killed by each Q vanishing,
for every R' ∈ 𝓡, at the roots of some polynomial killing s on R'. -/
lemma inClass_of_isLatticeIn {R t S} w {𝓡 : _ → Prop} (h : IsColumn D t τ S R) (m : 𝓡 R) :
  let v := matrixLattice (u.comp (decompGroup _ (placeOver w.1)).subtype)
  let J g := τ (complexEmbOf ((localChart ℓ _ w).e.comp (algebraMap ..)) g)
  IsLatticeIn R u → (∀ g, HasJumps v.ρ (coeffEmb O g) (J g)) ∧ InClass (⨅ _ : ↑w ∈ placesAboveG
    D, ⊥) (fun s Q ↦ w.1 ∈ placesAboveG D ∧ ∀ R, 𝓡 R → ∃ P, PolyKillsAt R (placeOver w.1) s.1 P ∧
    ∀ y, P.IsRoot y → Q.aeval y = 0) (toFinset ∘ J ∘ surjInv coeffEmb_surjective) v := by
  let ⟨⟨_, c⟩, d, z⟩ := h.local_conditions _ (by simp) w.1.isPlaceOver_placeOver
  intro v J ⟨P, hP⟩
  let L := P.toLin.toLinearEquiv
  let F := L.1.restrictScalars _ ∘ₗ O.1.val.toLinearMap.compLeft n
  have hf g x : F (v.ρ g x) = decompRep R _ g (F x) := congr(L $(funext
    (O.1.val.1.map_mulVec _ x))).trans (hP g ▸ by simp [L, F, mul_assoc]; rfl)
  suffices _ from ⟨this,
    .of_jointly_injective le_sup_left (by by_cases ↑w ∈ placesAboveG D <;> simp [*, (z _).2]) _
    (fun _ ↦ .of_forall hf) ?I, by simp [← count_ne_zero, ← this .., surjInv_eq], fun s Q k hs ↦
    (k.2 R m).rec fun _ ⟨a, _⟩ ↦ .of_jointly_injective hs _ (by tauto) ?I le_top (fun _ ↦ ⟨c,
    map_eq_zero_of_roots (eval₂RingHom' _ _ (commute_coefEnd_linearFrob c hs))
    ((((mapClusterPt_one_atTop_pow _).frequently (mem_comap'.1 c.eventually_linearFrob_eq_one)).mono
    (by simpa [← linearFrob_pow c hs ·] using · (map_pow ..) (hs.pow _))).forall_exists_of_atTop 1)
    (a.2 hs).2 (by simpa [eval_map])⟩) rfl fun () _ _ ↦ L.map_smul ..⟩
  any_goals intro g _; rw [coeffEmb, ← jump_baseChange ⟨F.1, fun _ _ ↦ L.map_smul
    ..⟩ (basisFun ..) ((basisFun ..).map L) (fun _ ↦ congr(L $(by ext; simp [apply_ite])))
    (.of_forall hf), ← @d _ _ g]
  all_goals simp [F, v, J, funext_iff]; tauto

open DistribSMul LinearMap NeZero Submodule crysCocycles Ideal.Quotient Matrix.Module

open Finset Fintype IsLocalRing Matrix
variable {P : _} {D : KData P} {ℓ : _} [ThePrime ℓ] [PadicIso ℓ] {n : Type} [Fintype n]

/-- For a row R of rank n, a chosen place w off ℓ and all large O, some lattice u is balanced
(`IsBalanced`) for Z_f above ℓ, and β plus v(det(u(σ) − 1)) for σ = σ_w, σ_w^{−c}
(σ_w a tame generator at w) has
normalised length ≤ 10fn·cr_ℓ. -/
lemma IsRow.eventually_isBalanced {t J R w} (r : IsRow D t J R) (hG : D.IsChosen w) (hℓ :
  w ∈ placesAboveG D \ placesDividing _ ℓ) M (h := (Finset.finite_toSet _).subset
  (placesDividing_union_subset_badPlaces D ℓ)) : ∀ᶠ O : CoeffRing ℓ in .atTop, ∃ u :
  _ →* Matrix n n O, ∃ γ β, IsLatticeIn R u ∧ O.normLength (β + ∑ b, IsDiscreteValuationRing.addVal
  _ (u (idOrConjInv b w.isPlaceOver_placeOver.tameGenerator) - 1).det)
  ≤ 10 * D.f * Fintype.card n * crudeUnit ℓ D ∧ IsBalanced ℓ h.toFinset u (crysRels u) γ β M := by
  filter_upwards [r.span_and_scalar, eventually_exists_isLatticeIn r.continuous] with O hs ⟨u, hu⟩
  obtain ⟨⟨hs, g, l, α, c, hg⟩, ⟨Φ, I, f, d⟩, ⟨i⟩, S, ⟨⟨a, b⟩⟩, h2, g₀, o, y, q, hy⟩ := hs u hu,
    hu.exists_algHomK, card_pos_iff.1 r.2.1.1, Set.union_sdiff_left ▸ h.sdiff, r.2,
    sum_mono r.card_neg_le, r.5
  cases by simpa [q] using congr($(hu.choose_spec g₀) i i)
  replace q : u _ = u _ .. • 1 := I (by simpa [f])
  have Y j h := (O.isUnit_iff_norm_eq_one (_ ^ j - 1)).2 (by simpa using hy 0 j h)
  choose! γ m Z F G H using (r.inertia_above_g · · (FinPlace.isPlaceOver_placeOver _))
  simp_rw [← f, ← map_one Φ, ← map_sub, d, ← S.mem_toFinset] at *
  choose L K using (inClass_of_isLatticeIn · r.1 r hu)
  have C {g y} (e : u g = y • 1) : IsUnit y ∧ u (conjGal g)⁻¹ = (cycInv ℓ _ O g⁻¹ ^ (t - 1) * y) •
    1 := ⟨by simpa [e, Nat.ne_of_gt a] using isUnits_det_units (u.toHomUnits g), (by exact fun _ _ ↦
    ext_iff_trace_mul_left.2 ∘ DFunLike.ext_iff.1 : (traceLinearMap .. ∘ₗ mulRight O ·).Injective)
    (ext_on_range hs fun k ↦ by ext; simp [cycInv,
    e, by simpa [↓← hu.trace_eqK] using
    And.intro (r.trace_conj (conjGal k * g⁻¹)) (r.trace_conj (conjGal k))]; ring)⟩
  refine ⟨u, _, _, hu, ?_, (isOpen_discrete · |>.preimage ((hu.continuousK r.continuous).matrix_map
    continuous_quot_mk)), fun _ ↦ hu.eq_oneK ∘ r.eq_one_of_mem_inertiaAbove _ ∘ by simp, hs,
    ⟨by simpa, _, ⟨by simp [C q, cycInv, cycChar_eq_one_of_mem_inertiaAbove (o.imp fun _ ↦
    .imp_left (·.2))], q⟩, by simpa [sq, mul_self_sub_one] using Y 2⟩, orderOf_le_card.trans_lt' (by
    simpa using (Y _ ⟨((C q).1.map (residue O)).isOfFinOrder.orderOf_pos, ·⟩ |>.map (residue O))),
    fun x b ↦ Quotient.induction_on_pi b fun b ↦ by simpa [obeying_crysRels, entrywise] using! (fun
    v _ ↦ comp_mem_obeying (Z := ZfAt _ u) _ (crysCocycles.coboundary_mem b)), _, _, _,
    ⟨hg, (C hg).2⟩, fun x hx ↦ by
    grw [iInf_le _ ⟨_, FinPlace.isPlaceOver_placeOver _⟩,
      (by simp [← Finset.coe_inj] : h.toFinset = (placesDividing _
      ℓ).toFinset ∪ S.toFinset), sum_union (by simp [Finset.disjoint_right]), ← sum_set_coe]
    refine .trans (add_le_add_three (sum_le_sum fun v _ ↦ .trans (length_mono (by
     rintro _ ⟨_, h, ⟨⟩⟩; simp [mem_selmerModule_iff, obeying_crysRels] at h; tauto))
      (length_obeying_relationsOn_le (crysCocycles.fg (K _).isPotCrys) i)) (sum_le_sum fun v
      c ↦ have p := v.isPlaceOver_placeOver.valuation_natCast_eq_one_iff.2 (S.mem_toFinset.1 c).2
      length_localCocycles_le (nsmul_quot_eq_zero hx) v.isPlaceOver_placeOver (hu.eq_oneK ∘ G v c ·)
        (((r.local_conditions v (·.1) v.isPlaceOver_placeOver).1.1
        p).mono fun _ ↦ (hu.eq_oneK ∘ ·)) (γ v) (by simp [*])) le_rfl) ?_
    simp_rw [← sum_mul, finrank_crysCocycles_eq_add_neg_jumps (localChart ..).inducesPlace.2
      (K _).isPotCrys (L _), ← Nat.cast_sum, sum_add_distrib]
    simp [NumberField.Embeddings.card, finrank_eq_two_mul_card_infinitePlace, ← two_mul, mul_assoc,
      star_involutive.bijective.sum_comp (J · |>.countP (· < 0))] at h2
    grw [sum_complexEmbOf_le, h2, length_ker_le_addVal_det, ← add_assoc, add_assoc]
    gcongr; simp [Finset.disjoint_right]; ring; rfl⟩
  simp [-univ_bool, ← Z w hℓ hG]
  grw [H w hℓ, sum_le_sum (by exact (H · · true)), sum_const, card_le_of_subset_placesAboveG,
    ellVal_le_ellVal, ellVal_le_crudeUnit D ℓ l ⟨mul_pos a (t - 1).succ_pos,
    mul_le_mul' b (D.t_odd.rec (by omega))⟩] <;> simp [← add_mul, cycInv, c, ← mul_assoc, pow_succ',
    ← one_sub_mul, pow_mul, norm_sub_rev, (O.isUnit_iff_norm_eq_one _).1 (C hg).1]
  gcongr; norm_cast; nlinarith [D.f.pos_of_neZero]
