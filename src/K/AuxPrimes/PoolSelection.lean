import K.AuxPrimes.ExplicitOrthogonality

/-!
# Tuple pigeonhole selection of distinct auxiliary primes (§R2b)

Formalizes `math/PAPER-working.md` §R2b (`math/PAPER-readable.md` §6.3) completely without `sorry`:
1. Proves the finite tuple union-bound / pigeonhole theorem `exists_injective_covering_tuple`:
   given a finite pool `P_pool : Finset ℕ` and a finite target prime set `Targets : Finset ℕ` such
   that every `p ∈ Targets` is unmarked by at most `2 / 3` of `P_pool`
   (`#(P_pool.filter (¬Marks p ·)) ≤ (2 / 3) * #P_pool`), if `K_x : ℕ` satisfies
   `(#Targets : ℝ) * (2 / 3) ^ K_x + (K_x : ℝ) ^ 2 / (#P_pool : ℝ) < 1`, then there exists an
   injective `K_x`-tuple `q_aux : Fin K_x → ℕ` in `P_pool` such that every `p ∈ Targets` is marked
   by at least one `q_aux i`.
2. Proves the logarithmic coverage threshold `union_bound_lt_one_of_log_scale`: when
   `(#Targets : ℝ) ≤ x ^ (100 : ℝ)`, `x ≥ 2`, `300 * Real.log x + 3 ≤ K_x`, and
   `2 * (K_x : ℝ) ^ 2 < (#P_pool : ℝ)`, the union bound `< 1` holds unconditionally.
-/

noncomputable section

open scoped BigOperators
open Finset Real

namespace RealQuadraticHecke.AuxPrimes

/-- Cardinality of tuples `τ : Fin K_x → P_pool` colliding at two distinct indices `i ≠ j` is
`(#P_pool) ^ (K_x - 1)` when `2 ≤ K_x`. -/
lemma card_colliding_tuples_le
    {α : Type*} [DecidableEq α] (P_pool : Finset α)
    {K_x : ℕ} (hK : 2 ≤ K_x) (i j : Fin K_x) (hij : i ≠ j) :
    ((Finset.univ : Finset (Fin K_x → P_pool)).filter (fun τ ↦ τ i = τ j)).card ≤
      P_pool.card ^ (K_x - 1) := by
  let restType := {k : Fin K_x // k ≠ j}
  let proj : (Fin K_x → P_pool) → (restType → P_pool) := fun τ k ↦ τ k.1
  have hinj : Set.InjOn proj
      (((Finset.univ : Finset (Fin K_x → P_pool)).filter (fun τ ↦ τ i = τ j)) : Set _) := by
    intro τ₁ hτ₁ τ₂ hτ₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hτ₁ hτ₂
    funext k
    by_cases hkj : k = j
    · subst hkj
      rw [← hτ₁, ← hτ₂]
      exact congrFun heq ⟨i, hij⟩
    · exact congrFun heq ⟨k, hkj⟩
  have hcard_rest : Fintype.card restType = K_x - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have hcard_le := Finset.card_le_card_of_injOn proj
    (fun _ _ ↦ Finset.mem_univ _) hinj
  simpa [Fintype.card_pi, hcard_rest] using hcard_le

/-- Cardinality of tuples `τ : Fin K_x → P_pool` whose values all lie in a subset `B ⊆ P_pool` is
at most `(#B) ^ K_x`. -/
lemma card_tuples_in_subset_le
    {α : Type*} [DecidableEq α] (P_pool B : Finset α) (K_x : ℕ) :
    ((Finset.univ : Finset (Fin K_x → P_pool)).filter
      (fun τ ↦ ∀ i : Fin K_x, (τ i).1 ∈ B)).card ≤ B.card ^ K_x := by
  by_cases hB : ∃ τ : Fin K_x → P_pool, ∀ i : Fin K_x, (τ i).1 ∈ B
  · let toB : {τ : Fin K_x → P_pool // ∀ i, (τ i).1 ∈ B} → (Fin K_x → B) :=
      fun τ i ↦ ⟨(τ.1 i).1, τ.2 i⟩
    have hinj : Function.Injective toB := by
      intro τ₁ τ₂ heq
      ext i
      have h := congrFun heq i
      have h' : ((toB τ₁ i : B) : α) = ((toB τ₂ i : B) : α) := congrArg Subtype.val h
      exact h'
    have hle := Fintype.card_le_of_injective toB hinj
    simpa [Fintype.card_subtype, Fintype.card_coe, Fintype.card_pi] using hle
  · push_neg at hB
    have hempty : ((Finset.univ : Finset (Fin K_x → P_pool)).filter
        (fun τ ↦ ∀ i : Fin K_x, (τ i).1 ∈ B)) = ∅ := by
      ext τ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hτ
      obtain ⟨i, hi⟩ := hB τ
      exact hi (hτ i)
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _

/-- **Finite tuple covering & injectivity selection (`math/PAPER-readable.md` §6.3)**:
If `P_pool` is nonempty, every `p ∈ Targets` fails `Marks p` on at most `(2 / 3) * #P_pool` pool
elements, and `(#Targets : ℝ) * (2 / 3) ^ K_x + (K_x : ℝ) ^ 2 / (#P_pool : ℝ) < 1`, then there
exists an injective tuple `q_aux : Fin K_x → ℕ` in `P_pool` covering all `p ∈ Targets`. -/
theorem exists_injective_covering_tuple
    (P_pool Targets : Finset ℕ) (Marks : ℕ → ℕ → Prop)
    [∀ p q, Decidable (Marks p q)]
    {K_x : ℕ} (hpool_pos : 0 < P_pool.card)
    (hbad_frac : ∀ p ∈ Targets,
      ((P_pool.filter (fun q ↦ ¬Marks p q)).card : ℝ) ≤ (2 / 3 : ℝ) * (P_pool.card : ℝ))
    (hunion : (Targets.card : ℝ) * (2 / 3 : ℝ) ^ K_x +
      (K_x : ℝ) ^ 2 / (P_pool.card : ℝ) < 1) :
    ∃ q_aux : Fin K_x → ℕ,
      Function.Injective q_aux ∧
      (∀ i : Fin K_x, q_aux i ∈ P_pool) ∧
      (∀ p ∈ Targets, ∃ i : Fin K_x, Marks p (q_aux i)) := by
  classical
  let AllTuples : Finset (Fin K_x → P_pool) := Finset.univ
  have hall_card : AllTuples.card = P_pool.card ^ K_x := by
    simp [AllTuples, Fintype.card_pi]
  let Uncovered : ℕ → Finset (Fin K_x → P_pool) := fun p ↦
    AllTuples.filter (fun τ ↦ ∀ i : Fin K_x, ¬Marks p (τ i).1)
  let DistinctPairs : Finset (Fin K_x × Fin K_x) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun ij ↦ ij.1 ≠ ij.2)
  let Colliding : (Fin K_x × Fin K_x) → Finset (Fin K_x → P_pool) := fun ij ↦
    AllTuples.filter (fun τ ↦ τ ij.1 = τ ij.2)
  let BadTuples : Finset (Fin K_x → P_pool) :=
    Targets.biUnion Uncovered ∪ DistinctPairs.biUnion Colliding
  have huncov_le :
      ((Targets.biUnion Uncovered).card : ℝ) ≤
        (Targets.card : ℝ) * (2 / 3 : ℝ) ^ K_x * (P_pool.card : ℝ) ^ K_x := by
    have hbi : (Targets.biUnion Uncovered).card ≤ ∑ p ∈ Targets, (Uncovered p).card :=
      Finset.card_biUnion_le
    calc
      ((Targets.biUnion Uncovered).card : ℝ)
        ≤ ∑ p ∈ Targets, ((Uncovered p).card : ℝ) := by exact_mod_cast hbi
      _ ≤ ∑ _p ∈ Targets, ((2 / 3 : ℝ) ^ K_x * (P_pool.card : ℝ) ^ K_x) := by
          refine Finset.sum_le_sum (fun p hp ↦ ?_)
          let Bp := P_pool.filter (fun q ↦ ¬Marks p q)
          have heq_f : Uncovered p =
              AllTuples.filter (fun τ ↦ ∀ i : Fin K_x, (τ i).1 ∈ Bp) := by
            ext τ
            simp only [Uncovered, Bp, Finset.mem_filter, Subtype.coe_prop, Finset.coe_mem, true_and]
          have hcard_Bp : ((Uncovered p).card : ℝ) ≤ (Bp.card : ℝ) ^ K_x := by
            rw [heq_f]
            exact_mod_cast card_tuples_in_subset_le P_pool Bp K_x
          have hpow_Bp : (Bp.card : ℝ) ^ K_x ≤ ((2 / 3 : ℝ) * (P_pool.card : ℝ)) ^ K_x :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (hbad_frac p hp) K_x
          simpa [mul_pow] using hcard_Bp.trans hpow_Bp
      _ = (Targets.card : ℝ) * (2 / 3 : ℝ) ^ K_x * (P_pool.card : ℝ) ^ K_x := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hcoll_le :
      ((DistinctPairs.biUnion Colliding).card : ℝ) ≤
        (K_x : ℝ) ^ 2 / (P_pool.card : ℝ) * (P_pool.card : ℝ) ^ K_x := by
    by_cases hK2 : 2 ≤ K_x
    · have hbi : (DistinctPairs.biUnion Colliding).card ≤
          ∑ ij ∈ DistinctPairs, (Colliding ij).card := Finset.card_biUnion_le
      have hpairs_le : DistinctPairs.card ≤ K_x ^ 2 := by
        have hsub : DistinctPairs ⊆ Finset.univ ×ˢ Finset.univ := Finset.filter_subset _ _
        simpa [sq] using Finset.card_le_card hsub
      have hK_pos : 1 ≤ K_x := by omega
      have hpow_split : (P_pool.card : ℝ) ^ (K_x - 1) =
          (P_pool.card : ℝ) ^ K_x / (P_pool.card : ℝ) := by
        have hP_ne : (P_pool.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpool_pos.ne'
        rw [eq_div_iff hP_ne, ← pow_succ, Nat.sub_add_cancel hK_pos]
      calc
        ((DistinctPairs.biUnion Colliding).card : ℝ)
          ≤ ∑ ij ∈ DistinctPairs, ((Colliding ij).card : ℝ) := by exact_mod_cast hbi
        _ ≤ ∑ _ij ∈ DistinctPairs, ((P_pool.card : ℝ) ^ (K_x - 1)) := by
            refine Finset.sum_le_sum (fun ij hij ↦ ?_)
            simp only [DistinctPairs, Finset.mem_filter] at hij
            exact_mod_cast card_colliding_tuples_le P_pool hK2 ij.1 ij.2 hij.2
        _ = (DistinctPairs.card : ℝ) * (P_pool.card : ℝ) ^ (K_x - 1) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (K_x : ℝ) ^ 2 * ((P_pool.card : ℝ) ^ K_x / (P_pool.card : ℝ)) := by
            rw [hpow_split]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hpairs_le) (by positivity)
        _ = (K_x : ℝ) ^ 2 / (P_pool.card : ℝ) * (P_pool.card : ℝ) ^ K_x := by ring
    · have hempty_pairs : DistinctPairs = ∅ := by
        ext ij
        simp only [DistinctPairs, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and,
          not_not]
        intro _
        have h1 := ij.1.isLt
        have h2 := ij.2.isLt
        ext
        omega
      simp only [hempty_pairs]
      have hzero_card : ((∅ : Finset (Fin K_x × Fin K_x)).biUnion Colliding).card = 0 := by simp
      rw [hzero_card, Nat.cast_zero]
      positivity
  have hbad_lt : BadTuples.card < AllTuples.card := by
    have hunion_card : (BadTuples.card : ℝ) ≤
        ((Targets.biUnion Uncovered).card : ℝ) +
          ((DistinctPairs.biUnion Colliding).card : ℝ) := by
      exact_mod_cast Finset.card_union_le _ _
    have hP_pow_pos : 0 < (P_pool.card : ℝ) ^ K_x :=
      pow_pos (Nat.cast_pos.mpr hpool_pos) K_x
    have hstrict_real : (BadTuples.card : ℝ) < (AllTuples.card : ℝ) := by
      rw [hall_card]
      push_cast
      calc
        (BadTuples.card : ℝ)
          ≤ ((Targets.biUnion Uncovered).card : ℝ) +
              ((DistinctPairs.biUnion Colliding).card : ℝ) := hunion_card
        _ ≤ ((Targets.card : ℝ) * (2 / 3 : ℝ) ^ K_x +
              (K_x : ℝ) ^ 2 / (P_pool.card : ℝ)) * (P_pool.card : ℝ) ^ K_x := by
            linarith
        _ < 1 * (P_pool.card : ℝ) ^ K_x :=
            mul_lt_mul_of_pos_right hunion hP_pow_pos
        _ = (P_pool.card : ℝ) ^ K_x := one_mul _
    exact Nat.cast_lt.mp hstrict_real
  have hsub_all : BadTuples ⊆ AllTuples := Finset.subset_univ _
  have hsdiff_eq := Finset.card_sdiff_add_card_eq_card hsub_all
  have hsdiff_pos : 0 < (AllTuples \ BadTuples).card := by
    omega
  obtain ⟨τ, hτ⟩ := Finset.card_pos.mp hsdiff_pos
  rw [Finset.mem_sdiff] at hτ
  refine ⟨fun i ↦ (τ i).1, ?_, fun i ↦ (τ i).2, ?_⟩
  · intro i j hij_eq
    by_contra hij_ne
    apply hτ.2
    rw [Finset.mem_union]
    right
    rw [Finset.mem_biUnion]
    refine ⟨(i, j), ?_, ?_⟩
    · simp [DistinctPairs, hij_ne]
    · simp only [Colliding, AllTuples, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Subtype.ext hij_eq
  · intro p hp
    by_contra hnone
    push_neg at hnone
    apply hτ.2
    rw [Finset.mem_union]
    left
    rw [Finset.mem_biUnion]
    exact ⟨p, hp, Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hnone⟩⟩

/-- Analytic threshold verification (`math/PAPER-readable.md` §6.3): since `(2 / 3) ^ 3 = 8 / 27 < 1 / e`,
for `x ≥ 2`, `#Targets ≤ x ^ 100`, `300 * Real.log x + 3 ≤ K_x`, and `2 * K_x ^ 2 < #P_pool`,
the union bound `(#Targets) * (2 / 3) ^ K_x + K_x ^ 2 / (#P_pool) < 1` holds. -/
theorem union_bound_lt_one_of_log_scale
    {x : ℝ} (hx : 2 ≤ x)
    {nTargets nPool K_x : ℕ}
    (htargets : (nTargets : ℝ) ≤ x ^ (100 : ℝ))
    (hK_scale : 300 * Real.log x + 3 ≤ (K_x : ℝ))
    (hpool_scale : 2 * (K_x : ℝ) ^ 2 < (nPool : ℝ)) :
    (nTargets : ℝ) * (2 / 3 : ℝ) ^ K_x + (K_x : ℝ) ^ 2 / (nPool : ℝ) < 1 := by
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hpool_pos : 0 < (nPool : ℝ) := by
    have hK_pos : 0 < (K_x : ℝ) := by linarith
    nlinarith
  have hterm2 : (K_x : ℝ) ^ 2 / (nPool : ℝ) < 1 / 2 := by
    rw [div_lt_iff₀ hpool_pos]
    linarith
  have hexp1_lt : (8 / 27 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
    have hexp_le_3 : Real.exp 1 ≤ 3 :=
      le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))
    linarith
  have h23_log : Real.log (2 / 3 : ℝ) ≤ -1 / 3 := by
    have hpow3 : (2 / 3 : ℝ) ^ (3 : ℕ) = 8 / 27 := by norm_num
    have hlog3 := Real.log_le_log (by norm_num) (hpow3 ▸ hexp1_lt)
    rw [Real.log_pow, Real.log_exp] at hlog3
    push_cast at hlog3
    linarith
  have hpow_exp : (2 / 3 : ℝ) ^ K_x ≤ Real.exp (-100 * Real.log x - 1) := by
    rw [← Real.rpow_natCast (2 / 3 : ℝ) K_x, Real.rpow_def_of_pos (by norm_num)]
    refine Real.exp_le_exp.mpr ?_
    calc
      Real.log (2 / 3 : ℝ) * (K_x : ℝ)
        ≤ (-1 / 3) * (K_x : ℝ) :=
          mul_le_mul_of_nonneg_right h23_log (Nat.cast_nonneg K_x)
      _ ≤ (-1 / 3) * (300 * Real.log x + 3) := by linarith
      _ = -100 * Real.log x - 1 := by ring
  have hterm1 : (nTargets : ℝ) * (2 / 3 : ℝ) ^ K_x ≤ 1 / 2 := by
    have he1 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    calc
      (nTargets : ℝ) * (2 / 3 : ℝ) ^ K_x
        ≤ x ^ (100 : ℝ) * Real.exp (-100 * Real.log x - 1) :=
          mul_le_mul htargets hpow_exp (by positivity) (by positivity)
      _ = Real.exp (100 * Real.log x) * Real.exp (-100 * Real.log x - 1) := by
          rw [Real.rpow_def_of_pos hx_pos, mul_comm (Real.log x) 100]
      _ = Real.exp (-1) := by
          rw [← Real.exp_add]
          ring_nf
      _ ≤ 1 / 2 := he1
  linarith

end RealQuadraticHecke.AuxPrimes
