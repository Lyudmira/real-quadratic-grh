import K.Data.RelData

/-!
# Size bookkeeping for the relative datum (port of compact `New/Data/Magnitudes.lean` and
`New/Data/Weights.lean`)

Logarithmic size calculus (upper and lower exponent bounds) for the parameters of `KData`, and size
comparisons among nominal weights and weights of the lifts. Verbatim port of the compact files,
except: the 2-tower count `towerDeg s` is replaced by `#C_s` (field `KData.card_C_mem`), and the
tower modulus `N₁ = N₀ q^S rt^c` gets its own bound `KData.N₁_le`.
-/

noncomputable section

open Real Set Finset Nat NeZero

namespace RealQuadraticHecke

namespace KData

variable {P : KParams} (D : KData P) {F G l l' c : ℝ} {A B : ℕ} {u : Bool}

/-- A bound on the size of the real F on a logarithmic scale: |F| ≤ exp(l) if u is true, and
exp(l) ≤ F if u is false (compact `Data.HasLogBound`). -/
class HasLogBound (D : KData P) (u : Bool) (F : ℝ) (l : outParam ℝ) : Prop where
  out : ite u (|F| ≤ exp l) (exp l ≤ F)

attribute [local grind!] HasLogBound NeZero exp_pos exp_log exp_zero add_one_le_exp inv_anti₀
  one_le_cast ceil_lt_add_one le_ceil ceil_eq_zero S_le log_mul

lemma r_odd : Odd D.r := by
  obtain ⟨e, he⟩ := D.r_pow
  rw [he]; exact Odd.pow (by decide)

/-- The number m of the data is even. -/
lemma m_even : Even D.m := by
  obtain ⟨e, he⟩ := D.m_pow
  rw [he, pow_succ]; exact even_two.mul_left _

/-- The sizes of the central group and of the degree, on the logarithmic scale:
`x¹¹ ≤ #C ≤ f ≤ e^c Q` (readable (5.8), §9.1). The auxiliary primes make `#C` quasipolynomial, so
`log #C` and `log f` are kept as atoms of the exponent calculus (compact: `towerDeg s` and `f` lie
within `(log b)^{1/5} e^c` of `x¹¹`); this lemma is passed to the default discharger of
`le_of_hasLogBound` together with `D.scale`. -/
lemma scaleF : 11 * D.logX ≤ Real.log (Fintype.card D.C) ∧ Real.log (Fintype.card D.C) ≤ D.logQ ∧
    Real.log (Fintype.card D.C) ≤ Real.log D.f ∧ Real.log D.f ≤ D.logQ + P.c := by
  have hC := D.card_C_mem
  have hC0 : (0 : ℝ) < Fintype.card D.C := by exact_mod_cast Fintype.card_pos
  have hG1 : (1 : ℝ) ≤ Fintype.card P.G₀ := by exact_mod_cast Fintype.card_pos
  have hGc : (Fintype.card P.G₀ : ℝ) ≤ exp P.c :=
    P.c_ge.2.1.trans (by linarith [add_one_le_exp P.c])
  have hf := D.f_eq
  have h1 := Real.log_le_log (exp_pos _) hC.1
  have h2 := Real.log_le_log hC0 hC.2
  rw [Real.log_exp] at h1 h2
  have h3 : Real.log D.f = Real.log (Fintype.card D.C) + Real.log (Fintype.card P.G₀) := by
    rw [hf, Real.log_mul hC0.ne' (by linarith)]
  have h4 := Real.log_nonneg hG1
  have h5 := Real.log_le_log (by linarith) hGc
  rw [Real.log_exp] at h5
  exact ⟨h1, h2, by linarith, by linarith⟩

attribute [grind! .] KParams.c_ge r_odd m_even

/-- For reals F and l, the statement that |F| ≤ exp(l). -/
abbrev HasLogUpper := D.HasLogBound true

/-- For reals F and l, the statement that exp(l) ≤ F. -/
abbrev HasLogLower := D.HasLogBound false

lemma HasLogBound.pos [D.HasLogLower F l] : 0 < F := by grind

section

variable {D} [HasLogBound D u F l] [HasLogBound D u G l']

lemma HasLogBound.of_mem_Icc {l} (G H := F) [D.HasLogLower G l] [D.HasLogUpper H l'] (e :
  F ∈ Icc G H := by simp) (a : ite u (l' ≤ c)
  (c ≤ l) := by cases u <;> grind [D.scale]) : HasLogBound D u F c := by grind [=_ exp_le_exp]

instance (priority := low) hasLogBound_natCast [NeZero A] :
  HasLogBound D u A (ite u A 0) := by grind

instance (priority := low) [A.AtLeastTwo] : HasLogBound D u ofNat(A) (ite u ofNat(A) 0) :=
  hasLogBound_natCast

instance : HasLogBound D u 1 0 := by grind

instance : HasLogBound D u c.exp c := by grind

instance hasLogBound_mul : HasLogBound D u (F * G) (l + l') := by grind [exp_add, mul_le_mul]

instance hasLogBound_add : HasLogBound D u (F + G) (max l l' + ite u 1 0) := ⟨by
  split; grw [exp_add, ← exp_one_gt_two, exp_monotone.map_max]; repeat grind⟩

instance [D.HasLogLower F l] : D.HasLogUpper F⁻¹ (-l) := by grind [exp_neg]

instance [D.HasLogUpper F l] [D.HasLogLower F l'] : D.HasLogLower F⁻¹ (-l) := by grind [exp_neg]

instance [HasLogBound D u G⁻¹ l'] : HasLogBound D u (F / G) (l + l') := hasLogBound_mul

instance : HasLogBound D u (F ^ A) (A * l) := by grind [exp_nat_mul, pow_le_pow_left₀]

instance : HasLogBound D u √F (l / 2) := by grind [exp_half, abs_le_sqrt, Real.le_sqrt]

instance [HasLogBound D u (A * B) l] : HasLogBound D u ↑(A * B) l := by simpa

instance [HasLogBound D u (A + B) l] : HasLogBound D u ↑(A + B) l := by simpa

instance [HasLogBound D u (A ^ B) l] : HasLogBound D u ↑(A ^ B) l := by simpa

instance [D.HasLogUpper (|F| + 1) c] : HasLogBound D u ⌈F⌉₊ (ite u c l) := by grind

instance : HasLogBound D u D.logB D.logB.log := by grind [D.scale]

instance : HasLogBound D u D.logX₁ D.logX₁.log := by grind [D.scale]

instance : D.HasLogUpper D.S D.logX₁.log := by grind [D.scale]

variable [D.HasLogUpper F l]

lemma hasLogUpper_of_abs_le : |G| ≤ F → D.HasLogUpper G l := by grind

lemma hasLogUpper_of_le_of_nonneg (e : G ≤ F) (h : 0 ≤ G := by positivity) :
  D.HasLogUpper G l := by grind

instance : D.HasLogUpper |F| l := by grind

instance [D.HasLogUpper G l'] : D.HasLogUpper (F - G) (max l l' + 1) :=
  hasLogUpper_of_abs_le (abs_sub ..)

instance (priority := low) [D.HasLogLower F l'] :
  D.HasLogUpper F.log (max (99 + D.logB.log) (max l (-l') - 99 *
  D.logB) + 1) := hasLogUpper_of_abs_le (F := 99 * D.logB + exp _) (by grind [exp_le_exp])

variable (D) [D.HasLogUpper A l] [D.HasLogLower G l'] [D.HasLogLower B l']
  (e : l < l' := by clear_aux_decl; clear * - D; (repeat clear ‹_›); grind (splits := 99) [D.scale, D.scaleF])

lemma hasLogUpper_of_le : B ≤ A → D.HasLogUpper B l := by grind [cast_le]

lemma hasLogLower_of_le : G ≤ F → D.HasLogLower F l' := by grind

include D e

protected lemma lt_of_hasLogBound : F < G := by grind [=_ exp_lt_exp]

/-- If |F| ≤ exp l, exp l' ≤ G and l < l', then F ≤ G. The exponents are found by instance search,
and l < l' is by default proved from the scale conditions of the data. -/
protected lemma le_of_hasLogBound : F ≤ G := (D.lt_of_hasLogBound e).le

lemma nat_lt_of_hasLogBound : A < B := cast_lt.1 (D.lt_of_hasLogBound e)

lemma nat_le_of_hasLogBound : A ≤ B := (D.nat_lt_of_hasLogBound e).le

end

instance : HasLogBound D u π (ite u 4 0) := by grind [two_le_pi, pi_le_four]

instance : HasLogBound D u D.m (D.logX / 2 + ite u 2 0) := .of_mem_Icc _ _ D.m_mem

instance : HasLogBound D u D.r (5 * D.logX + ite u 3 0) := .of_mem_Icc _ _ D.r_mem

instance : D.HasLogUpper P.c D.logB.log := by grind [scale]

lemma le_m : 10000 ≤ D.m := D.nat_le_of_hasLogBound

@[grind! .] lemma r_add : D.r + 1 = D.k + D.m := (Nat.sub_add_cancel D.nat_le_of_hasLogBound).symm

lemma k_le_r : D.k ≤ D.r := by grind [le_m]

instance : HasLogBound D u D.k (5 * D.logX + ite u 3 (-2)) := .of_mem_Icc (D.r / 2) D.r
  (by grind [le_m, k, cast_sub, (D.le_of_hasLogBound : D.m ≤ (D.r / 2 : ℝ))])

instance : HasLogBound D u D.t (5 * D.logX + ite u 8 0) := t.eq_1 D ▸ .of_mem_Icc

/-- `#C` on the logarithmic scale (compact: the instance for `towerDeg s`). -/
instance hasLogBound_card_C :
    HasLogBound D u (Fintype.card D.C) (Real.log (Fintype.card D.C)) := by
  have hC0 : (0 : ℝ) < Fintype.card D.C := by exact_mod_cast Fintype.card_pos
  cases u
  · exact ⟨by simp only [Bool.false_eq_true, ↓reduceIte]; exact (exp_log hC0).le⟩
  · exact ⟨by simp only [↓reduceIte]; rw [abs_of_pos hC0, exp_log hC0]⟩

/-- `f` on the logarithmic scale (compact `hasLogBound_f`, `x¹¹ ≤ f ≤ e^c x¹¹ (log b)^{1/5}`). -/
instance hasLogBound_f : HasLogBound D u D.f (Real.log D.f) := by
  have hf := D.f_pos
  cases u
  · exact ⟨by simp only [Bool.false_eq_true, ↓reduceIte]; exact (exp_log hf).le⟩
  · exact ⟨by simp only [↓reduceIte]; rw [abs_of_pos hf, exp_log hf]⟩
instance {S : Finset D.Γ} [D.HasLogUpper D.f l] : D.HasLogUpper #S l :=
  D.hasLogUpper_of_le ((card_le_univ _).trans_eq D.card_Γ)

instance {S : Finset (NumberField.InfinitePlace D.E)} [D.HasLogUpper D.f l] : D.HasLogUpper #S l :=
  D.hasLogUpper_of_le (card_le_univ _)

instance : HasLogBound D u (D.n D.m) (5.5 * D.logX + ite u 12 0) := n.eq_1 .. ▸ .of_mem_Icc

instance (i) : HasLogBound D u (D.g i) (ite u 11 10 * D.logB) := .of_mem_Icc _ _ (g_mem ..)

instance : HasLogBound D u D.gProd (ite u 22 20 * D.logB) := gProd.eq_1 D ▸ .of_mem_Icc

/-- `q^S ≤ 2 φ(q^S)` for a prime `q`. -/
lemma pow_le_two_mul_totient {p : ℕ} (hp : p.Prime) (S : ℕ) : p ^ S ≤ 2 * φ (p ^ S) := by
  cases S with
  | zero => simp
  | succ k =>
    rw [Nat.totient_prime_pow_succ hp, pow_succ]
    have h2 := hp.two_le
    have : p ≤ 2 * (p - 1) := by omega
    calc p ^ k * p ≤ p ^ k * (2 * (p - 1)) := Nat.mul_le_mul_left _ this
      _ = 2 * (p ^ k * (p - 1)) := by ring

/-- The conductor is at most the envelope: `N ≤ Q` (readable (5.8); field `KData.Ns_le_Q`). -/
instance hasLogUpper_N₁ : D.HasLogUpper D.N₁ D.logQ :=
  D.hasLogUpper_of_le_of_nonneg (F := exp D.logQ) D.Ns_le_Q

/-- `rd(E) ≤ exp(c + log Q)`, from `rd(E) ≤ C_rd N` (`KHost.rootDiscr_le`, readable (5.20)) and
`N ≤ Q`. -/
lemma rootDisc_le_exp : D.rootDisc ≤ exp (P.c + D.logQ) := by
  have hc := P.c_ge
  have hCrd := P.Crd_le_c
  have hexpc : P.Crd ≤ exp P.c := hCrd.trans (by linarith [add_one_le_exp P.c])
  have hrd : D.rootDisc ≤ P.Crd * D.N₁ := D.host.rootDiscr_le
  calc D.rootDisc ≤ P.Crd * D.N₁ := hrd
    _ ≤ exp P.c * exp D.logQ :=
        mul_le_mul hexpc D.Ns_le_Q (Nat.cast_nonneg _) (exp_pos _).le
    _ = _ := by rw [← exp_add]

/-- `0 ≤ log rd(E) ≤ c + log Q` (readable (5.8): `rd(E) ≤ Q_size`). -/
lemma logRootDisc_mem : D.logRootDisc ∈ Icc 0 (P.c + D.logQ) := by
  refine ⟨D.logRootDisc_nonneg, ?_⟩
  have h := Real.log_le_log D.rootDisc_pos D.rootDisc_le_exp
  rwa [Real.log_exp] at h

/-- `1 ≤ rd(E) ≤ e^c Q` (compact `Data.hasLogBound_rootDisc` gives `x¹⁰ ≤ rd ≤ x¹²`). -/
instance hasLogBound_rootDisc (u : Bool) :
    D.HasLogBound u D.rootDisc (ite u (P.c + D.logQ) 0) := by
  cases u
  · exact ⟨by simpa using one_le_rootDiscr D.E⟩
  · refine ⟨?_⟩
    simp only [↓reduceIte]
    rw [abs_of_pos D.rootDisc_pos]
    exact D.rootDisc_le_exp
/-- If the real number F satisfies exp(l) ≤ F for some real l, so that F > 0, then the rounded
value N₁⌈F/N₁⌉ (`KData.roundUp`) lies in the closed interval [F, F + N₁]. -/
lemma roundUp_mem_Icc [D.HasLogLower F l] : ↑(D.roundUp F) ∈ Icc F (F + D.N₁) := by
  simp [roundUp]; grw [ceil_lt_add_one (HasLogBound.pos D).le, ← le_ceil]
  simp [mul_add, mul_div_cancel₀, ne]

/-- `Q¹⁰⁰ ≤ h₂ ≤ e Q¹⁰⁰` (compact: `h₂ = r⁸`, exponent `40 log x`). -/
instance : HasLogBound D u D.h₂ (100 * D.logQ + ite u 1 0) := h₂.eq_1 D ▸ .of_mem_Icc

instance : HasLogBound D u D.h (100 * D.logQ + ite u 3 0) := h.eq_1 D ▸ .of_mem_Icc

instance : HasLogBound D u D.a (D.logB + D.logX + ite u 1 0) := .of_mem_Icc _ _ D.roundUp_mem_Icc

instance : HasLogBound D u D.b₁ (D.logB + ite u 2 (-2)) := .of_mem_Icc _ _ D.roundUp_mem_Icc

instance : HasLogBound D u D.b₂ (D.logB - D.logX₁ + D.logX + ite u 2 0) :=
  .of_mem_Icc _ _ D.roundUp_mem_Icc

instance {κ S} {v : κ → ℝ} [D.HasLogUpper #S l] [g : ∀ y, D.HasLogUpper (v y) l'] :
  D.HasLogUpper (∑ y ∈ S, v y) (l + l') :=
  hasLogUpper_of_abs_le (by simpa using norm_sum_le_of_le S (f := v) fun y _ ↦ (g y).1)

instance [D.HasLogUpper (|log F| + |log G|) l] : D.HasLogUpper (F * G).log l := by grind

instance [D.HasLogUpper (A * log F) l] : D.HasLogUpper (F ^ A).log l := by simpa

instance [D.HasLogUpper (A * .log A) l] : D.HasLogUpper (log A !) l :=
  hasLogUpper_of_le_of_nonneg (by grw [factorial_le_pow, cast_pow])

lemma hundred_mul_m_le_k : 100 * D.m ≤ D.k := D.nat_le_of_hasLogBound

@[simp] lemma k_pos : 0 < D.k := D.nat_le_of_hasLogBound

lemma n_mono : Monotone D.n := mul_left_mono.const_add _

lemma k_even : Even D.k := by grind

attribute [grind] t h w

lemma t_odd : Odd D.t := by grind

lemma r_add_six_le_t : D.r + 6 ≤ D.t := by grind [D.r_pow]

/-- The number k + t + 1 is at most the half-gap h₂ = ⌈Q¹⁰⁰⌉. -/
lemma k_add_t_add_one_le_h₂ : D.k + D.t + 1 ≤ D.h₂ := D.nat_le_of_hasLogBound

attribute [grind! .] k_add_t_add_one_le_h₂ k_pos hundred_mul_m_le_k k_even t_odd k_le_r
  r_add_six_le_t

/-! ### Weights (port of compact `New/Data/Weights.lean`) -/

section Weights

/-- The rounding tolerance `J = Q²⁰¹` (readable (5.7) `J_round = ⌈Q_size²⁰¹⌉`; compact: `x⁴²`). -/
def J : ℝ := exp (201 * D.logQ)

instance {u} : D.HasLogBound u D.J (201 * D.logQ) := by unfold J; infer_instance

variable {j : ℕ} (hj : j ≤ 2 * D.m) (σ : D.Γ)
attribute [local simp] w nominalWeight scaleAt b₁ b₂

lemma nominalWeight_mem_Icc :
  D.nominalWeight σ ∈ Icc (D.a / D.x₁) (D.a / D.x) := by
  simp [Set.mem_Icc]; split <;> simp_all <;> use D.le_of_hasLogBound

instance {u} : D.HasLogBound u (D.nominalWeight σ) (D.logB + ite u 1 (-D.logX₁)) :=
  .of_mem_Icc _ _ (nominalWeight_mem_Icc ..)

@[simp, bound] lemma nominalWeight_nonneg : 0 ≤ D.nominalWeight σ := (HasLogBound.pos D).le

/-- At every place σ, the nominal weight w(σ) satisfies w(σ) + J ≤ 2b, J = `KData.J` the rounding
tolerance (compact: x⁴²). -/
lemma nominalWeight_add_le : D.nominalWeight σ + D.J ≤ 2 * D.b := by
  grw [(nominalWeight_mem_Icc ..).2, a, D.roundUp_mem_Icc.2, two_mul, add_div,
    add_assoc]; simpa using D.le_of_hasLogBound

lemma nominalWeight_le_w_sub j σ : D.nominalWeight σ ≤
  D.w j σ - D.h₂ := by simp; split <;> grw [← D.roundUp_mem_Icc.1] <;> bound

include hj

/-- For j ≤ 2m, the weight w_j(σ) exceeds the nominal weight w(σ) by at most J (readable (9.2):
`0 ≤ w_j − w_nom ≤ N + (4m+1)h₂ ≤ J_round`; compact: x⁴²). -/
lemma w_le_nominalWeight_add : D.w j σ ≤ D.nominalWeight σ + D.J := by
  simp; split <;> grw [hj, D.roundUp_mem_Icc.2] <;> simpa [add_assoc] using D.le_of_hasLogBound

/-- For j ≤ 2m, the weight w_j(σ) is at most 2b. -/
lemma w_le_two_mul_b :
  D.w j σ ≤ 2 * D.b := by grw [w_le_nominalWeight_add _ hj, nominalWeight_add_le]

instance : D.HasLogUpper (D.w 0 σ) (2 + D.logB) :=
  hasLogUpper_of_le_of_nonneg (D.w_le_two_mul_b bot_le _)

instance {l} [D.HasLogLower (D.nominalWeight σ) l] :
  D.HasLogLower (D.w j σ) l := by grind [HasLogBound, D.nominalWeight_le_w_sub j σ]

/-- For j ≤ 2m, log w_j(σ) ≤ log w(σ) + 1/x. -/
lemma log_w_le : Real.log (D.w j σ) ≤ Real.log (D.nominalWeight σ) + D.x⁻¹ := by
  grw [log_le_iff_le_exp, w_le_nominalWeight_add _ hj, exp_add, exp_log, ← add_one_le_exp, mul_add,
    add_comm] <;> simp [HasLogBound.pos D, -nominalWeight, -w]
  exact D.le_of_hasLogBound

end Weights

end KData

end RealQuadraticHecke
