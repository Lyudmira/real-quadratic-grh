import New.Exchange.LValueRatio
import K.Seesaw.RelChars

/-!
# Pairs, powers of tame characters, `m`-fold twists and the L-value ratio (port of compact
`New/Exchange/LValueRatio.lean`)

Verbatim port for the relative datum `KData`: the pairs, tame characters and twists of
`K/Seesaw/RelChars.lean` (compact `Data.Pair`, `Data.TameChar`, `Data.Twist`) and the lifts
`KData.liftChar`. Finitely many pairs, from finiteness of tame Hecke characters; powers of tame
characters, `m`-fold twists (readable Fact B.41, compact `Data.MFoldTwist`), the characters of the
chain; the ratio of the twisted to the untwisted Hecke L-value; the trivial twist.
-/

namespace RealQuadraticHecke

variable {P : KParams} {D : KData P}

/-- Pairs are finitely many (compact `Data.finite_pair`). -/
instance KData.finite_pair : Finite (@Pair P D) := .of_injective (β := Set.Iic (fun _ ↦ ⌊_⌋₊) ×
  Set.Icc 1 _ × AutChar.tameChars D.finite_isChosen.toFinset) (fun p ↦
  ⟨⟨_, id (Nat.le_floor <| p.9 ·)⟩, ⟨_, p.7⟩, (_, _),
  id ⟨by simpa [Set.apply_rangeSplitting Pair.c] using p.hasWeight.mul (Set.rangeSplitting
  Pair.c ⟨_, p, rfl⟩).hasWeight.inv, by simp_all [Pair.ψ_eq_one]⟩⟩) (by rintro ⟨⟩ ⟨⟩; aesop)

/-- For a tame character ϑ and a natural number n, the tame character ϑⁿ, with the same set Q
and tame part ψⁿ (compact `Data.TameChar.pow`). -/
noncomputable def KData.TameChar.pow ϑ n :=
  @mk P D (toAutChar ϑ ^ n) _ (ϑ.ψ ^ n) (mod_cast ϑ.hasWeight.zpow n) (by simp_all [ϑ.5]) ϑ.6 ϑ.7

/-- An m-fold twist: a twist ϑ whose tame part has ψ_wⁿ non-trivial for all w in Q and 1 ≤ n ≤
m (compact `Data.MFoldTwist`). -/
structure KData.MFoldTwist (D :
  KData P) extends D.Twist where pow_ne_one : ∀ n ∈ D.LiftIndex, ∀ w ∈ Q, ψ w ^ n ≠ 1

/-- For a tame character ϑ and a natural number j, the character μ_j⁰ϑ^j of U(1)(𝔸), used for
lift j of a chain; μ_j⁰ = `KData.μ₀` j (compact `Data.chainChar`). -/
noncomputable abbrev KData.chainChar (D : KData P) ϑ j := D.liftChar (.pow ϑ j) j

noncomputable instance KData.instOneTws (D : KData P) : One D.MFoldTwist := ⟨1, nofun⟩

instance KData.instCoeTwsTwist (D : KData P) : Coe D.MFoldTwist D.Twist := ⟨MFoldTwist.toTwist⟩

/-- For an m-fold twist ϑ and 1 ≤ n ≤ m, the power ϑⁿ as a twist (compact
`Data.MFoldTwist.powTwist`). -/
noncomputable def KData.MFoldTwist.powTwist ϑ (n : LiftIndex D) :=
  Twist.mk (ϑ.pow n) (@pow_ne_one P D ϑ n n.2)

lemma KData.twist_one_spec : ((1 : D.Twist).toAutChar = 1 ∧ (1 : D.MFoldTwist).1 = 1) ∧
  (1 : D.Twist).Q = ∅ := by tauto

/-- The ratio |L(z, (νϑ^s)⁻¹)| / |L(z, ν⁻¹)|, Euler factors removed at the chosen places above g in
both, and at Q in the numerator (compact `Data.Pair.ratio`). -/
noncomputable def KData.Pair.ratio (p : D.Pair) (ϑ : D.TameChar) (s : ℤˣ := 1) := (‖(p.ν *
  ϑ.toAutChar ^ s.1)⁻¹.L ({w | D.IsChosen w} ∪ ϑ.Q) p.z‖ / ‖p.ν⁻¹.L {w | D.IsChosen w} p.z‖ : ℂ)

end RealQuadraticHecke
