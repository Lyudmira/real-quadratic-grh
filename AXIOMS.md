# Explicit input and axioms

`lake env lean scripts/PrintAxiomsK.lean` prints the type of `realQuadraticGRH` and the axioms it depends on:

```
realQuadraticGRH : RealQuadraticHecke.RelSha.DyadicFittingInput → RealQuadraticHecke.RealQuadraticGRH
```

The axioms are `propext`, `Classical.choice`, `Quot.sound` and the twenty statements listed in section 2.

## 1. The explicit input

`RealQuadraticHecke.RelSha.DyadicFittingInput` (`src/K/Selmer/RelShaDyadicInput.lean`) is a proposition, not an axiom. It is the case p = 2, unramified outside 2, of

> M. Kurihara, *On class groups and Iwasawa modules of CM-fields*, EMS Series of Congress Reports (2025), 149–183, Theorem 2.12, second equality:
> for a finite abelian CM extension K/k of a totally real field, unramified outside 2, S ⊇ S_∞ ∪ S_ram(K/k), T disjoint from S and (O^T_{K,S})^× torsion-free,
> Fitt_{ℤ_2[G]^−}(Sel^T_S(K)_{2,−}) = (θ^T_{K/k,S})^# ℤ_2[G]^−.

Because the extension is unramified outside 2, this follows directly from:
- S. Dasgupta, M. Kakde, J. Silliman, J. Wang, *The Brumer–Stark conjecture over ℤ*, arXiv:2310.16399 (accepted at *Duke Math. J.*), Theorem 1.2, for the minus part of the Ritter–Weiss module `∇^T_Σ(H)`; and
- S. Dasgupta, M. Kakde, *On the Brumer–Stark conjecture*, Ann. of Math. 197 (2023), 289–388, §3.1, Lemma A.8, Lemma 6.1, and Corollary 6.2, to transpose `∇` to `IntegralSelmer`.

The preprint arXiv:2312.09849 is not used.

Correspondence with the Lean statement:

| Kurihara | Lean |
|---|---|
| Sel^T_S(K) = Coker(∏_{w∉S_K∪T_K} ℤ → Hom((K^T)^×, ℤ)) | `IntegralSelmer` |
| natural action of G | `selmerRepresentation`: (g·u)(x) = u(g⁻¹x) |
| (θ^T_{K/k,S})^#, with χ((θ^T_S)^#) = ∏_{v∈T}(1 − χ(Frob_v)Nv)·L_S(χ, 0) | `IsDualStickelberger … 1 θ` |
| arithmetic Frobenius | `frobAt` |
| M_− = M/(1+ρ)M over ℤ_p[G]/(1+ρ) | `minusRelations`, `minusRing`, `toMinus` |
| S ⊇ S_ram, (O^T_{K,S})^× torsion-free | `hS`, `ht` |

The infinite places are not listed in the Lean set `S`; the divisor map runs over finite places only.

## 2. The axioms

"Form" says how the Lean statement relates to the cited text: *statement* (the cited theorem, possibly weakened), *from the proof* (a step or the construction of the cited proof), *combination* (several cited results in one statement).

### `src/K/Imported.lean`

| axiom | source | form |
|---|---|---|
| `heckeLFunction_exists` | E. Hecke, Math. Z. 6 (1920), 11–51, §6, main theorem (pp. 34–35); J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions* (1950), Main Theorem 4.4.1; J. Neukirch, *Algebraic Number Theory*, VII (8.5) | statement |
| `entireHeckeL_differentiable_and_ne_zero_at_one` | the same; Neukirch VII (5.11) for the residue at s = 1; E. Hecke, Math. Z. 1 (1918), p. 358 | statement |
| `heckeLFunction_ne_zero_of_one_le_re` | E. Hecke, Math. Z. 1 (1918), p. 358; S. Lang, *Algebraic Number Theory*, Ch. XV, Theorem 3 | statement |
| `heckeLFunction_zero_reflection` | functional equation: Hecke 1920, (45); Tate 1950, §4.5; Neukirch VII (8.5) | statement |
| `heckeLFunction_LSeriesHasSum_vonMangoldt` | logarithmic derivative of the Euler product | statement |
| `hecke_completed_theta_mellin` | Hecke 1920, (45); Neukirch VII (8.5), with Mellin inversion and elementary bounds | combination |
| `artin_reciprocity_law` | J. S. Milne, *Class Field Theory*, Ch. V, Theorem 3.5 (E. Artin, 1927) | statement (kernel not stated) |
| `takagi_ray_class_field` | Milne, Ch. V, Theorem 3.6 and the paragraph after it (T. Takagi, 1920) | statement |
| `artin_abelian_induction_over_Q` | Neukirch VII (10.4)(ii),(iv) and (10.6), with reciprocity over ℚ | combination |
| `montgomery_vaughan_explicit_formula` | H. L. Montgomery, R. C. Vaughan, *Multiplicative Number Theory I*, Theorem 13.7, (13.20) | statement (weaker error term) |
| `heath_brown_quadratic_large_sieve` | D. R. Heath-Brown, Acta Arith. 72 (1995), 235–275, Theorem 1 | statement |

### `src/K/Imported/FixedField.lean`

| axiom | source | form |
|---|---|---|
| `takagi_ray_class_field_real` | Milne, Ch. V, Theorem 3.6, Proposition 5.2, Theorem 5.3; Ch. VII, Example 8.2 | statement, with two clauses at the real places derived from the product formula |
| `artin_reciprocity_law_support` | Milne, Ch. V, Theorem 3.5 (S(𝔪) = S) | statement |
| `kronecker_weber` | Neukirch V (1.10) | statement |
| `jaulent_real_cyclotomic_principalization` | J.-F. Jaulent, *Capitulation abélienne des groupes de classes de rayons*, J. Number Theory 231 (2022), 316–332 (arXiv:1801.07173), Théorème 5 with Lemme 6 and Proposition 4 | from the proof, for base field ℚ and trivial modulus |

### `src/K/Imported/PrimeWindow.lean`

| axiom | source | form |
|---|---|---|
| `thorner_zaman_psi` | J. Thorner, A. Zaman, *A unified and improved Chebotarev density theorem*, Algebra & Number Theory 13 (2019), 1039–1068, proof of Theorem 5.1 (the estimate for ψ_C before (5-3)), (4-12), (2-2)–(2-4) | from the proof (constants allowed to depend on the base field) |
| `weiss_ray_class_degree` | A. Weiss, *The least prime ideal*, J. reine angew. Math. 338 (1983), 56–94, Lemma 1.16 | statement (constant depending on the base field) |

### `src/K/Imported/Selmer.lean`

| axiom | source | form |
|---|---|---|
| `kurihara_integral_selmer_fitting` | Kurihara 2025, Theorem 2.12, second equality, for odd p (S. Dasgupta, M. Kakde, Ann. of Math. 197 (2023), 289–388) | statement |
| `deligne_ribet_kummer` | P. Deligne, K. A. Ribet, Invent. Math. 59 (1980), 227–286, Theorem (0.4) | statement, written on a finite quotient of the ray class group |
| `artin_quadratic_functional_equation` | Neukirch VII (12.6) with the explicit form on p. 541, (11.9), (11.11) | statement, for a quadratic extension of a totally real field |

## 3. What is not an axiom

The five theorems of `src/Main.lean` (the Riemann Hypothesis and the Generalized Riemann Hypothesis for Dirichlet L-functions) are proved in `src/Lib` and `src/New` from `propext`, `Classical.choice` and `Quot.sound`; see `docs/compact/README.md`.
