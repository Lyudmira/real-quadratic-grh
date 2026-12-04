# A conditional critical-line theorem for parallel finite-order Hecke characters of real quadratic fields

## Abstract

Let $k$ be a real quadratic field and let $\psi$ be a finite-order Hecke character of $k$ whose signs at the two real places agree. Assuming the five rational-base statements specified in §1 and using the literature inputs recorded there, we prove that $L_k(s,\psi)$ has no zero in $\Re s>1/2$, apart from the pole at $s=1$ of the trivial character. Applying the same result to $\bar\psi$ and using the functional equation places all nontrivial zeros in the open critical strip on $\Re s=1/2$. The method adapts the compact rational-base argument to a real quadratic base. A principalized relative different, a growing family of auxiliary split primes, and relative theta lifts on a common family of integral lattices provide the arithmetic construction. A rank-zero cohomological bound controls one fitted family. A determinant comparison then gives a one-sided weighted prime-error estimate for a fixed finite packet, from which quadratic-twist selection and a Landau criterion yield the nonvanishing.



## 1. Introduction

### 1.1. Main theorem

**Theorem 1.1.** Let $k$ be a real quadratic field and let $\psi$ be a finite-order Hecke character of $k$ whose signs at the two real places agree. Assume the five rational-base statements in §1.2 and the literature inputs in §1.3. Then

\[
L_k(s,\psi)\ne0\qquad(\Re s>1/2),
\tag{1.1}
\]

with the pole at $s=1$ for the trivial character excepted. All nontrivial zeros of $L_k(s,\psi)$ in the open critical strip have real part $1/2$. No condition $(\star)$ is imposed on $\psi$, nor is invariance under the nontrivial automorphism of $k/\mathbf Q$ required.

The compact rational-base argument is used through its mathematical statements, with their hypotheses retained. In particular, the relative different, the noncommutative action on the new CM type, and the auxiliary ramification support are constructed for the new base. Throughout the argument the same coefficient lattices, pairings, finite moduli, periods and maps are retained.

### 1.2. Rational-base assumptions

We write $\zeta(s)$ for the Riemann zeta function and $L(s,\chi)$ for a Dirichlet $L$-function, with $\chi=1$ denoting the principal character at its given modulus. The five public assumptions are as follows.

1. **Riemann hypothesis** (*riemannHypothesis*). Every nontrivial zero of $\zeta(s)$ has real part $1/2$ (in the usual Riemann hypothesis convention).

2. **Zeta zeros** (*riemannZeta_eq_zero_re*). For every $s\in\mathbf C$, if $\zeta(s)=0$, $s\ne1$, and $s\ne-2(n+1)$ for every integer $n\ge0$, then $\Re s=1/2$.

3. **Dirichlet right-half-plane nonvanishing** (*LFunction_ne_zero_of_half_lt_re*). For every $N\ge1$, every complex Dirichlet character $\chi$ modulo $N$ and every $s\in\mathbf C$,

\[
\Re s>1/2,\qquad(\chi\ne1\ \text{or}\ s\ne1)
\quad\Longrightarrow\quad L(s,\chi)\ne0.
\tag{1.2}
\]

4. **Dirichlet zeros in the critical strip** (*LFunction_eq_zero_re*). For every $N\ge1$, every complex Dirichlet character $\chi$ modulo $N$ and every $s\in\mathbf C$,

\[
0<\Re s<1,\qquad L(s,\chi)=0
\quad\Longrightarrow\quad\Re s=1/2.
\tag{1.3}
\]

5. **Primitive Dirichlet zeros in the critical strip** (*LFunction_eq_zero_re_of_isPrimitive*). For every $N\ge1$ and every primitive complex Dirichlet character $\chi$ modulo $N$, (1.3) holds for every $s\in\mathbf C$.

The third and fourth statements include imprimitive characters.

### 1.3. Literature inputs

The specialized forms of the literature inputs used below are recorded here. Their hypotheses and applications are treated in the indicated sections; none is an assumption that the family on the new host already satisfies the desired geometric interfaces.

**Input 1.2 (controlled abelian principalization).** Jaulent [Jau, §6, Thm. 5 and the proof of Lemma 6, including its application of Prop. 4; pp. 7–8 of the author's version] supplies abelian principalization for a totally real Galois extension of $\mathbf Q$ with trivial ray modulus. For an $\ell$-primary class the construction first permits a real cyclotomic $\mathbf Z_\ell$-layer whose compositum with the given field is unramified over it; subsequent real cyclic $\ell$-extensions have prime conductors chosen by Chebotarev outside the specified finite set, including $\ell$. The real place is completely split. In §5.2 this construction is applied to a finite list of real radical ideals, and passage to the full cyclotomic conductor is shown not to introduce ramification above the old support.

**Input 1.3 (Dirichlet explicit-formula estimate).** Under the rational-base assumptions, for any Dirichlet character $\chi$ modulo $Q$ and $u\ge2$,

\[
\sum_{p\le u}\chi(p)\log p
=\mathbf1_{\{\chi=\chi_{\rm principal}\}}u
+O\!\left(\sqrt u\,\log^2(2Qu)\right).
\tag{1.4}
\]

The constant is absolute, and imprimitive characters are permitted. This follows from Montgomery–Vaughan [MV, Ch. 13, Thm. 13.7, p. 425, eqs. 13.19–13.20], whose estimate is stronger, on removing higher prime powers and imprimitive Euler factors. Its application by character orthogonality is given in §6.

**Input 1.4 (prime-element counting).** We use the following specialization of Kai [Kai, Thm. 3.1.1, eqs. 3.2–3.3]. Let $L$ be a fixed number field of degree $n$, take $\mathfrak a=\mathcal O_L$, and let $\mathcal C$ be a convex open body contained in an archimedean region of size $Y$. Put $Z=Y^n$. For a unit residue class modulo $\mathfrak q_x$, write $Q_x=N\mathfrak q_x$. The range

\[
Q_x<\exp(c_L\sqrt{\log Z})
\tag{1.5}
\]

is allowed, and the log-norm-weighted prime-element sum in that class is

\[
\frac{w_L}{2^{r_1}\pi^{r_2}h_LR_L\,\varphi_L(\mathfrak q_x)}
\int_{\mathcal C}
[1-\chi_{\rm exc}(z;1)|N(z)|^{\beta_{\rm exc}-1}]\,dz
+O_L\!\left(Z e^{-c_L'\sqrt{\log Z}}\right).
\tag{1.6}
\]

The exceptional term is absent when there is no exceptional zero. By [Kai, Thm. 2.3.1], the exceptional character and its zero are real. Constants depend only on the fixed field, not on the growing modulus. Section 8 uses the extended-modulus theorem rather than the logarithmic-modulus range of [Kai, Thm. 1.2.1].

**Input 1.5 (odd-prime cohomological determinant).** Gambheera–Popescu [GP, §7.3, Lemmas 7.22–7.23 and the exact sequence 7.25] give two finite quadratically presented modules with determinants equal to a smoothed special value and its smoothing factor. The exact sequence relates them to the indicated $H^2$ and $H^1$-torsion groups; the rank-zero length is the difference of the determinant valuations plus the torsion length. This part of the result does not require vanishing of the Iwasawa $\mu$-invariant. For odd $\ell$, after adjoining $\mu_\ell$ and descending by integral averaging over a group of order dividing $\ell-1$, the precise consequence used in §11.2 is

\[
\operatorname{length}_{\mathbf Z_\ell}
\epsilon_n H^2_{\rm et}(\mathcal O_{E,S_0}[1/\ell],\mathbf Z_\ell(n))
=v_\ell(w_n(E))+v_\ell(D_{0,n}),
\qquad n>1,
\tag{1.7}
\]

where $\epsilon_n$ is the rank-zero sign idempotent, $w_n(E)=|H^0(E,\mathbf Q/\mathbf Z(n))|$, and $D_{0,n}$ is the determinant of multiplication by the unsmoothed special value on that sign.

**Input 1.6 (all-primes equivariant determinant).** Dasgupta–Kakde–Silliman [DKS, Thms. 1 and 3] give, for a finite abelian CM extension $L/k$, with $S$ the minimal infinite-and-ramified set and $T$ an admissible smoothing set, a square presentation of the specified Ritter–Weiss module whose minus determinant is a unit times $\Theta^T_{S,L/k}(0)$, integrally also at $2$. Section 11.3 uses this all-primes statement.

**Input 1.7 (full-divisor compact support).** Burns–Kurihara–Sano [BKS, §2B, pp. 1534–1535] give the full-divisor compact-support convention and its $T$-modification. The comparison used in §11.3 for totally imaginary $L$ with $2$ inverted is

\[
C_{\rm fin}\longrightarrow C_{\rm full}
\longrightarrow \mathbf Z_2[S_\infty(L)][-1]
\longrightarrow C_{\rm fin}[1],
\qquad
C_{\rm fin}=R\Gamma_{\rm et}(\mathcal O_{L,S_*},\mathbf Z_2(1))[1].
\tag{1.8}
\]

The degree-one sequence retains the complex-place divisor term. The $T$-modified transpose surjects onto the unmodified transpose, and the ordinary étale identification concerns $C_{\rm fin}$, not $C_{\rm full}$.

**Input 1.8 (integral smoothing and weight congruences).** We use the Deligne–Ribet integral smoothing and weight-congruence statements over totally real fields in the formulation of Banaszak–Popescu [BP, Thms. 2.3–2.4]. For the admissible smoothing set $T$ of §11.2, the smoothed special values $\Theta^T_{S_0,E/k}(1-n)$ are integral in the specified group rings. The specialization in §11.3 sends $h\in\operatorname{Gal}(E(\mu_{2^m})/k)$ to $\chi_2(h)^{1-n}\bar h$ modulo $2^q$; for $m\ge q$ it yields the determinant congruence with $\Theta^T_{S_*,E/k}(1-n)$ in the sign quotient. The two smoothing characteristics and specialization of the minus sign are justified there.

**Input 1.9 (quadratic large sieve).** Heath-Brown [HB, Thm. 1, p. 237] gives, for every $\eta>0$ and every complex sequence $(u_n)$,

\[
\sum_{\substack{m\le M\\m\ {\rm odd,\ squarefree}}}
\left|\sum_{\substack{n\le N\\n\ {\rm odd,\ squarefree}}}
u_n\left(\frac{n}{m}\right)\right|^2
\ll_\eta(MN)^\eta(M+N)\sum_n|u_n|^2.
\tag{1.9}
\]

The squarefree restriction is removed for the application in §4.2 by decomposing the summation variable as $2^\alpha h^2r$.

We also use the classical analytic theory of finite-order Hecke characters: continuation, functional equations, Euler products and nonvanishing on $\Re s=1$. Only degree-one Dirichlet factors and degree-two monomial factors over $k$ occur in the fixed packet. The specialized arithmetic and automorphic facts used from the rational-base argument are recorded in Appendix B.

### 1.4. The invariant-character case

Let $\tau$ be the nontrivial automorphism of $k/\mathbf Q$, and let $G_k$ denote the absolute Galois group of $k$, viewed as an index-two subgroup of $G_{\mathbf Q}$.

**Proposition 1.10.** If $\psi^\tau=\psi$, Theorem 1.1 follows directly from the rational-base assumptions.

**Proof.** Regard $\psi$ as a finite character of $G_k$. Choose a lift $\sigma$ of $\tau$ and choose $z$ with $z^2=\psi(\sigma^2)$. Define $\chi|_{G_k}=\psi$ and $\chi(\sigma)=z$. Invariance under $\tau$ gives the conjugation relation, and the square relation gives multiplicativity across the two cosets. The image is finite and the kernel is open, so $\chi$ is a finite continuous character of $G_{\mathbf Q}$.

The two extensions are $\chi$ and $\chi\epsilon_k$, where $\epsilon_k$ is the quadratic character of $k$. Induction gives

\[
\operatorname{Ind}_{G_k}^{G_{\mathbf Q}}\psi=\chi\oplus\chi\epsilon_k.
\tag{1.10}
\]

By Artin reciprocity over $\mathbf Q$, these are Dirichlet characters. Artin formalism, including the local Euler factors, gives

\[
L_k(s,\psi)=L(s,\chi)L(s,\chi\epsilon_k).
\tag{1.11}
\]

Assumption (1.2) gives the asserted nonvanishing. The only pole is at $s=1$ for the trivial $k$-character. In an imprimitive presentation, the finitely removed Euler factors have the form $1-u(N\mathfrak p)^{-s}$, with $|u|=1$; their zeros have real part zero and do not change the asserted half-plane. The critical-strip conclusion follows by applying the same nonvanishing to the conjugate character and the functional equation as in §13. $\square$

The remaining construction concerns the non-invariant case.

### 1.5. The fixed finite-image packet

Choose $F_\psi$ to contain the class fields of $\psi$ and $\psi^\tau$. Then $F_\psi/k$ is abelian and $F_\psi/\mathbf Q$ is Galois, with an abelian subgroup of index at most two. The parallel-sign assumption means that the two real conjugations act identically on the character pair. Complex conjugation in this normal closure is consequently central, and $F_\psi$ is totally real or CM according to the common sign.

The fixed CM overfield $M_0$ is constructed in §5. Its Galois group $G_0$ has the same abelian-index-two property. The associated packet consists of its irreducible representations with their regular multiplicities. The Clifford decomposition, which gives degree-one Dirichlet factors and degree-two monomial Hecke factors of $k$, is established in §4.1. The induced character $\operatorname{Ind}_k^{\mathbf Q}\psi$ occurs in the regular representation of this quotient. The selector and final criterion do not assume the desired nonvanishing of any degree-two factor.



## 2. Outline of the argument

The proof adapts the compact rational-base comparison of arithmetic lattices and analytic prime errors to a real quadratic base. Its central feature is that the growing CM extension serves the geometric construction, whereas the analytic packet belongs to a fixed quotient. The two are connected by an exact count of Frobenius powers. Neither the increasing degree nor the additional ramification introduced for the marked Hecke operators is absorbed into a fixed constant.

### 2.1. The fixed base and the analytic reduction

The initial field $F_\psi$ contains the class fields of the character and its conjugate under $k/\mathbf Q$. The fixed arithmetic choices in §§5.1–5.2 precede the quadratic selector. Real radical ideals above the old support are principalized in a controlled real abelian extension, and the passage to full cyclotomic conductors is arranged not to introduce new ramification above that support. One computes the relative different after this extension and chooses its real generator $\eta$. This handles wild ramification as well as tame ramification. Two fresh odd cyclotomic primes, used for independent towers, are included in the fixed base.

The abelian subgroup of index two in $G_0$ gives a packet of irreducible representations of degree at most two, including the desired induced character. Its regular character detects the identity class by a weighted sum of traces. Section 4.1 attaches two weighted remainders, $R_{d,G_0}(x)$ and $R_{d,1}(x)$, to the packet and to the scalar case. At each prime power $p^e$, the weights contain the factor $1-\chi_d(p)^e$; the packet weight also detects the identity Frobenius power in the fixed quotient. The ramified prime $d$ itself contributes for every positive exponent. Removal of fixed Euler factors, normalization at one, and integration of the prime sum give a Mellin transform whose residues are the differences of untwisted and twisted zero orders.

For a hypothetical zero $\rho$ with $1/2<\Re\rho<1$, fix $\beta$ and $Y$ with $1/2<\beta<\Re\rho$ and $Y>|\Im\rho|$. Section 4.2 uses the quadratic large sieve and the functional equations of the fixed degree-at-most-two factors to choose a prime $d$ in the required progression such that all twisted factors are nonzero in $\beta\le\Re s\le1$, $|\Im s|\le Y$. This precedes all scale-dependent auxiliary prime choices. Section 4.3 proves a long-window principle and a one-sided Landau criterion for the polar functions obtained from the packet and the scalar case.

### 2.2. The growing host and its CM places

After the selector supplies $K=\mathbf Q(\sqrt{-d})$, the host is $E_s=KM_s$, with $M_s$ the compositum of $F_\psi$ and the cyclotomic field. Its growing Galois group is a central extension of the fixed quotient. Section 5 supplies the relative different, full different, half-idele and periods. The action on the CM places need not be abelian.

At each scale §6 selects $O(\log x)$ additional split rational primes. The Dirichlet explicit-formula input estimates sums in residue classes and with quadratic characters. A finite average restores the even-order condition required by the marked Hecke operators, and bounds the aggregate contribution of exceptional primes. The independent odd towers of §7 supply thick-set spacing, and the thick set is lifted along all auxiliary fibers. Top and thick places belong to different central cosets. Section 7 also gives all the required short Frobenius arcs and local ramification thresholds.

The uniform host envelope is

\[
Q_{\rm size}=\exp(C_0(\log x)^2).
\]

After the host and thick set have been chosen, the long-window argument selects a secondary scale $x_1$. Section 8 supplies prime elements in a fixed number field, in the required congruence classes and archimedean windows. The modulus may vary. Retaining and estimating the exceptional-zero term in the prime-element theorem avoids any zero-free assumption for that field.

### 2.3. The relative family and arithmetic input

Section 9 constructs the coefficient lattices, splitting and weight characters, Harish-Chandra parameters, Bessel systems, and Filling datum. Admissibility and fitting are established for these same objects. This adapts the rational-base construction of columns, theta chains and sufficiently many forms to the relative host.

Section 10 constructs prescribed-scalar frames on the half-lattices, with two fixed coprime scalars, and bounds the vacuum log-height. It computes periods in every archimedean and prime-adic embedding. The Frobenius pairings and jets use the noncommutative action on the CM type rather than an abelian substitute. The auxiliary pairs, sharp comparison maps, exchange identities and normalized exchange scalar arise on these same lattices.

The finite good projector gives a Bessel main term with coefficient one and near-full rank in the finite rows. The marked-column operators use the even-order condition from §6; a prime without the required marking does not receive the corresponding gain. The exceptional primes enter the short-height and index budgets. The six quantities used in the final determinant comparison thus refer to the same family, lattices and pairings.

The all-level arithmetic interfaces of §§5.7–5.9 supply the Galois attachments and local labels for the entire surrounding spectrum, together with value families and finite interpolation. Section 11 gives a single integer $X_{\rm rel}(E,t)$ bounding the rank-zero cocycle lengths before the coefficient prime and torsion depth are chosen. At odd primes it uses the rank-zero cohomological determinant; at two it retains the complex-place divisor contribution and uses an integral sign quotient. Detection, separation and triangular elimination give one fitted family indexed simultaneously by the prime-adic identifications. The product formula is applied to this family.

### 2.4. The determinant and the analytic contradiction

Section 12 begins with the exact prime-power count on the CM places, including the prime $d$ and the noncommutative Frobenius pairings. It identifies the geometric remainder with a combination of the two fixed remainders of §4. The logarithmic main terms and their constants cancel with their prescribed coefficients.

The subsequent numerical estimates pay for the common denominators, relative frames and vacuum heights, exchange and ratio-height bounds, fitted family and marked-column indices. The extra exceptional-prime contribution satisfies $E_{\rm bad}\le fa x^{-48}$, entering the short-height and finite-index budgets. The determinant comparison bounds one squared covolume from the short-family construction and from the product formula. Cancellation of the common main height gives

\[
m\,\mathrm{Rem}\le faL^5,\qquad L=x^\epsilon,\qquad m\asymp\sqrt x.
\]

The long-window result supplies $x_1$ with

\[
Q_{\rm size}^{304}\le x_1\le
\exp\!\bigl(C_{\rm win}^2(\log x)^4\bigr).
\]

With the exact two-scale identity and the thick density, the growing degree cancels. For every sufficiently large real $x$ this gives

\[
R_{d,G_0}(x)\le x^{-1/2+8\epsilon}.
\]

Here $8\epsilon<\beta-1/2$. The real residues above $\beta$ are nonnegative by the selector and analyticity at and beyond one. The one-sided criterion implies that the Mellin transform is analytic in $\Re s>\beta$. But the untwisted packet has a zero at $\rho$ and all twisted factors are nonzero there; the residue is nonzero. This contradiction yields right-half-plane nonvanishing. Section 13 applies the argument also to $\bar\psi$ and uses the functional equation.

The dependency interfaces, together with their rational-base counterparts, are summarized below.

| Section | Output used later | Rational-base counterpart in [CT] |
|---|---|---|
| §§5.1–5.2 | Fixed principalizers, new relative different, fixed quotient | Chapter 3; principalization is proved here |
| §4 | Fixed packet, selector, long window, one-sided criterion | Chapters 1–2 |
| §§5.3–5.6 | CM host, different, half-idele, periods | Chapter 3 |
| §6 | New split primes, even-order marking, total exceptional loss | Chapters 3–5; varying support is treated here |
| §7 | Scales, thick density, short arcs, local thresholds | Chapter 3 |
| §8 | Fixed-field prime-element windows | Chapter 3; the relative windows are proved here |
| §9 | Lattices, Filling, Bessel systems, admissibility and fitting | Chapters 5–7 |
| §10 | Frames, periods, jets, exchange, good projector and marked columns | Chapters 5–9 |
| §§5.7–5.9 and 11 | All-level Galois data, value families, common cocycle integer, fitted twists | Chapters 10 and 12 |
| §12 | Exact Frobenius count, budgets, determinant and analytic contradiction | Chapters 4, 8–11 and 13 |
| §13 | Main theorem and functional-equation conclusion | Chapter 13 |

At every handoff the next step uses the objects constructed in the preceding steps; in particular, a dimension identity for a substitute space is not used as an identity for a theta map.



## 3. Notation and conventions

Unless another convention is stated locally, Frobenius elements are arithmetic Frobenius elements. All finite places are nonarchimedean; $Nv$ denotes the cardinality of the residue field of a finite place. Complex conjugation on a CM field is denoted by $c$ or by an overbar. In formulas involving a prime-adic embedding, the embeddings are composed in the order written, not permuted by commutativity. Valuations used for lengths are normalized in the coefficient discrete valuation ring; $v_\ell(\ell)=1$. A subscript $+$ denotes the positive part, $z_+=\max(z,0)$. All logarithms are natural unless a base is explicitly written.

The following table records the principal notation. Local variables in individual lemmas are identified in their statements. The order of choices and fixed numerical constants are collected in Appendix A.

| Symbol | Meaning | First definition |
|---|---|---|
| $k,\tau$ | Real quadratic base and its nonidentity automorphism | §1 |
| $\psi,\psi^\tau,\bar\psi$ | Target finite-order Hecke character, Galois translate, complex conjugate | §1 |
| $F=F_\psi$ | Fixed normal closure of the field cut out by $\psi$ | §5.1 |
| $M_0,G_0$ | Fixed CM field and its Galois group over $\mathbf Q$ | §4.1, §5 |
| $\pi,d_\pi$ | An irreducible representation of $G_0$ and its dimension | §4.1 |
| $\rho,\beta,Y$ | Hypothetical zero, left edge and height of the zero-free rectangle | §4.2 |
| $d,K,\chi_d=\chi_K$ | Fixed prime discriminant parameter, imaginary quadratic field $\mathbf Q(\sqrt{-d})$, quadratic character | §4 |
| $S_0$ | Fixed excluded rational-prime support in the analytic sums | §4.1 |
| $\lambda_{d,G_0},\lambda_{d,1}$ | Fixed-packet and scalar prime-power coefficients | §4.1 |
| $S_{d,G_0},S_{d,1}$ | Weighted partial sums | §4.1 |
| $R_{d,G_0},R_{d,1}$ | Centered remainders | §4.1 |
| $\kappa_{d,G_0},\kappa_{d,1},\ell_d$ | Fixed centering constants and logarithmic-derivative constant | §4.1 |
| $N_0$ | Fixed conductor after principalization and fixed auxiliary factors | §5 |
| $\eta$ | Fixed generator of the relative different | §5 |
| $q,r$ | Two distinct fixed tower primes | §5, §7 |
| $q_i,K_x$ | Additional scale-dependent split primes and their number | §6 |
| $\mathcal B_x$ | Primes not covered by the required quadratic nonresidue condition | §6 |
| $x,\epsilon,L,b$ | Main scale, small positive exponent, $L=x^\epsilon$, exponential scale $b$ | §6, §7 |
| $m,R,\kappa,t,\rho_{\rm grid}$ | Number of steps, row rank, column rank, auxiliary rank difference, half-band size (written $\rho$ locally in §§7–10) | §7.1 |
| $N,B,M,C,E$ | Growing conductor, cyclotomic field, $FB$, $BK$, $MK$ | §5, §7 |
| $G_s,\mathcal C,H$ | $\operatorname{Gal}(M/\mathbf Q)$, its central kernel over $G_0$, top group $H=\mathcal C$ | §7 |
| $\operatorname{Top},\operatorname{Thick}$ | Tops and thick CM places | §7 |
| $T_H,H_{\rm thick}$ | Cardinalities of these two sets | §12.1, (12.1)–(12.2) |
| $f,D_E,D_{\rm rt},\Delta_E$ | CM degree, absolute degree $2f$, root discriminant, absolute discriminant | §5, §9 |
| $Q_{\rm size}$ | Quasipolynomial host bound | §5, §7 |
| $h_2,J_{\rm round},\Delta_{\rm grid}$ | Half-gap, rounding tolerance, grid gap $2h_2$ | §5, §7 |
| $H_{\rm arc},h_{\rm pack}$ | Short-arc and packing lengths | §7 |
| $Q_q$ | Order of the principal $q$-tower | §7 |
| $g_N,\gamma_N,\varpi_N$ | Cyclotomic, relative-to-$K$ and full different generators | §5 |
| $\alpha_N,M_\omega$ | Half-codifferent idele and character modulus | §5 |
| $s_0,u_0,t_\sigma,\Omega_{\rm big}$ | Finite splitting-character root, CM normalization, conjugate jet scale, period constant | §5.6, §10.3 |
| $L_{\rm fix},m_x,Q_x$ | Fixed field for prime elements, integer modulus, its ideal norm | §8 |
| $x_1,a,b_1,b_2$ | Second scale, rounded multiple of $N$ near $xb$, rounded thick and thin weights | §7, §9 |
| $w_{\rm nom},w_j,S_w$ | Nominal weight, grid weight, sum of logarithmic nominal weights | §9.1 |
| $g_0,g_1,g,\pi_G,\mathfrak M$ | Chosen primes, their product, half-generator and chosen-place modulus | §9 |
| $T_w,\omega_w,\mu_j^0,\upsilon_{U(1)}$ | Local character, tame weight character, global grid character, Weil character | §9.2 |
| $I,d_B,H_I$ | Number of Bessel coordinates, formal degree product, coordinate-count logarithm | §9.3 |
| $\varkappa_\tau$ | Real basis scaling (distinct from column rank $\kappa$) | §9.3 |
| $P_{\rm col},\pi_{\rm col}$ | Fixing prime and its half-generator | §9.4 |
| $\mathcal G,\mathcal E_*,\mathcal E_{\mathscr S}$ | Finite reduction group and the two Filling energies | §9.4 |
| $J_E,Q_{\rm fr},c_*,C_{\rm rel}$ | Relative half-lattice and fixed frame/coordinate integers | §10.1 |
| $c_N,n_{\rm aux},C_N$ | Half selector, its norm, coprime cyclotomic-frame scalar | §10.2 |
| $T_j$ | Live left Frobenius pairing permutation | §10.4 |
| $c_{\rm loss},A_\sigma,\rho_p,F(p)$ | Jet depth loss width, clearing factor, local formal exponent, summed local ask | §10.5 |
| $Q_\theta,\theta$ | Auxiliary tame level and twist | §10.6 |
| $c_\theta,\kappa_{\rm square}$ | Exchange scalar and fixed square constant | §10.7 |
| $D=d_{\rm row},\mathcal T_0$ | Row dimension and selected finite translates | §10.8 |
| $r_p,d_p,n_\ell,\Lambda$ | Marking cutoff, fixed-quotient order, cycle length and marked-place set | §10.9 |
| $\mathcal B_{\rm bad},\operatorname{loss}_{\rm new}(p)$ | Unserved exceptional primes and enlarged local loss | §10.9 |
| $\mathcal S_{\ell,\mathcal O},X_{\rm rel},J_{\rm lev}$ | Raw Tate cocycle module, common bounding integer, finite-level clearing integer | §11 |
| $\operatorname{Det}(E,\ell)$ | Depth-independent finite detector | §11.5 |
| $c_{{\rm r},\ell},R_\ell,\beta_\ell,M_\ell$ | Local ratio, row, denominator and depth budgets | §11.7 |
| $\operatorname{Ask},A_{\rm main},\operatorname{Rem}$ | Prime-power ask, common top main term, total remainder | §12.3 |
| $C_{\rm win},t_0$ | Fixed long-window constant and logarithmic window start | §12.4.1 |
| $B_0,\mathcal B,\mathcal L$ | Denominator and determinant allowances | §12.4.2 |
| $E_{\rm bad},A'_p,q_{\rm rat}$ | Total exceptional marking allowance, allowed loss, rational scaling | §12.4.4 |
| $\operatorname{jetSize},\operatorname{dirCost},\mathrm{MainH}$ | Jet size, cost of one direction, main height $m\kappa\,\mathrm{dirCost}$ | §12.5.1 |
| $D,n,\delta,h$ | Row dimension, number of selected rows, index allowance, short height | §12.5.2 |



## 4. The analytic criterion

### 4.1. The fixed packet and its analytic functions

Let $M_0/\mathbf Q$ be the fixed Galois CM field constructed in §5, containing $k$ and abelian over $k$. Put

\[
G_0=\operatorname{Gal}(M_0/\mathbf Q),\qquad
A=\operatorname{Gal}(M_0/k).
\]

Class field theory identifies $\psi$ with a character of $A$. The fixed principalization and the abelian composita over $\mathbf Q$ preserve the commutativity of $A$. The growing layers will enter only as central extensions of $G_0$.

Since $A$ is abelian of index two, Clifford theory gives a simple description of $\operatorname{Irr}(G_0)$. The action of $G_0/A$ on the characters occurring upon restriction to $A$ has orbits of size one or two. An orbit of size two gives an irreducible representation $\operatorname{Ind}_A^{G_0}\xi$ of degree two. A character in an orbit of size one extends to $G_0$, yielding the degree-one representations. Thus each $\pi\in\operatorname{Irr}(G_0)$ has degree $d_\pi\le2$. Its Artin $L$-function is a Dirichlet $L$-function in degree one and a finite-order Hecke $L$-function over $k$ in degree two. In the latter case the inducing character is nontrivial, so the finite part is entire. Only the trivial representation has a simple pole at one; no general Artin holomorphy conjecture is used.

Artin induction gives

\[
L_{\mathbf Q}\!\left(s,\operatorname{Ind}_A^{G_0}\psi\right)
=L_k(s,\psi).
\tag{4.1}
\]

Every irreducible $\pi$ occurs in the regular representation with multiplicity $d_\pi>0$. Its character identity is

\[
\mathbf1_{\{g=1\}}
=\frac1{|G_0|}\sum_\pi d_\pi\operatorname{tr}\pi(g).
\tag{4.2}
\]

Consequently every irreducible factor of the target function occurs in this fixed packet. Classical finite-order Hecke theory applies to each factor: the characters are unitary of finite order, the Euler products converge absolutely and are nonzero in $\Re s>1$, and nontrivial factors have the usual continuation, functional equation and nonvanishing on $\Re s=1$.

**Fixed bad primes and the quadratic prime.** Let the fixed modulus $N_{\rm base}$ be divisible by $55440=\operatorname{lcm}(5040,18480)$ and include all fixed ramified primes, the two tower primes $q,r$, and the remaining fixed primes required to split in the construction. Let $S_0$ be its prime support; the later growing auxiliary support is not added to $S_0$.

We choose a prime $d$ satisfying

\[
d\equiv N_{\rm base}/2-1\pmod {N_{\rm base}},
\qquad d\nmid\operatorname{disc}(M_0),
\tag{4.3}
\]

and the specified compatible fixed conditions, after the fixed extensions and $q,r$ have been chosen. Since $16\mid N_{\rm base}$, we have $d\equiv7\pmod8$. For every odd $p\mid N_{\rm base}$, $-d\equiv1\pmod p$. The prime two also splits in $K_d=\mathbf Q(\sqrt{-d})$. Thus the primitive quadratic character $\chi_d$ of discriminant $-d$ is locally trivial at every $p\in S_0$. Proposition 4.1 will show that the additional zero-avoidance condition can be imposed simultaneously.

For $p\notin S_0$, let $\bar F_p$ be the arithmetic Frobenius conjugacy class of $M_0/\mathbf Q$. In particular $\bar F_d$ is defined. For $e\ge1$, set

\[
\begin{aligned}
\lambda_{d,1}(p^e)&=\log p\,[1-\chi_d(p)^e],\\
\lambda_{d,G_0}(p^e)&=\lambda_{d,1}(p^e)
                     \mathbf1_{\{\bar F_p^{\,e}=1\}} .
\end{aligned}
\tag{4.4}
\]

Both weights are zero on non-prime-powers and on powers of primes in $S_0$. They are nonnegative and bounded by $2n$ at the argument $n$. In particular,

\[
\lambda_{d,1}(d^e)=\log d,\qquad
\lambda_{d,G_0}(d^e)=\log d\,\mathbf1_{\{\bar F_d^{\,e}=1\}}.
\tag{4.5}
\]

These formulas include every $e\ge1$; the value $\chi_d(d)=0$ is not a group element.

The two norm primes $g_0,g_1$ chosen later split completely in $E_s$. Hence $\chi_d(g_i)=1$ and all their powers have zero coefficient in (4.4). Excluding these primes in the local comparison changes neither the analytic series nor its constants and remainder. The same observation applies to any later prime explicitly required to split in $K_d$. Other varying primes must be retained in the series.

**The Mellin transform and its residues.** Remove the Euler factors in $S_0$ from $L_\pi$ and, for the trivial factor alone, multiply by $s-1$ to remove its simple pole. Denote the result by $\widetilde L_\pi^{S_0}$. Since $d$ is unramified in $M_0$, every $\pi\otimes\chi_d$ is nontrivial. Define

\[
\begin{aligned}
Q_{d,G_0}(s)
&=\frac1{|G_0|}\sum_\pi d_\pi
\left(
\frac{(\widetilde L_{\pi\otimes\chi_d}^{S_0})'}
     {\widetilde L_{\pi\otimes\chi_d}^{S_0}}
-\frac{(\widetilde L_\pi^{S_0})'}{\widetilde L_\pi^{S_0}}
\right)(s)-\frac1{|G_0|},\\
\kappa_{d,G_0}&=Q_{d,G_0}(1).
\end{aligned}
\tag{4.6}
\]

The packet is closed under conjugation, so $\kappa_{d,G_0}$ is real. Nonvanishing on the line one makes it finite. At primes in $S_0$ the quadratic character is locally trivial, so the removed twisted and untwisted Euler factors agree individually. Removing them leaves the difference of logarithmic derivatives unchanged.

At $p=d$, $\pi$ is unramified and the inertia invariants of $\pi\otimes\chi_d$ vanish. The twisted local factor is therefore one. The contribution of this prime to the difference of logarithmic derivatives is

\[
\sum_{e\ge1}\operatorname{tr}\pi(\bar F_d^e)\log d\,d^{-es}.
\]

Together with (4.2), this yields exactly (4.5), without an additional factor of two.

For $\Re s>1$, the absolutely convergent series and (4.2) give

\[
\sum_n\lambda_{d,G_0}(n)n^{-s}
=Q_{d,G_0}(s)+\frac{s}{|G_0|(s-1)}.
\tag{4.7}
\]

The equality $s/(s-1)=1+1/(s-1)$ accounts both for the subtracted constant in (4.6) and for the pole normalization of the trivial factor. Define

\[
\begin{aligned}
S_{d,G_0}(x)&=\sum_n\lambda_{d,G_0}(n)(1/n-1/x)_+,\\
R_{d,G_0}(x)&=S_{d,G_0}(x)-\frac{\log x}{|G_0|}
-\kappa_{d,G_0}.
\end{aligned}
\tag{4.8}
\]

Initially for $\Re s>2$, termwise integration gives

\[
\int_n^\infty(1/n-1/x)x^{-s}\,dx=\frac{n^{-s}}{s(s-1)}.
\]

The logarithmic term cancels exactly, and hence

\[
\Phi_{d,G_0}(s)
=\int_1^\infty R_{d,G_0}(x)x^{-s}\,dx
=\frac{Q_{d,G_0}(s)/s-\kappa_{d,G_0}}{s-1}.
\tag{4.9}
\]

The apparent singularity at one is removable. At $\rho\ne0,1$ the residue is

\[
\operatorname{Res}_{s=\rho}\Phi_{d,G_0}(s)
=\frac{\sum_\pi d_\pi
\left(\operatorname{ord}_\rho\widetilde L_\pi^{S_0}
-\operatorname{ord}_\rho\widetilde L_{\pi\otimes\chi_d}^{S_0}\right)}
{|G_0|\rho(1-\rho)}.
\tag{4.10}
\]

Indeed the residue of $Q_{d,G_0}$ has the opposite order of subtraction, and dividing by $\rho(\rho-1)$ reverses the sign again. For nonreal $\rho$ the conclusion needed below is nonvanishing of this residue, not positivity. For a real $u\in(0,1)$ its denominator $u(1-u)$ is positive.

All finite-order local eigenvalues have absolute value one, so the zeros of the removed Euler factors lie on $\Re s=0$. The logarithmic derivatives are meromorphic; (4.9) thus extends meromorphically to the plane, has at most simple poles in $\Re s>0$, and is analytic in a neighborhood of each point of $\Re s\ge1$. The function $E_{d,G_0}(v)=R_{d,G_0}(e^v)$, $v\ge0$, is real and measurable. From $0\le\lambda(n)\le2n$ one obtains $|E_{d,G_0}(v)|\le Ce^v$.

For the scalar packet $G_0=1$ use the same $S_0$. The individual cancellation of the removed Euler factors yields

\[
\kappa_{d,1}=-1-\ell_d,\qquad
\ell_d=\gamma-\frac{L'}{L}(1,\chi_d)\in\mathbf R,
\tag{4.11}
\]

where $\gamma$ is Euler's constant. This scalar identity is the rational-base normalization recorded in Appendix B; equations (4.6)–(4.10) establish the fixed noncommutative packet analogue directly by the regular-character identity.

### 4.2. Quadratic twists avoiding zeros in a fixed rectangle

**Proposition 4.1.** Fix the packet of §4.1, a compatible prescribed prime progression, $\beta>1/2$, and $Y<\infty$. There are arbitrarily large primes $d$ in this progression such that each $L(s,\pi\otimes\chi_d)$ is nonzero in

\[
\beta\le\Re s\le1,\qquad |\Im s|\le Y.
\tag{4.12}
\]

In particular, $d$ can be fixed before the growing layers are chosen.

**Proof.** Exclude the finitely many fixed ramified primes. For a fixed $\pi$, all these primitive twists have the same gamma factor $G(s)$ since $d\equiv7\pmod8$ fixes the infinite type. Write $L_d(s)$ for the finite part and

\[
\Lambda_d(s)=Q_d^{s/2}G(s)L_d(s),\qquad Q_d\ll_\pi d^2.
\tag{4.13}
\]

In degree one the conductor grows only by $d$; in degree two the original representation is unramified at the new prime $d$ and the quadratic twist contributes one conductor exponent in each dimension, giving growth by $d^2$. All other local conductors are fixed. The completed function is entire and satisfies

\[
\Lambda_d(s)=\varepsilon_d\Lambda_d^*(1-s),\qquad
|\varepsilon_d|=1,
\tag{4.14}
\]

with the same gamma factor $G$ for the dual.

The Dirichlet coefficients of the original function, its reciprocal and its dual are respectively $a(n)\chi_d(n)$, $b(n)\chi_d(n)$ and $a^*(n)\chi_d(n)$. The three fixed coefficient sequences satisfy $|c(n)|\le\tau(n)^C$. At unramified primes this follows from Euler factors of degree at most two with unit-modulus roots and their reciprocals. At the fixed ramified primes the same degree bound applies. At $d$ the twist has no inertia invariants, so all coefficients divisible by $d$ vanish, exactly as expressed by $\chi_d(n)=0$. Thus the coefficient sequences to which the mean-value estimate is applied are independent of $d$.

Let $W$ be the inverse Mellin transform of $G$ and define

\[
\theta_{c,d}(t)=\sum_{n\ge1}c(n)\chi_d(n)W(nt).
\tag{4.15}
\]

Standard vertical-line estimates for gamma factors and shifting the line give, for every $\delta>0$ and $A>0$,

\[
W(u)\ll_\delta u^{-\delta}\quad(0<u\le1),\qquad
W(u)\ll_Au^{-A}\quad(u\ge1).
\tag{4.16}
\]

The real gamma parameters are zero or one, so no pole is crossed in shifting to an arbitrary positive real part.

The mean-value input is the quadratic large sieve (1.9). To remove its squarefree restriction, write uniquely in a block $n\asymp N$

\[
n=2^\alpha h^2r,\qquad h,r\ {\rm odd},\quad r\ {\rm squarefree}.
\]

Fix $\alpha,h$. Then $r\asymp N/(2^\alpha h^2)$ and

\[
\chi_d(n)=\chi_d(2)^\alpha\chi_d(r)\mathbf1_{(d,h)=1}.
\]

As $d$ is prime, the indicator merely deletes rows from the outer large-sieve sum, leaving the inner coefficients unchanged. The factor $\chi_d(2)^\alpha$ has modulus one. Apply (1.9) to these rows and then the triangle inequality in $\ell^2(d)$ over $\alpha,h$. The estimates

\[
\sum_{\alpha,h}\sqrt{XN/(2^\alpha h^2)}
\ll\sqrt{XN}\log(2N),\qquad
\sum_{\alpha,h}N/(2^\alpha h^2)\ll N
\]

and absorption of divisor functions and logarithms in arbitrarily small powers give

\[
\left\|\sum_{n\asymp N}c(n)\chi_d(n)W(nt)
\right\|_{\ell^2(d\le2X)}
\ll_\eta (XN)^\eta\sqrt{(X+N)N}\,
             \sup_{u\asymp Nt}|W(u)|.
\tag{4.17}
\]

Quadratic reciprocity expresses $\chi_d(r)$ as the Jacobi symbol in the sieve: in this progression $d\equiv3\pmod4$, and the character of discriminant $-d$ on positive integers equals $(r/d)$ at $r$. Restricting to the specified prime progression only decreases the left side.

Choose $T=C_\pi X$ so that $Q_d\le T^2$ for $X\le d\le2X$. By (4.16), summing (4.17) over dyadic blocks gives, after relabeling the arbitrarily small parameter $\eta>0$,

\[
\sum_{X\le d\le2X}|\theta_{c,d}(t)|^2
\ll_\eta X^{1+\eta}t^{-1-\eta}
\qquad(1/T\le t\le1).
\tag{4.18}
\]

For $t\ge1$ the sum decays faster than any fixed power. More explicitly, the two terms in the block sum are $\sqrt X\,t^{-1/2-\eta}$ and $t^{-1-\eta}$. The latter is no larger in order since $t^{-1}\le T\ll X$.

Put

\[
I_{c,d}=\int_{1/T}^\infty|\theta_{c,d}(t)|\,\frac{dt}{\sqrt t},
\qquad J_d=I_{a,d}+I_{b,d}+I_{a^*,d}.
\tag{4.19}
\]

Applying Cauchy's inequality in $d$ and integrating (4.18) gives, for every $\eta>0$,

\[
\sum_{X\le d\le2X}J_d\ll_\eta X^{1+\eta}.
\tag{4.20}
\]

The sieve is used separately for each of the three integrals at length of order $T\asymp X$.

By (4.14), the Mellin reflection for the entire completed function, with no polar term, is

\[
\theta_{a,d}(t)=
\varepsilon_dQ_d^{-1/2}t^{-1}
\theta_{a^*,d}(1/(Q_dt)).
\tag{4.21}
\]

Split the Mellin integral for $G(s)L_d(s)$ at $1/T$ on the line $\Re s=1/2$, and apply (4.21) on the smaller interval. Since $T/Q_d\ge1/T$, this yields

\[
|G(s)L_d(s)|\le I_{a,d}+I_{a^*,d}.
\tag{4.22}
\]

Define the analytic function on $\Re s\ge1/2$ by

\[
F_d(s)=G(s)^2-G(s)L_d(s)
\int_{1/T}^\infty\theta_{b,d}(t)t^{s-1}\,dt.
\tag{4.23}
\]

If $J_d\le T^{\eta_0}$, then uniformly in $y\in\mathbf R$,

\[
|F_d(1/2+iy)|\ll T^{2\eta_0}.
\tag{4.24}
\]

On the right boundary $\Re s=2$, absolute convergence of the reciprocal Dirichlet series gives

\[
F_d(s)=G(s)L_d(s)\int_0^{1/T}\theta_{b,d}(t)t^{s-1}\,dt.
\]

The divisor bound and (4.16) imply $\theta_{b,d}(t)\ll t^{-5/4}$. Since $G(2+iy)L_d(2+iy)$ is uniformly bounded, it follows that

\[
|F_d(2+iy)|\ll T^{-3/4}.
\tag{4.25}
\]

Gamma decay, the functional equation, and (4.23) show that for each fixed $d$, $F_d$ is bounded on the closed strip $1/2\le\Re s\le2$. The boundary constants above are independent of $d$. The three-lines theorem therefore gives

\[
|F_d(\sigma+iy)|
\ll T^{2\eta_0-(\sigma-1/2)/2}
\qquad(1/2\le\sigma\le2).
\tag{4.26}
\]

Choose $0<\eta_0<(\beta-1/2)/8$. In the rectangle (4.12) the right side tends to zero. If $L_d(\rho)=0$ there, (4.23) would give $F_d(\rho)=G(\rho)^2$. But $G$ is analytic and nonvanishing on the compact rectangle and its modulus has a strictly positive minimum. This is impossible for sufficiently large $T$. Every $d$ with $J_d\le T^{\eta_0}$ is therefore good for this factor.

Finally take $\eta=\eta_0/4$ in (4.20). Markov's inequality bounds the number of bad primes by $O(X^{1-3\eta_0/4})$. The union over the finitely many $\pi$ satisfies the same bound. The prescribed fixed progression contains asymptotically $X/(\varphi(N_{\rm base})\log X)$ primes in $[X,2X]$, with additional compatible conditions incorporated into the fixed modulus. Thus every sufficiently large such interval contains a good prime. $\square$

This proof uses only classical finite-order Hecke theory, the quadratic large sieve, the three-lines theorem and the prime number theorem for a fixed progression. It does not require the rational-base GRH assumptions or a zero-density estimate for degree-four products. The chosen $d$ may depend on the fixed packet, $\beta,Y$ and the fixed progression, but remains unchanged throughout the growing construction.

### 4.3. The long window and one-sided Landau criterion

**Definition 4.2.** A real measurable function $E(v)$ on $[0,\infty)$ is called polar here if $|E(v)|\le Ce^v$ and its transform

\[
\Phi(s)=\int_0^\infty E(v)e^{(1-s)v}\,dv\qquad(\Re s>2)
\]

extends meromorphically to the plane with at most simple poles in $\Re s>0$ and is analytic in a neighborhood of every point of $\Re s\ge1$.

Section 4.1 proves that both $E_{d,G_0}$ and $E_{d,1}$ are polar.

**Proposition 4.3 (long window).** For two fixed polar functions $E,E'$, there is a threshold $t_*$ depending only on them such that

\[
t\ge t_*,\quad0\le X\le e^t
\quad\Longrightarrow\quad
\exists u\in[t,t^2]\colon E(u)-XE'(u)\le e^{-t}.
\tag{4.27}
\]

**Proof.** The closed disk of center $4$ and radius $3$ lies in $\Re s\ge1$. By pointwise analyticity and compactness, choose one $R\in(3,4)$ such that both transforms are analytic on a slightly larger disk of center $4$ and radius $R$. Cauchy's estimates give a fixed $M$ such that for all integers $j\ge0$,

\[
\left|\int_0^\infty v^je^{-3v}E(v)\,dv\right|,\quad
\left|\int_0^\infty v^je^{-3v}E'(v)\,dv\right|
\le Mj!R^{-j}.
\tag{4.28}
\]

The initial integrals converge absolutely in $\Re s>2$ and permit repeated differentiation; the moments on the left are the derivatives, up to sign, at $4$. Increasing $t_*$, we can bound $M$ and both growth constants by $t$.

If (4.27) fails, put

\[
F(v)=E(v)-XE'(v)-e^{-t},\qquad j=\lceil t^2/9\rceil.
\]

Then $F(v)>0$ on $[t,t^2]$ and $F(v)\ge-e^{2t}e^v$ on the whole half-line for sufficiently large $t$. Pointwise,

\[
e^{7t}e^{-Rv}+e^{2t-t^2}e^{-v}+e^{-3v}F(v)\ge0.
\tag{4.29}
\]

For $0\le v<t$ the first term dominates the possible negative term because $R<4$; for $v>t^2$ the second term does so; on the middle interval $F>0$.

Multiply by $v^j$ and integrate, using (4.28) and $\int_0^\infty v^je^{-av}\,dv=j!/a^{j+1}$. Dividing the nonnegative result by $j!$ bounds it above by

\[
\frac{e^{7t}}{R^{j+1}}+e^{2t-t^2}
+\frac{t(1+X)}{R^j}-\frac{e^{-t}}{3^{j+1}}.
\tag{4.30}
\]

The ratios of the first three terms to the absolute value of the last are bounded respectively by

\[
e^{8t}(3/R)^{j+1},\qquad
e^{3t-t^2}3^{j+1},\qquad
6te^{2t}(3/R)^j.
\]

Since $R>3$ and $j=t^2/9+O(1)$, all three ratios tend to zero uniformly in $0\le X\le e^t$. Thus (4.30) is eventually negative, a contradiction. $\square$

**Proposition 4.4 (one-sided Landau criterion).** Let $\beta>0$, let $E$ be polar, and suppose

\[
E(v)\le e^{(\beta-1)v}\qquad(v\gg1).
\tag{4.31}
\]

If the residue $r(u)$ of its transform at every real $u>\beta$ is nonnegative, then the transform has no poles in $\Re s>\beta$.

**Proof.** Add a sufficiently large nonnegative integrable function of bounded support so that

\[
F(v)=e^{(\beta-1)v}-E(v)+\text{the bounded-support correction}
\]

is nonnegative on the whole half-line. In the initial right half-plane its Laplace transform is

\[
\Psi(s)=\frac1{s-\beta}-\Phi(s)+H(s),
\tag{4.32}
\]

where $H$ is entire. Since $F=O(e^{\max(1,\beta-1)v})$, the abscissa of convergence $\sigma_c$ is bounded above. If it equals $-\infty$, the conclusion already follows.

If a nonnegative Laplace transform were analytic at its real abscissa of convergence $\sigma_c$, its Taylor expansion at a real point slightly to the right of $\sigma_c$ would have a disk of convergence extending to the left of $\sigma_c$. The Taylor series in the leftward direction has nonnegative exponential moments as its terms. Monotone convergence interchanges the sum and integral, proving convergence of the original integral at some $\sigma<\sigma_c$, a contradiction. This is the Landau positivity argument needed here.

Suppose $\sigma_c>\beta$. Formula (4.32) is meromorphic at $\sigma_c$ with at most a simple pole. Positivity excludes a removable singularity. The nonnegative integral cannot tend to negative infinity from the right, so the residue must be strictly positive. But by (4.32) that residue is $-r(\sigma_c)\le0$, a contradiction. Consequently $\sigma_c\le\beta$, and the nonnegative integral is analytic on $\Re s>\sigma_c$. Formula (4.32) now proves analyticity of $\Phi$ in $\Re s>\beta$. $\square$

In particular the real-residue hypothesis concerns the entire real half-line $u>\beta$. The residue at a nonreal point is not required to have a sign. The rational-base provenance of the two propositions is recorded in Appendix B.



## 5. The CM host

The constructions below take place in number fields, integer rings, fractional ideals and finite ideles. Sections 9–10 use the same lattices, generators and normalizations throughout. Section 6 supplies the varying rational primes.

### 5.1. The fixed normal closure and real radical ideals

Let $K_\psi/k$ be the class field cut out by $\psi$ and let $\tau$ be the nontrivial automorphism of $k/\mathbf Q$. Put

\[
F=K_\psi K_\psi^\tau=F_\psi.
\]

Then $F/\mathbf Q$ is Galois, $F/k$ is abelian and $\psi$ factors through $\operatorname{Gal}(F/k)$. If both signs are even, $F$ is totally real. If both are odd, the two complex conjugations have the same image in $\operatorname{Gal}(K_\psi/k)$, since the faithful character defining this cyclic quotient takes both to $-1$. The same holds in the conjugate factor. Consequently complex conjugation in $\operatorname{Gal}(F/\mathbf Q)$ is central with totally real fixed field. Thus $F$ is totally real or CM.

Choose a fixed integer $N_{\rm pre}$ divisible by $55440=\operatorname{lcm}(5040,18480)$, every rational prime ramified in $F$, and the complete conductor of its maximal abelian subfield $F^{\rm ab}/\mathbf Q$. Set

\[
B_{\rm pre}=\mathbf Q(\zeta_{N_{\rm pre}}),\quad
M_{\rm pre}=FB_{\rm pre},\quad L=M_{\rm pre}^+,\quad
S=\{p:p\mid N_{\rm pre}\}.
\]

The field $M_{\rm pre}$ is Galois CM and $L$ is Galois and totally real. The quadratic extension $M_{\rm pre}/L$ is unramified at every finite place. Indeed, for a rational prime $p$ choose $a\in\{3,5\}$ different from $p$. The subfield $\mathbf Q(\zeta_a)$ is unramified at $p$, while global conjugation acts nontrivially on it. Consequently conjugation belongs to no inertia group at $p$ and its order-two subgroup has trivial intersection with inertia.

For a field $T$ Galois over $\mathbf Q$, denote the product of its prime ideals above $p$ by $\mathfrak R_{T,p}$. The preceding observation gives

\[
\mathfrak R_{L,p}\mathcal O_{M_{\rm pre}}
=\mathfrak R_{M_{\rm pre},p}\quad(p\in S).
\tag{5.1}
\]

### 5.2. Principalization and full cyclotomic closure

We apply Input 1.2 with base $\mathbf Q$, totally real Galois extension $L$ and trivial ray modulus. The real place splits completely in $L$; the empty finite modulus is squarefree and prime to every class prime.

**Lemma 5.1.** There is a fixed multiple $N_{\rm pr}$ of $N_{\rm pre}$ such that, with $B_{\rm pr}=\mathbf Q(\zeta_{N_{\rm pr}})$ and $M_{\rm pr}=M_{\rm pre}B_{\rm pr}$, the extension $M_{\rm pr}/M_{\rm pre}$ is unramified above $S$ and for every $p\in S$ there is a real algebraic integer $\lambda_p$ satisfying

\[
\lambda_p\mathcal O_{M_{\rm pr}}=\mathfrak R_{M_{\rm pr},p}.
\tag{5.2}
\]

**Proof.** Decompose the finitely many classes $[\mathfrak R_{L,p}]$ into primary components. For an $\ell$-primary component the principalization construction first passes to $LF_0$, where $F_0$ is a finite real cyclotomic $\mathbf Z_\ell$-layer and $LF_0/L$ is unramified. This preliminary field comes from the intersection of the cyclotomic tower and the Hilbert class field. The subsequent real cyclic $\ell$-extensions have prime conductors $q',q''$. The Chebotarev choices allow these primes to avoid $S$, $\ell$, and all previously chosen primes. The exceptional replacement involving $L[i]$ does not occur since $L$ is totally real and $L[i]/L$ is not split at infinity.

Make these finitely many applications independently over the original $L$, then take the compositum of their real abelian fields. Every $\mathfrak R_{L,p}$ becomes principal; choose a generator $\lambda_p$ in that totally real field.

The cyclic $\ell$-extensions of prime conductors $q',q''$ lie in $\mathbf Q(\zeta_{q'})$ and $\mathbf Q(\zeta_{q''})$. Their ramification is tame, and the full cyclotomic fields ramify only at the respective prime conductors. Prime divisors of $q'-1$ or $q''-1$ do not introduce new ramification.

For a preliminary $\mathbf Z_\ell$-layer at an old prime $\ell$, the full tame factor is already in $B_{\rm pre}$. If $Q_a$ is the degree $\ell^a$ real layer, then for odd $\ell$

\[
\mathbf Q(\zeta_\ell)Q_a=\mathbf Q(\zeta_{\ell^{a+1}}).
\]

At $\ell=2$ the corresponding identity is $\mathbf Q(i)Q_a=\mathbf Q(\zeta_{2^{a+2}})$. Thus passing to the full conductor of $F_0$ adds nothing to $M_{\rm pre}F_0$, which is unramified above $S$ by base change from $LF_0/L$. If $\ell\notin S$, then $L$ is unramified at $\ell$ while every nontrivial $\mathbf Z_\ell$-layer is totally ramified there. Its intersection with the Hilbert class field of $L$ is therefore $L$, so the preliminary layer may be omitted. In any event the full $\ell$-power conductor would ramify only outside $S$.

Take $N_{\rm pr}$ to be the least common multiple of $N_{\rm pre}$ and all the conductors used. Every factor of $M_{\rm pr}/M_{\rm pre}$ is unramified above $S$. By (5.1), $M_{\rm pr}/L$ is unramified there as well, and

\[
\lambda_p\mathcal O_{M_{\rm pr}}
=\mathfrak R_{L,p}\mathcal O_{M_{\rm pr}}
=\mathfrak R_{M_{\rm pr},p}.
\]

The generated ideals are integral, so the real generators are algebraic integers. Each exponent in (5.2) is exactly one. $\square$

Define $d_p$ from the relative different after this extension:

\[
\mathfrak D_{M_{\rm pr}/B_{\rm pr}}
=\prod_{p\in S}\mathfrak R_{M_{\rm pr},p}^{d_p},\qquad
\eta=\prod_{p\in S}\lambda_p^{d_p}.
\tag{5.3}
\]

The support lies in $S$, since the original relative extension was unramified elsewhere and unramified extensions remain so under base change. The exponent is constant over primes above $p$ because both fields are Galois over $\mathbf Q$ and their automorphisms preserve the different. Thus $\eta$ is a fixed nonzero real algebraic integer with

\[
\eta\mathcal O_{M_{\rm pr}}=\mathfrak D_{M_{\rm pr}/B_{\rm pr}}.
\tag{5.4}
\]

No tameness assumption is made, nor is the new $d_p$ identified with the old different exponent. Locally when $M_{\rm pr}/M_{\rm pre}$ is unramified, transitivity gives instead

\[
d(M_{\rm pr}/B_{\rm pr})=
d(M_{\rm pre}/B_{\rm pre})
-e(M_{\rm pr}/B_{\rm pr})d(B_{\rm pr}/B_{\rm pre}).
\]

Identity (5.2) handles the required exponent whether or not wild inertia remains.

### 5.3. Conductors and quantitative size

Choose two fixed distinct odd primes $q,r$ outside $N_{\rm pr}$ and put $N_0=N_{\rm pr}qr$. Set $M_0=F\mathbf Q(\zeta_{N_0})$. By Proposition 4.1 choose a prime $d>64$ in the reduced progression

\[
d\equiv N_0/2-1\pmod{N_0},\qquad K=\mathbf Q(\sqrt{-d}).
\tag{5.5}
\]

The residue is coprime to $N_0$, so Dirichlet's theorem applies. Since $16\mid N_0$, $d\equiv7\pmod8$ and $\operatorname{disc}(K)=-d$. Every prime dividing $N_0$ splits in $K$: for odd $p$ we have $-d\equiv1\pmod p$, and at two the discriminant is one modulo eight. This includes every rational prime at most $11$; the factor $18480$ in $N_0$ provides the small-prime splitting and packing conditions of Fact B.4.

Fix $0<\epsilon<1/100$, put $L_x=x^\epsilon$ and $b=\exp(L_x)$, and use the ranks

\[
m=2^{\lceil\log_2\sqrt x\rceil},\qquad
R\asymp x^5,\qquad \kappa=R+1-m,\quad t=5R.
\]

Section 6 selects $K_x=\lceil1000\log x\rceil$ distinct primes $q_i\in[x^4,2x^4]$, congruent to one modulo $N_0d$ and with the prescribed exact $2$-part of $q_i-1$. These primes lie outside $N_0d$ and split in $K$. Every active prime $p\le x^{100}$, meaning $\chi_K(p)=-1$, is a quadratic nonresidue at some $q_i$. Section 6 also bounds the total contribution of uncovered active primes beyond $x^{100}$.

With the spacing exponents $S,c$ of the fixed towers put

\[
N=N_0q^Sr^c\prod_{i=1}^{K_x}q_i,\qquad
B=\mathbf Q(\zeta_N),\quad M=FB,\quad C=BK,\quad E=MK.
\tag{5.6}
\]

Here $q^S\asymp x^{11(q-1)}$, the short-return horizon $H_{\rm arc}$ is a sufficiently large fixed constant times $(\log x)^2$, and $r^c\asymp H_{\rm arc}$. All old bad-prime conductor exponents, including the $2$-primary exponent, remain fixed.

Choose a sufficiently large fixed $C_0$ and set

\[
Q_{\rm size}=\exp(C_0(\log x)^2),\quad
h_2=\lceil Q_{\rm size}^{100}\rceil,\quad h=2h_2,\quad
J_{\rm round}=\lceil Q_{\rm size}^{201}\rceil.
\tag{5.7}
\]

Beyond a fixed threshold,

\[
N,\ [E: \mathbf Q],\ f=[E: \mathbf Q]/2,\ \operatorname{rd}(E)\le Q_{\rm size},
\qquad\log|\Delta_E|\le Q_{\rm size}^2.
\tag{5.8}
\]

Indeed the new primes contribute at most $(4000+o(1))(\log x)^2$ to $\log N$, the $q$-tower contributes $O(\log x)$, and the $r$-tower contributes $O(\log\log x)$. Also $[E: \mathbf Q]=2[F:F^{\rm ab}]\varphi(N)$; the root-discriminant bound is proved in §5.5. Choose $C_0$ first with a fixed positive margin, then choose the constant in $H_{\rm arc}$. Changing the latter affects only the $O(\log\log x)$ term from $r^c$, so only the starting threshold increases.

The weight grid of §9 uses the gap and rounding tolerance in (5.7). Enlarge the fixed constant in $H_{\rm arc}$ until its half-length suffices for the packing base $13$ and all required fixed powers of $Q_{\rm size}$; in particular $H_{\rm arc}$ exceeds every required $\log_\ell(h_2^3)$. All fixed powers of $Q_{\rm size},h_2,J_{\rm round}$ are $b^{o(1)}$. The data depend on the fixed $k,\psi$, packet and previously fixed $\beta,Y,\epsilon$. The principalizers and $d$ are chosen before $x$, and the constants are independent of the chosen $q_i$ and $x$.

### 5.4. Integral lattices, abelian subfields and embeddings

At primes in $S$, $C/C_{N_0}$ is unramified. At every other finite prime $E_{N_0}/C_{N_0}$ is unramified. Locally at least one extension is therefore étale on integer rings, making their integral tensor product normal. Their generic tensor product is a field: $E_{N_0}\cap C=C_{N_0}$ because the full maximal abelian conductor of $F$ was absorbed in $N_0$. Consequently

\[
\mathcal O_E=\mathcal O_{E_{N_0}}
\otimes_{\mathcal O_{C_{N_0}}}\mathcal O_C,\qquad
\mathfrak D_{E/C}=\eta\mathcal O_E.
\tag{5.9}
\]

The trace pairing, relative different, and chosen relative half-ideal commute with this base change. If $J_0$ denotes the relative trace-self-dual half-codifferent at the fixed bottom, then

\[
J_E=J_0\otimes_{\mathcal O_{C_{N_0}}}\mathcal O_C.
\tag{5.10}
\]

Choose one $K$-prime above each old rational prime in the relative different, assigning $J_0$ the negative different exponent on that half and zero on the conjugate half. Then $J_0\bar J_0=\mathfrak D_{E_{N_0}/C_{N_0}}^{-1}$, giving self-duality for the trace-Hermitian pairing. This ideal contains the integer ring and need not be principal or free of rank one. Section 10 constructs two coprime relative tight frames at the fixed bottom and extends them using (5.10). The constants are fixed and the new cyclotomic primes contribute no relative different.

Every rational prime ramified in $M$ splits in $K$, and $d$ is unramified in $M$. The coprime-discriminant theorem gives

\[
\mathcal O_E=\mathcal O_M\otimes_{\mathbf Z}\mathcal O_K.
\tag{5.11}
\]

An integral $\mathbf Z$-basis of $\mathcal O_M$ is an $\mathcal O_K$-basis of $\mathcal O_E$. Neither monogenicity nor a height bound for an arbitrary basis is needed. As in §5.1, the factors $\mathbf Q(\zeta_3),\mathbf Q(\zeta_5)$ show that $E/E^+$ and $B/B^+$ are unramified at all finite places. The CM type $\Phi$ consists of the embeddings inducing one fixed embedding of $K$.

For finite Galois $T/\mathbf Q$ and abelian $A'/\mathbf Q$,

\[
(TA')^{\rm ab}=T^{\rm ab}A'.
\tag{5.12}
\]

Write the Galois group as a fiber product over the common quotient. Every commutator has second coordinate one. Conversely, lift $g,h\in\operatorname{Gal}(T/\mathbf Q)$ into the fiber product; their commutator is $([g,h],1)$. Hence its derived group is precisely $[\operatorname{Gal}(T/\mathbf Q),\operatorname{Gal}(T/\mathbf Q)]\times\{1\}$, proving (5.12). It follows that

\[
M^{\rm ab}=B,\qquad E^{\rm ab}=C.
\tag{5.13}
\]

Every root of unity in $E$ lies in $C$. We have $C\subseteq\mathbf Q(\zeta_{Nd})$ and $[C:B]=2$. Since $4\mid N$, the roots in $\mathbf Q(\zeta_{Nd})$ are exactly $\mu_{Nd}$. A root in $C$ whose order did not divide $N$ would force $\zeta_d\in C$, contradicting $[B(\zeta_d):B]=d-1>2$. Therefore

\[
\mu(E)=\mu_N.
\tag{5.14}
\]

The field $E/k$ remains abelian. Its Galois group over $\mathbf Q$ has an abelian subgroup of index two, and the argument of §4.1 again bounds all irreducible dimensions by two. The character $\psi$ still occurs over $k$.

Put $N_{\rm core}=N_0q^Sr^c$. The intersection $\mathbf Q(\zeta_{\prod_iq_i})\cap E_{N_{\rm core}}$ is $\mathbf Q$, since a common field is abelian with conductor dividing two coprime conductors. Thus the added Galois fiber is the central direct factor $\prod_i(\mathbf Z/q_i\mathbf Z)^\times$. The top and thick sets of §§6–7 and 9–10 are pulled back along the entire fiber; their relative density is unchanged. Conjugation invariance follows from centrality rather than commutativity of $\operatorname{Gal}(E/K)$.

At a ramified prime different from $d$, the local Galois group fixes $K$ because the prime splits in $K$. The CM sign is constant along its local orbits. At $d$, (5.5) gives $d^2\equiv1\pmod{N_0}$ and $d\not\equiv-1\pmod{N_0}$, so $d^j\not\equiv-1\pmod{N_0}$ for any $j\ge0$.

For an inert prime $p$ unramified in $E$, choose a local embedding and Frobenius $F_p$. The odd paired embedding is obtained by left multiplication by $F_p^jc_E$, whose cyclotomic projection is $-p^j$. At $d$ use the pure $K$-inertia element to obtain projection $-d^j$. These local identities enter the tight-frame Gram calculation. Conjugate jets are indexed by composition of embeddings; $F_p$ is not commuted with arbitrary elements of $\operatorname{Gal}(E/K)$.


### 5.5. Different generators and uniform bounds

Choose compatible roots and put

\[
g_N=\frac{N}{\prod_{p\mid N}(1-\zeta_p)},\qquad
\gamma_N=\eta g_N.
\tag{5.15}
\]

The element $g_N$ generates the cyclotomic different. If $p^a$ exactly divides $N$, the valuations at a prime above $p$ of $N$ and $1-\zeta_p$ are respectively $a\varphi(p^a)$ and $p^{a-1}$, and the other factors are local units. The difference is $p^{a-1}(a(p-1)-1)$, the cyclotomic different exponent. Both $g_N$ and $N/g_N$ are integral.

Writing $w=\omega(N)$, conjugation gives $\bar g_N=\rho_N g_N$, where $\rho_N=(-1)^w\prod_{p\mid N}\zeta_p$. This root has a square root $u_N\in\mu_N$: the odd-order factors are squares in their respective odd-order groups, while $-1$ is a square because $4\mid N$ (the factor $\zeta_2$ is also $-1$). Define

\[
\theta_N=u_Ng_N,\qquad
\varpi_N=\sqrt{-d}\,\eta\theta_N.
\tag{5.16}
\]

Then $\theta_N$ is real and $\bar\varpi_N=-\varpi_N$. Transitivity of differents, (5.9) and (5.11) give

\[
\mathfrak D_{E/K}=(\gamma_N),\qquad
\mathfrak D_{E/\mathbf Q}=(\varpi_N).
\tag{5.17}
\]

The trace pairings with $\gamma_N^{-1}\mathcal O_E$ and $\varpi_N^{-1}\mathcal O_E$ are integral and perfect. The ratio $\theta_N/g_N$ is a root of unity, so their absolute values coincide at each embedding. This assertion is not made for the unit $g_N/\Phi_N'(\zeta_N)$.

For every embedding $\sigma$, $4/p\le |1-\sigma(\zeta_p)|\le2$. Hence

\[
\frac{N}{2^w}\le|\sigma(g_N)|
\le\frac{N\operatorname{rad}(N)}{4^w}\le N^2.
\tag{5.18}
\]

As $2^w\le\operatorname{rad}(N)\le N$ and $\eta$ is fixed and nonzero, the generators $\gamma_N,\varpi_N$ and their inverses have logarithmic size $O_{\rm fixed}(\log N)=O_{\rm fixed}((\log x)^2)$ uniformly at every embedding. In particular their absolute values and reciprocals are bounded by $b$ beyond a fixed threshold.

Choose a fixed positive integer $C_{\rm fix}$ supported on $S$ with $C_{\rm fix}\eta^{-1}$ integral, and put

\[
M_\omega=C_{\rm fix}dN.
\tag{5.19}
\]

This choice of support is possible because the ideal of $\eta$ is supported on $S$. Both $M_\omega/\gamma_N$ and $M_\omega/\varpi_N$ are integral; for the latter use $d/\sqrt{-d}=-\sqrt{-d}$ and $N/g_N=\prod_{p\mid N}(1-\zeta_p)$. Thus $\log M_\omega=O_{\rm fixed}((\log x)^2)$ and its prime support is precisely that of $Nd$. This integer is used throughout the finite period and coefficient bounds.

Let $c_\eta$ be the fixed normalized absolute norm of $\eta$. Taking norms of the principal different gives

\[
\operatorname{rd}(E)=\sqrt d\,c_\eta N\prod_{p\mid N}p^{-1/(p-1)},
\qquad
\prod_{v\in\Phi}|v(\varpi_N)|=\operatorname{rd}(E)^f.
\tag{5.20}
\]

This proves the root-discriminant assertion in (5.8). The product identity is exact even if the real embeddings of $\eta$ have different signs.

### 5.6. Half-ideles and the period scale

For each rational prime in the support of $\mathfrak D_{E/K}$ choose one of its two $K$-primes. Retain the fixed old selections and choose either half at a new $q_i$. Let $\alpha_N$ be the finite idele equal to $\gamma_N^{-1}$ at all $E$-places above the selected $K$-prime and equal to one on its conjugate half and elsewhere. Then

\[
(\alpha_N\bar\alpha_N)\mathfrak D_{E/K}=\mathcal O_E.
\tag{5.21}
\]

This is an equality of fractional ideals. Its valuations are $\operatorname{Gal}(E/K)$-invariant since both the $K$-place selection and the different ideal are invariant. Pointwise invariance of the idele is not needed. By (5.19), $M_\omega\alpha_N$ is integral at every finite place. With the finite idele norm convention,

\[
|\alpha_N|_{\rm fin}=N(\mathfrak D_{E/K})^{1/2}
=\left(\frac{\operatorname{rd}(E)}{\sqrt d}\right)^f.
\tag{5.22}
\]

Since $55440\mid N$, the roots-of-unity hypothesis of Fact B.4 holds. For the splitting-character hypothesis of Fact B.5 take $\delta=1+\zeta_N$. It is a unit because $N$ has at least two prime divisors and $\Phi_N(-1)=1$. Moreover $\delta/\bar\delta=\zeta_N$ and $N_{E/K}(\delta)=N_{B/\mathbf Q}(\delta)^{[E:C]}=1$. Powers of $\delta$ realize all elements of $\mu(E)=\mu_N$ with this norm-one property. Fact B.5 gives an everywhere-unramified weight-one splitting character. Together with the anti-real scalar $-1/\sqrt{-d}$, the half-idele and the positive CM type, this gives the Weil datum in Fact B.6.

For this splitting character, choosing a positive integer $h'$ and a principal representative $y$ by Fact B.7 gives

\[
\chi_{\rm fin}(\alpha_N)^{h'}=N_{E/K}(\bar y)\in K.
\]

Thus all complex conjugates over $K$ have equal modulus, and the unitary part of the finite character has modulus one. If $s_0^f=\chi_{\rm fin}(\alpha_N)^{-1}$, then

\[
|\sigma(s_0)|^2=\operatorname{rd}(E)/\sqrt d.
\tag{5.23}
\]

The same ideal invariance gives, for every coefficient embedding $\iota: \mathbf C\to\mathbf C_p$ and every $\tau\in\Phi$,

\[
|\iota(s_0)|_p
=\left|\operatorname{adeleExtension}
(\iota\circ\Phi_\tau\circ\operatorname{conj},\alpha_N)\right|_p^{-1}.
\]

The $f$ factors in the product formula of Fact B.7 have equal $p$-adic norm. This holds even when $p\mid f$: it is an equality of valuations divided by $f$, not inversion of $f$ in a residue ring.

Choose the fixed CM elliptic curve with lattice $\Omega_0\mathcal O_K$. As $K$ has prime discriminant, its class number is odd by the genus-theoretic $2$-rank formula. Fact B.8 gives periods $\Omega_\sigma$, finite adeles and the theta-conjugation identity with area $|\Omega_\sigma|^2\sqrt d/2$. The Chowla–Selberg normalization in Fact B.9 supplies a nonzero algebraic $u_0$ which is a unit at every finite embedding. Combining the normalizations gives

\[
|\sigma(u_0)\Omega_\sigma|^2=\frac{4\pi^2e^{\mathrm{CS}(K)}}d.
\]

Define $t_\sigma=\sigma(s_0/u_0)\sqrt{2\pi/\sqrt d}/\Omega_\sigma$. It follows that

\[
|t_\sigma|^2=\Omega_{\rm big}^{-1},\qquad
\Omega_{\rm big}=\frac{2\pi e^{\mathrm{CS}(K)}}{\operatorname{rd}(E)}.
\tag{5.24}
\]

The factor $2\pi$ is fixed by this calculation. Because $u_0$ is a finite unit, the period factor $s_0/u_0$ has the same $p$-adic norms as $s_0$. These are the period identities required by the integral tight frames and theta jets (Fact B.10). The definitions throughout use $\gamma_N$ of (5.15), with no subsequent change of unit.

The absolute cyclotomic frame in §10 can select the halves by a trace-one element. Choose an odd integer $t_N$ by the Chinese remainder theorem, retaining the old residues and choosing the prescribed root of $dt_N^2\equiv-1\pmod p$ at each new odd $p\mid N$. Impose $t_N\equiv1\pmod4$. A representative satisfies $|t_N|\le2\operatorname{rad}(N)$. Then

\[
c_N=(1+t_N\sqrt{-d})/2,\quad c_N+\bar c_N=1,\quad
\operatorname{rad}(N)\mid c_N\bar c_N\le C_dN^2.
\]

At two the divisibility follows from $d\equiv7\pmod8$ and odd $t_N$. The two conjugate ideals are coprime. The element realizes the prescribed half choices while leaving the fixed relative lattice (5.10) and its frames unchanged.


### 5.7. Integral projection and Galois attachment at every level

Use the auxiliary pair $O$, labelled columns, nonzero projected vector and aptness conditions constructed in §10. Its fields are those of (5.6), integral module (5.11), half-lattice (5.21), and residue actions in those bases. Its infinity weights and finite types are those of the same construction.

For each chosen split place $w$, let $R_*$ dominate the total rank of the simultaneous residue-matrix blocks there. We may take $R_*=Rt$. The product embeds block diagonally into $\mathrm{GL}_{R_*}(k_w)$; the bound must concern the total rank rather than each block separately. For the chosen set $W$ define

\[
J_{\rm lev}=\prod_{w\in W}|\mathrm{GL}_{R_*}(k_w)|.
\tag{5.25}
\]

This integer clears the class-stabilizer orders. Such a stabilizer is finite. In an integral basis the kernel of reduction at an odd chosen prime lies in $1+p\operatorname{Mat}_j(\mathbf Z_p)$. This group is torsion-free: the $p$-adic logarithm is injective on it and carries a finite-order element to torsion in an additive characteristic-zero module. Thus the stabilizer injects into the residue group, whose order divides the corresponding factor of (5.25).

Let $U$ be the full smooth automorphic form space with the specified infinity type, fixed central character and local conditions at $W$. No additional level is imposed away from $W$. Let $e_c$ be the central projector for the selected finite residue representation and $Y=e_cU$. Its character formula has denominator the finite group order and algebraic-integer numerators. Moreover each lifted group element preserves the integral form lattice: it belongs to the compact local level, and its finite determinant-character factor has $\ell$-adic norm one. Therefore, for every coefficient prime $\ell$,

\[
J_{\rm lev}e_c(\text{integral form lattice})
\subseteq\text{integral form lattice}.
\tag{5.26}
\]

Preservation of the lattice by the lifted elements is essential in addition to integrality of character values.

For each subsequently allowed finite level $u$ away from the chosen bad set, take the intersection of $Y$ with the forms of level $u$. This includes every eigensystem newly ramified at $u$ with a nonzero vector in that intersection. Since $|W|\le2f$ and $Nk_w\le b^{11}$,

\[
\log J_{\rm lev}
\le\sum_{w\in W}R_*^2\log Nk_w
\le22f(Rt)^2\log b.
\tag{5.27}
\]

This realizes the base-level and integral-projection construction of Fact B.11 on the specified lattices.

For every nonzero eigensystem in each such space, attach a representation of its eigenform by Fact B.12, applicable over arbitrary CM fields with the specified Weil datum. The datum is constructed in §5.6; §10 supplies the regular infinity type and finite local form data. The label compatibility and parahoric calculation in Fact B.13 give the normalized labelled column, with the specified jump type, twisted label and exceptional inertia support. In particular, on the indicated tame inertia,

\[
(\rho(g)-a(g))(\rho(g)-1)=0,
\]

where $a$ is the inverse avatar of the auxiliary twist. These conclusions hold for every later level, with the same generic vector and packet as the row construction.

The order is the lattice and aptness data, the projected form space, the eigensystem at each later level, and its own attached representation. None of these steps requires $\operatorname{Gal}(E/\mathbf Q)$ to be abelian.

### 5.8. The local crystalline defect

Fact B.14 gives the local bound for a row-plus-string family of lattices under the specified field-fixing, jump and size hypotheses. We verify the field-fixing conditions for the present host instead of using a cyclotomic identification of the field.

At a chosen auxiliary coefficient prime $g_i$, the prime-element construction of §9 makes $g_i$ split completely in $E$. Every local embedding $E\to\overline{\mathbf Q}_{g_i}$ therefore has image in $\mathbf Q_{g_i}$, fixed pointwise by the absolute local Galois group. This supplies the field-fixing premise of the tame-type exponent estimate, with the same local predicate, representation, lattice and jumps as in §5.7.

If the coefficient prime $\ell$ lies outside the full ramification support, the embedded local extension is unramified over $\mathbf Q_\ell$, so absolute inertia fixes its image pointwise. This gives the unramified condition of the Kummer chart. The embedding comparison and the unramified crystalline estimate then apply. Since $2,3,5\mid N$, this branch has $\ell\ge7$.

The ramified branch has two distinct size requirements. First every ramified coefficient prime must satisfy $\ell\le\kappa t$. The new $q_i$ lie in $[x^4,2x^4]$, whereas $\kappa\asymp x^5$. All other ramified rational primes lie in the fixed support of $N_0d$. Hence the inequality holds uniformly after a fixed threshold. Increasing the $q$- and $r$-tower exponents introduces no new rational ramification prime. A prime inert in $K$ cannot be one of the new $q_i$.

Second the local ramification index $e$ must be at most $h_2$. At $q_i$ it equals $q_i-1$, at $q,r$ it equals $(q-1)q^S,(r-1)r^c$, at the old primes it is fixed, and at $d$ it equals two. Alternatively, the direct bound $e\le[E: \mathbf Q]\le Q_{\rm size}$ suffices.

The separate global inequality $D(t-1)<h_2^2$, with $D=[E: \mathbf Q]$, follows since $D,t\le Q_{\rm size}$ beyond a threshold and $h_2^2\ge Q_{\rm size}^{200}$. The gap is $h=2h_2$ and the rounding and jet tolerance is $J_{\rm round}=\lceil Q_{\rm size}^{201}\rceil$. Their logarithms and those of all required fixed powers of $h_2$ are $O((\log x)^2)$.

For the two jump-window centers put $b_1=\operatorname{roundUp}(a/x)$ and $b_2=\operatorname{roundUp}(a/x_1)$, rounding to multiples of $N$. Section 12 uses $C_{\rm win}=304C_0+10^6$ and $t_0=C_{\rm win}(\log x)^2$, so $x_1\ge Q_{\rm size}^{304}$ and $\log x_1=O((\log x)^4)$. Consequently $x_1/x$ exceeds every fixed constant times $h_2^3$. Since $a=\operatorname{roundUp}(xb)$ has logarithm $L_x+O(\log x)$ and $\log x_1=o(L_x)$, eventually $x_1<a/(1000h_2^3)$. The rounding errors, each smaller than $N$, are negligible, and

\[
99h_2^3\le b_2,\qquad
99(b_2h_2^3+b_2)\le b_1.
\]

These are the separate center inequalities of Fact B.14. Its other parameters are $W=4t$ and $\eta_{\rm window}=h_2^2+1$. The inequalities involving $(\kappa t)^2$, $W\kappa t$ and $\eta_{\rm window}$ follow from $h_2\gg(\kappa t)^2+t$; the displacement $\delta=O(Rh_2)$ is smaller than $\eta_{\rm window}$. The logarithmic bound $2\log(4b_1)<m$ follows from $\log a=O(L_x)$, $m\asymp\sqrt x$, and $\epsilon<1/100$. There is no requirement $x_1\le h_2$ or an upper bound for $x_1$ by a fixed power of $Q_{\rm size}$. The exceptional-prime sum of §6 remains valid with $\log x_1=O((\log x)^4)$: its error is $O((\log x)^8/x^{50})$, at most $x^{-49}$ beyond a threshold. The envelope $Q_{\rm size}$ continues to control the host, degree and root discriminant, not $x_1$.

The thick-set construction uses $H_{\rm arc}=C_H(\log x)^2$ with a sufficiently large fixed $C_H$. For $\ell\ne q$ the fixed $q$-tower gives the lifting-the-exponent contradiction for all $\ell\le\kappa t$, including $\ell=q_i$. For $\ell=q$, the $r$-tower has order exceeding $H_{\rm arc}$. At ramified primes different from $d$ the CM sign is constant on the local orbit by §5.4; at $d$ the fixed congruence excludes $-d^j=1$ on the old conductor. Thus all short-return and sign hypotheses hold.

Substituting these field-fixing statements and parameters into Fact B.14 gives its local estimate for the representations of §5.7: the row bound and the additional factor $1/t$ for each rank-one string. The local representation and its crystalline evaluation remain unchanged.

### 5.9. Value families and finite interpolation

Let $p=(\nu,z)$ be a ramified pair of §10 with $z\ge1$, infinity weights $c_\tau\ge z$, and the specified nontrivial tame characters at the chosen places. Let $\theta$ range over the tame anticyclotomic twists of squarefree auxiliary modulus $I$. Denote the twisted-to-untwisted Hecke-value ratio with the prescribed Euler factors removed by $\rho(\theta)$.

There are a finite index set $A_I$, norm-one finite ideles $u_a$, and coefficients $c_a$ integral away from $I$ such that

\[
F_I(\theta)=\sum_{a\in A_I}c_a\theta(u_a),\qquad
F_\varnothing(1)\ne0.
\tag{5.28}
\]

Put $m_0=0$ for $z\ge2$ and $m_0=1$ for $z=1$. Then

\[
F_I(\theta)=F_\varnothing(1)N(I)^{m_0}\rho(\theta)^{m_0+1}.
\tag{5.29}
\]

We construct the coefficients as follows. For $z\ge2$ use the theta lift $\Xi_\theta$ from definite $U(1)$ to $U(2z)$ with jet degrees $c_\tau-z$. Let $D_p$ be its denominator-clearing integer and put

\[
F_I(\theta)=J_{\rm lev}D_p^2\|\Xi_\theta\|^2/N(I)^{2z-1}.
\]

Expanding its finite class sum gives pairs of representatives and residue lifts. The twist enters only through their determinant ratios, giving $u_a$ in (5.28). The integral theta map of §§9–10 and the stabilizer integer (5.25) prove coefficient integrality away from $I$. The inner-product identity of Fact B.15 gives a nonzero proportionality factor times the required $L$-value, and (5.29) with $m_0=0$. The insertion factor at an unramified auxiliary place $v$ is

\[
\prod_{\varepsilon=\pm1}
\left(1-\frac{((\nu\theta)^{\rm base}(v))^\varepsilon}{Nv^z}\right).
\]

For $z=1$, put $c'_\tau=c_\tau-1$ and use the rank-two determinant period $\Lambda(\theta)$ of Fact B.16, with character $\nu\theta$ times the fixed $U(1)$ Weil character and with the prescribed modulus and tame part. The integral theta-jet construction gives one nonzero algebraic scalar $n_p$, independent of $I,\theta$ at the fixed degree, such that

\[
F_I(\theta)=\|J_{\rm lev}n_p\Lambda(\theta)\|^2
\]

has coefficients integral away from $I$. The normalizing scalar need not be a rational integer. The nonzero CM matching and insertion calculation of Fact B.16 give the nonzero empty value and (5.29) with $m_0=1$. Both constructions obtain their coefficients from the finite theta maps.

Fix a coefficient prime $\ell$ and $\iota: \mathbf C\to\mathbf C_\ell$. Hilbert 90 on finite ideles gives $y_a$ with $y_a/\bar y_a=u_a$; these are finite ideles, not global principal elements. For $s=\pm1$ set

\[
\operatorname{val}(I,\chi)=
\sum_a\iota(c_a)\chi(\operatorname{Art}_E(y_a)^{-s}).
\tag{5.30}
\]

The anticyclotomic condition gives independence of the Hilbert-90 lift. Reciprocity yields

\[
\operatorname{val}(I,\theta^{\rm invAvatar})
=\iota(F_I(\theta^s)).
\tag{5.31}
\]

Conversely every character arising from the norm-one idele group with the specified tame conditions and triviality at coefficient places comes from such a tame $\theta$ by Hilbert 90 and reciprocity (Fact B.17). The Artin elements in (5.30) belong to the abelianized Galois group of $E$.

Index the family characters by $(j,\varepsilon)\in\{0,1\}\times\{\pm1\}$. They are the continuous $\ell$-adic avatars of $\nu^\varepsilon$ with norm adjustment $-(z-j)$, and their Frobenius values give the indicated Euler factors. The insertion factors have $j=0$ for $z\ge2$ and $j=0,1$ for $z=1$. The empty value is nonzero by (5.28). The insertion relation and subadditivity of nonnegative valuation give

\[
v_\ell(\operatorname{val}(I\cup\{v\},\chi))
\le v_\ell(\operatorname{val}(I,\chi))+8C
\tag{5.32}
\]

under the specified bound $C$ for the character factors, of which at most four occur (Fact B.17).

At a chosen tame place $w$ not above $\ell$, the residue character takes a generator to $\alpha\ne1$ with $\alpha^{Nw-1}=1$. Put $n_w=Nw-1$. The identity

\[
n_w=(1-\alpha)\sum_{j=1}^{n_w-1}\sum_{a=0}^{j-1}\alpha^a
\]

gives $v_\ell(\alpha-1)\le v_\ell(Nw-1)$. The norm twist is unramified, proving the required estimate for every family character on the tame generator.

Finally let $v$ be ordinary additive valuation and $v^+=\max(0,v)$. The empty coefficients are integral, so $v(F_\varnothing(1))\ge0$. Since $N(I)$ is an $\ell$-adic unit, (5.29)–(5.31) give

\[
v(\operatorname{val}(I,\theta^{\rm invAvatar}))
=v(F_\varnothing(1))+(m_0+1)v(\rho(\theta^s)).
\]

If $v^+(\operatorname{val}(I,\theta^{\rm invAvatar}))\le
v^+(\operatorname{val}(\varnothing,1))+C$ with $C\ge0$, it follows that $v^+(\rho(\theta^s))\le C$. The argument uses ordinary valuation additivity before truncation.

The order of choices and dependence of constants are collected in Appendix A.



## 6. Auxiliary split primes, even-order marking and the total exceptional loss

### 6.1. Fixed and varying data

Fix $k,\psi$ and the principalized host $M_0$ of §5, with conductor parameter $N_0$, together with $K=\mathbf Q(\sqrt{-d})$. The integer $N_0$ is divisible by $55440$ and the fixed new odd primes $q,r$; $d\nmid N_0$ and all primes dividing $N_0$ split in $K$. All these choices precede $x$. Write $G_0=\operatorname{Gal}(M_0/\mathbf Q)$ and let $c_0$ be its central complex conjugation.

For $0<\epsilon<1/100$ fixed, put $L=x^\epsilon$, $b=e^L$, $m=2^{\lceil\log_2\sqrt x\rceil}$ and choose $R\in[x^5,3x^5]$, with $\kappa=R+1-m$ and $t=5R$. The short-return horizon $H_{\rm arc}$ is a fixed constant times $(\log x)^2$, with packing length $\lfloor H_{\rm arc}/2\rfloor$. The two fixed towers are those of §7, so that $q^S\asymp x^{11(q-1)}$ and $r^c\asymp(\log x)^2$.

The new primes $q_1,\ldots,q_{K_x}$ constructed below are distinct from one another and from $q,r$. With them the conductor and host are given by (5.6): $N=N(x)$, $M=M_0\mathbf Q(\zeta_N)$ and $E=MK$. These new split primes introduce absolute ramification, but leave the old relative different unchanged, as the added extension is unramified at the old ramified primes. The old $2$-primary exponent in $N_0$ is not increased.

### 6.2. The rational-base explicit formula

The five rational-base assumptions imply GRH for Dirichlet $L$-functions. The only rational-base analytic input here is (1.4), with an absolute error constant and with imprimitive characters allowed. The cited theorem of Montgomery and Vaughan gives the stronger error $O(\sqrt u\log u\log(Qu))$. Taking $T=u$ in the truncated explicit formula, GRH bounds the modulus of each zero's contribution by $\sqrt u/|\rho|$. The uniform zero count gives
\[
\sum_{|\operatorname{Im}\rho|\le u}\frac1{|\rho|}
=O(\log^2(2Qu)).
\]
Removing the imprimitive Euler factors and prime powers of exponent at least two costs no more than the error in (1.4). No GRH for any non-Dirichlet $L$-function is used.

Averaging (1.4) by character orthogonality modulo $M$ does not introduce a factor $\varphi(M)$ into the error: the coefficient $1/\varphi(M)$ cancels the number of characters. If every character in the average is multiplied by a nontrivial quadratic character of coprime modulus, there is no principal term and the same square-root error applies.

### 6.3. Simultaneous choice of the auxiliary primes

Set
\[
Y_{\rm aux}=x^{100},\qquad
K_x=\lceil1000\log x\rceil,\qquad
J_2=\log_2m\in\mathbf Z,\qquad Z=x^4.
\tag{6.1}
\]
Let $M_{\rm pool}=\operatorname{lcm}(N_0d,2^{J_2+2})$. Specify a reduced residue class $a_{\rm pool}$ modulo this integer by
\[
a_{\rm pool}\equiv1\pmod{N_0d},\qquad
a_{\rm pool}\equiv1+2^{J_2+1}\pmod{2^{J_2+2}}.
\tag{6.2}
\]
The conditions are compatible for sufficiently large $x$, since the exponent of $2$ in $N_0$ is fixed. We have $M_{\rm pool}\le C_{N_0,d}\sqrt x$. Let $\mathcal P$ be the primes in $[Z,2Z]$ belonging to this class. By (1.4) and partial summation,
\[
|\mathcal P|\asymp\frac{Z}{\varphi(M_{\rm pool})\log Z}
\gg_{N_0,d}\frac{x^{7/2}}{\log x}.
\tag{6.3}
\]

For an active prime $p\le Y_{\rm aux}$, that is, a prime with $\chi_K(p)=-1$, we have $p\nmid N_0d$: all primes dividing $N_0$ split in $K$, while $\chi_K(d)=0$. Also $p\ne2$, since $d\equiv7\pmod8$. Thus $p$ is odd and coprime to $M_{\rm pool}$.

Every $q'\in\mathcal P$ is $1$ modulo $4$, and quadratic reciprocity gives $(p/q')=(q'/p)$. Multiplying the characters modulo $M_{\rm pool}$ in (1.4) by the quadratic character modulo $p$ yields
\[
\#\{q'\in\mathcal P:(p/q')=-1\}
=\frac12|\mathcal P|+
O\!\left(\sqrt Z\log^2(2M_{\rm pool}pZ)\right).
\tag{6.4}
\]
Partial summation to remove the prime weights only improves the allowed error. Since $p\le x^{100}$ affects the bound only through $\log p$, the error relative to the main term is $O(x^{-3/2}\log^C x)$, uniformly tending to zero. For sufficiently large $x$, at least a third of $\mathcal P$ consists of primes for which $(p/q')=-1$.

Choose $K_x$ independent uniform samples from $\mathcal P$. The probability that a specified active prime is not covered is at most $(2/3)^{K_x}$. Applying the union bound also to repeated samples gives
\[
\Pr(\text{some active }p\le Y_{\rm aux}\text{ is uncovered, or a repetition occurs})
\le x^{100}(2/3)^{K_x}+\frac{K_x(K_x-1)}{2|\mathcal P|}<1.
\tag{6.5}
\]
Consequently there are distinct primes $q_1,\ldots,q_{K_x}\in\mathcal P$ such that
\[
\forall p\le Y_{\rm aux},\qquad
\chi_K(p)=-1\ \Longrightarrow\ \exists i: \ (p/q_i)=-1.
\tag{6.6}
\]
One may choose the lexicographically first increasing tuple satisfying this finite condition at each sufficiently large real $x$.

Since $q_i\equiv1\pmod d$, every $q_i$ splits in $K$ and is distinct from the fixed ramified primes. Although $q_i\le Y_{\rm aux}$, an active $p$ cannot equal $q_i$, so (6.4) has no degeneracy at the modulus $p$. In addition,
\[
v_2(q_i-1)=J_2+1.
\tag{6.7}
\]

### 6.4. The total loss at exceptional primes

Let $\mathcal B_x$ consist of primes not dividing $\prod_iq_i$ and satisfying $(p/q_i)=1$ for every $i$. By (6.6), its active primes exceed $Y_{\rm aux}$. Put $Q_{\rm aux}=\prod_iq_i$ and $\delta=2^{-K_x}$. For $p\nmid Q_{\rm aux}$,
\[
\mathbf1_{p\in\mathcal B_x}
=2^{-K_x}\prod_i(1+(p/q_i))
=2^{-K_x}\sum_{A\subset\{1,\ldots,K_x\}}\chi_A(p).
\tag{6.8}
\]
Every nonempty $A$ corresponds to a nonprincipal quadratic Dirichlet character of conductor $\prod_{i\in A}q_i$. Because the primes are distinct and are $1$ modulo $4$, no further principal term occurs. Averaging (1.4) yields
\[
A_x(u):=\sum_{\substack{p\le u\\p\in\mathcal B_x}}\log p
=\delta u+O\!\left(\sqrt u\log^2(2Q_{\rm aux}u)\right).
\tag{6.9}
\]
The deletion of primes dividing $Q_{\rm aux}$ costs at most $O(\log Q_{\rm aux})$, absorbed in this error. The sum of the absolute values of the expansion coefficients is one, so no factor $2^{K_x}$ appears.

For any $Y_{\rm aux}\le U\le\exp(C_1(\log x)^4)$, partial summation gives
\[
\sum_{\substack{Y_{\rm aux}<p\le U\\p\in\mathcal B_x}}
\frac{\log p}{p}
\ll \delta\log U+
\frac{\log^2(2Q_{\rm aux}U)}{\sqrt{Y_{\rm aux}}}
\ll_{C_1,N_0,d}x^{-49}.
\tag{6.10}
\]
Indeed, $\log Q_{\rm aux}=O((\log x)^2)$, $\delta\le x^{-1000\log2}$ and $Y_{\rm aux}=x^{100}$. The logarithmic factor in the second term is at most $O((\log x)^8)$ and is absorbed by $x$. Even after multiplying by $m\le2\sqrt x$ the bound is $o(1)$.

The collision sum of the compact argument has the geometric-series bound $\operatorname{collisionSum}_p\le2fa/p$ (Fact B.18). We omit marking at these exceptional places, incurring total loss
\[
\sum_{\substack{p<x_1,\ \chi_K(p)=-1\\p\in\mathcal B_x}}
m\,\operatorname{collisionSum}_p\log p
\le2mfa\sum_{\substack{Y_{\rm aux}<p<x_1\\p\in\mathcal B_x}}
\frac{\log p}{p}=o(fa).
\tag{6.11}
\]
Here the long-window choice of §§4 and 12 ensures $\log x_1=O((\log x)^4)$.

### 6.5. Even order and marking at split places

Let $p<x_1$ be active. Choose arithmetic Frobenius $F_p$ in $E$, and put $u=c_EF_p\in\operatorname{Gal}(E/K)$. Let $o_0$ be the order of its image in $G_0$. The cases that require marking are precisely
\[
o_0\text{ odd},\qquad o_0\le r_p:=\lceil\log_p m\rceil.
\tag{6.12}
\]
Suppose $p\notin\mathcal B_x$. Then some $i$ satisfies $(p/q_i)=-1$. Since $q_i\equiv1\pmod4$, also $(-p/q_i)=-1$. The order of a nonsquare in a cyclic group is divisible by the full $2$-part of the group order. Hence
\[
2^{J_2+1}\mid\operatorname{ord}_{q_i}(-p)\mid\operatorname{ord}(u).
\tag{6.13}
\]
In particular $m\mid\operatorname{ord}(u)$ and $\operatorname{ord}(u)/o_0$ is even, giving the order condition in Fact B.19.

Write $n=\operatorname{ord}(u)$. We have $F_p=c_Eu$, where $c_E$ is central, does not fix $K$, and $u$ does fix $K$. If $F_p^j=c_E$, then $j$ is odd and $u^j=1$, contradicting the evenness of $n$. Thus $c_E$ does not belong to the decomposition group, and every prime ideal above $p$ is distinct from its conjugate. Moreover $\operatorname{ord}(F_p)=n$: $F_p^n=1$, an even exponent annihilating $F_p$ must annihilate $u$, and an odd exponent cannot annihilate the action on $K$. The residue cardinality is therefore $p^n$.

For a top $\tau$, its suborbit of tops under $\langle u\rangle$ is
\[
\{u^{o_0j}\tau:j\in\mathbf Z/(n/o_0)\}.
\tag{6.14}
\]
Adjacent members induce conjugate prime ideals, since $o_0$ is odd. The orbit length $n/o_0$ is even, so alternating marking is possible. The identity $p^n=(p^{o_0})^{n/o_0}$ is the finite-field cardinality identity required by Fact B.20.

These are left-multiplication orbits; we do not commute $F_p$ with arbitrary elements of $\operatorname{Gal}(E/K)$. Tops and thick places lie over $1$ and $c_0$ in the fixed quotient, respectively. The odd-order subgroup of the fixed quotient cannot contain $c_0$, so the marked orbits avoid the thick places. Thus their nominal low column weight remains $a/x_1$, as required by Fact B.19.

If $o_0$ is even, there are no odd collisions. If $o_0>r_p$, each collision exponent is at least $r_p+1$ and the geometric-series bound of Fact B.18 gives $m\operatorname{collisionSum}_p\le2fa/p$. At $p=d$, the congruence $d^e\not\equiv-1\pmod{N_0}$ still excludes top-to-top collisions. Primes dividing $N$ split in $K$ and require no nonsplit local contribution.

Call a prime served if it satisfies (6.12), is active, and does not belong to $\mathcal B_x$. A per-prime budget is
\[
\ell_x(p)=\frac{3faL^2}{p}
+\frac{2mfa}{p}\mathbf1_{p\in\mathcal B_x,\ \chi_K(p)=-1}.
\tag{6.15}
\]
From (6.10) and ordinary Chebyshev bounds with partial summation,
\[
\sum_{p<x_1}\ell_x(p)\log p
=O(faL^2(\log x)^4)+o(fa)=o(faL^3).
\]
The local operators use upward integer rounding of this budget. The total rounding cost is $O(x_1\log x_1)=\exp(O((\log x)^4))=o(faL^3)$.

### 6.6. Lifting the thick set across all auxiliary fibers

The new primes $q_i$ serve only to obtain (6.13). Retain the Behrend construction on the two fixed towers of §7. Let $\mathcal C_{\rm old}$ denote their central kernel and put $\mathcal C_{\rm aux}=\prod_i\mathbf F_{q_i}^{\times}$. Their ramification supports are disjoint, giving the direct product
\[
\mathcal C=\mathcal C_{\rm old}\times\mathcal C_{\rm aux},
\qquad
\operatorname{Top}=\mathcal C,\qquad
\operatorname{Thick}=\operatorname{Thick}_{\rm old}\times\mathcal C_{\rm aux}.
\tag{6.16}
\]
Here $\operatorname{Thick}_{\rm old}$ lies in the specified coset $c_0\mathcal C_{\rm old}$. The new degree $[\mathbf Q(\zeta_{Q_{\rm aux}}):\mathbf Q]$ multiplies $f$ and the cardinality of the thick set by the same factor. Thus its density is unchanged.

The short-arc proof in §7 projects to the $q$- and $r$-components only. With $H_{\rm arc}=C_H(\log x)^2$ and $r^c\asymp H_{\rm arc}$, the auxiliary order at $\ell=q$ is greater than $H_{\rm arc}$. For $\ell\ne q$ the lifting-the-exponent bound on a putative return is
\[
2H_{\rm arc}(60x^{10})^{q-1}<q^S\asymp x^{11(q-1)}.
\]
All the $q_i$ satisfy $q_i\le2x^4<\kappa t$. At $\ell=q_i$ the same argument applies in the fixed $q$-component, since $q_i\ne q$. These new ramified primes all fall in the ramified small-prime branch of Fact B.14. The fixed-dimensional digit sphere costs only a fixed power of $\log x$, and $|\operatorname{Thick}|\ge f/L$ still holds with the dimension chosen as a function of $\epsilon$ and the fixed prime $q$.

At a new $q_i$, the local Galois group fixes $K$ since $q_i$ splits in $K$. Hence the CM type pulled back from $K$ has a constant sign on each local orbit. This is the local sign assertion needed for the crystalline argument, independently of how $c_0$ projects to the new prime factors. At $d$ we still use $d^e\not\equiv-1\pmod{N_0}$.



## 7. Scales, the thick set and short Frobenius arcs

The fixed field, $N_0,q,r$ and $K$ come from §5. The distinct primes $q_1,\ldots,q_{K_x}$ of §6 satisfy $q_i\le2x^4$; all their central fibers are retained.

### 7.1. Order of choices and the uniform envelope

For a fixed $0<\epsilon<1/100$ and each sufficiently large real $x$, choose
\[
L=x^\epsilon,\qquad b=e^L,\qquad
m=2^{\lceil\log_2\sqrt x\rceil},\qquad
R=3^{\lceil\log_3x^5\rceil},\qquad
\kappa=R+1-m,\quad t=5R,\quad \rho=m/2-1.
\tag{7.1}
\]
These are the compact rank relations (Fact B.21), with only the construction of the host changed. In particular,
\[
\sqrt x\le m\le2\sqrt x,\qquad
x^5\le R\le3x^5,\qquad\kappa t\le60x^{10}.
\tag{7.2}
\]

Put $A=11(q-1)$ and choose a fixed $C_0$ sufficiently large that $N,f,\operatorname{rd}(E),M_\omega$ and all fixed comparison constants are bounded by the envelope $Q_{\rm size}=\exp(C_0(\log x)^2)$ of (5.7), with $\log|\Delta_E|\le Q_{\rm size}^2$. This is an explicit fixed choice: the contribution of the auxiliary primes is at most $\lceil1000\log x\rceil\log(2x^4)$, the principal $q$-tower contributes $(A+O(1))\log x$, and the remaining contributions are fixed or $O(\log\log x)$. For example, one may take $10^6+100A$ plus one hundred times the logarithms of the fixed field degrees, fixed conductors, clearing integers and the fixed order constants at $r$ below. Enlarging the threshold for $x$ absorbs fixed additive terms.

Use the half-gap $h_2=\lceil Q_{\rm size}^{100}\rceil$, grid gap $\Delta_{\rm grid}=2h_2$ and tolerance $J_{\rm round}=\lceil Q_{\rm size}^{201}\rceil$ from (5.7). Choose a fixed $C_H>10^6C_0+10^6$, and put
\[
H_{\rm arc}=\lceil C_H(\log x)^2\rceil,\qquad
h_{\rm pack}=\lfloor H_{\rm arc}/2\rfloor.
\tag{7.3}
\]
Increase the fixed $C_H$ if necessary to include every required $2\lfloor\log_\ell(h_2^3)\rfloor$ and $\log_{13}(J_{\rm round}^2)$ within this length. Since $\ell\ge2$, both bounds are $O(C_0(\log x)^2)$; the choice is therefore noncircular. The $r$-tower below changes by only a fixed factor when $C_H$ is enlarged, leaving the leading order of $Q_{\rm size}$ unchanged. It suffices to increase the threshold once more.

The integer $M_\omega=C_{\rm fix}dN$ of (5.19) includes every fixed denominator-clearing factor in $C_{\rm fix}$. Thus $Nd\mid M_\omega$, $M_\omega>2m$ and $\log M_\omega=o(L)$, the last being the required bound for the chosen characters. All chosen primes will be $1$ modulo $M_\omega^2$. The old cyclotomic exponents at ramified primes need not be increased.

### 7.2. Independent orders of the two fixed primes

Put
\[
\begin{aligned}
S&=\lceil\log_q(m^{22(q-1)})\rceil,\qquad Q_q=q^S,\\
d_r&=\operatorname{ord}_r(q^2),\qquad
a_r=v_r(q^{2d_r}-1),\\
c_r&=\max(0,a_r-1)+\lceil\log_r(H_{\rm arc}+1)\rceil+1.
\end{aligned}
\tag{7.4}
\]
Then $Q_q\asymp x^A$ and $r^{c_r}\asymp H_{\rm arc}$. Lifting the exponent at the odd prime $r$ gives
\[
\operatorname{ord}_{r^{1+c_r}}(q^2)
=d_r r^{\max(0,1+c_r-a_r)}>H_{\rm arc}.
\tag{7.5}
\]
In (5.6) take $c=c_r$, so the conductor is $N=N_0q^Sr^{c_r}\prod_iq_i$. The central kernel $\mathcal C=\mathcal C_{\rm old}\times\mathcal C_{\rm aux}$ of (6.16) satisfies
\[
|\mathcal C_{\rm old}|=Q_qr^{c_r},\qquad
\mathcal C_{\rm aux}=\prod_i(\mathbf Z/q_i\mathbf Z)^\times,\qquad
f=|G_0||\mathcal C|.
\tag{7.6}
\]
Every new ramification support avoids that of the fixed relative different, so the same $\eta$ of §5 generates the relative different. Although $\operatorname{Gal}(E/K)$ need not be commutative, the kernel and the complex conjugation $c_M$ of $M$ are central.

In the old factor let $u$ be the element $1+N_0r^{c_r}$ on the $q$-component and one on the other components. Its $q$-component has exact order $Q_q$. The top set is $\mathcal C$. The thick set will consist of the full $\mathcal C_{\rm aux}$ fibers of a subset of $c_M\langle u\rangle$. It is disjoint from the top set because their images in the fixed quotient modulo $4$ are $-1$ and $1$, respectively.

### 7.3. A finite digit-sphere construction

Let $L_{\rm rel}=12H_{\rm arc}$. Choose a fixed integer $d_{\rm digit}>\max(3,4A/\epsilon)$, and put
\[
M_{\rm digit}=\left\lfloor\frac{Q_q^{1/d_{\rm digit}}}{4L_{\rm rel}}\right\rfloor,\qquad
\beta_{\rm digit}=2L_{\rm rel}M_{\rm digit}+1.
\tag{7.7}
\]
For sufficiently large $x$, $M_{\rm digit}\ge2$, $\beta_{\rm digit}^{d_{\rm digit}}\le Q_q$, and $M_{\rm digit}\ge Q_q^{1/d_{\rm digit}}/(8L_{\rm rel})$. Partition $\{0,\ldots,M_{\rm digit}-1\}^{d_{\rm digit}}$ by the squared Euclidean norm, and take a largest class $V$. There are at most $d_{\rm digit}(M_{\rm digit}-1)^2+1$ classes, so
\[
|V|\ge M_{\rm digit}^{d_{\rm digit}-2}/d_{\rm digit}.
\tag{7.8}
\]

Encode $v\in V$ by $E_{\rm digit}(v)=\sum_{j=0}^{d_{\rm digit}-1}v_j\beta_{\rm digit}^j$. Define
\[
H_{\rm old}=\{c_Mu^{E_{\rm digit}(v)}:v\in V\},\qquad
\operatorname{Thick}=H_{\rm old}\times\mathcal C_{\rm aux}.
\tag{7.9}
\]
Suppose $0<i<j\le L_{\rm rel}$ and
\[
j(E_{\rm digit}(v_\tau)-E_{\rm digit}(v_\sigma))
\equiv i(E_{\rm digit}(v_\eta)-E_{\rm digit}(v_\sigma))\pmod{Q_q}.
\]
The absolute value of the difference is less than $\beta_{\rm digit}^{d_{\rm digit}}/2\le Q_q/2$, so equality holds over the integers. Each signed digit coefficient is of absolute value less than $\beta_{\rm digit}/2$. Reducing modulo $\beta_{\rm digit}$ and dividing repeatedly gives
\[
jv_\tau=(j-i)v_\sigma+iv_\eta.
\tag{7.10}
\]
The middle vector is a strict convex combination of the two others. All three lie on the same sphere, and strict convexity of the squared norm forces them to coincide. This establishes the exclusion of every required short weighted three-term relation, not merely arithmetic progressions.

By (7.7)–(7.8),
\[
|H_{\rm old}|\ge
\frac{Q_q^{1-2/d_{\rm digit}}}
{d_{\rm digit}(8L_{\rm rel})^{d_{\rm digit}-2}}.
\tag{7.11}
\]
Dividing by $Q_qr^{c_r}$ and using $H_{\rm arc}\asymp(\log x)^2$ gives
\[
\frac{|\operatorname{Thick}|}{f}
\ge C_{G_0,q,r,\epsilon}
x^{-2A/d_{\rm digit}}(\log x)^{-2(d_{\rm digit}-1)}.
\tag{7.12}
\]
The auxiliary fiber degree cancels exactly. Since $2A/d_{\rm digit}<\epsilon/2$, beyond a fixed threshold
\[
|\operatorname{Thick}|\ge f/L.
\tag{7.13}
\]

### 7.4. Short arcs at every coefficient prime

Consider the two root-of-unity relations of Fact B.22 for $\ell\le\kappa t$ and $0<i<n_{\rm arc}\le H_{\rm arc}$, and suppose that the three CM places in these relations lie in the thick set. Project to a cyclotomic factor prime to $\ell$ and square to remove the two CM signs. Only the cyclotomic characters are used in this projection; the entire host need not be generated by roots of unity.

If $\ell=q$, project to $r^{1+c_r}$. The ratios of thick places are all one in this component, giving $q^{2i}=1$ modulo $r^{1+c_r}$, contrary to (7.5).

If $\ell\ne q$, project to $q^{1+S}$ and write $A_1,B_1,C_1$ for the exponents of the three thick places. The squared relations are
\[
u^{2(A_1-B_1)}=\ell^{2n_{\rm arc}},\qquad
u^{2(C_1-B_1)}=\ell^{2i}.
\]
Eliminating $\ell$ gives $2i(A_1-B_1)\equiv2n_{\rm arc}(C_1-B_1)\pmod{Q_q}$. The coefficients are at most $2H_{\rm arc}\le L_{\rm rel}$, so (7.10) shows that the three projected exponents agree. It follows that $\ell^{2i}=1$ modulo $q^{1+S}$.

Let $d_0=\operatorname{ord}_q(\ell)$, which divides $q-1$ and $2i$. Lifting the exponent gives
\[
1+S\le v_q(\ell^{d_0}-1)+v_q(2i/d_0).
\]
Hence
\[
Q_q\le q^{1+S}
\le(\ell^{d_0}-1)(2i/d_0)
\le2H_{\rm arc}\ell^{q-1}
\le2H_{\rm arc}(60x^{10})^{q-1}.
\tag{7.14}
\]
This contradicts $Q_q\ge x^{11(q-1)}$. The proof includes $\ell=2,\ell=r$ and $\ell=q_i$, since each new prime is different from the fixed $q$. It does not require the local Galois elements to be distinct.

Every $p\mid N$ splits in $K$, so its local Galois group fixes $K$, and the CM type pulled back from $K$ has constant sign on the whole local orbit. At the remaining ramified prime $d$,
\[
d\equiv N_0/2-1\pmod{N_0},\qquad
d^2\equiv1\pmod{N_0},\qquad
d^j\not\equiv-1\pmod{N_0}\quad(j\ge1).
\tag{7.15}
\]
This excludes thick returns between opposite signs and provides the CM-sign assertion for the present host. All powers of $d$ are still retained in the analytic sums.

### 7.5. Numerical gates and rounding

All ramified rational primes are smaller than $\kappa t$: this holds eventually for the fixed primes, and $q_i\le2x^4$ while $\kappa t\asymp x^{10}$. Thus the ramified small-prime branch of Fact B.14 is compatible with the length (7.3). At unramified places use inertia-fixing of the embedded field $E$, as in §5.8.

Within each thick or thin class use a common base obtained by rounding up to a multiple of $N$, then increase the weights by $2h_2$. The difference from the nominal weight is at most
\[
N+(4m+1)h_2\le J_{\rm round}.
\tag{7.16}
\]
The long-window choice in §§4 and 12 uses $t_0=C_{\rm win}(\log x)^2$, where $C_{\rm win}=304C_0+10^6$, and gives $Q_{\rm size}^{304}\le x_1\le\exp(C_{\rm win}^2(\log x)^4)$. Every nominal weight is at least $\exp(L-O((\log x)^4))$. Consequently $J_{\rm round}$ and $xJ_{\rm round}$ divided by the least weight tend to zero, preserving the compact $1/x$ error for the formal degrees. The rounded quantity $a=N\lceil xb/N\rceil$ satisfies $a/(xb)\to1$. At thick places the greatest jet order is at most $a/x+J_{\rm round}<2b$ beyond a fixed threshold, by this precise rounding estimate.

The remaining numerical inequalities are
\[
\begin{gathered}
8f\le2^\rho,\qquad 4\rho+12\le\kappa,\qquad
2^{-\rho}\le b^{-9},\qquad (200f\kappa\operatorname{rd}(E))^{1000}\le b,\\
1000m^9\le\kappa,\qquad
m^2/\kappa\to0,\qquad
(\rho+1)^7/\kappa\to0,\qquad
m((\rho+1)^7+m)/\kappa\to0.
\end{gathered}
\tag{7.17}
\]
Indeed $\log f+\log\operatorname{rd}(E)=O((\log x)^2)=o(L)$, $\rho\asymp\sqrt x$ and $\kappa\asymp x^5$. The local ramification index is at most $2f\le h_2$. Also $D_E(t-1)<h_2^2$ and all fixed-degree detector gates hold, where $D_E=[E: \mathbf Q]$ denotes the degree, not the different.

For packing, take $c_{\rm pack}=\lceil60b/\kappa\rceil$. The thin contribution $O(H_{\rm arc}(a/x_1+N))$ is smaller than the required margin $c_{\rm pack}/\kappa$, since $x_1\ge x^{10^6}$. For the $a/x_1$ term compare powers of $x$ directly; for $N$ and $J_{\rm round}$ use $\log N+\log J_{\rm round}=O((\log x)^2)=o(L)$. The tail is controlled by $13^{h_{\rm pack}-1}$ dominating $J_{\rm round}^2$, with no factor $2^{H_{\rm arc}}$.

The long window also makes $x_1/x$ much larger than $h_2^3$. Thus $99h_2^3\le b_2$ and $99(b_2h_2^3+b_2)\le b_1$, for $b_1=N\lceil a/(xN)\rceil$ and $b_2=N\lceil a/(x_1N)\rceil$. In fact $b_2\le a/x_1+N$ and $h_2^3\le8Q_{\rm size}^{300}$, so the second left-hand side is at most $891a/Q_{\rm size}^4+891Q_{\rm size}^{301}=o(a/x)$. The first follows from $b_2\ge\exp(L-O((\log x)^4))$. These are the two independent center conditions in Fact B.14. The envelope $Q_{\rm size}$ bounds the host; it is not an upper bound of fixed-power type for $x_1$.

### 7.6. Prime-element windows and half-generators

Section 8 proves the prime-element window assertion in the fixed Galois CM field $L_{\rm fix}$. For moduli satisfying $\log m_{\rm mod}=O((\log x)^D)$ with $D$ fixed, each archimedean box of scale $(X,2X)$ with $\log X\ge c x^\epsilon$ contains sufficiently many prime elements $\pi\equiv1$ modulo $m_{\rm mod}$. The theorem [Kai, Thm. 3.1.1] is used with the exceptional-zero term retained and controlled quantitatively; the smaller, logarithmic-polynomial modulus range is insufficient here.

Take $m_{\rm mod}$ divisible by $M_\omega^2,N$ and all the other required fixed congruence moduli. Taking $X=b^{10}$ gives distinct chosen primes $g_0,g_1\in[b^{10},b^{11}]$, and taking $X=\exp(\lambda)$ gives the fixing-prime logarithmic window $[\lambda,\lambda+\sqrt L]$. Since $L_{\rm fix}$ is fixed, the element $\pi_K=N_{L_{\rm fix}/K}(\pi)$ is integral and satisfies $\pi_K\bar\pi_K=P$. The rational prime $P$ splits completely in $L_{\rm fix}$ and in $\mathbf Q(\zeta_N)$ and hence in $E$.



## 8. Prime-element windows in a fixed field

### 8.1. Statement and modulus range

Fix a Galois CM field $L_{\rm fix}/\mathbf Q$ containing the fixed character fields, the principalization fields and $K=K_d$. Write $n=[L_{\rm fix}:\mathbf Q]$. Allow an integer modulus $m_x$ varying with the real parameter $x$, such that
\[
\log m_x=O((\log x)^D)
\tag{8.1}
\]
for some fixed $D$. The conductor with the auxiliary primes satisfies this for $D=2$, and one may conservatively take $D=3$ on including the powers of the chosen-character moduli. For $\mathfrak q_x=m_x\mathcal O_{L_{\rm fix}}$, put
\[
Q_x=N_{L_{\rm fix}/\mathbf Q}\mathfrak q_x=m_x^n,\qquad
\log Q_x=O_{L_{\rm fix}}((\log x)^D).
\tag{8.2}
\]
Let $X=X(x)$ satisfy $\log X\ge c x^\epsilon$ for fixed $c,\epsilon>0$.

**Proposition 8.1.** For every sufficiently large $x$, there are any prescribed fixed number of distinct rational primes $P\in(X,2X)$ with the following properties:

1. $P$ splits completely in $L_{\rm fix}$.
2. $P\equiv1\pmod {m_x}$.
3. There is an element $\pi\in\mathcal O_{L_{\rm fix}}$ such that $(\pi)$ is a prime ideal of absolute residue degree one, $\pi\equiv1\pmod{\mathfrak q_x}$, and $N_{L_{\rm fix}/\mathbf Q}\pi=P$.
4. The element $\pi_K=N_{L_{\rm fix}/K}\pi$ satisfies $\pi_K\bar\pi_K=P$.

This proposition does not require GRH. We prove existence with arbitrarily many fixed choices, without asserting that the remaining main term is always a fixed positive proportion of $X/\varphi_{L_{\rm fix}}(\mathfrak q_x)$. The exceptional-zero contribution is explicitly retained and bounded.

### 8.2. An effective coarse zero separation in fixed degree

Let $\chi$ be a nontrivial primitive real finite-order Hecke character of the fixed field $L_{\rm fix}$, of conductor norm $Q$. It is quadratic. Its quadratic class field $E_\chi/L_{\rm fix}$ satisfies
\[
[E_\chi: \mathbf Q]=2n,\qquad
|\Delta_{E_\chi}|=|\Delta_{L_{\rm fix}}|^2 Q,\qquad
\zeta_{E_\chi}(s)=\zeta_{L_{\rm fix}}(s)L(s,\chi).
\tag{8.3}
\]

First we give a uniform positive lower bound for regulators of number fields of bounded degree $d_{\rm deg}$. The minimal polynomials of algebraic integers of degree at most $d_{\rm deg}$ and logarithmic height at most one have coefficients bounded by an explicit constant depending only on $d_{\rm deg}$. Thus only finitely many such algebraic integers exist. Kronecker's argument shows that a unit of height zero is a root of unity: its powers have minimal polynomials with one common coefficient bound, so two powers coincide. The positive heights of non-root units in this finite set have a strictly positive minimum; units of height greater than one satisfy the same type of lower bound. It follows that there is an effective $c_{d_{\rm deg}}>0$ such that every nonzero vector of the unit logarithm lattice has Euclidean length at least $c_{d_{\rm deg}}$.

In the real span of the lattice, the open ball of radius $c_{d_{\rm deg}}/2$ maps injectively to the flat torus obtained by quotienting by that lattice. Its volume is consequently no larger than the lattice covolume. This covolume differs from the regulator only by a factor depending on the signature, and there are finitely many possible signatures. Hence
\[
R_{E_\chi}\ge c'_{d_{\rm deg}}>0.
\tag{8.4}
\]
In rank zero the regulator is $1$ by convention. The number $w_{E_\chi}$ of roots of unity is also uniformly bounded: $\varphi(w_{E_\chi})\le d_{\rm deg}$, while the elementary product estimate $\varphi(w)\ge\sqrt{w/2}$ gives $w_{E_\chi}\le2d_{\rm deg}^2$.

Apply the analytic class number formula,
\[
\operatorname{Res}_{s=1}\zeta_{E_\chi}(s)
=\frac{2^{r_1(E_\chi)}(2\pi)^{r_2(E_\chi)}h_{E_\chi}R_{E_\chi}}
{w_{E_\chi}\sqrt{|\Delta_{E_\chi}|}},
\]
using $h_{E_\chi}\ge1$, (8.4) and the bound on roots of unity. Equation (8.3) gives
\[
L(1,\chi)\ge c_{L_{\rm fix}}Q^{-1/2}>0.
\tag{8.5}
\]
All constants here depend only on $L_{\rm fix}$ and not on $\chi$ or its conductor.

We also need a coarse derivative estimate. On $\operatorname{Re}s=2$, finite-order Hecke $L$-functions are bounded uniformly by $\zeta_{L_{\rm fix}}(2)$. On $\operatorname{Re}s=-1$, the functional equation gives
\[
|L(-1+it,\chi)|\le C_{L_{\rm fix}}Q^{3/2}(1+|t|)^{C_{L_{\rm fix}}}.
\]
The gamma parameters have only finitely many possibilities; a real quadratic character of this CM field has no nontrivial continuous infinity type. Divide by a sufficiently large power of $s+4$, apply Phragmén–Lindelöf to $-1\le\operatorname{Re}s\le2$, and use Cauchy's estimate in a compact substrip. The resulting safe bound is
\[
\sup_{1/2\le\sigma\le1}|L'(\sigma,\chi)|
\le C_{L_{\rm fix}}Q^2.
\tag{8.6}
\]
This uses ordinary Hecke continuation and the functional equation, with no additional integrality hypothesis on the new host or its Galois representations.

If $L(\beta,\chi)=0$ for $1/2\le\beta<1$, the real mean value theorem and (8.5)–(8.6) give
\[
1-\beta\ge c_{L_{\rm fix}}Q^{-5/2}.
\tag{8.7}
\]
For $\beta<1/2$ the separation is larger. A positive real zero of an imprimitive real character belongs to its primitive character, since the deleted finite Euler factors have zeros only on $\operatorname{Re}s=0$; its primitive conductor norm is at most the modulus norm. If the exceptional character is trivial, the underlying $\zeta_{L_{\rm fix}}$ is fixed and has no zero near its pole at one, so a fixed positive separation can also be included in the same coarse bound.

Consequently every possible exceptional zero modulo $\mathfrak q_x$ satisfies
\[
1-\beta\ge c_{L_{\rm fix}}Q_x^{-3}.
\tag{8.8}
\]
This is much weaker than the strongest form of Siegel's theorem, but the fixed polynomial lower bound suffices here. No exceptional-zero descent theorem is required.

### 8.3. Kai's theorem and its applicability

We use Input 1.4 in §1, that is, [Kai, Thm. 3.1.1, eqs. 3.2–3.3], with the fixed ideal $\mathfrak a=\mathcal O_{L_{\rm fix}}$. By [Kai, Thm. 2.3.1], the exceptional character and the exceptional zero are real. For a convex open body $\mathcal C$ in an archimedean region of size $Y$ and $Z=Y^n$, the range (1.5) allows $Q_x<\exp(c_{L_{\rm fix}}\sqrt{\log Z})$, and (1.6) gives the logarithm-of-norm weighted prime-element sum, with constants depending only on the fixed field. The exceptional term is omitted if there is no exceptional zero. It is the extended-modulus theorem that we use: the range $Q_x<(\log Y)^B$ of [Kai, Thm. 1.2.1] does not directly cover (8.1).

In the Minkowski space choose a fixed small convex open box $\mathcal C_0$ whose embedding coordinates have absolute values between fixed positive bounds and for which $1<|N(z)|<2$ for $z\in\mathcal C_0$. For instance, choose a sufficiently small box around the point with all complex coordinates equal to a positive real number giving norm $3/2$. Let $\mathcal C=X^{1/n}\mathcal C_0$. Then $\operatorname{Vol}(\mathcal C)=c_0X$ and its archimedean size is $Y=C_0'X^{1/n}$, so $Z=(C_0')^nX$. By (8.2) and the assumed growth of $X$,
\[
\log Q_x=O((\log x)^D)=o(\sqrt{\log X}).
\]
Thus the modulus condition holds beyond a uniform threshold.

### 8.4. The contribution surviving the exceptional zero

Because the exceptional character has values $\pm1$ on the class being counted and $|N(z)|\in(X,2X)$ in the box, the integrand in (1.6) is pointwise at least
\[
1-X^{\beta-1}\ge\tfrac12\min(1,(1-\beta)\log X).
\]
By (8.8) and $\log X\ge1$, we may use the weaker lower bound $c_{L_{\rm fix}}Q_x^{-3}$. Since $\varphi_{L_{\rm fix}}(\mathfrak q_x)\le Q_x$, the main term of (1.6) is at least
\[
c_{L_{\rm fix}}XQ_x^{-4}.
\tag{8.9}
\]
The ratio of the error to this lower bound, up to fixed constants, satisfies
\[
\frac{Xe^{-c'_{L_{\rm fix}}\sqrt{\log X}}}{XQ_x^{-4}}
\le
\exp\{4C(\log x)^D-c''_{L_{\rm fix}}x^{\epsilon/2}\}
\longrightarrow0.
\tag{8.10}
\]
Thus the logarithm-of-norm weighted prime-element count is at least $\tfrac12 c_{L_{\rm fix}}XQ_x^{-4}$. This tends to infinity and still does so after division by $\log(2X)$.

A prime ideal of absolute residue degree greater than one and norm in $(X,2X)$ lies over a rational prime at most $\sqrt{2X}$. In fixed degree there are $O_{L_{\rm fix}}(\sqrt X)$ such ideals. Each ideal has a uniformly bounded number of generators in the scaled box: the ratio of any two generators is a unit whose absolute values at all embeddings lie in a fixed compact interval. The unit logarithm lattice is discrete and the group of roots of unity is finite. Hence the total logarithm-of-norm weight of these higher-degree prime elements is
\[
O_{L_{\rm fix}}(\sqrt X\log X)=o(XQ_x^{-4}).
\tag{8.11}
\]
Deleting them leaves arbitrarily many principal prime ideals of absolute residue degree one.

Since $L_{\rm fix}/\mathbf Q$ is Galois, a rational prime with such an ideal splits completely if it is unramified. The fixed finite set of ramified primes lies outside the interval for sufficiently large $x$. In a CM field the absolute norm of a nonzero element is positive, and $\pi\equiv1\pmod{m_x\mathcal O_{L_{\rm fix}}}$ gives
\[
P=N_{L_{\rm fix}/\mathbf Q}\pi\equiv1\pmod{m_x}
\]
by the norm polynomial. Transitivity gives
\[
\pi_K=N_{L_{\rm fix}/K}\pi,\qquad
\pi_K\bar\pi_K=N_{L_{\rm fix}/\mathbf Q}\pi=P.
\]
These are integral generators of prime ideals, rather than merely split rational primes. Since each rational prime has at most $n$ ideals above it, the abundance of degree-one ideals proves the assertion for any fixed number of distinct rational primes. This completes the proof of Proposition 8.1.

### 8.5. Application to the varying host

Take $m_x$ to include the entire new cyclotomic conductor $N$, the square of the chosen-character modulus, the fixed clearing factors and all required fixed congruences. By Proposition 8.1, $P$ splits completely in the host $E$ and satisfies all these congruences.

For $g_0,g_1$ take $X=b^{10}$. Eventually $(X,2X)\subset[b^{10},b^{11}]$, so we can choose distinct rational primes and multiply the two relative norm elements to obtain the half-generator
\[
\pi_G\bar\pi_G=g_0g_1.
\]
For the fixing prime take $X=e^\lambda$. The definition below gives $\lambda\ge m\log b$, and therefore $\log X\ge c x^\epsilon$. Its logarithm is in $[\lambda,\lambda+\log2]\subset[\lambda,\lambda+\sqrt{\log b}]$.

Throughout this application the field degree in Kai's theorem is the fixed degree $n=[L_{\rm fix}:\mathbf Q]$. The growing field $E$ enters only through the congruence modulus; no Mitsui theorem uniform in a growing field is assumed.



## 9. The relative family: lattices, Filling, Bessel systems and admissibility

All constructions in §§9–10 use the single family of fields, differents, finite lattices and normalizations obtained in §§5–8.

### 9.1. The field and its weight grid

Write $M=M_s$, $E=MK$, $B=\mathbf Q(\zeta_N)$, $C=BK$ and $G_s=\operatorname{Gal}(E/K)=\operatorname{Gal}(M/\mathbf Q)$. Thus the conductor is (5.6), with $55440\mid N_0$; the fixed $N_0$ contains the conductor of the maximal abelian subfield of the fixed field and all its old ramified primes. The prime $d$ was chosen last among the fixed parameters, as in (5.5). The new ramified primes $q_j$ are the ones constructed in §6: their number is $K_x=\lceil1000\log x\rceil$, they lie in $[x^4,2x^4]$, split in $K$, and have $v_2(q_j-1)=v_2(m)+1$. They ensure even Frobenius periods. The two fixed towers ensure the short-return exclusion for thick places. Every ramified rational prime is eventually at most $\kappa t$. Every nonsplit prime is at least $13$.

The degree is $f=[E:K]$, and write $D_{\rm rt}=\operatorname{rd}(E)$. Use the same generators (5.15)–(5.17):
\[
g_N=\frac{N}{\prod_{p\mid N}(1-\zeta_p)},\quad
\rho_N=(-1)^{\omega(N)}\prod_{p\mid N}\zeta_p,\quad
u_N^2=\rho_N,\quad\theta_N=u_Ng_N,
\]
\[
\gamma_N=\eta g_N,\quad(\gamma_N)=\mathfrak D_{E/K},
\qquad
\varpi_N=\sqrt{-d}\,\eta\theta_N,\quad
\bar\varpi_N=-\varpi_N,\quad(\varpi_N)=\mathfrak D_{E/\mathbf Q}.
\]
In particular (5.18) gives $\max_\tau|\log|\tau(\varpi_N)||=O(\log N)=O((\log x)^2)=o(L)$. The real generator $\eta$ need not have the same sign in each embedding. All half-ideles and periods use $\gamma_N$, rather than a generator differing by a cyclotomic unit of uncontrolled absolute value.

The ranks are (7.1); put $n=\rho+1=m/2$. Because $q_j\ge x^4$ and $K_x=O(\log x)$, we have $\prod_j(1-1/q_j)\to1$. Hence $f\asymp N$ and $D_{\rm rt}\asymp N$, though $N$ is no longer bounded by a fixed power of $x$. The fixed core tower already gives $f$ much larger than $x^{11}$. In particular
\[
L=o(m),\qquad R^2L^2=o(f),\qquad
\log N+\log f+\log D_{\rm rt}+\log M_\omega
=O((\log x)^2)=o(L).
\]
The constant $C_0$ is the one chosen in §7.1; $Q_{\rm size}$ bounds $N,f,D_{\rm rt},M_\omega,x^{10}$ and all fixed comparison constants, and $\log|\Delta_E|\le Q_{\rm size}^2$. The half-gap and rounding tolerance are (5.7), with $t=5R$. We have $[E: \mathbf Q](t-1)<h_2^2-1$ and the arithmetic detector size in §11 is smaller than $h_2^{20}$. These two gates use the same $h_2$, not the smaller compact half-gap $R^8$.

Define the nominal weight, rounded parameter and grid by
\[
w_{\rm nom}(\tau)=
\begin{cases}
a/x&\tau\in\operatorname{Thick},\\
a/x_1&\tau\notin\operatorname{Thick},
\end{cases}
\qquad
a=N\lceil xb/N\rceil,\qquad b_\tau=N\lceil w_{\rm nom}(\tau)/N\rceil,\qquad
w_j(\tau)=b_\tau+h_2+j\Delta_{\rm grid}.
\tag{9.1}
\]
Here $\Delta_{\rm grid}=2h_2$. The long-window choice is $t_0=(304C_0+10^6)(\log x)^2$; it gives $x_1\ge Q_{\rm size}^{304}$, $x_1\ge x^{10^6}$ and $\log x_1=O((\log x)^4)=o(L)$. Since $a=xb+O(N)$, we have $a/(xb)\to1$. The logarithms of $N,h_2$ are $O((\log x)^2)$ and the least nominal weight is $\exp(L-O((\log x)^4))$, larger than every fixed power of $h_2$. Thus $w_j<2b$ for $j\le2m$ and
\[
0\le w_j-w_{\rm nom}\le N+(4m+1)h_2\le J_{\rm round},\qquad
xJ_{\rm round}\le\min_\tau w_{\rm nom}(\tau),\quad
J_{\rm round}\le\lceil60b/\kappa\rceil/8.
\tag{9.2}
\]
Consequently $\log w_j\le\log w_{\rm nom}+1/x$, preserving the formal-degree error.

The envelope continues to refer to the host: $N,f,D_{\rm rt},M_\omega,h_2,J_{\rm round},H_{\rm arc}$ remain fixed at the values chosen before $x_1$. In the rounded thick and thin weights $b_1,b_2$, we have $b_1\ge a/x$, $b_2\le a/x_1+N$ and $h_2^3\le8Q_{\rm size}^{300}$. Therefore
\[
\frac{99(b_2h_2^3+b_2)}{b_1}
\le C\left(\frac{xQ_{\rm size}^{300}}{x_1}
+\frac{xNQ_{\rm size}^{300}}a\right)\longrightarrow0.
\]
Also $b_2\ge a/x_1=\exp(L-O((\log x)^4))\gg99h_2^3$. These verify the center conditions of Fact B.14 with the large and small centers $b_1,b_2$ and half-gap $h_2$. The window in (9.2) likewise follows from $xJ_{\rm round}x_1/a\le\exp(-L+O((\log x)^4))\to0$.

For $H_{\rm arc}=\lceil C_H(\log x)^2\rceil$, the choice of §7 includes $C_H>10000C_0/\log13$ and covers $2\log(\kappa t)+3\log h_2$ and the fixed rank terms. The packing length is $h_{\rm pack}=\lfloor H_{\rm arc}/2\rfloor$. The full auxiliary fibers of the thick set do not change its density, nor the core projections used in the short-return proof.

Choose distinct completely split primes $g_0,g_1$ with $b^{10}\le g_i\le b^{11}$ and $\pi_i\in\mathcal O_K$ such that $\pi_i\bar\pi_i=g_i$, by Proposition 8.1. Let $g=g_0g_1$ and $\pi_G=\pi_0\pi_1$. The principal ideals of these same $\pi_i$ in $E$ specify the chosen halves. With the fixed half convention their product is $\mathfrak M=(\bar\pi_G)$.

Use $M_\omega=C_{\rm fix}dN$, where $C_{\rm fix}$ is the fixed positive integer of (5.19) supported on the old ramified set and with $C_{\rm fix}\eta^{-1}$ integral. Since $g_N$ divides $N$, the finite idele $C_{\rm fix}N\alpha_N$ is integral. The support of $M_\omega$ is exactly the support of $Nd$. The frame vectors below lie in the half-codifferent lattice $J$, whose intrinsic denominators are controlled by the different. The fixed integers $C_{\rm rel},Q_{\rm fr},c_*$ in the Gram coordinates and coin combinations, and the extra fixed factor $Q_{\rm fr}$ of the vacuum scalar $\delta_{\rm vac}=Q_{\rm fr}N$, are not finite-level factors and are not included in $M_\omega$; their prime factors need not all split in $K$. The conditions used for the chosen characters are $N\mid M_\omega$, $M_\omega>2m$, and the exact tame orders at chosen places, for which we take $g_i\equiv1\pmod{M_\omega^2}$. The fixed-field prime-element window is applicable because $\log M_\omega=O((\log x)^2)$.

### 9.2. Splitting and global weight characters

By (5.12) the maximal abelian subfield of $M$ is contained in $\mathbf Q(\zeta_N)$, and the roots of unity of $E$ lie in $K\mathbf Q(\zeta_N)$. Since $d\ge7$ and $\gcd(d,N)=1$, the quadratic extension by $K$ cannot contain a primitive $d$th root. Thus (5.14) gives $\mu(E)=\mu_N$. An integral rational norm-one unit has all conjugate absolute values one and is a root of unity by Kronecker's theorem. For $u\in\mu_N$, the chosen type, consisting of embeddings over the fixed embedding of $K$, gives
\[
\prod_{\tau\in\Phi}\Phi_\tau(u)=N_{E/K}(u)=1.
\tag{9.3}
\]
For $\delta_0=1+\zeta_N$, we have $\Phi_N(-1)=1$ since $55440\mid N$, so $\delta_0$ is a unit. Also $\delta_0/\bar\delta_0=\zeta_N$ and $N_{E/K}(\delta_0)=1$. For $y=\zeta_N^a$, taking $\delta=\delta_0^a$ verifies $y\bar\delta=\delta$ and $\prod_\tau\Phi_\tau(\delta)=1$. The primitive $5040$th root condition (Fact B.4) and every hypothesis of Fact B.5 therefore hold, yielding the splitting character and Weil datum in Fact B.6. Its norm-one restriction $\upsilon_{U(1)}$ has weight one and trivial finite tame part.

At every chosen place $w$ the residue group is $\mathbf F_{g_i}^\times$. Choose a character $T_w$ of exact order $M_\omega^2$ and put $\omega_w=T_w^{M_\omega}$; elsewhere set $\omega_w=1$. The character has exact order $M_\omega$ at chosen places, and is trivial on the reductions of $\mu_N$.

The global character extension criterion (Fact B.23) requires that for each integral rational norm-one unit $u$,
\[
\left(\prod_\tau\Phi_\tau(u)^{e_\tau}\right)
\left(\prod_{w\in S_{\rm tame}}\psi_w(\operatorname{red}_w u)\right)=1,
\tag{9.4}
\]
with $\psi_w=1$ away from $S_{\rm tame}$. For $e_\tau=-w_0(\tau)$ and $\psi=1$, the expression equals $N_{E/K}(u)^{-h_2}=1$, because $N\mid b_\tau$. For $e=0$ and $\psi=\omega$ every finite factor is one. The criterion yields characters $\mu_{\rm flat}$ and $\chi$ of weights $-w_0,0$ and tame parts $1,\omega$, respectively. Fix these choices and define
\[
\mu_j^0=\mu_{\rm flat}(\upsilon_{U(1)}^{-\Delta_{\rm grid}}\chi)^j,\qquad
\operatorname{liftChar}(\theta,j)=\mu_j^0\theta .
\]
For any weight-zero twist $\theta$ we have
\[
\operatorname{weight}(\operatorname{liftChar}(\theta,j))=-w_j,\qquad
\operatorname{tame}(\operatorname{liftChar}(\theta,j))=\omega^j\theta_{\rm tame}.
\tag{9.5}
\]

### 9.3. Harish–Chandra parameters and Bessel systems

Number the row basis by $0,\ldots,R-1$ using the fixed basis numbering. Define
\[
\sigma_\tau(i)=
\begin{cases}
\kappa/2-1-i&i+1<\kappa,\\
h_2-w_{i+2-\kappa}(\tau)&\text{otherwise},
\end{cases}
\qquad
\operatorname{paramW}_\tau(c)=2\sigma_\tau(\operatorname{basisNumber}(c)).
\tag{9.6}
\]
The signs of the grid and the parameters are those of Fact B.24 and do not depend on the signs of $\eta$. Consecutive parameters on the outer band differ by $\Delta_{\rm grid}$; the middle Levi block retains the prescribed sequence of consecutive integers. The large-gap condition concerns the signed Harish–Chandra parameter, not every adjacent difference in the Levi block.

The parameter rearrangement of Fact B.24, including the correction from Harish–Chandra parameter to lowest compact type, gives the steepness condition. Its numerical hypotheses include $\Delta_{\rm grid}^2\le w_0$ and the rank and gap bounds. They hold because $\log\Delta_{\rm grid}=O((\log x)^2)$ and $\log w_0=L-o(L)$. Fact B.25 constructs a Bessel system at each $\tau$: take the positive Weyl Gram matrix of the one-row Schur representation, take its square root to obtain a unitary model, construct the normalized highest-weight Bessel function and two-factor pairing, and choose the resulting finite-dimensional coordinates. The system has parameter $\operatorname{paramW}_\tau$ and column weight $\kappa_{{\rm col},\tau}$. Its hypotheses $|\operatorname{paramW}|\le3a$, signed Harish–Chandra gap at least $R^7$, and column weight at most $a$ follow from (5.7), (9.2), $h_2\ge R^8$ and $\log h_2=o(L)$.

The one-row highest weight $\kappa_{{\rm col},\tau}$ is distinct from the real scalar
\[
\varkappa_\tau=\frac{g\,\operatorname{Im}(\Phi_\tau(\varpi_N))}{2\pi}
\]
used in the basis scaling. The latter may be negative: the scaling uses integer powers and admissibility concerns its absolute value. The anti-real generator gives $|\Phi_\tau(\varpi_N)|\le b$ and
\[
1\le|\varkappa_\tau|\le b^{23}.
\tag{9.7}
\]

Let $I$ be the number of all Bessel coordinates, $d_B$ the product of formal degrees, and $S_w=\sum_\tau\log w_{\rm nom}(\tau)$. The dimension of a one-row Schur representation is $\binom{\kappa+T_\tau-1}{\kappa-1}$, where $T_\tau\le Cb$. It follows that
\[
0\le H_I:=\log I+f\log((\kappa-1)!)\le(5/4)f\kappa L.
\tag{9.8}
\]
The Weyl product for the formal degree gives
\[
m(\kappa-1)S_w
\le\log d_B+f\sum_{j=\kappa-1}^{R-1}\log(j!)
\le mR(S_w+f/x).
\tag{9.9}
\]
These are the degree estimates of Fact B.26, which use the Bessel systems, (9.2) and the one-row weight. The enlarged $h_2$ therefore does not add a dimension cost of order $\kappa^2\log h_2$.


### 9.4. Filling, compatibility and admissibility

Let $P_{\rm col}$ be another completely split principal prime, different from $g_0,g_1$, with half-generator $\pi_{\rm col}\bar\pi_{\rm col}=P_{\rm col}$. Require
\[
\lambda=\frac{m S_w}f+(m-1)\log\frac{gD_{\rm rt}}{2\pi}-\frac{15}2 L,\qquad
\lambda\le\log P_{\rm col}\le\lambda+\sqrt L.
\tag{9.10}
\]
Proposition 8.1 provides the prime and generator in this window. The prime $P_{\rm col}$ is the fixing level, distinct from the cyclotomic conductor $N$.

Indeed $S_w/f=L-O((\log x)^4)=L-o(L)$ and $\log(gD_{\rm rt}/(2\pi))\ge20L-O((\log x)^2)$, so $\lambda\ge mL$ for sufficiently large $x$. Thus the logarithmic-scale hypothesis of Proposition 8.1 holds in this window. The enlargement of $x_1$ affects only the $o(L)$ in the first term.

We describe the Filling datum. In the rational basis
\[
e_1,\ldots,e_\rho;\quad X_0\oplus Ez;\quad e_1^*,\ldots,e_\rho^*
\]
the form on the middle block is $\operatorname{diag}(1_\kappa,-P_{\rm col})$, and the outer pairs are hyperbolic. Replace the distinguished vector $x_{\kappa_0}$ of $X_0$ by $x_{\kappa_0}/\bar\pi_{\rm col}+z/P_{\rm col}$ in the finite lattice basis. Its middle form is unimodular. The finite idele $\bar\pi_{\rm col}$ is integral and has norm product $P_{\rm col}$, with its support at precisely the selected half over $P_{\rm col}$. The chosen halves $\mathcal W_i$ over $g_i$ consist of one place per conjugate pair, each of residue cardinality $g_i$ and of cardinality $f$. They are pairwise disjoint and conjugation-disjoint. For integral $u$, the relation $g\mid u$ is equivalent to the simultaneous vanishing of the reductions of $u$ and $\bar u$ at these places. This follows from complete splitting, distinctness of the two primes and the Chinese remainder theorem. Together with the full different generator $\varpi_N$, the coefficient lattice and point matrix, these are the finite data of Fact B.27.

Let $K_{\rm lat}$ be the integral stabilizer in the row unitary group in the lattice basis, and let
\[
\mathcal G=\prod_{i=0,1}\prod_{w\in\mathcal W_i}
\operatorname{GL}_{R}(\mathcal O_E/w).
\]
The reduction $K_{\rm lat}\to\mathcal G$ is surjective by local matrix lifting and the Chinese remainder theorem. Its kernel is the principal level $K(g)$. The column group embeds by acting on $X_0$ and fixing the outside frame. In the lattice coordinates the column-level relation is exactly
\[
K_{\rm col}=\operatorname{inclH}_{\rm fin}^{-1}(K(g)).
\tag{9.11}
\]
The reduction kernels are the principal congruence kernels at the chosen split places.

For clarity, the compatibility required between the Bessel system, point and finite level is the following (Fact B.28). The Bessel systems have the designated parameters and weights. The grading index equivalence is the Bessel index equivalence, and the type kernel for the row parameter is idempotent. If $\xi$ is the inverse central finite lattice scaling and $B_{\rm lat}$ the lattice-basis matrix, the finite point has the form
\[
x_{\rm fin}=v\cdot\operatorname{toBesselH}(P_{\rm col},\xi)\,B_{\rm lat}k',
\qquad
v\in(\mathbb A_{E,f})^\times,\quad
\operatorname{red}_w(k')=1\quad(w\in\mathcal W_0\cup\mathcal W_1).
\]
Here $\operatorname{toBesselH}$ denotes the inclusion into the middle block, written in the Bessel coordinates; $k'$ is an integral invertible matrix, and $\xi$ commutes with the column action. In this construction the point equality is obtained by multiplying the graded lattice basis by the inverse of its central scaling, then expressing that basis through the Bessel index equivalence and the displayed lattice basis. This uses the fixed point, basis, and level, and proves the required compatibility.

We now check the size conditions of Fact B.30. Write $h_0=m-1$ and $n=\rho+1$. The norm identity of (5.20) is
\[
\prod_\tau|\Phi_\tau(\varpi_N)|=D_{\rm rt}^{\,f}.
\tag{9.12}
\]
It is this identity for the full different that cancels the different factors in the frame scales and Haar volumes.

Let $H=U(X_0)$, let $\mathcal U$ be the Bessel unipotent group and let $\mathscr S=\mathcal UH$. Bars on these groups will denote their reductions in $\mathcal G$ after intersection with the integral stabilizer. The relative index and class count of Fact B.29 are
\[
\operatorname{index}=(P_{\rm col}^{\,\kappa}-1)^f,\qquad
|\mathrm{Cl}|=|\bar H|(P_{\rm col}^{\,\kappa}-1)^f
\operatorname{mass}(E,\kappa).
\tag{9.13}
\]
In fact the column stabilizer reduces at each place above the selected half of $P_{\rm col}$ to the stabilizer of a nonzero vector in $\operatorname{GL}_\kappa(\mathbf F_{P_{\rm col}})$; its orbit has exactly $P_{\rm col}^{\,\kappa}-1$ elements. The principal level has trivial class stabilizers, giving the class sum. The self-dual finite lattice belongs locally to the same unramified hermitian genus; the class sum traverses the global ideal classes, so using the present coefficient lattice preserves that mass.

The volume convention is $\operatorname{vol}U(j)=\prod_{i<j}2\pi^{i+1}/i!$. It gives the band constant identity
\[
\frac{\operatorname{bandConst}}{\prod_{j=\kappa-1}^{R-1}j!}
=\frac{1}{2^{h_0}\pi^{h_0m/2}(\kappa-1)!}.
\tag{9.14}
\]
The consecutive mass-ratio estimate of Fact B.29 has hypotheses $8f\le2^u$ and $j\ge4u+12$. Taking $u=\rho$, these hold by $\log f=O((\log x)^2)$, $\rho\asymp\sqrt x$ and $j\ge\kappa\asymp x^5$. Summing from $j=\kappa$ to $R-1$ gives
\[
\begin{aligned}
\log\frac{\operatorname{mass}(E,R)}{\operatorname{mass}(E,\kappa)}
&=f\sum_{j=\kappa}^{R-1}\big[(j+\tfrac12)\log D_{\rm rt}
+\log(j!)-(j+1)\log(2\pi)\big]+e_M,\\
|e_M|&\le2h_0\,2^{-\rho}.
\end{aligned}
\tag{9.15}
\]

For the energies, let $d_c=|\mathrm{Cl}|I$, put $\mathcal E_* =d_c^2/(d_B\operatorname{mass}(E,R))$ and $\mathcal E_{\mathscr S}=|\bar{\mathscr S}|d_c$, and set $Q_{\rm energy}=\mathcal E_*/\mathcal E_{\mathscr S}$. Substituting (9.8)–(9.9) and (9.12)–(9.15) into the energy and volume formulas of Fact B.30 cancels the class, volume and factorial factors and yields
\[
\log Q_{\rm energy}=f\kappa(\log g-\tfrac{15}2 L)+H_I+E_{\rm en}.
\tag{9.16}
\]
Here $u_{\rm col}=\log P_{\rm col}-\lambda$ and
\[
e_D=\log d_B+f\sum_{j=\kappa-1}^{R-1}\log(j!)-m\kappa S_w.
\]
The error is exactly
\[
\begin{aligned}
E_{\rm en}={}&f\log(1-P_{\rm col}^{-\kappa})+f\kappa u_{\rm col}-e_D-e_M\\
&-f\rho h_0\log g-\frac{fh_0^2}2\log D_{\rm rt}
+\frac{fh_0m}2\log(2\pi).
\end{aligned}
\]
We have $|E_{\rm en}|=o(f\kappa L)$: $u_{\rm col}\le\sqrt L$, $h_0,m=O(\sqrt x)$, $\kappa\asymp x^5$, $\log D_{\rm rt}=O((\log x)^2)$, and the error in (9.9) and the $m^2S_w$ term are both $o(f\kappa L)$. By (9.8) and $20L\le\log g\le22L$ we obtain
\[
\tau_B^{44}\mathcal E_{\mathscr S}\le\mathcal E_*,
\qquad
\tau_B^{18}\operatorname{codimFactor}\,\mathcal E_*\le\mathcal E_{\mathscr S},
\tag{9.17}
\]
where $\tau_B=b^{f\kappa/4}$ and $\operatorname{codimFactor}=2b^{3f\kappa/2}/g^{f\kappa}$. The second inequality has logarithmic main term $-3f\kappa L/2+H_I+o(f\kappa L)<0$, and the first has a margin of at least $(25/2-11)f\kappa L$. Also $\operatorname{codimFactor}\le1$.

The band condition is
\[
\prod_\tau\operatorname{bandConst}\, b^{7\kappa}
\left(\frac{|\varkappa_\tau|^{2\rho+1}}{gP_{\rm col}}\right)^{\kappa-n^7}
\le d_B^{-1}.
\]
Using (9.14) to cancel factorials, the logarithm of its left side multiplied by $d_B$ has main term at most
\[
f\kappa[(7+15/2)L-\log g]+o(f\kappa L)
\le-\tfrac{11}2 f\kappa L+o(f\kappa L)<0.
\]
The correction exponent $n^7$ costs $O(fm^8 L)=o(f\kappa L)$. The level bound $\log P_{\rm col}<30mL=60nL$ follows from (9.10).

The coordinate bound $I\le b^{2\kappa f}$ follows from (9.8), and the relative index is at least $(P_{\rm col}^{\,\kappa}/b)^f$ by (9.13). Finally the ratio of the left side of the packet bound of Fact B.30 to the right side with its factor $1+b^{-9}$ omitted is exactly
\[
\exp(e_M)(1-P_{\rm col}^{-\kappa})^{-f}.
\]
Because $\rho\asymp\sqrt x$, $L=x^\epsilon$, $\epsilon<1/100$, and $\log f=O((\log x)^2)$, this ratio is at most $1+b^{-9}$. Together with (9.7), (9.11), and the surjectivity of reduction, these are all the admissibility conditions in Fact B.30 for this Filling datum.



## 10. The relative family: frames, periods, Frobenius jets and exchange

### 10.1. Frames on the relative lattice

Let $J_E$ be the relative half-codifferent self-dual coefficient lattice of (5.10), which contains $\mathcal O_E$. This inclusion is specific to the chosen half-codifferent. Choose a fixed relative basis $\omega_i$. The conductor comparison gives
\[
A_E=\sum_i\mathcal O_C\omega_i\subset J_E\subset C_{\rm rel}^{-1}A_E,
\tag{10.1}
\]
where $C_{\rm rel}$ is fixed. The relative degree is fixed, and the Gram matrices and their conjugates come from a fixed finite list.

The exact base change $J_E=J_0\otimes_{\mathcal O_{C_0}}\mathcal O_C$ was established in §5.4, where $C_0$ here denotes the fixed bottom field of the relative extension. In particular the trace, relative different and selected half-ideal all commute with base change. The absolute half at a new $q_i$ lies in the cyclotomic factor and does not change the bottom relative lattice.

For the required unit-index property, at each rational prime $p$ in the support of $J_0$ choose $v_p\in J_0$ by the Chinese remainder theorem, with valuation equal to the minimum allowed by $J_0$ at every $w\mid p$. Such a choice exists because each local rank-one fractional ideal has a generator whose residue class may be lifted simultaneously. Outside the support take $v_p=1$. This produces a fixed finite list of reserved vectors.

We construct two relative frames with coprime fixed scalars. Write $H_{\rm rel}$ for the relative hermitian Gram matrix in the chosen basis. Choose a sufficiently large integer $A$ such that $A H_{\rm rel}^{-1}$ minus the outer products of all the reserved vectors is positive definite at every real embedding. Hermitian Gram–Schmidt gives positive real diagonal entries, and the Artin–Schreier sum-of-squares theorem expresses each as a finite sum of squares in the fixed real field. This represents the difference as a finite sum of vector outer products over the field. Choose a fixed integer $c$ clearing the denominators of these vectors, with $C_{\rm rel}\mid c$. Their $c$-multiples lie in $A_0$, and the reserved contributions are represented by $c^2$ copies of the corresponding original vectors. The resulting frame has scalar $Q_{\rm fr}=c^2A$ and includes prescribed copies of each basis vector, $1$, and each $v_p$. We have $Q_{\rm fr}>1$ and $C_{\rm rel}\mid Q_{\rm fr}$. Its cardinality and all conjugate bounds are fixed.

For the second frame, enlarge the fixed $C_{\rm rel}$ if necessary so that $H_{\rm rel}$ and $C_{\rm rel}^2H_{\rm rel}^{-1}$ are integral, using (10.1) and self-duality. The fixed bottom CM field $C_0$ is unramified over its real subfield at finite places: at any candidate ramified prime complex conjugation is nontrivial on another unramified root-of-unity factor, including at $d$. This is the argument of §5.

A unimodular hermitian module over an unramified quadratic local ring admits an orthonormal basis modulo any fixed ideal. Take a nonzero-norm vector in the finite residue field, lift it and normalize it by the surjectivity of the norm on units, then induct on the orthogonal complement. In the split case the module and its dual are paired free modules. This also holds in residue characteristic two. Thus the Chinese remainder theorem gives an orthonormal basis of $J_0/(Q_{\rm fr}C_{\rm rel}^2)J_0$. Lift its vectors to $u_a\in J_0$, with coordinate matrix $U$. At each prime dividing $Q_{\rm fr}$ the matrix $M_U=U^*H_{\rm rel}U$ is the identity modulo $Q_{\rm fr}C_{\rm rel}^2$, so $M_U$ and $U$ are invertible. It follows that
\[
H_{\rm rel}^{-1}-UU^*
=U(M_U^{-1}-1)U^*\in Q_{\rm fr}\operatorname{Mat}(\mathcal O_{C_0}).
\]
Indeed the two copies of $U$ use at most one factor $C_{\rm rel}$ each, retaining $Q_{\rm fr}$. Outside the primes dividing $Q_{\rm fr}$ all possible denominators are units. Therefore
\[
R_{\rm mat}=(H_{\rm rel}^{-1}-UU^*)/Q_{\rm fr}
\]
is a fixed integral hermitian matrix.

Since the discriminant of $K$ is coprime to $N_0$, we have $\mathcal O_{C_0}=\mathcal O_K\mathcal O_{\mathbf Q(\zeta_{N_0})}$. Expand $Q_{\rm fr}R_{\rm mat}$ using elements $\nu=\zeta_{N_0}^a$ or $\omega_K\zeta_{N_0}^a$; each $\nu\bar\nu$ is a positive rational integer. Termwise polarization gives
\[
Q_{\rm fr}R_{\rm mat}=VV^*-\operatorname{diag}(d_i),
\qquad d_i\ge0,
\]
with fixed integral $d_i$. For the off-diagonal terms use $(e_i+\bar\nu e_j)(e_i+\bar\nu e_j)^*$ and the version with a minus sign; the removed diagonal contributions are nonnegative integers. For a real diagonal entry $h$, the primitive sixth root $\zeta_6$ satisfies $\zeta_6+\bar\zeta_6=1$, so $h=\operatorname{Tr}(\zeta_6h)$ for the trace to the fixed real subfield. After expansion use $|1+\nu|^2-1-|\nu|^2$ and $|1-\nu|^2-1-|\nu|^2$ for the positive and negative terms. All columns of $V$ belong to $A_0\subset J_0$. This calculation is made in the fixed ring, not in an integer basis varying with the new ramification support.

Take a fixed $t_*\ge\max_i d_i+1$. From $t_*$ copies of the $Q_{\rm fr}$-frame remove $d_i$ designated copies of basis vector $i$, retaining all $v_p$ and $1$ reserves. Add the columns of $U,V$. The outer-product sum is
\[
t_*Q_{\rm fr}H_{\rm rel}^{-1}-\operatorname{diag}(d_i)+UU^*+VV^*
=(1+t_*Q_{\rm fr})H_{\rm rel}^{-1}.
\]
Thus $c_*=1+t_*Q_{\rm fr}$ is a second fixed scalar, with $\gcd(c_*,Q_{\rm fr})=1$. Both frames and all unit-index reserves extend by base change to $J_E$, with the same cardinalities, scalars and conjugate bounds.

### 10.2. The cyclotomic frame on the enlarged ramification support

Use the half-selecting element of §5.6, writing $c_N=(1+t_N\sqrt{-d})/2$ and $n_{\rm aux}=c_N\bar c_N=(1+dt_N^2)/4$. Here $t_N$ is odd and positive, at most $2\operatorname{rad}(N)$, with the prescribed residues at the old primes and the chosen roots at each new prime. Its conjugate is $1-c_N$; the ideals are coprime, and $\operatorname{rad}(N)\mid n_{\rm aux}\le C_d N^2$. The residue at two is fixed modulo four.

For each $p\mid N$ set $r_{N,p}=N/p$, $M_p=\prod_{\ell\mid N,\ell\ne p}\ell$ and
\[
V_p=-\prod_{\ell\mid N,\ell\ne p}\frac{\ell}{1-\zeta_\ell}.
\]
Then $M_p\le N$, $p\nmid M_p$, $V_p\mid M_p$, and the generator of (5.15) satisfies
\[
g_N(\zeta_p-1)M_p=NV_p.
\tag{10.2}
\]
This factor identity uses the chosen generator itself.

Since $n_{\rm aux}$ is nilpotent modulo $N$, the map $z\mapsto n_{\rm aux}z^2+z$ is a bijection modulo $N$: the difference of its values at $z,z'$ equals $(z-z')[1+n_{\rm aux}(z+z')]$, whose bracket is a unit. Choose $0\le z_{\rm aux}<N$ with $N\mid n_{\rm aux}z_{\rm aux}^2+z_{\rm aux}+1$. Put
\[
e_{\rm aux}=(n_{\rm aux}z_{\rm aux}^2+z_{\rm aux}+1)/N,\qquad
\beta_{\rm aux}=1-c_N+n_{\rm aux}z_{\rm aux}.
\]
Then $\beta_{\rm aux}+\bar\beta_{\rm aux}=1+2n_{\rm aux}z_{\rm aux}$ and $\beta_{\rm aux}\bar\beta_{\rm aux}=n_{\rm aux}Ne_{\rm aux}$. Define the vectors
\[
u_{p,j,k,i}=\zeta_N^j\left[
\mathbf1_{\{k=0\}}\zeta_p^i+
\frac{\beta_{\rm aux}M_p}{N}(\zeta_p^i-\zeta_p^k)\right],
\qquad
0\le j<r_{N,p},\quad0\le k,i<p.
\tag{10.3}
\]
The finite geometric sums of Fact B.31 give their Gram scalar
\[
C_N=\sum_{p\mid N}[N+M_p(1+2n_{\rm aux}(z_{\rm aux}+pM_pe_{\rm aux}))].
\]
The off-diagonal sums vanish; the diagonal sums use the displayed identities for $\beta_{\rm aux}$, derived from $c_N+\bar c_N=1$, $c_N\bar c_N=n_{\rm aux}$ and $n_{\rm aux}z_{\rm aux}^2+z_{\rm aux}+1=Ne_{\rm aux}$. Modulo any $p\mid N$, only $M_p$ remains nonzero, so $\gcd(C_N,N)=1$.

At a selected half, (10.2) shows $g_Nu_{p,j,k,i}$ is integral. At an unselected half, $c_N$ is a unit and $\bar c_N$ is not. The identity
\[
(1+c_Nz_{\rm aux})(1+\bar c_Nz_{\rm aux})=Ne_{\rm aux}
\]
implies that $1+c_Nz_{\rm aux}$ is divisible by $N$, and hence $\beta_{\rm aux}=\bar c_N(1+c_Nz_{\rm aux})$ is divisible by $N$. The vector is integral there. Outside $N$ the denominators are units. This proves the half-lattice integrality. If a coefficient embedding at $p$ selects the selected half, use $j=0,k=1,i=0$. The vector is $-\beta_{\rm aux}V_p/g_N$; both $\beta_{\rm aux}$ and $V_p$ are units there, and this one vector attains the minimum permitted valuation at every embedding over the fixed embedding of $K$. At an unselected half the root-of-unity vector $1$ has the required property.

The $N$ powers of $\zeta_N$ give a frame of scalar $N$ (Fact B.31). Combine it with the scalar-$C_N$ frame (10.3). The coprime-scalar identity of Fact B.31 gives scalar $m_0$ with every multiplicity at least $R_{\rm res}$ whenever
\[
m_0\ge ((n_{\rm aux}+2)N)^6(R_{\rm res}+1).
\]
As $n_{\rm aux}\le C_dN^2$, one uniform sufficient threshold is
\[
T_R=C'_dN^{18}(R_{\rm res}+1).
\tag{10.4}
\]
Also $|\beta_{\rm aux}|\le1+\sqrt{n_{\rm aux}}+n_{\rm aux}N$, so each conjugate of every vector in (10.3) has absolute value at most $C_dN^3$. There are $\sum_{p\mid N}Np\le N^3$ vectors.

For each $p$, tensor the relative reserved vector $v_p$ with the cyclotomic all-embedding unit vector. The finite period formula (10.11) below and the simultaneous minimum valuations of the reserves imply
\[
|\iota(\operatorname{periodFactor}\,\overline{\Phi_\tau(v)})|_p=1
\quad\text{for every }\tau.
\]
This is a single vector for all embeddings, rather than separate local generators.

Tensor the fixed $Q_{\rm fr}$-frame with the $N$ powers of $\zeta_N$. This gives an absolute frame of scalar $Q_{\rm fr}N$, length at most $CN$, and bounded conjugates. Repeating each vector $Q_{\rm fr}N$ times gives scalar $(Q_{\rm fr}N)^2$, length at most $CN^2$, and take $\delta_{\rm vac}=Q_{\rm fr}N\in K$. The underlying frame reconstruction identity is
\[
x=\frac1{Q_{\rm fr}N}\sum_{i,j}
\operatorname{Tr}_{E/K}(x\overline{u_i\zeta_N^j})u_i\zeta_N^j.
\tag{10.5}
\]
This is the Galois trace identity, valid without commutativity of $G_s$. For a fixed CM isogeny integer $e$, repeat $e^2$ times more and take $\delta_{\rm vac}=Q_{\rm fr}Ne$.

To realize any prescribed sufficiently large scalar, in particular $g$, tensor a cyclotomic frame of scalar $a_0$ with the relative $Q_{\rm fr}$-frame and one of scalar $b_0$ with the relative $c_*$-frame. The union has scalar $Q_{\rm fr}a_0+c_*b_0$. For $T_R$ from (10.4), the sufficient threshold is
\[
g\ge(Q_{\rm fr}-1)(c_*-1)+(Q_{\rm fr}+c_*)T_R,
\qquad
(Q_{\rm fr}-1)(c_*-1)+(Q_{\rm fr}+c_*)T_R
\le CN^{18}(R_{\rm res}+1).
\tag{10.6}
\]
Choose $b_0$ in the correct residue class modulo $Q_{\rm fr}$ with $T_R\le b_0<T_R+Q_{\rm fr}$, and put $a_0=(g-b_0c_*)/Q_{\rm fr}$. The threshold implies $g-b_0c_*-Q_{\rm fr}T_R\ge-(Q_{\rm fr}-1)$; since it is a multiple of $Q_{\rm fr}$ it is nonnegative. Hence both $a_0,b_0\ge T_R$. Here $R_{\rm res}\le6fb$, so the logarithm of the right side is $L+O((\log x)^2)$, whereas $\log g\ge20L$. Thus (10.6) holds. The half-idele is the product of the relative and cyclotomic half-ideles; the product of the relative reserve with the cyclotomic unit vector attains the minimum valuation of this product at every embedding, retaining the unit-index property and all multiplicities.

In the CM theta construction of Fact B.32 use (10.5), with coordinate
\[
-\frac{\operatorname{Tr}_{E/K}(\gamma_{\rm coord}\overline{u_i\zeta_N^j})}{Q_{\rm fr}N}.
\]
The finite-part construction requires only the frame and $\delta_{\rm vac}\bar\delta_{\rm vac}=(Q_{\rm fr}N)^2$, without a splitting restriction on prime factors of $Q_{\rm fr}$. Its integrality follows from the half-lattice and (10.11). There are at most $CN^2$ frame factors, the fixed CM theta factors have bounded conjugates, and the logarithm of the finite residue index is $O(fn\log N)\le CN^2n$. Consequently a nonzero algebraic clearing scalar $c_{\rm vac}$ makes the vacuum integral and satisfies, for all conjugates over $K$,
\[
|\sigma(c_{\rm vac}\operatorname{vacuum})|\le\exp(CN^2n).
\tag{10.7}
\]
The exponent is exactly the stated quadratic bound in $N$. It uses the scalar-$(Q_{\rm fr}N)^2$ frame, not the scalar-$g$ frame.

For $\sigma\in\operatorname{Gal}(\mathbf C/K)$ write $\sigma_E$ for its restriction to $E$. The half-choices come from $K$, so $\sigma_E(J_E)=J_E$. Conjugating each vacuum-frame vector by $\sigma_E$ gives a frame on the same lattice with the same rational scalar and conjugate bounds. Use Fact B.32 with this frame and the CM isogeny $e_\sigma$ to obtain the finite part $F'_\sigma$. The coordinate transformation is the exact trace equality
\[
\sigma\operatorname{Tr}_{E/K}(\gamma_{\rm coord}\bar v)
=\operatorname{Tr}_{E/K}(\sigma_E(\gamma_{\rm coord})
\overline{\sigma_E(v)}),
\]
compatible with the permutation of the CM embeddings. This gives the conjugacy of the jets, without requiring the original list of relative vectors to be permuted by $G_s$.

### 10.3. Archimedean and prime-adic period identities

The same element $c_N$ specifies the halves of the different-support primes. Take the finite idele $\alpha_N$ of §5.6, equal to $\gamma_N^{-1}$ where $w\mid c_N$ and one elsewhere. Galois invariance of the different gives
\[
v_w(\alpha_N\bar\alpha_N\gamma_N)=0
\tag{10.8}
\]
at every finite place, and the valuations of $\alpha_N$ are invariant under $\operatorname{Gal}(E/K)$. The integer $C_{\rm fix}$ clears $\eta^{-1}$, so $C_{\rm fix}N\alpha_N$ is integral since $N/g_N$ is integral. The clearing does not change any chosen finite modulus.

For the splitting character use $s_0=\chi_{\rm fin}(\alpha_N)^{-1/f}$ as in (5.23). Fact B.7 gives a positive $h'$ and $y\in E^\times$ such that $\alpha_N^{h'}$ and $y$ have equal valuations and
\[
\chi_{\rm fin}(\alpha_N)^{h'}=\prod_\tau\Phi_\tau(\bar y)
=N_{E/K}(\bar y)\in K^\times.
\tag{10.9}
\]
Hence $s_0$ is algebraic and all its conjugates over $K$ have the same absolute value. The norm product (10.8) gives
\[
|\alpha_N|_{\rm fin}=(D_{\rm rt}/\sqrt d)^f,\qquad
|\sigma(s_0)|^2=D_{\rm rt}/\sqrt d.
\tag{10.10}
\]
At each $\iota: \mathbf C\to\mathbf C_p$, the invariance of the valuations of $\alpha_N$ makes the $f$ prime-adic factors of (10.9) equal in absolute value. Thus
\[
|\iota(s_0)|_p=
\left|\operatorname{adeleExtension}
(\iota\circ\Phi_\tau\circ\operatorname{conj},\alpha_N)\right|_p^{-1}
\tag{10.11}
\]
for every $\tau$, including when $p\mid f$. This is an equality of absolute values, so taking the $f$th root has no separability restriction.

The fixed CM elliptic curve and Fact B.8 give the conjugate period $\Omega_\sigma$ and the finite adele $\beta_\sigma$, with $\operatorname{area}(C^\sigma)=|\Omega_\sigma|^2\sqrt d/2$. The unit $u_0$ of Fact B.9 has the stated Chowla–Selberg normalization. The definitions of Fact B.10 are
\[
\operatorname{periodFactor}=s_0/u_0,\quad
\operatorname{areaScale}=\sqrt{2\pi/\sqrt d},\quad
\operatorname{jetScale}=\operatorname{periodFactor}\operatorname{areaScale}/\Omega_0,\quad
t_\sigma=\sigma(\operatorname{periodFactor})\operatorname{areaScale}/\Omega_\sigma.
\]
By (10.10) and the area normalization,
\[
|t_\sigma|^2=\frac{D_{\rm rt}}{2\pi e^{\mathrm{CS}(K)}}
=\Omega_{\rm big}^{-1},\qquad
\Omega_{\rm big}=\frac{2\pi e^{\mathrm{CS}(K)}}{D_{\rm rt}}.
\tag{10.12}
\]
Since $D_{\rm rt}\asymp N$ and $\log N=O((\log x)^2)$, $|\log\Omega_{\rm big}|=O((\log x)^2)$. The same $\operatorname{periodFactor}$ is used in (10.11), because $u_0$ is a unit at all finite embeddings. The finite and infinite jet normalizations are therefore fixed together.

### 10.4. Frobenius pairing on the noncommutative group

Fix a prime-adic embedding $f_0:E\to\mathbf C_p$ and index the selected CM embeddings by $g'\in G_s$, with $f_{g'}=f_0\circ g'$. Write $c_E$ for the central complex conjugation of $E/\mathbf Q$.

If $p\ne d$ and $\chi_K(p)=-1$, then $p$ is unramified in $E$. Choose the arithmetic Frobenius $F$ compatible with $f_0$; it induces conjugation on $K$ and $\zeta_N\mapsto\zeta_N^p$. For odd $j$ set
\[
T_j=F^jc_E=(Fc_E)^j\in G_s.
\tag{10.13}
\]
For a tight frame $(w_i)$ of scalar $M_{\rm frame}$ and $z_{g',i}=\beta f_{g'}(\bar w_i)$, the characteristic-$p$ quotient of Fact B.33 satisfies
\[
\sum_i z_{g',i}^{p^j}z_{g'',i}
=\beta^{p^j+1}M_{\rm frame}\,\mathbf1_{\{T_jg'=g''\}}.
\tag{10.14}
\]
Indeed the Frobenius relation reads $f_0(c_Eg'(w_i))^{p^j}=f_0(F^jc_Eg'(w_i))$ in the quotient. The tight-frame Gram identity gives (10.14). The order of composition is retained; $F$ need not commute with $g'$. At a nonsplit $p$ the half-idele is a unit, so the frame vectors are prime-adically integral, and the period formula (10.11) applies without any extra splitting hypothesis on clearing integers.

At $p=d$, the extension $M/\mathbf Q$ is unramified and $K/\mathbf Q$ is totally ramified. Let $\jmath_K=(1,c_K)$ be the pure $K$-inertia involution and $F$ the Frobenius lift fixing $K$. Every $j\ge1$ is live; set
\[
T_j=\jmath_KF^jc_E\in G_s.
\tag{10.15}
\]
Since $\jmath_K$ acts trivially modulo $\sqrt{-d}$, the same calculation gives (10.14). Both (10.13) and (10.15) have projection $-p^j$ in the cyclotomic quotient. In particular the even $j$ at $d$ are retained.

The Frobenius packing condition uses the left actions $g'\mapsto T_jg'$. Changing the prime-adic embedding conjugates the Frobenius element but does not change its cyclotomic projection, and all estimates are uniform. The thick set lies in the prescribed central coset, and its projected short-return exclusion suffices to exclude three thick points in the full orbit. The permutation of CM places in the conjugate-jet comparison is the composition of embeddings $\sigma\circ\Phi_\tau$, as in the trace identity (10.5), without a commutativity assumption. Equation (10.14) is the needed Frobenius row identity for the null-cone, jet divisibility and large-split constructions of Fact B.33; the quantitative packing is proved next.


### 10.5. Frobenius packing and uniform jet loss

At each nonsplit prime $p$ take integers $n_\sigma$ with
\[
w_{\rm nom}(\sigma)\le n_\sigma\le w_{\rm nom}(\sigma)+J_{\rm round}.
\]
Let $c_{\rm loss}=\lceil60b/\kappa\rceil$, $l_\sigma=\max(n_\sigma-c_{\rm loss},0)$ and $A_\sigma=\prod_{j=1}^{c_{\rm loss}}(l_\sigma+j)$. The depth-loss integer is $A_\sigma^2$. Define
\[
\alpha_p=\frac{1-\chi_K(p)}2,\qquad
\operatorname{Ask}_p(\sigma)=\alpha_p\sum_{e\ {\rm live}}
\left(\frac{w_{\rm nom}(\sigma)}{p^e}-w_{\rm nom}(T_e\sigma)\right)_+,\qquad
F(p)=\sum_\sigma\operatorname{Ask}_p(\sigma).
\tag{10.16}
\]
For inert primes the live exponents are the positive odd integers, and at $p=d$ they are all positive integers. Define $\rho_p=1/(p^2-1)$ for inert $p$ and $\rho_d=1/[2(d-1)]$. The geometric series gives
\[
\alpha_p\sum_{e\ {\rm live}}p^{-e}=\frac1{p-1}-\rho_p.
\tag{10.17}
\]
Thus the ramified prime carries coefficient $1/2$.

For $p\le\kappa$ the horizon in (7.3) ensures $13^{h_{\rm pack}-1}\ge\kappa$ and covers the Frobenius truncation involving $h_2$. Section 7 excludes three thick places in the core projection within length $2h_{\rm pack}\le H_{\rm arc}$, also after lifting along the new auxiliary fibers. At inert $p\le\kappa$ we have $p\ne q$. If the projection of $T_1$ had a period $u\le H_{\rm arc}$ then $p^{2u}=1$ in that projection. The lifting-the-exponent estimate gives
\[
Q_q\le2H_{\rm arc}p^{q-1}\le2H_{\rm arc}\kappa^{q-1}
<x^{11(q-1)}\le Q_q
\]
for sufficiently large $x$, a contradiction. The order of $T_1$ is consequently greater than $2h_{\rm pack}$. At $p=d$ use (7.15) instead, excluding every thick-to-thick return. No order bound for $p>\kappa$ is needed.

We construct the packing of Fact B.34 in two branches. First let $p>\kappa$; eventually $p\ne d$, so $p$ is inert. Put $i_\sigma=1$ and
\[
y_\sigma=\min(n_{T_1\sigma},\lfloor l_\sigma/p\rfloor).
\]
Since $T_1$ is a permutation, there is at most one incoming edge at each $\tau$, from $T_1^{-1}\tau$. Its multiplicity is at most $\min(n_\tau,c_{\rm loss})$, the second bound following from $n_\sigma\le2b$, $p>\kappa$ and $c_{\rm loss}\ge60b/\kappa$. The outgoing edge satisfies $py_\tau\le(n_\tau-c_{\rm loss})_+$; when $n_\tau<c_{\rm loss}$ it is zero. Thus the capacity condition holds even for a fixed point of $T_1$. The earlier-collision condition is vacuous since there is no positive odd $j<1$.

Writing $q_\sigma=\lfloor l_\sigma/p\rfloor$, we have $q_\sigma\le c_{\rm loss}$ and
\[
v_p(n_\sigma!)-y_\sigma
\le(q_\sigma-n_{T_1\sigma})_++2v_p(A_\sigma)
\le\operatorname{Ask}_p(\sigma)+2v_p(A_\sigma).
\tag{10.18}
\]
For the first inequality use $v_p(l!)=q+v_p(q!)$ and $q!\mid c_{\rm loss}!\mid A_\sigma$. For the second use $J_{\rm round}\le c_{\rm loss}$ and the term $e=1$ of (10.16). When $n_\sigma<c_{\rm loss}$, use $n_\sigma!\mid c_{\rm loss}!\mid A_\sigma$ directly.

Now let $p\le\kappa$. At an inert prime put $y_\sigma\ne0$ only if $\sigma$ is thick and there is an odd $i<h_{\rm pack}$ such that $T_i\sigma$ is thick. Take that unique $i$ for $i_\sigma$ and put $y_\sigma=\lfloor n_\sigma/p^i\rfloor$. All other $y_\sigma$ are zero, and at $p=d$ take every $y_\sigma=0$. The exclusion of three thick points gives uniqueness, at most one incoming edge per target, and no outgoing edge from a thick target with an incoming edge. An earlier odd collision would, by translating the two indices, give three thick points within length $2h_{\rm pack}$ or a period shorter than $2h_{\rm pack}$. Both have been excluded. Incoming multiplicity is at most $2b/13$ and a thick target has $n_{\rm target}\ge b$, proving the capacity condition. These are exactly the three conditions of Fact B.34.

For the estimate subtract $\operatorname{Ask}_p(\sigma)$ and $y_\sigma$ from $\alpha_p\sum_{e\ {\rm live}}n_\sigma/p^e$. Every short non-return term is at most $b_2+J_{\rm round}/p^e$, the unique thick return is canceled by $y_\sigma$ with error less than one, and the total short-term error at a thin place is at most $b_2+J_{\rm round}/(p-1)$ per corresponding bound. The tail is at most
\[
\frac{2b p^{1-h_{\rm pack}}}{p-1}\le\frac{c_{\rm loss}}{30(p-1)}.
\]
It follows that
\[
\left(\frac1{p-1}-\rho_p\right)n_\sigma-y_\sigma-
\operatorname{Ask}_p(\sigma)
\le h_{\rm pack}b_2+\frac{J_{\rm round}}{p-1}+1+
\frac{c_{\rm loss}}{30(p-1)}.
\tag{10.19}
\]
At $d$ the termwise comparison has factor $1/2$ and $y_\sigma=0$; since $\alpha_p y_\sigma=y_\sigma$ the same upper bound holds with all live exponents.

From $x_1\ge x^{10^6}$ and $b_2\le a/x_1+N$ we get $(h_{\rm pack}+4)b_2\le c_{\rm loss}/(8\kappa)$. Also $J_{\rm round}\le c_{\rm loss}/8$ and $1\le c_{\rm loss}/[8(p-1)]$. Thus adding $4b_2$ to the right side of (10.19) still leaves it below $c_{\rm loss}/(p-1)$. Legendre's formula gives
\[
2v_p(A_\sigma)\ge2v_p(c_{\rm loss}!)\ge c_{\rm loss}/(p-1);
\]
the last inequality holds uniformly for $p\le\kappa$ because $c_{\rm loss}/\kappa\gg\log c_{\rm loss}$. Therefore
\[
\sum_\sigma\left[
\left(\frac1{p-1}-\rho_p\right)n_\sigma+4b_2-y_\sigma\right]
\le F(p)+\sum_\sigma v_p(A_\sigma^2).
\tag{10.20}
\]
Equations (10.18) and (10.20) are the two numerical branches of Fact B.34 with the enlarged rounding tolerance and the genuine left pairings.

The scalar-$g$ frame has $p\nmid g$ at every nonsplit prime. The period identity (10.11) gives its integrality and (10.14) gives the null-cone and normal-form hypotheses of Fact B.33. The large-split construction of Fact B.34 uses only capacity, earlier-collision exclusion and formal series operations, with the finite indexing permutation given by $T_j$. Hence the jets have the same forced valuation $F(p)$ and the same depth-loss integer. Finally,
\[
\sum_\sigma\log(A_\sigma^2)\le2fc_{\rm loss}\log(2b+c_{\rm loss})
=O(f(b/\kappa)L)=o(fmb/\kappa).
\]
The added vacuum term $CN^2$ is also $o(fmb/\kappa)$, since $f\asymp N$ and $\log N=o(L)$. The new tolerance has not increased any $n_\sigma$ above $2b$.

### 10.6. Auxiliary pairs, parameter compatibility and aptness

Fix $1\le j\le m$. Let $W_j$ be the signed row space of (9.6), with target index set the row indices disjoint union $\{0,\ldots,t-1\}$. The inclusion $\iota$ is that of the first component. If $s_j(c)$ is its sign and $b(c)$ the basis number, put
\[
\begin{aligned}
\operatorname{ord}(c)&=
\begin{cases}b(c)&s_j(c)=1,\\R-1-b(c)&s_j(c)=-1,\end{cases}\\
\operatorname{colsPlus}(\tau,l)&=
[\sigma_\tau(l-1)-\max(\sigma_\tau(l),t/2-w_j(\tau))-1]_+,\\
\operatorname{colsMinus}(\tau,l)&=
[\min(\sigma_\tau(R-l-1),-w_j(\tau)-t/2)-\sigma_\tau(R-l)-1]_+.
\end{aligned}
\]
The finite places are those of $\mathfrak M$ together with the tame support $Q_\theta$ of the twist, and the character is $\operatorname{liftChar}(\theta,j)$ of (9.5). These data define the auxiliary pair of Fact B.35: the weight formula, disjoint supports and positive rank difference give the character and rank conditions.

Let $a_+$ denote the number of positive signs on $W_j$ and let $u(p)=0$ for $p<a_+$ and $t$ otherwise. The column formulas give the target Harish–Chandra parameter exactly as
\[
R+2
\begin{cases}
\sigma_\tau(p-u(p))+w_j(\tau)-a_+&u(p)\le p-a_+,\\
t/2-p&\text{otherwise}.
\end{cases}
\tag{10.21}
\]
The parameters $\sigma_\tau$ are strictly decreasing; before the positive cut $\sigma_\tau+w_j\ge h_2$, and after it $\sigma_\tau+w_j\le-h_2$. As $h_2$ exceeds all the rank offsets, the inserted $t$ central columns are separated from the two outside bands. Formula (10.21) gives the correspondence of signed parameters, the ordering within each sign, and the vanishing of $\operatorname{colsPlus}$ and $\operatorname{colsMinus}$ beyond their respective ranks. This verifies the fitting conditions of Fact B.35. The edges in both grids are given by the integer matchings of Fact B.36; their size condition is the signed gap greater than the grid ranks. The larger half-gap thus gives the required joint harmonics and arrow maps.

At each chosen residue field choose a good label, namely a monic squarefree polynomial of degree $R$ with no root in $\mu_{M_\omega}$. Require at least one primitive label over each $g_i$. For each such tuple the six conditions of Fact B.37 are satisfied: the same places, tame part $\omega^j\theta$, odd ranks $R,t$, the two rank bounds, the specified labels and primitive witnesses, and no root one in the twisted labels. For the last condition, the twist $\theta$ is trivial at the chosen places and $\omega^j$ has order dividing $M_\omega$. Twisting multiplies each label root by the inverse of the character name; if the result were one, the original label would have had an $M_\omega$th root of unity as a root.

For the rank-one auxiliary pair take all labels $X-1$. Since $1\le j\le m<M_\omega$, $\omega^j$ is nontrivial at every chosen place and twisting removes the root one. Section 10.8 establishes a nonzero projector and the dimension of its range; the aptness conditions here apply to that range.

### 10.7. The sharp data, Gram factor, triangle order and exchange

The finite moduli are $\mathfrak m_\theta(c)=\mathfrak M^c Q_\theta$. The two triangle moduli are $\mathfrak M Q_\theta$ and $\mathfrak M^{b_1}$, with generator $\bar\pi_G^{\,b_1}$ for the latter. None of the coordinate-clearing integers is inserted into a finite modulus.

The finite point requires the valuation identity
\[
v(c_{\rm real})=v(a_{\rm point}\bar a_{\rm point}),\qquad
c_{\rm real}=-(\sqrt{-d}\,g\varpi_N)^{-1}.
\tag{10.22}
\]
This follows placewise from the full different identity, the self-dual coefficient lattice, and the norm product $b_g\bar b_g=(g)$ for its finite scaling. The scalar $c_{\rm real}$ is real, or conjugation-fixed, but need not be positive.

The general finite-matrix construction of Fact B.38 applies to a matrix function $F$ on the finite residue ring $\mathcal R$, with support admitting a fixed left inverse, nonzero squared norm and the prescribed tame support. It gives the sharp lift vector, with constant
\[
c_F=\frac{\sum |F|^2}{|\operatorname{Mat}(\mathcal R)|\,|\operatorname{GL}_{\rm source}(\mathcal R)|}.
\tag{10.23}
\]
For the character lift use
\[
\gamma_Q=\prod_{w\mid Q_\theta}|\operatorname{GL}_{R}(k_w)|,\qquad
F=\gamma_Q\,\operatorname{levelIndicator}.
\]
The transpose of the inclusion is the left inverse on the support. The Chinese remainder theorem gives
\[
\sum|F|^2=\gamma_Q^2\left(\prod_{w\mid Q_\theta}Nw\right)^{tR}.
\tag{10.24}
\]
On principal-level invariant vectors we have the exact equality of lifts
\[
\operatorname{lift}(\operatorname{auxDatum},y)=
\operatorname{lift}(\operatorname{modDatum}(\gamma_Q\operatorname{levelIndicator}),y).
\tag{10.25}
\]
In particular, the factor $\gamma_Q$ is part of the same map.

With $K'$ the auxiliary-pair level group and $\mathcal R_\theta=\mathcal O_E/(\mathfrak M Q_\theta)$, put
\[
\operatorname{gramFactor}
=[K_0:K'\cap K_0]\,
\frac{\gamma_Q^2(\prod_{w\mid Q_\theta}Nw)^{tR}}
{|\operatorname{GL}_{R}(\mathcal R_\theta)|},
\qquad
\operatorname{rallisTerm}=
\frac{\operatorname{cosetTerm}}
{|\operatorname{Mat}_{(R+t)\times R}(\mathcal R_\theta)|}.
\tag{10.26}
\]
The compatibility of §10.6, (10.23)–(10.25), and the Rallis identity of Fact B.39 give a nonzero $A_j$ chosen before $\theta$, with
\[
\langle\operatorname{auxLift}x,\operatorname{auxLift}y\rangle
=\sum_\gamma A_j\operatorname{gramFactor}\,
\operatorname{rallisTerm}(x,y,\gamma).
\tag{10.27}
\]
The auxiliary lift is injective. Here $A_j$ is the Rallis constant times the number of Weyl indices of the target with its specified weight, which does not vary with the weight-zero twist. Equation (10.25) identifies the adjoint theta map with the lift on forms, and the algebraic-coordinate comparison converts its inner products. Thus (10.27) is the Gram identity for the vectors in the later determinant.

For a triangle arrow take $F$ to be the indicator of a single inclusion matrix, so $\sum|F|^2=1$. Define
\[
\begin{aligned}
\operatorname{triangleOrder}(z,\theta,n')&=
|\operatorname{GL}_{\operatorname{GridIndex}(z,0,n')}(\mathcal R_{\rm triangle})|,\\
\operatorname{gridChar}(\theta,c,l,n')&=
\operatorname{liftChar}(\theta^{\,l+1}\text{ if }c,\text{ else }1,l+1)
\,\upsilon_{U(1)}^{(|n'|+\mathbf1_{\{\neg c\}})/2}.
\end{aligned}
\tag{10.28}
\]
For the same single-point theta vector Fact B.40 gives
\[
\operatorname{triangleOrder}(z,\theta,0)\langle a'x,a'y\rangle
=\sum_\gamma C_{\rm triangle}\,
\frac{\operatorname{cosetTerm}(x,y,\gamma)}
{|\operatorname{Mat}_{\rm target\times source}(\mathcal R_{\rm triangle})|},
\tag{10.29}
\]
where $a'$ denotes the arrow. It also gives injectivity and adjoint stability. The constant $C_{\rm triangle}$ is chosen before $\theta$ for the present parameter family.

For exchange the twist is required to be an $m$-fold twist: at every $w\mid Q_\theta$ the characters $\theta_w^n$ are nontrivial for $1\le n\le m$ (Fact B.41). Fix a grid square $a',b'<m$ and put
\[
\nu_0=\mu_{a'+1}^0\mu_{b'+1}^0,\quad
\mu_\tau=w_{a'+1}(\tau)+w_{b'+1}(\tau),\quad
n_\theta=\begin{cases}a'+1&z,\\ b'+1&\neg z,\end{cases}
\qquad
\nu_\theta=(\nu_0\theta^{n_\theta})^{-1}.
\]
At the chosen places the exponent of $\omega$ lies between $2$ and $2m$, so is nontrivial because $M_\omega>2m$. At $Q_\theta$ use the $m$-fold condition. Thus $\nu_\theta$ has the required tame type for $\mathfrak M^{b_1}Q_\theta$. The four edges of the square have been constructed in §10.6. Their rank difference is $2t$, their negative-sign counts add to the same number, and the total rank is at most $2\mu_\tau$ plus twice the negative-sign count, since $h_2\ge n(m)$ in the grid bounds. The paired products of their characters, using (10.28), cancel the splitting-character factors and equal the rank twist of $\nu_\theta^{-1}$ (Fact B.41).

The exchange identity (Fact B.41) then supplies a nonzero $c_\theta$ and a twist-independent scalar $\kappa_{\rm square}$, possibly zero, such that
\[
|c_\theta|^2=C_{\rm square}
\left(\prod_{w\in S_\theta}Nw\right)^{t^2}
\prod_{j=1}^t|L^{S_\theta}(j,\nu_\theta)|^2,
\tag{10.30}
\]
\[
\sum_y\Psi(y)L'_\theta(y)
=\frac{\kappa_{\rm square}}{c_\theta}\sum_x\Phi(x)L_\theta(x)
\tag{10.31}
\]
for every pair of the specified finite partners $\Phi,\Psi$. The set $S_\theta$ consists of the places of the modulus, so the product of their norms is $N(\mathfrak M Q_\theta)$, not the norm of $\mathfrak M^{b_1}Q_\theta$.

The partners are constructed by the finite graph kernel of Fact B.42. The residue ring is a finite product of quotients of discrete valuation rings, with the valuation-pair property. The kernel retains its general-linear denominators, its nonzero normalization is a root of unity, and it transfers the support's left inverse to the opposite block. The finite sum is exactly
\[
|\operatorname{GL}_{a'}(\mathcal R)|
\sum_y p(y)L'_\theta(y;\operatorname{incl})
=\frac{\kappa_{\rm square}}{c_\theta}
|\operatorname{GL}_{n'\sqcup b'}(\mathcal R)|
\sum_x\operatorname{nextDatum}(p)(x)L_\theta(\operatorname{incl},x).
\tag{10.32}
\]
Across $a'$ squares these scalars are multiplied one at a time and the tidy order increases by $2a'$. This preserves all same-map normalizations.

Sections 11.8 and 12.4.3 give the common ratio-height budget $\sum_\ell9c_{{\rm r},\ell}\log\ell\le Q_{\rm size}^{10}$ for the same fitted family. The height assertion of Fact B.43 concerns the normalized inverse squared family $(|c_\theta/c_1|^2)^{-1}$, not the absolute height of $c_\theta$. Multiplying the $t$ ratios in (10.30) gives a height bound $2tQ_{\rm size}^{10}$; the integer powers of the modulus norms have zero cost in this family. There are at most $m^2$ squares, so
\[
\operatorname{Cost}_{\rm direction}
\le2m^2tQ_{\rm size}^{10}
\le120x^6 Q_{\rm size}^{10}=o(faL^4).
\tag{10.33}
\]
Indeed $m\le2\sqrt x$, $t=5R\le15x^5$, $Q_{\rm size}^{10}=\exp(O((\log x)^2))$, and $a\ge x e^L$. The exchange budget in §12 uses precisely this coefficient and normalized family.


### 10.8. The good projector and the normalized Bessel main term

For each $g_i$ there are $f$ chosen residue fields, all isomorphic to $\mathbf F_{g_i}$. Fact B.44 bounds the bad share provided
\[
1<R<g_i,\quad (1+M_\omega+2R)/g_i\le\epsilon_{\rm bad}\le1,\qquad
2R(2R\log g_i+1)L_{\rm bad}\le f.
\]
Take $\epsilon_{\rm bad}=b^{-9}/(4f)$ and $L_{\rm bad}=10\log b$. The first two conditions follow from $g_i\ge b^{10}$ and $\log(fM_\omega R)=O((\log x)^2)=o(L)$; the last follows from $R^2L^2=o(f)$. Thus on either side the bad central idempotent has identity coefficient
\[
\operatorname{Re}(1-e_i)(1)\le f\epsilon_{\rm bad}+e^{-L_{\rm bad}}
\le b^{-9}/2\le b^{-8}/2.
\tag{10.34}
\]
The tensor product of the two good idempotents is the good projector $e_0$, the sum of the tuple idempotents over the specified good families. The congruence $g_i\equiv1\pmod{M_\omega^2}$ also preserves primitive labels under the required multiplication of roots by $M_\omega$th roots of unity (Fact B.44).

The all-level attachment and local-type assertions of §5.7 make each occurring primitive label unique. Apply Fact B.45 to the injective auxiliary lift to obtain label rigidity for $W_j$, and to the column embedding to obtain label rigidity for the projected column space $Y_0$. The attachment is constructed for the same auxiliary pairs of §10.6 independently of the row nonvanishing assertion.

The good-form transfer of Fact B.45 then transfers the good Hecke trace from $Y_0$ to the definite space $W_m$. The Rallis constants and exact lift identities of §10.7 give equality of traces at each eigensystem, hence equality of dimensions. The definite principal level has trivial class stabilizers: at an odd completely split $g_i$ the group $1+g_i\operatorname{Mat}_R(\mathbf Z_{g_i})$ is torsion-free, and its intersection with a finite class-automorphism group is trivial. The class sum and formal-degree formula therefore give
\[
d_{\rm row}:=\dim\operatorname{Rows}
\le|\mathcal G|d_B\operatorname{mass}(E,R).
\tag{10.35}
\]
The hermitian genus is the one in (9.13).

Let $\nu_U$ be the unipotent covolume of the Filling datum. Fact B.46 gives, for its Bessel subgroup rational points,
\[
\operatorname{amplitudeSum}_{\rm Bessel}(c,1,c';i,j)
=\nu_U\mathbf1_{\{c=c',\,i=j\}}.
\tag{10.36}
\]
The rational-class cutoff sums to one and the normalized Bessel function has integral one. The different and finite lattice factors are already included in the same $\nu_U$.

The compatibility of §9.4 gives the Poincaré map $Q$ satisfying
\[
\langle\rho(s)Qe_y,Qe_x\rangle
=c_{\rm pos}\operatorname{amplitudeSum}(x,s,y),
\]
with $c_{\rm pos}>0$ the level measure. Choose $t_{\rm norm}>0$ with $t_{\rm norm}^2c_{\rm pos}\nu_U=1$ and put $P=t_{\rm norm}Q$. Then
\[
\langle\rho(b')Pe_y,\rho(a')Pe_x\rangle
=\operatorname{amplitudeSum}(x,(a')^{-1}b',y)/\nu_U.
\tag{10.37}
\]
By (10.36), the Bessel main term is the Kronecker delta with coefficient exactly one.

All admissibility conditions for the tail and second-moment estimates of Fact B.46 were verified in §9.4. Combining them with (10.34)–(10.37) gives the following: for any row subspace $F$, writing $\phi=\dim F/d_{\rm row}$, there is $s\in\mathcal G$ such that
\[
\dim(Q_s^{-1}F)\le
\left[\frac{1+\phi}{2}+\frac{19}2b^{-4}\right]\dim\operatorname{Column},
\qquad Q_s=e_0\rho(s)Q.
\tag{10.38}
\]
A common nonzero scaling does not change these inverse-image dimensions.

To make the columns ramified at $P_{\rm col}$, use $T=\prod_{w\mid\pi_{\rm col}}(1-z_w)$, where $z_w$ is the local averaging operator of Fact B.47. Its successive factors satisfy
\[
\dim T^{-1}U\le\dim U+\frac{f}{P_{\rm col}-1}\dim\operatorname{Column},
\]
and increase shortness by the precise factor $4^f$. By (9.10), $f/(P_{\rm col}-1)+(19/2)b^{-4}\le b^{-2}$. Consequently
\[
\dim((Q_sT)^{-1}F)
\le\left[\frac{1+\phi}{2}+b^{-2}\right]\dim\operatorname{Column}.
\tag{10.39}
\]
Taking $F=\operatorname{Rows}$ if $d_{\rm row}=0$ would make the nonzero column space have dimension strictly less than itself (the zero-rank quotient convention gives $\phi=0$). Thus $d_{\rm row}>0$.

Apply the translate-selection lemma of Fact B.47 with $\eta=b^{-2}$. It gives a finite set $\mathcal T_0$ of translates such that
\[
|\mathcal T_0|\dim\operatorname{Column}\le5d_{\rm row}\log(1+b^2),\qquad
\dim\operatorname{span}_{s\in\mathcal T_0}\operatorname{im}(Q_sT)
\ge(1-4b^{-2})d_{\rm row}.
\tag{10.40}
\]
The proof uses the logarithm of the remaining codimension as a potential: until the remaining codimension is at most $4b^{-2}d_{\rm row}$, adding one of the images furnished by (10.39) decreases the potential by at least $\dim\operatorname{Column}$.

Thus the same family has the Filling admissibility and Bessel compatibility, relative frames and period identities, Frobenius packing and jets, apt auxiliary pairs, sharp vectors and exchange constants, and the good projector and finite-rank conclusion (10.40). The all-level Galois attachments are those constructed in §5.7. The Selmer height assertion for the family of $c_\theta$ is proved in §11 with the same enlarged $h_2$. In the analytic comparison the period and local ask are (10.12) and (10.16), including every positive exponent and the coefficient $1/2$ at $d$.

### 10.9. Marked columns and their index

#### 10.9.1. Served primes and decomposition groups

Write $H=\operatorname{Top}=\mathcal C$ and $T_H=|H|\le f$. The fixed quotient is $G_s/H=G_0$, and the thick places map to the nontrivial central involution $c_0$. Let $p<x_1$ be inert in $K$, and let $\mathfrak P$ be the prime of $E$ determined by $f_0$. Its arithmetic Frobenius is $F_E=c_Eu$ with $u\in G_s$. Put
\[
r_p=\lceil\log_p m\rceil,\qquad d_p=\operatorname{ord}(u\bmod H).
\]
By §6.5 it is served if $d_p$ is odd, $d_p\le r_p$, and $(p/q_j)=-1$ for some $j$. Since $q_j\equiv1\pmod4$ and $v_2(q_j-1)=v_2(m)+1$, (6.13) gives
\[
2m\mid\operatorname{ord}_{q_j}(-p)\mid\operatorname{ord}(u).
\tag{10.41}
\]
No further exclusion of short primes is made.

The group of $E/\mathbf Q$ is $G_s\times\langle c_E\rangle$, and the decomposition group gives
\[
D_{\mathfrak P}=\langle c_Eu\rangle,\quad
D_{\mathfrak P}\cap G_s=\langle u^2\rangle,\quad
c_ED_{\mathfrak P}\cap G_s=\{u^{2j+1}:j\in\mathbf Z\},\quad
N\mathfrak P=p^{\operatorname{lcm}(\operatorname{ord}(u),2)}.
\tag{10.42}
\]
The induced place of $g'\in G_s$ is $(g')^{-1}\mathfrak P$. Therefore
\[
\begin{aligned}
\operatorname{inducedPlace}(\sigma)=\operatorname{inducedPlace}(\tau)
&\iff\sigma\in\langle u^2\rangle\tau,\\
\operatorname{inducedPlace}(\sigma)=\overline{\operatorname{inducedPlace}(\tau)}
&\iff\sigma\in\{u^{2j+1}\tau:j\in\mathbf Z\}.
\end{aligned}
\tag{10.43}
\]
These identities use left multiplication and do not commute two elements of $G_s$.

#### 10.9.2. Twisting data and split Hecke transfer

For a served prime let $n_\ell=\operatorname{ord}(u)/d_p=\operatorname{ord}(u^{d_p})$. By (10.41), $m\mid n_\ell$ and $n_\ell$ is even. For a top $\tau$,
\[
t(j)=u^{d_pj}\tau,\qquad j\in\mathbf Z/n_\ell\mathbf Z,
\]
enumerates the tops inducing one of a pair $\ell,\bar\ell$ of places. In fact (10.43) gives an exponent of $u$, and membership of both endpoints in $H$ makes that exponent divisible by $d_p$. Adjacent elements induce conjugate places since $d_p$ is odd; the places are distinct. Their residue cardinality is
\[
N\ell=p^{d_p n_\ell}=(p^{d_p})^{n_\ell}.
\tag{10.44}
\]
The maps from the valuation ring at $\ell$ to the chosen prime-adic valuation ring are
\[
\iota_j=f_0\circ c_E^j\circ t(j)=f_0\circ F_E^{d_pj}\circ\tau.
\]
The first expression uses the CM embedding at even positions and its conjugate at odd positions. The second gives
\[
\iota_{j+1}(z)\equiv\iota_j(z)^{p^{d_p}}\pmod p
\]
for integral $z$ and proves periodicity modulo $n_\ell$. Use the integral $\sqrt p$ for the square-root parameter of Fact B.20. Thus the twisting datum comes from the local ring, with its Frobenius semilinearity.

Choose one place from each conjugate pair meeting the tops and call the resulting set $\Lambda$. These cycles partition the tops, so
\[
\sum_{\ell\in\Lambda}n_\ell=T_H,\qquad
|\Lambda|\le T_H/m,\qquad A_\ell=an_\ell/2.
\tag{10.45}
\]
The set $\Lambda$ is conjugation-disjoint, every member is induced by a top, and it covers all tops up to conjugation. Since the image of the orbit in $G_0$ lies in the odd-order group generated by $u\bmod H$, it cannot meet the thick coset $c_0$. Pair the weights by $g'\mapsto u^{d_p}g'$: it preserves tops, interchanges $\ell$ and $\bar\ell$, and preserves the categorical weight on all other marked points. Thus, writing $\ell(\tau)$ for the place induced by $\tau$, for every function $F'$,
\[
\sum_\tau\left[
\mathbf1_{\{\ell(\tau)\in\Lambda\}}F'(w_j(\tau),\ell(\tau))-
\mathbf1_{\{\bar\ell(\tau)\in\Lambda\}}F'(w_j(\tau),\bar\ell(\tau))
\right]=0.
\]
These are the full-mark properties of Fact B.19.

The split-Hecke transfer of Fact B.48 is consequently applicable: $\ell\ne\bar\ell$, $p$ is a local uniformizer, the column level is spherical, the residue norm is (10.44), and the characters are unramified there with weight norm given by the preceding balance. The spherical and unramified conditions follow from $p<x_1$ and $x_1\ll g_0,g_1,P_{\rm col}$. This is the split general-linear transfer on the same column lattice. Its other marked-place conditions are that the maximal compact lies in the column level, $p$ belongs to the place, and its valuation is one, all verified here.

#### 10.9.3. Choice of the local size parameters

The elementary-divisor estimate of Fact B.49 uses the following conditions for $P=p^{d_p}$, cycle $n=n_\ell$, degree $a$, column rank $\kappa$, $r=r_p$ and $l=n/2$:
\[
\begin{gathered}
0<r,\quad2r\le\kappa,\quad\kappa_\ell\le1\le y,\quad2l=n,\\
na\kappa(l+2)+a+\kappa<P^l,\qquad
6[2(\kappa+\kappa^2)(d_pn)n+2]+2\le y,\\
2(n+2)\kappa/y\le\kappa_\ell,\qquad
(y+n(\kappa+1))\kappa P^{3r}+\kappa+2\le a/y,\\
na[P^{-2r}+r^2/(\kappa P)]\le z_\ell .
\end{gathered}
\tag{10.46}
\]
Choose
\[
y=e^{L/4},\qquad
\kappa_\ell=\frac{2(n_\ell+2)\kappa}{y},\qquad
z_\ell=n_\ell a[P^{-2r_p}+r_p^2/(\kappa P)].
\tag{10.47}
\]
We verify each condition. Since $r_p=O(\log x)$, $2r_p\le\kappa$. If $p\le m$ then $r_p\log p<\log m+\log p\le2\log m$ and $d_p\le r_p$, so $\log(P^{3r_p})=O((\log x)^2)$. If $p>m$ then $r_p=d_p=1$, and $\log(P^{3r_p})\le3\log x_1=O((\log x)^4)$. Uniformly $P^{3r_p}=\exp(O((\log x)^4))=\exp(o(L))$. Because $n_\ell\le f$, every fixed polynomial in $n_\ell,\kappa,d_p$ is $\exp(O((\log x)^2))$, less than $y$. This verifies $\kappa_\ell\le1$ and the second size threshold. The left side of the reciprocal-$y$ condition is $\exp(L/4+O((\log x)^4))$, whereas $a/y=\exp(3L/4+O(\log x))$. For the strict polynomial-degree threshold,
\[
\log[n_\ell a\kappa(n_\ell/2+2)+a+\kappa]\le L+O((\log x)^2),
\qquad \log(P^{n_\ell/2})\ge(m/2)\log13\gg L.
\]
The two remaining inequalities are equalities by (10.47). Thus (10.46) holds uniformly for $p<x_1$.

Fact B.49 bounds the index exponent for the twisted operator by $(z_\ell+\kappa_\ell s+y)\dim\operatorname{Column}$ at depth $s$. Its transfer to the column lattice uses the local matrix, the two-block parahoric of the general linear group and the one-row Schur representation. The local conditions were verified in §10.9.2.

#### 10.9.4. Index of the product

The local depth and transfer parameters of Fact B.50 are
\[
r_p=\lceil\log_p m\rceil,\qquad
\delta_p=r_pf(n_m+r_p),\qquad s_p=\lceil2mfa/p\rceil,
\tag{10.48}
\]
where $n_m$ is the terminal grid rank. For the ordered product $Y=\prod_{\ell\in\Lambda}Y_\ell$, the product rule for index exponents gives for $Y^m$
\[
B_p=m\sum_{\ell\in\Lambda}(z_\ell+\kappa_\ell s_p+y).
\]
By (10.45), $\sum_\ell\kappa_\ell=2\kappa(T_H+2|\Lambda|)/y\le4\kappa T_H/y$. Hence
\[
B_p\le mT_Ha[P^{-2r_p}+r_p^2/(\kappa P)]
+\frac{4m\kappa T_H}{y}(2mfa/p+1)+T_Hy.
\tag{10.49}
\]
Since $p^{r_p}\ge m,p$ and $P\ge p$, we have $mP^{-2r_p}\le1/p$. The first term is at most $(1+mr_p^2/\kappa)fa/p$. After division by $fa/p$, the other terms are bounded by
\[
8m^2\kappa f/y+4m\kappa p/(ay),\qquad py/a.
\]
Here $\log(fx\kappa)=O((\log x)^2)$, $\log p\le\log x_1=O((\log x)^4)$, $y=e^{L/4}$ and $a\sim xe^L$. The logarithms of the three error terms are bounded by $-L/4+O((\log x)^4)$ or $-3L/4+O((\log x)^4)$, tending uniformly to $-\infty$; also $mr_p^2/\kappa\to0$. Consequently
\[
B_p\le3fa/p.
\tag{10.50}
\]
In particular the degree factor in $s_p$ and the factor from the number of cycles have both been retained.

#### 10.9.5. Divisibility and the exceptional loss

The even cycles imply that the collision sum outside the even places is zero: an odd-exponent top partner interchanges $\ell$ and $\bar\ell$, so the two endpoints cannot both lie in the unselected half. The transfer overhead is at most
\[
m|\Lambda|\delta_p\le T_Hr_pf(n_m+r_p).
\]
Divided by $fa/p$, its logarithm is $-L+O((\log x)^4)$, so it is less than $faL^2/p$ before division. The low-box and low-column estimates of Fact B.50 use rounding error $E_{\rm round}=\exp(O((\log x)^2))$ with the present $h_2$. Their size premises require these errors and the finite-rank factors to be smaller than $a/(pm)$, and $5\log_p(\#\operatorname{boxes})+5\le L^2$. The former follows from $a/(pm)\ge\exp(L-O((\log x)^4))$. The latter follows from $\#\operatorname{boxes}\le\exp(L+O((\log x)^2))$; smaller thin weights do not enlarge this bound. Thus Fact B.51 gives valuation at least $\operatorname{gain}(p)-2faL^2/p$ for the marked column. Inequality (10.50) is stronger than the required three-loss index bound.

If $d_p$ is even or $d_p>r_p$, the first possible top collision has exponent at least $r_p+1$ and Fact B.18 gives $m\operatorname{collisionSum}_p\le2fa/p$. At $p=d$, (7.15) excludes top collisions. The set requiring an extra payment is
\[
\mathcal B_{\rm bad}=\{p<x_1:\chi_K(p)=-1,\ d_p\text{ odd},\
d_p\le r_p,\ (p/q_j)=1\text{ for every }j\}.
\]
For these primes the empty marking uses the same theta map and Fact B.51 gives the direct integral estimate with collision sum at most $2fa/p$. Define
\[
\operatorname{loss}_{\rm new}(p)=\frac{faL^2}{p}
+\frac{2mfa}{p}\mathbf1_{\mathcal B_{\rm bad}}(p).
\tag{10.51}
\]
For each small nonsplit prime there is therefore a submodule of index exponent at most $3\operatorname{loss}_{\rm new}(p)\dim\operatorname{Column}$ on which the same column chain has valuation at least $\operatorname{gain}(p)-2\operatorname{loss}_{\rm new}(p)$. For served primes take the sum of the images of $Y^m$ and of multiplication by $p^{s_p}$; in the other cases use the empty marking and its direct estimate.

Equation (6.10) gives $m\sum_{p\in\mathcal B_{\rm bad}}\log p/p=o(1)$, while $\sum_{p<x_1}\log p/p=O(\log x_1)=O((\log x)^4)=o(L)$. Consequently
\[
\sum_p\operatorname{loss}_{\rm new}(p)\log p=O(faL^3).
\]
The ordinary term is $O(faL^2(\log x)^4)=o(faL^3)$ and the exceptional collision term is $o(fa)$. The proof uses the weighted coverage estimate, not just the density of the exceptional primes.

**Remark.** Without the new $q_j$, if the $2$-primary conductor is fixed and the new kernel has odd order, odd $d_p$ forces $\operatorname{ord}(u)$ odd. Then $\mathfrak P=\bar{\mathfrak P}$ and this split-Hecke construction is unavailable. Equivalently, a cyclic Boolean label required to satisfy $\epsilon(j+1)=1-\epsilon(j)$ cannot close up after an odd number of steps. Equation (10.41) gives the even period on the places, removing this particular obstruction.



## 11. Rank-zero cocycles and the fitted family

### 11.1. A common integer for the raw Tate cocycles

Let $E/k$ be a finite abelian CM extension with $k$ real quadratic and $\mu_4\subset E$. Write $G=\operatorname{Gal}(E/k)$, let $c$ denote complex conjugation, and put $D_E=[E: \mathbf Q]=2|G|$, $\Delta_E=|\operatorname{disc}(E)|$ and $h_E=|\operatorname{Cl}(E)|$. The host also contains $\mu_{5040}$ and has at least four complex places.

For a prime $\ell$, a discrete valuation ring $\mathcal O$ finite free over $\mathbf Z_\ell$, and integers $e,\nu\ge0$, consider locally constant crossed homomorphisms
\[
z:G_E\to(\mathcal O/\ell^\nu\mathcal O)(-e),\qquad
z(gh)=z(g)+\chi_\ell(g)^{-e}z(h).
\]
They vanish on inertia away from $\ell$. If $e=0$, require vanishing on inertia at $\ell$ as well, without a conjugation condition. If $e>0$, require
\[
z|_{D_w\cap\ker\chi_\ell}=0\quad(w\mid\ell),
\qquad z(cgc)=-z(g). \tag{11.1}
\]
Denote their module, without quotienting by coboundaries, by $\mathcal S_{\ell,\mathcal O}(e,\nu)$ (Fact B.52). For $n=e+1\ge2$ the natural cohomological sign is $s_n=(-1)^n$, including the coefficient sign $(-1)^e$. This is the rank-zero parity for the finite-order Hecke values $L_k(1-n,\chi)$ with $\chi(c)=s_n$.

**Theorem 11.1.** For $t\ge2$ there is an explicitly defined positive integer $X_{\rm rel}(E,t)$, fixed independently of $\ell,\mathcal O,e,\nu$, such that
\[
\begin{aligned}
\operatorname{length}_{\mathcal O}\mathcal S_{\ell,\mathcal O}(e,\nu)
 &\le v_{\mathcal O}(X_{\rm rel}(E,t)) \quad(0\le e<t,\ \nu\ge0),\\
\log X_{\rm rel}(E,t)&\le1000 D_Et^2
 [1+\log(4D_E(t+1))+\log(2\Delta_E)] .
\end{aligned}\tag{11.2}
\]
We construct this integer and prove the bounds below. Every field over which we use cohomological dimension at two is totally imaginary.

### 11.2. Smoothing and odd coefficient primes

Choose prime divisors $r_1\mid\Delta_E+1$ and $r_2\mid\Delta_Er_1+1$, and a place $v_i$ of $k$ above each $r_i$. These are distinct odd rational primes unramified in $E$, since $\Delta_E$ is even. For $T=\{v_1,v_2\}$,
\[
\sum_{v\in T}\log Nv\le6\log(\Delta_E+1). \tag{11.3}
\]
This is an integral smoothing set in every weight. For each coefficient prime at least one residue characteristic differs from it and kills the relevant root-of-unity denominator; a root of unity reducing to one at both places is trivial, since the two reduction kernels have relatively prime primary orders. We use the integral smoothing and weight congruences of Input 1.8.

Let $S_0=S_\infty(k)\cup S_{\rm ram}(E/k)$; in this section it denotes the places in the special-value truncation. For $2\le n\le t$ put $\epsilon_n=(1+s_nc)/2$ in $\mathbf Q[G]$. On $\epsilon_n\mathbf Q[G]$ define the rational determinants
\[
\begin{aligned}
D_{0,n}&=\det m_{\Theta_{S_0,E/k}(1-n)},\\
A_n&=\det m_{\Theta^T_{S_0,E/k}(1-n)},\\
B_n&=\det m_{\delta_T(1-n)},\qquad
\delta_T(1-n)=\prod_{v\in T}(1-\operatorname{Frob}_v^{-1}(Nv)^n).
\end{aligned}
\]
The full lattice $\epsilon_n\mathbf Q[G]\cap\mathbf Z[G]$ is stable under integral multiplication, so $A_n,B_n$ are integers. The functional equation and matching sign give nonzero character factors. Thus
\[
A_n=B_nD_{0,n},\qquad A_nB_n\ne0. \tag{11.4}
\]
No integrality of $D_{0,n}$ is asserted.

For odd $\ell$, Input 1.5 gives
\[
\begin{aligned}
\operatorname{length}_{\mathbf Z_\ell}\epsilon_n H^2_{\rm et}
  (\mathcal O_{E,S_0}[1/\ell],\mathbf Z_\ell(n))
 &=v_\ell(w_n(E))+v_\ell(D_{0,n})\\
 &\le v_\ell(w_n(E) A_n),
\end{aligned}\tag{11.5}
\]
where $w_n(E)=|H^0(E,\mathbf Q/\mathbf Z(n))|$. More precisely, the two finite quadratically presented modules in [GP, §7.3, Lemmas 7.22–7.23 and eq. 7.25] have determinants the smoothed special value and smoothing factor. Their exact sequence also contains the indicated $H^2$ and $H^1$ torsion. This result does not assume Iwasawa $\mu=0$.

Apply it first over $E(\mu_\ell)/k$ with an auxiliary smoothing set $T_\ell$ away from $\ell$ and all ramified places, to meet the root-of-unity hypothesis. As $[E(\mu_\ell):E]\mid\ell-1$, averaging over this subgroup is integral over $\mathbf Z_\ell$; taking invariants preserves exactness and the square presentations. Restriction of scalars gives ordinary determinants. The length in the exact sequence [GP, eq. 7.25] is the difference of determinant valuations plus the length of $H^1$ torsion, namely $H^0(E,\mathbf Q_\ell/\mathbf Z_\ell(n))$, entirely of sign $s_n$. The $T_\ell$ factors cancel, and the added Euler factors at $\ell$ are units since $n>1$. This proves the equality in (11.5); (11.4) gives the inequality with the single fixed $T$. No averaging over $G$ is needed.

For $e>0$ embed the coefficients into $A=\mathbf Q_\ell/\mathbf Z_\ell(-e)$. The restriction at $w\mid\ell$ in (11.1) factors through the infinite open procyclic group $\chi_\ell(D_w)$. Multiplication by $u^{-e}-1$ for a topological generator $u$ is nonzero and hence surjective on $A$. Solving at $u$, then applying the cocycle identity and continuity, shows that the restriction is a coboundary. Away from $\ell$ the unramified class is also zero in local $H^1(A)$: Frobenius minus one acts by the nonzero scalar $(Nw)^{-e}-1$, surjective on $A$. The global class is locally trivial everywhere.

A global coboundary is raw even, so a raw odd coboundary is killed by two and vanishes for odd $\ell$. The raw module injects into the sign-$s_n$ subgroup of strict $\Sha^1(A)$. Poitou–Tate duality identifies its dual with a quotient of $\Sha^2(\mathbf Z_\ell(n))/(c-s_n)$, where $\Sha^2$ is the localization kernel in global $H^2$. The odd-prime sign idempotent is integral and exact, so the length is bounded by the corresponding sign of global $H^2$. Localization into the group of (11.5) is injective since the preceding support group $H^0(\kappa(w),\mathbf Z_\ell(e))$ is zero. Therefore
\[
\operatorname{length}_{\mathbf Z_\ell}\mathcal S_{\ell,\mathbf Z_\ell}(e,\nu)
\le v_\ell(w_{e+1}(E)A_{e+1}). \tag{11.6}
\]
Set
\[
X_{\rm odd}(E,t)=\prod_{n=2}^t w_n(E)_{\rm odd}|A_n|_{\rm odd}. \tag{11.7}
\]
The product includes every exponent before the coefficient prime is chosen.


### 11.3. The dyadic determinant and the complex places

Put $S_*=S_0\cup S_2(k)$, $L_j=E(\mu_{2^j})$ and
\[
R_n=\mathbf Z_2[G]/(c-s_n),\quad
\theta_n=\Theta^T_{S_*,E/k}(1-n),\quad
a_n=v_2\det_{\mathbf Z_2}(m_{\theta_n}|R_n).
\]
The ring $R_n$ is free of rank $|G|/2$ over $\mathbf Z_2$. No integral parity idempotent is used. Smoothing and the functional equation make its determinant a nonzero integer.

By Input 1.6 ([DKS, Theorems 1 and 3]), for finite abelian CM $L/k$, with $S$ its minimal infinite-and-ramified set and $T$ an admissible smoothing set, the specified Ritter–Weiss module has a square presentation whose minus determinant is a unit times $\Theta^T_{S,L/k}(0)$, integrally also at two.

For sufficiently large $j$, $S_*$ is the minimal set for $L_j/k$: existing ramification persists, only dyadic ramification is added, and the dyadic indices become unbounded. Fix $q>a_n$, $q\ge2$, and take $j\ge q$ at such a level. Put $H=\operatorname{Gal}(L_j/k)$ and $J=\operatorname{Gal}(L_j/E)$. Specialize the square presentation by
\[
\mathbf Z_2[H]\longrightarrow(\mathbf Z/2^q)[G]/(c-s_n),
\qquad h\longmapsto\chi_2(h)^{1-n}\bar h. \tag{11.8}
\]
The character is well-defined modulo $2^q$. Conjugation maps to $(-1)^{1-n}s_n=-1$, so the map factors through the minus quotient. The Deligne–Ribet weight congruence (Input 1.8) identifies its determinant with a unit times $\theta_n$ modulo $2^q$. Lift the matrix to $R_n$. Its ordinary $\mathbf Z_2$-determinant has valuation $a_n$ since $q>a_n$, so Smith normal form bounds its finite cokernel length by $a_n$.

In the full-divisor compact-support convention write
\[
U_L=H^2_{\rm et}(\mathcal O_{L,S_*},\mathbf Z_2(1)),\quad
D_L=H^1(C_{L,S_*}),\quad B_L=\mathbf Z_2[S_\infty(L)].
\]
Let $C_{\rm fin}$ omit the complex-place degree-zero local terms and $C_{\rm full}$ be the full-divisor complex. Their support complexes and duality give the triangle of Input 1.7. The identification with ordinary étale cohomology shifted by one concerns $C_{\rm fin}$, not $C_{\rm full}$. Since $H^3_{\rm et}$ vanishes over totally imaginary $L$ with two inverted, the degree-one sequence gives
\[
0\longrightarrow U_L\longrightarrow D_L\longrightarrow B_L
 \longrightarrow0. \tag{11.9}
\]
The $T$-modified transpose $D_L^T$ surjects onto $D_L$. Here we use [BKS, §2B, pp. 1534–1535], including the complex-place divisor term.

Reduce (11.9) modulo $2^q$ and twist by $\chi_2^{n-1}$. Reduction preserves the injection because $B_L$ is $\mathbf Z_2$-free. The action of $J$ on the complex places is free: their stabilizer in $H$ is generated by $c$, nontrivial on $E$. The scalar twist of this permutation module is still free over $(\mathbf Z/2^q)[J]$, so its first $J$-homology vanishes. Coinvariants preserve the injection:
\[
H^2_{\rm et}(\mathcal O_{L,S_*},\mathbf Z/2^q(n))_J
 \lhook\joinrel\longrightarrow (D_L/2^q)'_J . \tag{11.10}
\]
Corestriction identifies the left side with $H^2_{\rm et}(\mathcal O_{E,S_*},\mathbf Z/2^q(n))$. Indeed the augmentation presentation of the induced coefficient sheaf is preserved by top-degree $H^2$, which is right exact because $H^3$ of finite $2$-primary sheaves vanishes over totally imaginary $E$; Shapiro identifies the presentations. This step is not taken over real $k$.

For any finite $\mathbf Z_2[c]$-module $M$,
\[
\operatorname{length}\ker(c-s_n|M)
=\operatorname{length}\operatorname{coker}(c-s_n|M). \tag{11.11}
\]
Hence an equivariant injection gives a monotone length inequality for sign coinvariants, even when coinvariants fail to preserve injections. Apply (11.11) to (11.10) and use the surjection from $(D_L^T/2^q)'_J$. Its further sign quotient is the specialized cokernel in (11.8). Taking arbitrarily large $q$ gives
\[
\operatorname{length}_{\mathbf Z_2}
 H^2_{\rm et}(\mathcal O_{E,S_*},\mathbf Z_2(n))/(c-s_n)\le a_n. \tag{11.12}
\]
The finite-coefficient transition maps are surjective since the next $H^3$ vanishes; their uniformly bounded finite orders stabilize, proving finiteness and the bound upon taking inverse limits. The ordinary finite-coefficient comparison uses the same vanishing.

For a finitely generated $\mathbf Z_2[c]$-module $M$ with finite $M/(c-s_n)$, the free quotient has sign $-s_n$. Writing $T_M=M_{\rm tors}$, the kernel–cokernel sequence gives
\[
\operatorname{length} M/(c-s_n)
=\operatorname{length}\ker(c-s_n|T_M)+\operatorname{rank}_{\mathbf Z_2}M.
\]
The integral cohomology modules are finitely generated by the ordinary perfect étale complex. Both terms on the right are monotone for a $c$-stable submodule, so the sign-quotient length is monotone without requiring finiteness of the other parity.

The local procyclic argument for raw cocycles works at two since $\mu_4\subset E$ puts $\chi_2(D_w)$ in the torsion-free procyclic group $1+4\mathbf Z_2$. Duality identifies the dual of the strict sign subgroup with the sign quotient of a submodule of $H^2_{\rm et}(\mathcal O_E[1/2],\mathbf Z_2(n))$. Localization injects this into the module of (11.12); monotonicity bounds the length by $a_n$.

The kernel from raw cocycles to cohomology is killed by two and contained in the $\mathbf F_2$-valued characters unramified outside two. Class field theory and the local square-class bound give dimension at most $\lceil\log_2h_E\rceil+D_E+2s_2(E)$. For a generous allowance define
\[
\begin{aligned}
r_{\rm det}&=2+\lceil\log_2h_E\rceil+D_E+2s_2(E),\\
A_2(E,t)&=\max_{2\le n\le t}
 [a_n+s_2(E)+r_S(E/k)+r_{\rm det}],
\end{aligned}\tag{11.13}
\]
where $r_S$ counts the finite $E$-places added in passing from $\mathcal O_E[1/2]$ to $\mathcal O_{E,S_*}$. These additional nonnegative allowances are harmless. We have proved $\operatorname{length}_{\mathbf Z_2}\mathcal S_{2,\mathbf Z_2}(e,\nu)\le A_2(E,t)$ for $1\le e<t$.

Set
\[
X_{\rm rel}(E,t)=h_EX_{\rm odd}(E,t)\,2^{A_2(E,t)}. \tag{11.14}
\]
For $e=0$, the raw module is $\operatorname{Hom}(\operatorname{Cl}(E),\mathcal O/\ell^\nu\mathcal O)$, bounded by $v_{\mathcal O}(h_E)$. All the conditions are linear, so extension from $\mathbf Z_\ell$ to $\mathcal O$ commutes with the module. The $\mathcal O$-length is multiplied by $v_{\mathcal O}(\ell)$, just as the valuation of the integer (11.14), not by the residue degree. Equations (11.6), (11.13) and (11.14) give the length assertion of Theorem 11.1.


### 11.4. Uniform size of the common integer

Let $H_E=1+\log(4D_E(t+1))+\log(2\Delta_E)$. For a primitive matching-parity character of $E/k$, the functional equation over real quadratic $k$ gives
\[
|L_k(1-n,\chi)|=Q_\chi^{n-1/2}
\left[\frac{2\Gamma(n)}{(2\pi)^n}\right]^2
|L_k(n,\chi^{-1})|,\qquad Q_\chi=|D_k|N(\mathfrak f_\chi)\le\Delta_E.
\]
Also $|L_k(n,\chi)|\le\zeta_k(2)\le\zeta(2)^2<3$. The removed Euler factors and fixed smoothing factors are bounded by their indicated norms; (11.3) gives the bound $20nH_E$ per matching character. There are $D_E/4$ such characters, so
\[
\log|A_n|\le10D_EnH_E,\qquad a_n\log2\le10D_EnH_E. \tag{11.15}
\]

For the roots-of-unity terms let $I_p$ be the index of the $p$-component of the cyclotomic image of $G_E$ in $\mathbf Z_p^\times$. The product of the indices is at most $D_E$, and at most $\log_2D_E$ exceed one. If the $p$-primary part of $w_n(E)$ is $p^a$, for odd $p$ we have $(p-1)p^{a-1}\mid nI_p$ and $p^a\le2nD_E$. At two the structure of $\mathbf Z_2^\times$ gives $2^a\le4nD_E$. The factors with $I_p=1$ are bounded by $w_n(\mathbf Q)\le(4n)^{n+2}$. Thus
\[
\log w_n(E)\le(n+2)\log(4n)+(\log_2D_E)\log(4D_En)
\le D_EnH_E. \tag{11.16}
\]
Minkowski's bound and the elementary ideal count give $\log h_E\le2D_EH_E$. Also $s_2(E)\le D_E$ and $r_S(E/k)\log2\le D_E\log\Delta_E$. Summing (11.15)–(11.16) over $2\le n\le t$ in (11.14) proves (11.2), with room in the constant $1000$. This completes the proof of Theorem 11.1.

### 11.5. Detection and separation before the depth

There is a finite subset $\operatorname{Det}(E,\ell)$ of $G_E$, independent of $\mathcal O,e,\nu$, detecting every finite-depth Tate cocycle unramified outside $\ell$. Put $K'=E(\mu_\ell)$. The $\ell$-killed coefficient action on $G_{K'}$ is trivial. The maximal elementary-$\ell$ quotient unramified outside $\ell$ has order at most
\[
h_{K'}\ell^{2s_\ell(K')+[K':\mathbf Q]}.
\]
Lift generators and include representatives of $G_E/G_{K'}$; they detect $\ell$-killed cocycles. Reduction modulo $\ell$, followed by division by $\ell$ when the reduction vanishes, proves detection at every depth by induction with the same elements. The argument extends coordinatewise to $\mathcal O$. The class-number and discriminant bounds give an absolute $C_{\rm det}$ such that
\[
|\operatorname{Det}(E,\ell)|\le C_{\rm det}D_E^2\ell^2
 [1+\log(2\Delta_E)+\log\ell]. \tag{11.17}
\]
This is the detector construction of Fact B.53; no effective Chebotarev estimate depending on the torsion depth is required.

Let $J_{\rm lev}=\prod_{w\in W}|\operatorname{GL}_{Rt}(\mathbf F_w)|$, with $W$ the chosen degree-one places over $g_0,g_1$. If $y^2-1>D_E(t-1)$, there are $\gamma\in G_E$ and $h\ge0$ with
\[
h\le v_\ell(J_{\rm lev}),\quad(\ell\le y^2\text{ or }h=0),\quad
\chi_\ell(\gamma)^a-1\mid\ell^h\quad(0<a<t). \tag{11.18}
\]
If $\ell-1>D_E(t-1)$, the mod-$\ell$ cyclotomic image has order greater than $t-1$; take a generator and $h=0$. Otherwise choose one of the rational primes $g_i\ne\ell$. Complete splitting gives a degree-one place whose arithmetic Frobenius has cyclotomic value $g_i$. Each $g_i^a-1$ divides the corresponding general-linear group order, proving (11.18).

The prime-triangle argument (Fact B.54) requires an embedded CM field with the stable unramified condition, at least four infinite places, $t+2\le y$, (11.18), $|\operatorname{Det}|\le y^{20}$ when $\ell\le y^2$, and the Frobenius neighbourhood from the complete surrounding weak-lift family. Specifically, for every $\nu$ and $g$ there is $\delta\in\ker\chi_\ell$ such that
\[
W_{\rm Fr}\in \operatorname{mostFrobeniiAt}(E,\delta^{\ell^\nu}g).
\]
The construction first fixes a finite ordered list of paired relations, then realizes it at any requested depth by Chebotarev. Its costs are $yh$ and $y^{22}h$. The ordered triangle includes a coboundary relation; merely choosing split primes would not suffice.

Fact B.55 removes the raw even component by these relations. The remaining quotient maps by subtraction of its conjugate into (11.1), and the triangle's coboundary relation controls its kernel, including the factors of two. Each Tate block contributes at most its crystalline defect plus $v_{\mathcal O}(X_{\rm rel})$. Theorem 11.1 applies also at $\ell=2$.

### 11.6. Rows, normalized value families and the surrounding spectrum

All the following constructions take place on a single datum after its permitted translation, and rows and normalized measures precede the later twist and torsion depth.

**Rows.** For every untwisted good eigensystem and every rank-one auxiliary pair, the Galois attachment and local labels supply a twist-independent row. The unramified theta identity splits the lift trace into this row and the inverse-cyclotomic string. Fact B.56 applies to an apt auxiliary pair, a labelled column, Frobenius trace agreement and the shifted row type, with these data obtained from the untwisted eigenform. The fitting parameters, good labels and attachments constructed above give these hypotheses. Primitive tame labels at one of $g_0,g_1$ away from $\ell$ give full matrix span and the required scalar; no residual-character distinctness assumption is added. The rank-one row has the explicit rank-one construction of Fact B.56.

**Value families.** The finite theta expansion with its normalizing scalar gives integral coefficients and the Artin-symbol formula, simultaneously for both signs and every ramified pair. The construction in §5 uses the generic lift-norm and rank-two determinant-period identities, proving the nonzero base value and comparison with the ratios before choosing a twist (Fact B.57).

**Surrounding forms.** First project the full smooth integral form space at the selected components, then impose each later auxiliary level. The finite eigenfamily includes forms not obtained from the selected theta lift. Section 5 constructs their attachments, with the requisite labels, inertia and jumps. Fact B.58 supplies the Frobenius neighbourhood in §11.5 for every congruent weak lift. Finite stabilizer and character-projector denominators are cleared by $J_{\rm lev}$.

**Local defects.** At each chosen rational prime, complete splitting in $E$ gives the local embedding property; away from the full ramification support, inertia fixes $E$. These verify the two field-fixing inputs of Fact B.14. Since $h_2\ge[E: \mathbf Q]$, the gap exceeds every local ramification index. The left Frobenius action and two-prime spacing give the remaining short-return hypothesis. The row balance and the sum of the block losses (Fact B.59) therefore apply to the same representations.


### 11.7. Fitting calculation and a single twist family

For every rational prime put
\[
\begin{aligned}
c_{{\rm r},\ell}&=v_\ell(J_{\rm lev})+2^{-\ell},\\
R_\ell&=h_2^{27}[c_{{\rm r},\ell}+v_\ell(X_{\rm rel})]+4f\operatorname{loss}_\ell,\\
\beta_\ell&=R_\ell\log\ell,\qquad M_\ell=\lfloor RR_\ell\rfloor+1,
\end{aligned}\tag{11.19}
\]
where $R$ is the row-rank bound, and
\[
\begin{aligned}
\operatorname{loss}_\ell&=10^6\frac m\kappa
 [b_1v_\ell(g_0g_1)+v_\ell(\Lambda(h_2,b_1))],\\
\Lambda(h,b)&=(2b)!\left(\prod_{\max(b-30h^3,0)<j\le b+30h^3}j\right)^{h^3}.
\end{aligned}\tag{11.20}
\]
The index $j$ runs over positive integers, not just primes (Fact B.60).

Fix $\ell$ and a prime-adic identification. Apply Fact B.61 at depth $M_\ell$ to the finite collection of rows and to both signs of every value family simultaneously. Its hypotheses are row balance and the integral normalized value-family relations. It supplies one $m$-fold tame twist $\tau$. For all $1\le j\le m$, the twist $\tau^j$ has auxiliary support away from $\ell$, satisfies the row-length bound, and its inverse-ratio norm is at most
\[
\exp(9c_{{\rm r},\ell}\log\ell). \tag{11.21}
\]
Construct the ordered prime triangle of §11.5. All Tate exponents are in $0\le e<t$, so Theorem 11.1 applies to each block.

The Ribet calculation takes the trace algebra $\mathcal A$ inside the product of coefficient polynomial rings over the complete ambient eigenfamily $Y$. It contains the variables and all characteristic-polynomial coefficients. Its submodule $\mathcal I$ contains $\ell^\nu\operatorname{tr}(u_x(g))$ and
\[
\operatorname{tr}((u_x(\tau_i)-1)u_x(g))
-X_{k(i)}\operatorname{tr}(((X-1)\epsilon_{k(i)})(u_x(\phi_i))u_x(g)).
\tag{11.22}
\]
The characteristic-polynomial coefficients are in $\mathcal A$, not in $\mathcal I$.

By Fact B.62 the full coefficient bound is
\[
b_0+\sum_{e=0}^{t-1}b_e
+t^2\sum_{v\in W}v_{\mathcal O}(o_v(1))
+[2t^2|W||\operatorname{Det}|+t(|J|+1)]v_{\mathcal O}(C).
\tag{11.23}
\]
Here $C$ is the separator clearing scalar, $W$ the inertia-annihilator index set, $J$ the ordered triangle, $b_0$ the row bound and $b_e$ the Tate-block bounds. Full matrix span, the scalar row element, inertia polynomials and triangle costs have been supplied; congruent residual blocks are permitted.

Fact B.63, with (11.17)–(11.20), bounds (11.23) by the row budget. It constructs a scalar determinant family $\Delta$ and a polynomial family $F$ in $\mathcal A$ with $F\Delta\in\mathcal I$. On the selected family $\Delta=0$. Every coefficient of $F$ at a proper divisor of $\prod_jX_j$ is zero, and the coefficient $d_\pi$ of $\prod_jX_j$ at the selected $\pi$ satisfies
\[
v_\ell(J_{\rm lev}^3d_\pi)\le r_{\rm src}R_\ell,\qquad r_{\rm src}\le R. \tag{11.24}
\]
The final numerical coefficient is
\[
4+t(2+10f+6h_2^{22})+h_2^{22}+h_2.
\]
The remaining local terms are (11.20); $h_2^{27}$ dominates the full expression, including both nested sums in (11.23).

The local Hecke tie realizing (11.22) is constructed in this order. Fix $J$, the separator polynomial $P$ and the stabilizer scalar $c_{\rm lev}$; choose $\nu$ so that
\[
(2N!)(P(0)c_{\rm lev}^2)^{|J|+1}\mid\ell^\nu
\]
in the coefficient discrete valuation ring. Then realize the Frobenii, using the ordered triangle. Fact B.64 yields a diagonal operator with the bound (11.24). Its eigenvalue can differ from $d_\pi$ by the prescribed separator factors.

The tested-vector and orthogonality conditions remove complementary weak lifts. The span, tuple-idempotent and aptness identities give the denominator bound for the prescribed good-lift cuts and each rank-one line (Fact B.65). The integral module is the intersection with the integral form space, whose Weyl gauge is at most one at every adelic argument; arbitrary projections of arbitrary lattices are not being used.

The result is one fitted family, with one twist for each pair $(\ell,\iota)$, simultaneously serving the required rows, lines and pair ratios. Its denominator contribution per dimension and row rank is $\beta_\ell$ and its ratio height is governed by (11.21).

### 11.8. Quantities passed to the endgame

For every finite set $U$ of coefficient primes, unique factorization gives
\[
\begin{aligned}
\sum_{\ell\in U}\beta_\ell
&\le h_2^{27}[\log J_{\rm lev}+C_{\rm tail}+\log X_{\rm rel}]\\
&\quad+4f\,10^6\frac m\kappa
[b_1\log(g_0g_1)+\log\Lambda(h_2,b_1)],
\end{aligned}\tag{11.25}
\]
and
\[
\sum_{\ell\in U}9c_{{\rm r},\ell}\log\ell
\le9(\log J_{\rm lev}+C_{\rm tail}),\qquad
C_{\rm tail}=\sum_{\ell\ {\rm prime}}2^{-\ell}\log\ell<\infty .
\tag{11.26}
\]
In particular the summation contains no unknown Selmer lengths.

For the varying-support host, $N,f,D_{\rm rt},M_\omega\le Q_{\rm size}$ and $\log\Delta_E\le Q_{\rm size}^2$. With $h_2,J_{\rm round}$ of (5.7), Theorem 11.1 and the finite-group order give, eventually, $\log X_{\rm rel}\le Q_{\rm size}^6$ and $\log J_{\rm lev}\le Q_{\rm size}^5$. The detector condition is needed only for $\ell\le h_2^2$; there $\log\ell\le2\log h_2$, so (11.17) is less than $h_2^{20}$. Also $D_E(t-1)<h_2^2$.

The numerical bounds are
\[
\sum_{\ell\in U}\beta_\ell\le\frac{faL^3}{m\kappa},\qquad
\sum_{\ell\in U}9c_{{\rm r},\ell}\log\ell\le Q_{\rm size}^{10}. \tag{11.27}
\]
Indeed, the first term of (11.25) is $\exp(O((\log x)^2))$, whereas $faL^3/(m\kappa)\ge c b x^{-9/2}L^3$. Their ratio tends to zero. From the explicit factorial product, $\log\Lambda=O(bL)$ because $\log h_2=O((\log x)^2)=o(L)$. Dividing the second term by the target gives $O(m^2 b/(aL^2))=O(L^{-2})$. Thus the coefficient one in (11.27) holds beyond a fixed threshold. The second bound is immediate from (11.26). The cost $Q_{\rm size}^{10}$ is used in (10.33); every fixed polynomial in $Q_{\rm size}$ is $\exp(O((\log x)^2))=o(b)$.

The arithmetic inputs for §§11.2–11.3 are [GP, §7.3, Lemmas 7.22–7.23 and eq. 7.25], [DKS, Thms. 1 and 3], [BKS, §2B] and Deligne–Ribet in [BP, Thms. 2.3–2.4]. The first concerns finite abelian CM extensions of the totally real base, with the odd-prime descent explained above. The second includes the prime two. The third uses the full-divisor convention and the $T$-modification, and the fourth applies with the two smoothing characteristics and the specified weight specialization. We also used finite-coefficient Poitou–Tate and Artin–Verdier duality, localization, class field theory, Shapiro and Chebotarev in the stated forms; the dyadic cohomological-dimension argument takes place over totally imaginary fields.



## 12. The exact Frobenius count, the numerical budget and the analytic endgame

This chapter consists of four parts. Sections 12.1–12.3 count prime powers exactly on the CM places of the growing host and identify the geometric remainder with a combination of the two fixed remainders of §4. Section 12.4 pays every cost of the quasipolynomial host. Section 12.5 proves the crude bounds, carries out the exact cancellation in the determinant comparison and obtains the main inequality. Section 12.6 chooses the second scale, cancels the growing degree, and derives the contradiction with a zero in $\Re s>1/2$.

Throughout, $N$, $M$, $E$, $K$ and $G_s$ are as in (5.6) and §7, the central kernel of $G_s$ over the fixed quotient $G_0$ is denoted $\mathcal C$ (it is the top group written $H=\operatorname{Top}$ in §10.9), $T_H=|\mathcal C|$, and $H_{\rm thick}=|\operatorname{Thick}|$.

### 12.1. The group, the CM type and the local Galois elements at $p=d$

Let
\[
M=M_1\mathbf Q(\zeta_N),\qquad
N=N_0q^Sr^c\prod_{i=1}^{K_x}q_i,\qquad
G_s=\operatorname{Gal}(M/\mathbf Q),
\]
where $M_1$ and $M_0=M_1\mathbf Q(\zeta_{N_0})$ are fixed. The new primes $q_i$ all split in $K$, and none of them divides any of the fixed ramified integers. Put
\[
\mathcal C=\ker(G_s\longrightarrow G_0),\qquad T_H=|\mathcal C|.
\]
Since $G_s$ embeds in the fibre product of the fixed Galois group with the abelian cyclotomic group, the kernel $\mathcal C$ is central. Complex conjugation $c_M\in G_s$ is also central. The prime $d$ is unramified in $M$ and ramified in $K$, so $K\cap M=\mathbf Q$ and
\[
\operatorname{Gal}(E/\mathbf Q)=\langle c_K\rangle\times G_s,\qquad E=KM.
\]
The global complex conjugation is $(c_K,c_M)$. Fix an embedding $K\hookrightarrow\mathbf C$. Each pair of conjugate complex embeddings of $E$ has exactly one member extending it. Consequently the CM type is indexed by $G_s$, and
\[
f=[E: \mathbf Q]/2=|G_s|=|G_0|T_H.
\tag{12.1}
\]
There is no further division by the two embeddings of $k$ into $\mathbf C$.

The tops are the elements of $\mathcal C$. The thick set is the arbitrary subset already constructed in §§6.6 and 7.3, with
\[
\operatorname{Thick}\subset c_M\mathcal C,\qquad
H_{\rm thick}=|\operatorname{Thick}|\ge T_H/L,\qquad
L=\log b.
\tag{12.2}
\]
Since $i\in M_0$, the image of $c_M$ in the fixed quotient is nontrivial, and the two cosets $\mathcal C$ and $c_M\mathcal C$ are disjoint. It is not required that the thick set be the whole coset, nor that it be a union of complete cyclotomic fibres.

We use arithmetic Frobenius $F_p\in G_s$ throughout, that is, $F_p(\zeta_N)=\zeta_N^{\,p}$. This notation is used only for primes unramified in $M$. If $p\notin S_0$, $p\ne d$ and $\chi_d(p)^e=-1$, then $p$ cannot be one of the $q_i$, and so it is indeed unramified; the $e$th power of the Frobenius of $E$ is $(c_K,F_p^e)$. At the newly ramified primes $q_i$ we have $1-\chi_d(q_i)^e=0$, so the ask and all power terms of the fixed packet vanish simultaneously, and no fictitious unramified Frobenius has to be chosen. To return the transformed embedding to the CM representative extending the fixed embedding of $K$, one multiplies by $(c_K,c_M)$. Hence the partner of each remaining prime power is, on $G_s$,
\[
u(p^e)=c_MF_p^e.
\tag{12.3}
\]
Its cyclotomic coordinate is $-p^e$. If geometric Frobenius were used instead, the inverse would have to be taken at this point at the same time; after such a change of name one may not continue to write its cyclotomic action as $p$.

At $p=d$ we do not claim that $E/\mathbf Q$ is unramified. Locally $K/\mathbf Q_d$ is a totally ramified quadratic extension, every completion of $M/\mathbf Q_d$ is unramified, and the two are linearly disjoint. The corresponding decomposition group contains the inertia element $(c_K,1)$ and the unramified Frobenius lift $(1,F_d)$ fixing $K$. For each $e\ge1$ the product
\[
(c_K,1)(1,F_d^e)=(c_K,F_d^e)
\]
is a genuine local Galois element. After passage to the CM representative it again gives
\[
u(d^e)=c_MF_d^e,\qquad\text{with cyclotomic coordinate }-d^e.
\tag{12.4}
\]
On the ramified branch these partners are composed of the inertia element and the individual Frobenius powers. They must not be written incorrectly as powers of a single element "$\chi_d(d)F_d$".

The identification can also be checked directly on the local jet coordinates of §§10.4–10.5. Fix the local embedding $f_0$. The integral coordinates of the theta products are $z_{g,i}=\beta_{\rm fr}f_0(cgw_i)$, where $c=(c_K,c_M)$ is the global conjugation. In the quotient of the formal group modulo $\sqrt{-d}$, raising to the power $d^j$ gives
\[
\beta_{\rm fr}^{\,d^j}f_0(F_d^jcgw_i).
\]
The inertia element $J_0=(c_K,1)$ acts trivially on this quotient, so the same coordinate equals
\[
\beta_{\rm fr}^{\,d^j}f_0(J_0F_d^jcgw_i).
\]
Now $J_0F_d^jc=c_MF_d^j\in\operatorname{Gal}(E/K)$, and the Gram identity of the tight frame gives, term by term, the matrix $\delta_{(c_MF_d^j)g,g'}$; compare (10.14) and (10.15). Thus (12.4) is the true partner for the same coordinates, the same Gram pairing and the same formal-group quotient. It is not another Galois element which merely has the same cyclotomic projection. The integrality and denominator clearing of the local jet normal form of §10.5 are used for these coordinates; no other jet is chosen here.

The definition in the rational-base argument (Fact B.66) is exactly
\[
\operatorname{localAsk}_p(y,\sigma)
=\frac{1-\chi_d(p)}2
\sum_{\substack{e\ge1\\ e\ {\rm odd}\ {\rm or}\ p=d}}
\left(\frac y{p^e}-w_{\rm nom}(\sigma\,c_MF_p^e)\right)_+ .
\tag{12.5}
\]
The choice between left and right action need only agree with the convention for the local embeddings. The elements $\sigma=\tau\in\mathcal C$ counted below are central, so the two conventions give the same element. The global $\operatorname{Ask}$ is $2\sum_p\log p\,\operatorname{localAsk}_p$. For an inert $p$ and odd $e$ the coefficient is $2\log p$. For $p=d$ and every $e$ the prefactor is $1/2$, and the coefficient is exactly $\log d$, in agreement with (4.4)–(4.5).

Moreover (4.3) gives $d^2\equiv1\pmod{N_0}$, and $d^e$ is always $1$ or $N_0/2-1$, never $-1$; see (7.15). Hence $p=d$ produces no return from a thick place to a thick place; this is the use of the corresponding clause of Fact B.66. A return of even order from a top to a thick place under a power of $d$ may nevertheless occur. Such returns are retained in all the identities below; no $d$-term is discarded as a "bounded error".

### 12.2. The count for each prime power

Fix a prime power $p^e$ with $\lambda_{d,1}(p^e)\ne0$, and consider the map
\[
\mathcal C\longrightarrow G_s,\qquad
\tau\longmapsto\tau c_MF_p^e .
\]
If $F_p^e\in\mathcal C$, this map is a bijection from $\mathcal C$ onto $c_M\mathcal C$, so the preimage of $\operatorname{Thick}$ has exactly $H_{\rm thick}$ elements. If $F_p^e\notin\mathcal C$, the image lies in another coset of $\mathcal C$, disjoint from $c_M\mathcal C$, and there is no preimage. Hence, term by term,
\[
\#\{\tau\in\mathcal C: \tau c_MF_p^e\in\operatorname{Thick}\}
=H_{\rm thick}\,\mathbf 1_{\{\bar F_p^{\,e}=1\}}.
\tag{12.6}
\]
Replacing Frobenius by a conjugate representative does not change the right side; in the nonzero case $F_p^e\in\mathcal C$ is even central. The proof uses only the quotient of the group $G_s$ and its central kernel. It does not require $G_0$ to be abelian, nor $\operatorname{Thick}$ to be closed under conjugation. The case $p=d$ is included: by (12.4), the same identity (12.6) holds for each $e$ separately.

### 12.3. The ask, the logarithmic main terms, the constants and the remainder

Let $a\ge\max(x,x_1)$ and define the nominal weight
\[
w_{\rm nom}(\sigma)=
\begin{cases}
a/x,&\sigma\in\operatorname{Thick},\\
a/x_1,&\sigma\notin\operatorname{Thick}.
\end{cases}
\tag{12.7}
\]
This is the nominal weight of (9.1). The nominal weight must be used here. The integer rounding in the geometric weight grid has already been paid for in the jet error budget, and it may not be substituted silently into the present exact identity. The prime sum of the rational-base argument uses precisely this nominal weight (Fact B.67).

Define
\[
\operatorname{Ask}(a,\tau)=
\sum_{\nu\le a}\lambda_{d,1}(\nu)
\left(\frac a\nu-w_{\rm nom}(\tau u(\nu))\right)_+ .
\tag{12.8}
\]
Where $\lambda_{d,1}(\nu)=0$ the element $u(\nu)$ may be chosen arbitrarily, because the term vanishes. Fix a prime power $\nu=p^e$ with $\lambda_{d,1}(\nu)\ne0$ and put $c_\nu=\#\{\tau\in\mathcal C: \tau u(\nu)\in\operatorname{Thick}\}$. By (12.7),
\[
\sum_{\tau\in\mathcal C}\left(\frac a\nu-w_{\rm nom}(\tau u(\nu))\right)_+
=c_\nu\,a\Bigl(\frac1\nu-\frac1x\Bigr)_+
+(T_H-c_\nu)\,a\Bigl(\frac1\nu-\frac1{x_1}\Bigr)_+ .
\]
By (12.6), $c_\nu=H_{\rm thick}\mathbf 1_{\{\bar F_p^{\,e}=1\}}$, and by (4.4) this gives $c_\nu\lambda_{d,1}(\nu)=H_{\rm thick}\lambda_{d,G_0}(\nu)$. Multiplying by $\lambda_{d,1}(\nu)$ and summing first over the tops and then over $\nu$,
\[
\sum_{\tau\in\mathcal C}\operatorname{Ask}(a,\tau)
=aH_{\rm thick}\sum_\nu\lambda_{d,G_0}(\nu)
\left[\Bigl(\frac1\nu-\frac1x\Bigr)_+-\Bigl(\frac1\nu-\frac1{x_1}\Bigr)_+\right]
+aT_H\sum_\nu\lambda_{d,1}(\nu)\Bigl(\frac1\nu-\frac1{x_1}\Bigr)_+ .
\]
With the definition (4.8) of the weighted sums, this is
\[
\sum_{\tau\in\mathcal C}\operatorname{Ask}(a,\tau)
=a\bigl\{H_{\rm thick}[S_{d,G_0}(x)-S_{d,G_0}(x_1)]
+T_HS_{d,1}(x_1)\bigr\}.
\tag{12.9}
\]
Since $a\ge\max(x,x_1)$, the positive parts beyond $\nu\le a$ already vanish, so removing the finite cutoff introduces no error.

On the other hand,
\[
\sum_{\sigma\in G_s}\log w_{\rm nom}(\sigma)
=f\log a-H_{\rm thick}\log x-(f-H_{\rm thick})\log x_1.
\tag{12.10}
\]
Define the common main term of each top and the total remainder by
\[
\begin{split}
A_{\rm main}
&=a\left(\log a-1-\ell_d
-\frac1f\sum_{\sigma\in G_s}\log w_{\rm nom}(\sigma)\right),\\
\operatorname{Rem}
&=\sum_{\tau\in\mathcal C}
[\operatorname{Ask}(a,\tau)-A_{\rm main}].
\end{split}
\tag{12.11}
\]
Substituting (12.10) into (12.11) gives
\[
\frac{A_{\rm main}}a=\log x_1-1-\ell_d+\frac{H_{\rm thick}}f(\log x-\log x_1).
\]
Multiply by $T_H$, and use $f=|G_0|T_H$ from (12.1) and $\kappa_{d,1}=-1-\ell_d$ from (4.11):
\[
\frac{T_HA_{\rm main}}a
=\frac{H_{\rm thick}}{|G_0|}(\log x-\log x_1)
+T_H\log x_1+T_H\kappa_{d,1}.
\tag{12.12}
\]
Now substitute (4.8) into (12.9), that is, $S_{d,G_0}(y)=R_{d,G_0}(y)+|G_0|^{-1}\log y+\kappa_{d,G_0}$ and $S_{d,1}(y)=R_{d,1}(y)+\log y+\kappa_{d,1}$. The constant $\kappa_{d,G_0}$ cancels in the difference of the two values of $S_{d,G_0}$:
\[
\frac1a\sum_{\tau\in\mathcal C}\operatorname{Ask}(a,\tau)
=H_{\rm thick}[R_{d,G_0}(x)-R_{d,G_0}(x_1)]+T_HR_{d,1}(x_1)
+\frac{H_{\rm thick}}{|G_0|}(\log x-\log x_1)+T_H\log x_1+T_H\kappa_{d,1}.
\]
The two remaining logarithmic main terms and the single constant $T_H\kappa_{d,1}$ are exactly the right side of (12.12). Since $\operatorname{Rem}=\sum_\tau\operatorname{Ask}(a,\tau)-T_HA_{\rm main}$, subtraction gives
\[
\boxed{\displaystyle
\operatorname{Rem}
=a\bigl\{H_{\rm thick}[R_{d,G_0}(x)-R_{d,G_0}(x_1)]
+T_HR_{d,1}(x_1)\bigr\}.}
\tag{12.13}
\]
This accounts for every factor $a$, $f$, $T_H$, $H_{\rm thick}$, for the constants and for the CM type. In particular only $f=|G_0|T_H$ occurs, with no additional factor two. Every power of $p=d$ has been counted both in the ask and in the fixed packet, so (12.13) is an exact identity rather than an estimate with an unknown local remainder.

### 12.4. The numerical budget of the quasipolynomial host

This section retains the original level, the main-term coefficient of the exchange formula and the comparison objects of the same family. Fix $0<\epsilon<1/100$, take a sufficiently large fixed $C_0$, and set
\[
\begin{gathered}
L=\log b=x^\epsilon+O(\log x),\quad 0<\epsilon<1/100,\qquad
\sqrt x\le m\le2\sqrt x,\\
x^5\le R\le3x^5,\qquad
\kappa=R+1-m,\quad t=5R,\\
Q_{\rm size}=\exp(C_0(\log x)^2),\qquad
h_2=\lceil Q_{\rm size}^{100}\rceil,\qquad J_{\rm round}=\lceil Q_{\rm size}^{201}\rceil.
\end{gathered}
\tag{12.14}
\]
These are the choices (5.7) and (7.1)–(7.2). The constant $C_0$ depends only on the chosen fixed fields, the frames and $q,r,d,\epsilon$; it does not depend on $x$ or on the subsequently chosen $x_1$. The relation $t=5R$ is the chain length of the rational-base data (Fact B.21). The cutoff for small coefficient primes is $\kappa t\le60x^{10}$, which depends neither on $f$ nor on $h_2$. All newly ramified primes satisfy $q_i\le2x^4<\kappa t$, so they remain in the small-prime branch of the crystalline and ramified local analysis (Fact B.14).

After a single uniform enlargement of $C_0$, the degrees and discriminants of the fixed fields and of the new tower, and the common integers already constructed, satisfy
\[
\begin{gathered}
N,\ D_E=[E: \mathbf Q],\ f,\ D_{\rm rt}=\operatorname{rd}(E),\ M_\omega\le Q_{\rm size},\quad
\log(2\Delta_E)\le Q_{\rm size}^2,\\
\log X_{\rm rel}\le Q_{\rm size}^6,\qquad
\log J_{\rm lev}\le Q_{\rm size}^5.
\end{gathered}
\tag{12.15}
\]
Here $X_{\rm rel}$ is the common Selmer integer, $J_{\rm lev}$ is the integer clearing the stabilizers and projection operator, and $M_\omega$ is the common modulus required for the roots of unity and the denominators. They are constructed in §§11.1–11.8, §5.7 and §5.5 respectively, and the displayed bounds are verified in §11.8 and §5.3; see (5.8) and (11.27). If coarser bounds $Q_{\rm size}^B$ were used instead, the fixed exponents below could be increased uniformly. Since $\log Q_{\rm size}=O((\log x)^2)=o(L)$, every fixed power of $Q_{\rm size}$ is dominated by $b=e^L$.

The weight grid has adjacent spacing $2h_2$. Rounding the common base up costs at most $N$, and the individual row weights are not rounded again. The maximal error is therefore at most $N+(4m+1)h_2$, and
\[
0\le w_j(\sigma)-w_{\rm nom}(\sigma)
\le N+(4m+1)h_2\le J_{\rm round};
\tag{12.16}
\]
compare (7.16) and (9.2). In this chapter the second window satisfies $\log x_1=O((\log x)^4)$. The least nominal weight is then $\exp(L-O((\log x)^4))$, which still dominates every fixed power of $Q_{\rm size}$, and so $xJ_{\rm round}/\min_\sigma w_{\rm nom}(\sigma)\to0$. The relative errors of size $1/x$ used for the Harish–Chandra parameters, for the logarithmic weight estimates and for the band factorial cancellation therefore remain valid. The value $h_2=R^8$ of the rational-base argument and the earlier bound $N\le x^{12}$ are not used. Two kinds of size must be distinguished. The fields, the different, $h_2$ and $J_{\rm round}$ have size $\exp(O((\log x)^2))$. The second scale $x_1$ and the coarsest local errors involving primes $p<x_1$ are only guaranteed to have size $\exp(O((\log x)^4))$. Both are $e^{o(L)}$, but $x_1$ cannot be written as a fixed power of $Q_{\rm size}$.

#### 12.4.1. The detector and Tate-weight thresholds

The relative detector uses the bound (11.17), namely
\[
C\,D_E^2\ell^2(1+\log\Delta_E+\log\ell).
\tag{12.17}
\]
For $\ell\le h_2^2$, (12.15) shows that the factor remaining after removal of $\ell^2$ is at most $Q_{\rm size}^5$ beyond a fixed late threshold. Since $h_2^{16}\ge Q_{\rm size}^{1600}$ and $\ell^2\le h_2^4$,
\[
C\,D_E^2\ell^2(1+\log\Delta_E+\log\ell)\le h_2^{20}.
\tag{12.18}
\]
At the same time
\[
D_E(t-1)\le Q_{\rm size}^2<h_2^2-1,\qquad t+2\le Q_{\rm size}<h_2.
\tag{12.19}
\]
Here $t\le Q_{\rm size}$ holds automatically beyond the uniform late threshold. Enlarging $h_2$ does not change the small-coefficient-prime cutoff $\kappa t$. The length of the short Frobenius arcs required for packing may be taken to be $H_{\rm arc}=C_H(\log x)^2$, so that $13^{\lfloor H_{\rm arc}/2\rfloor}$ dominates $J_{\rm round}$ and its finitely many products of fixed degree. Once $C_H$ has been chosen it is fixed. The lifting-the-exponent estimate for the fixed $q$- and $r$-towers acquires only an additional factor $H_{\rm arc}$, and $q^S\asymp x^{11(q-1)}$ still dominates $2H_{\rm arc}(60x^{10})^{q-1}$; see (7.14). There is no circularity which would in turn enlarge the coefficient cutoff.

There is another crystalline threshold, which cannot be replaced by the condition $x_1\ge x^{10^6}$. The crystalline defect bound of Fact B.69 requires, with $G=b_2$, $b=b_1$ and $h=h_2$ in its notation,
\[
99(b_2h_2^3+b_2)\le b_1.
\tag{12.20}
\]
Here the $b_i$ are the common base weights, $b_1=N\lceil a/(xN)\rceil$ and $b_2=N\lceil a/(x_1N)\rceil$. Put
\[
C_{\rm win}=304C_0+10^6,\qquad
t_0=C_{\rm win}(\log x)^2.
\tag{12.21}
\]
Section 12.6 uses the long window to choose $t_0\le\log x_1\le t_0^2$, and hence $x_1\ge Q_{\rm size}^{304}$. From $h_2\le2Q_{\rm size}^{100}$ we get $h_2^3+1\le9Q_{\rm size}^{300}$; from the rounding, $b_2\le a/x_1+N$; and $N\le Q_{\rm size}$. Therefore
\[
99b_2(h_2^3+1)
\le891(a/x_1+N)Q_{\rm size}^{300}
\le891a/Q_{\rm size}^4+891Q_{\rm size}^{301}\le a/x\le b_1.
\tag{12.22}
\]
The penultimate step holds beyond a fixed late threshold, because $Q_{\rm size}^4\ge1782x$ gives $891a/Q_{\rm size}^4\le a/(2x)$, and $891Q_{\rm size}^{301}\le b/2\le a/(2x)$. On the other hand $b_2\ge a/x_1=\exp(L-O((\log x)^4))$, so the adjacent threshold $99h_2^3\le b_2$ of Fact B.69 also holds. Enlarging $t_0$ changes only the second window. The detector and $X_{\rm rel}$ depend on the field and on $t$, not on $x_1$, so there is no need to enlarge $h_2$ again.

#### 12.4.2. The total common denominator

Set
\[
B_0=\frac{faL^3}{m\kappa},\qquad
\mathcal B=faL^3,\qquad
\mathcal L=faL^4=L\mathcal B,\qquad
xb\le a\le2xb.
\tag{12.23}
\]
The first base weight satisfies $b_1\asymp b$, and the product $g=g_0g_1$ of the two norm primes satisfies $b^{20}\le g\le b^{22}$. Define the local denominator polynomial
\[
\Lambda(h,b_1)
=(2b_1)!
\left(\prod_{\max(b_1-30h^3,0)<j\le b_1+30h^3}j\right)^{h^3},
\tag{12.24}
\]
in which $j$ runs over positive integers; this is the factorial of (11.20).

The local upper bounds and the common integer give the following total inequality: for every finite set $\mathscr T$ of coefficient primes,
\[
\begin{split}
\sum_{\ell\in\mathscr T}\beta_\ell
\le{}&h_2^{27}
[\log J_{\rm lev}+C_{\rm tail}+\log X_{\rm rel}]\\
&+4\cdot10^6 f\frac m\kappa
[b_1\log g+\log\Lambda(h_2,b_1)],
\end{split}
\tag{12.25}
\]
where $C_{\rm tail}=\sum_{\ell\ {\rm prime}}2^{-\ell}\log\ell<\infty$ is an absolute constant. This is (11.25), the input form of the local arithmetic conclusions proved for the same family; the corresponding inequality of the rational-base argument is [CT, §10.12]. The summability of the unknown Selmer lengths is not taken as an additional hypothesis.

Since $b=e^L$ dominates every fixed power of $h_2$, eventually $b_1>30h_2^3$. The interval in (12.24) then contains exactly $60h_2^3$ integers, each at most $b_1+30h_2^3$, and $\log((2b_1)!)\le2b_1\log(2b_1)$. Hence
\[
\begin{split}
\log\Lambda(h_2,b_1)
&\le2b_1\log(2b_1)+60h_2^6\log(b_1+30h_2^3)\\
&\le CbL .
\end{split}
\tag{12.26}
\]
Divide the second term of (12.25) by $B_0$. All factors $f$ and $\kappa$ cancel, leaving $4\cdot10^6m^2[b_1\log g+\log\Lambda(h_2,b_1)]/(aL^3)$. Using $\log g\le22L$, $b_1\asymp b$ and (12.26), the result is at most
\[
C\frac{m^2b}{aL^2}\le\frac{4C}{L^2}\longrightarrow0,
\tag{12.27}
\]
since $m^2\le4x$ and $a\ge xb$. By (12.15), $h_2^{27}\le2^{27}Q_{\rm size}^{2700}$ and the bracket in the first term is at most $3Q_{\rm size}^6$; so the first term is at most
\[
C Q_{\rm size}^{2710}.
\tag{12.28}
\]
On the other hand $m\kappa\le8x^{11/2}$, $a\ge xb$ and $f\ge1$ give
\[
B_0\ge\frac{bL^3}{8x^{9/2}}.
\tag{12.29}
\]
Therefore the ratio of (12.28) to $B_0$ is at most $CQ_{\rm size}^{2710}x^{9/2}L^{-3}e^{-L}$, which tends to zero. Choose one fixed threshold beyond which each of the two ratios is at most $1/2$. This gives the gate with exactly the required coefficient one:
\[
\sum_{\ell\in\mathscr T}\beta_\ell\le B_0
\qquad\text{simultaneously for every finite }\mathscr T.
\tag{12.30}
\]
These thresholds are independent of the set of coefficient primes and of the twist, eigensystem or row chosen later. Inequality (12.30) is the first bound in (11.27).

#### 12.4.3. Ratio heights and the total exchange cost

Unique factorization of the same integer gives
\[
\sum_{\ell\in\mathscr T}9\,c_{{\rm r},\ell}\log\ell
\le9(\log J_{\rm lev}+C_{\rm tail})
\le Q_{\rm size}^{10};
\tag{12.31}
\]
compare (11.26)–(11.27). This explicitly replaces the arbitrary numerical power $x^{999}$ of the rational-base argument [CT, §10.12]. The exchange formula uses at most $m^2$ squares, and the cost is at most
\[
2m^2t Q_{\rm size}^{10}
\le120x^6 Q_{\rm size}^{10}=o(faL^4),
\tag{12.32}
\]
because $m^2\le4x$ and $t\le15x^5$; compare (10.33). In comparison, $\mathcal L\ge xbL^4$. Hence (12.32) is eventually at most $2\mathcal L$, and the original allocation of the exchange budget is preserved. Any larger fixed power of $Q_{\rm size}$ would lead to the same conclusion. Once $f$ is quasipolynomial, however, one may not continue to pretend that every cost is a fixed power of $x$.

Insert (12.30) into the sharp comparison at the original level for the same family, and insert (12.32) into the exchange identity of the same family (Fact B.43). The two signed height bounds obtained are
\[
\mathsf H_{D(\mathcal L-\mathrm{MainH})}
\!\left(\prod_j\frac{\lambda_j(1)}{\lambda_j(\theta)}\right),
\qquad
\mathsf H_{2\mathcal L}
\!\left(|c(\theta)/c(1)|^{-2}\right).
\tag{12.33}
\]
Here $D$ is the dimension of the row space and $\mathrm{MainH}=m\kappa\,\mathrm{dirCost}$. The values $\lambda_j$ and $c$ are those of the same maps constructed earlier (§§10.7 and 11.7); they are not replaced by values chosen afresh in an isomorphic space. Squaring the first family and raising the second to the $D$th power gives the required squared-volume bound of the opposite orientation,
\[
\mathsf H_{2D(2\mathcal L-\mathrm{MainH})}\!\left(\mathfrak z(1)^2/\mathfrak z(\theta)^2\right),
\]
where $\mathfrak z$ denotes the row volume of Fact B.71. The crude volume bound for the same rows (Fact B.71) is
\[
\mathsf H_{nh+2\delta+Db}\!\left(\mathfrak z(\theta)/\mathfrak z(1)\right).
\]
The square of the second family times the first is identically one, so the product formula gives $0\le2(nh+2\delta+Db)+2D(2\mathcal L-\mathrm{MainH})$, that is,
\[
D(\mathrm{MainH}-2\mathcal L-b)\le nh+2\delta.
\]
Since $b\le\mathcal L$, the main-term coefficient one is preserved:
\[
D(\mathrm{MainH}-3\mathcal L)\le nh+2\delta.
\tag{12.34}
\]
The exchange and product-formula identities themselves are those of Facts B.43 and B.71. This subsection shows how each cost is paid after the growth rates have changed; it does not infer, from separate numerical bounds, any volume identity for an object not yet constructed.

#### 12.4.4. New split primes, marked columns and the total exceptional loss

This subsection records the local conclusions consumed in this chapter and states explicitly to which budget each exceptional cost is charged. As in (6.1)–(6.2), let
\[
Y_{\rm aux}=x^{100},\quad K_x=\lceil1000\log x\rceil,\quad
J_2=\log_2m,\quad Z=x^4,
\quad M_{\rm pool}=\operatorname{lcm}(N_0d,2^{J_2+2}).
\tag{12.35}
\]
In $[Z,2Z]$ take distinct primes satisfying $q_i\equiv1\pmod{N_0d}$ and $q_i\equiv1+2^{J_2+1}\pmod{2^{J_2+2}}$. The uniform explicit formula of Dirichlet GRH, Input 1.3,
\[
\sum_{p\le u}\chi(p)\log p
=\mathbf 1_{\{\chi=1\}}u+O\bigl(\sqrt u\log^2(2\operatorname{mod}(\chi)u)\bigr),
\tag{12.36}
\]
averaged by orthogonality of the characters modulo $M_{\rm pool}$, gives a pool of size $\gg x^{7/2}/\log x$; see (6.3). Every $p\le Y_{\rm aux}$ with $\chi_d(p)=-1$ is prime to $M_{\rm pool}$. Quadratic reciprocity and the same formula show that the proportion of the pool with $(p/q)=-1$ is at least $1/3$, with uniform error $O(x^2\log^2x)$; see (6.4). For $K_x$ independent draws, the probability that some such prime is not covered, or that a draw is repeated, is at most
\[
x^{100}(2/3)^{K_x}+\frac{K_x(K_x-1)}{2|\mathrm{pool}|}<1,
\]
as in (6.5). Hence one can choose primes $q_i$ which cover all the active primes above. They all split in $K$, so no active $p$ can equal any $q_i$. This is a finite existence construction at every sufficiently large **real** $x$. The uniform explicit formula is [MV, Thm. 13.7, eqs. 13.19–13.20]. It also follows directly from the truncated explicit formula under GRH together with $\sum_{|\Im\rho|\le u}|\rho|^{-1}=O(\log^2(2Qu))$, as explained in §6.2.

Let $\mathcal B_x$ be the set of primes which are quadratic residues modulo every $q_i$ and do not divide $Q_{\rm aux}=\prod_iq_i$. Its indicator is $2^{-K_x}\sum_{S\subset\{1,\ldots,K_x\}}\chi_S$, as in (6.8). Each nonempty $S$ gives a nontrivial quadratic character, and the absolute values of the expansion coefficients sum to one. Therefore (12.36) gives
\[
\sum_{p\le u,\ p\in\mathcal B_x}\log p
=2^{-K_x}u+O\bigl(\sqrt u\log^2(2Q_{\rm aux}u)\bigr).
\tag{12.37}
\]
The finitely many terms with $p\mid Q_{\rm aux}$ are absorbed by this error. If $Y_{\rm aux}\le U\le\exp(C_1(\log x)^4)$, partial summation gives
\[
\sum_{Y_{\rm aux}<p\le U,\ p\in\mathcal B_x}\frac{\log p}p
\ll2^{-K_x}\log U+Y_{\rm aux}^{-1/2}\log^2(2Q_{\rm aux}U)
\ll x^{-49}.
\tag{12.38}
\]
This estimate holds uniformly for the $x_1$ later chosen by the long window; one may take the fixed constant $C_1=C_{\rm win}^2$. The error term is then at most $O(x^{-50}(\log x)^8)$ and the main term at most $O(x^{-1000\log2}(\log x)^4)$; both are $O(x^{-49})$.

For $p<x_1$ inert in $K$, let $F$ be the arithmetic Frobenius, and put $u=c_EF\in\operatorname{Gal}(E/K)$, $o_0=\operatorname{ord}(u\bmod\mathcal C)$ and $r_p=\lceil\log_pm\rceil$. Thus $o_0$ is the order of (6.12), denoted $d_p$ in §10.9.1. If $o_0$ is odd, $o_0\le r_p$ and $p\notin\mathcal B_x$, then $(p/q_i)=-1$ for some $i$, and therefore
\[
2m=2^{J_2+1}\mid\operatorname{ord}_{q_i}(-p)
\mid\operatorname{ord}(u),
\tag{12.39}
\]
as in (6.13) and (10.41). Consequently $c_E\notin\langle F\rangle$, and every prime ideal above $p$ differs from its conjugate. For a top $\tau$, the sequence $u^{o_0j}\tau$, of length $n=\operatorname{ord}(u)/o_0$, alternately induces the two members of a pair of conjugate prime ideals. The length $n$ is even and $m\mid n$; the residue cardinality is $p^{o_0n}$. The embeddings
\[
f_0\circ c_E^j\circ u^{o_0j}\tau=f_0\circ F^{o_0j}\tau
\]
successively raise to the power $p^{o_0}$ on the residue field. This gives genuine twisting data on the same local valuation ring (§10.9.2), not merely a formal condition on orders. The orbit in the fixed quotient has odd order, so it cannot meet the nontrivial central involution of the thick coset, and the low-column weight remains $a/x_1$. The proof also shows that the condition "not short" of the rational-base marking (Fact B.48) is no longer needed. That condition served only to derive $m\mid\operatorname{ord}(u)$ by a dyadic argument; this divisibility is now supplied directly by (12.39).

The numerical bound for the marked columns must retain the factor $f$. Write $P=p^{o_0}$ and $s_p=\lceil2mfa/p\rceil$. For each marked cycle, with marked place $\mathfrak l$ (written $\ell$ in §10.9) and cycle length $n_{\mathfrak l}$, take
\[
y=e^{L/4},\quad
\kappa_{\mathfrak l}=2(n_{\mathfrak l}+2)\kappa/y,\quad
z_{\mathfrak l}=n_{\mathfrak l}a
\{P^{-2r_p}+r_p^2/(\kappa P)\},
\]
as in (10.47). The free-parameter condition in the size hypotheses of Fact B.49 holds: $n_{\mathfrak l}\le f$. When $p\le m$, $\log(P^{3r_p})=O((\log x)^2)$. When $p>m$, $r_p=o_0=1$, so $\log(P^{3r_p})=3\log p\le3\log x_1=O((\log x)^4)$. All these finite factors are therefore still $e^{o(L)}$, whereas $\log(P^{n_{\mathfrak l}/2})\ge(m/2)\log13\gg L$. Fact B.49 gives the raw index exponent $(z_{\mathfrak l}+\kappa_{\mathfrak l}s_p+y)\dim(\operatorname{Column})$. Since $\sum_{\mathfrak l}n_{\mathfrak l}=T_H$ and $|\Lambda|\le T_H/m$, we have $\sum_{\mathfrak l}\kappa_{\mathfrak l}\le4\kappa T_H/y$, $s_p\le2mfa/p+1$ and $m|\Lambda|y\le T_Hy$. Hence the exponent of the $m$th power of the ordered product, divided by $\dim(\operatorname{Column})$, is at most
\[
mT_Ha\{P^{-2r_p}+r_p^2/(\kappa P)\}
+\frac{4m\kappa T_H}{y}(2mfa/p+1)+T_Hy\le3fa/p.
\tag{12.40}
\]
The last step uses $p^{r_p}\ge\max(p,m)$, which gives $mP^{-2r_p}\le1/p$, together with $m^2\kappa f/y\to0$ and $py/a\to0$, uniformly over the whole range $p<x_1$; compare (10.49)–(10.50). In particular $\log(py/a)\le-3L/4+O((\log x)^4)\to-\infty$. In the size hypotheses of Fact B.49 the left side containing $P^{3r_p}$ is $\exp(L/4+O((\log x)^4))$, while the right side $a/y$ is $\exp(3L/4+O(\log x))$; so the enlarged window does not violate that inequality. The maps, term by term, and the complete verification of the size hypotheses are given in §§10.9.1–10.9.5, in particular (10.46)–(10.50). This chapter only consumes the results proved there for the same theta kernel and the same categorical weights. Two different theta constructions may not be identified merely because their dimensions agree.

If $o_0$ is even, there is no odd collision. If $o_0>r_p$, the geometric series gives $m\operatorname{collisionSum}_p\le2fa/p$ (Fact B.18). For all powers of $p=d$, the fixed congruence $d^e\not\equiv-1\pmod{N_0}$ excludes collisions from a top to a top. The primes $p\mid N$ split in $K$. The only primes requiring an extra payment are the active $p\in\mathcal B_x$, all of which exceed $Y_{\rm aux}$. Define their total cost
\[
E_{\rm bad}
=\sum_{\substack{p<x_1,\ \chi_d(p)=-1\\p\in\mathcal B_x}}
m\operatorname{collisionSum}_p\log p.
\tag{12.41}
\]
The geometric series of Fact B.18 gives $\operatorname{collisionSum}_p\le2fa/p$, and (12.38) with $U=x_1$ therefore gives
\[
0\le E_{\rm bad}\le2mfa\,O(x^{-49})
\le fa x^{-48}=o(fa)
\tag{12.42}
\]
beyond the uniform late threshold; compare (6.11). This estimate concerns the collisions of the unmarked columns. They are not deleted from the definition of the gain.

Concretely, for each nonsplit $p<x_1$ one may use as allowed loss
\[
A'_p=\left\lceil3faL^2/p
+\mathbf 1_{\{p\in\mathcal B_x,\ \chi_d(p)=-1\}}\,
m\operatorname{collisionSum}_p\right\rceil;
\tag{12.43}
\]
compare (6.15) and (10.51). The original Fourier cost at the level prime is retained unchanged. The marked case is supplied by (12.40) and by the full-marking inequality of Fact B.51. The remaining cases use directly the empty-marking inequality of Fact B.51. In the bad case the lattice taken is the full lattice of integral columns; no split Hecke operator is invented. The ordinary prime losses sum to $O(faL^2\log x_1)=O(faL^2(\log x)^4)=o(\mathcal B)$. The cost of the ceilings is at most $\sum_{p<x_1}\log p=O(x_1)=e^{O((\log x)^4)}=o(\mathcal B)$. The original level-prime cost is $O(m^2fbL)=O(faL)=o(\mathcal B)$, since $m^2\le4x$ and $a\ge xb$. Hence
\[
\sum_pA'_p\log p\le\mathcal B+E_{\rm bad}.
\tag{12.44}
\]

We now use the single rational scaling
\[
q_{\rm rat}=\prod_p p^{\lfloor A'_p-\mathbf 1_{\rm nonsplit}(p)\,G_p\rfloor},
\]
where $G_p$ is the gain at $p$ (Fact B.70), rather than a separately chosen scalar at each place. Its archimedean squared-norm cost increases by at most $2E_{\rm bad}$. For one translate, the finite index is at most $D_c(\mathcal B+E_{\rm bad})$, where $D_c=\dim\operatorname{Column}$. When the near-full rows are selected, $|\mathcal T_0|D_c\le5D\log(1+b^2)$ by (10.40), so the increase in the index must be counted conservatively as $5D\log(1+b^2)E_{\rm bad}$. This is the same proof as that of Fact B.70, except that the sum of the allowed losses is replaced by (12.44). All maps and finite lattices remain the same.

### 12.5. The crude bounds, the exact cancellation in the determinant and the main inequality

#### 12.5.1. A crude lower bound proved directly

The definitions are (Fact B.67)
\[
\operatorname{jetSize}(j)=\log(j!)-j\log(\Omega_{\rm big}/g),\qquad
\operatorname{dirCost}
=\sum_\sigma\bigl[
\operatorname{jetSize}(w_0(\sigma))
-\operatorname{primeSum}(w_{\rm nom}(\sigma),\sigma)\bigr].
\tag{12.45}
\]
The normalization of the CM period and frame gives the scalar
\[
\Omega_{\rm big}=e^{\ell_d}\frac{2\pi}{D_{\rm rt}}.
\tag{12.46}
\]
Here $\ell_d$ is the Chowla–Selberg constant of (4.11), written $\mathrm{CS}(K)$ in (10.12); this scale is the one defined in Fact B.68. Although the relative frame contains the fixed real generator $\eta$, the period comparison coefficients $t_\sigma$ at the various embeddings satisfy
\[
|t_\sigma|^2
=\frac{D_{\rm rt}}{2\pi e^{\ell_d}}
=\Omega_{\rm big}^{-1},
\]
as in (10.12). Hence no uncontrolled period factor depending on $\sigma$ has been added. The individual sources of this identification are Facts B.8–B.10 and B.68; this chapter consumes only the scalar value already determined. Since $1\le D_{\rm rt}\le Q_{\rm size}$,
\[
|\log\Omega_{\rm big}|=O_{\rm fixed}((\log x)^2)=o(L).
\tag{12.47}
\]

From $w_{\rm nom}(\sigma)\le a/x\le2b$ and (12.16), eventually $w_0(\sigma)\le3b$. Also $\log g\le22L$. Therefore
\[
|\operatorname{jetSize}(w_0(\sigma))|\le CbL.
\]
Since $0\le\lambda_{d,1}(\nu)\le2\nu$, the definition of the prime sum (Fact B.67; compare (12.8)) likewise gives
\[
0\le\operatorname{primeSum}(y,\sigma)
\le\sum_{1\le\nu\le a}2\nu(y/\nu)
\le2ay.
\]
Each of the $f$ terms of $\operatorname{dirCost}$ is therefore at most $CbL+2a\cdot2b\le CbL+8xb^2$ in absolute value, and $m\kappa\le8x^{11/2}$. Hence
\[
|\operatorname{dirCost}|\le Cfxb^2,\qquad
|\mathrm{MainH}|\le Cfx^{13/2}b^2.
\tag{12.48}
\]
The additional crude bound of type $x^{99}$ recorded in the rational-base argument [CT, §4.7] is not needed.

On the other hand $\operatorname{Ask}(a,\tau)\le2a^2$, and (12.11) together with (12.10) gives
\[
|A_{\rm main}|\le a(C_d+\log x_1).
\]
The second scale will satisfy $\log x_1=O((\log x)^4)$, and $T_H\le f$. Therefore
\[
m|\operatorname{Rem}|\le Cfx^{5/2}b^2.
\tag{12.49}
\]
Retaining the possibly quasipolynomial $f$, beyond a fixed late threshold
\[
|\mathrm{MainH}|+m|\operatorname{Rem}|
\le C f x^7b^2.
\tag{12.50}
\]
The bound $f\le x^A$ is not used here. The error from the missing dimensions in §12.5.2 still contains $f$, but it disappears exactly upon division by the budget $faL^3$.

#### 12.5.2. The cancellation without assuming a sign for the short height

For each datum, the finite row selection and the maps constructed earlier give
\[
\begin{gathered}
D>0,\qquad (1-4b^{-2})D\le n\le D,\\
\delta\le5D\log(1+b^2)(\mathcal B+E_{\rm bad}),\\
h=\mathrm{MainH}-m\operatorname{Rem}+\mathcal L+2E_{\rm bad}.
\end{gathered}
\tag{12.51}
\]
These are the same $D$, $n$, $\delta$ and $h$ throughout, not bounds chosen separately. The first line comes from (10.40) and Fact B.47, and the second from the index count at the end of §12.4.4. In the third line, the rational scaling of (12.44) adds $2E_{\rm bad}$ to the squared norm; the other costs, a fixed multiple of $\mathcal B$, are eventually at most $L\mathcal B=\mathcal L$ (Fact B.70). The factor $5\log(1+b^2)$ in the finite index cannot be omitted. By (12.50), $\mathcal L>0$ and $E_{\rm bad}\ge0$,
\[
-h\le C f x^7b^2.
\]
Hence, whatever the sign of $h$: if $-h\le0$, the second term below is nonpositive, and otherwise it is at most $4b^{-2}D\cdot Cfx^7b^2$. In both cases
\[
nh=Dh+(D-n)(-h)\le Dh+4C Df x^7.
\tag{12.52}
\]
Substitute (12.51)–(12.52) into (12.34):
\[
D(\mathrm{MainH}-3\mathcal L)
\le D(\mathrm{MainH}-m\operatorname{Rem}+\mathcal L+2E_{\rm bad})
+4CDfx^7+10D\log(1+b^2)(\mathcal B+E_{\rm bad}).
\]
Divide by $D>0$ and cancel the same $\mathrm{MainH}$ on the two sides. This gives exactly
\[
m\operatorname{Rem}
\le4\mathcal L+4C f x^7
+10\log(1+b^2)\mathcal B
+\{2+10\log(1+b^2)\}E_{\rm bad}.
\tag{12.53}
\]
Since $\mathcal B=faL^3$ and $a\ge xb$, we have $4Cfx^7/\mathcal B\le4Cx^6e^{-L}L^{-3}\to0$; no factor $f$ growing with the host has been omitted. Also $E_{\rm bad}\le fax^{-48}$, so the last term of (12.53), divided by $\mathcal B$, is at most $O(x^{-48}/L^2)\to0$. Moreover $\log(1+b^2)\le2L+\log2$. Hence the right side of (12.53), divided by $\mathcal B$, is eventually at most
\[
24L+2+10\log2\le L^2.
\]
This gives the main inequality with the original coefficient required by this route:
\[
\boxed{\,m\operatorname{Rem}\le faL^5\,}.
\tag{12.54}
\]
This cancellation is a direct algebraic proof, with the new parameters, of the deduction from the six numerical inequalities in the rational-base argument (Fact B.72). It retains explicitly the new collision term, its squared-norm cost and the amplification of the index after the selection of rows. No constant growing with the degree of the host has been left out of the right side.

### 12.6. The choice of the second scale, the cancellation of the growing degree and the zero contradiction

Fix $\epsilon>0$ and a sufficiently large $x$. First determine the layer $s$, the quantity $L$, the central kernel $\mathcal C$, the tops and the thick set, and their cardinalities $T_H$ and $H_{\rm thick}$. Only after these have been chosen is Proposition 4.3 applied. Take
\[
t_0=C_{\rm win}(\log x)^2,\qquad
C_{\rm win}=304C_0+10^6,\qquad X=T_H/H_{\rm thick}\le L.
\]
Since $L=x^\epsilon+O(\log x)$, eventually $0\le X\le e^{t_0}$. The quantifiers of Proposition 4.3 are: for every sufficiently large real $t$ and every $X\in[0,e^t]$ there is the required $u\in[t,t^2]$. The proposition does not require $t$ to be linear in $\log x$. The two functions $E_{d,G_0}$ and $E_{d,1}$ are fixed and do not change with the layer, and therefore neither does their threshold. Applied with $t=t_0$, the proposition gives $x_1=e^u$ with
\[
t_0\le\log x_1\le t_0^2,\qquad
R_{d,G_0}(x_1)-\frac{T_H}{H_{\rm thick}}R_{d,1}(x_1)
\le e^{-t_0}\le x^{-10^6}.
\tag{12.55}
\]
Only now are all the objects depending on $x_1$ constructed: the nominal weights, the weight grid, the norm primes, the local sections, the theta maps, the integral lattices and the comparison rows. These constructions, and §§12.4–12.5, are uniformly valid on the whole interval in (12.55). In particular
\[
Q_{\rm size}^{304}\le x_1\le\exp\bigl(C_{\rm win}^2(\log x)^4\bigr),
\tag{12.56}
\]
so (12.22) supplies the crystalline separation. Moreover $\log x_1=O((\log x)^4)=o(L)$ makes $a\ge xb$ eventually larger than $x_1$, which is the condition $a\ge\max(x,x_1)$ for the exact truncation in §12.3. At this point the mean logarithmic nominal weight is
\[
f^{-1}\sum_\sigma\log w_{\rm nom}(\sigma)=L+O(\log x)-O((\log x)^4)=(1-o(1))L.
\]
Consequently the target for the fixing level,
\[
mf^{-1}\sum_\sigma\log w_{\rm nom}(\sigma)+(m-1)\log\bigl(gD_{\rm rt}/(2\pi)\bigr)-\tfrac{15}{2}L,
\]
still lies between $mL$ and $CmL$. The prime-element window and the bound $\log N_{\rm level}=O(mL)$ for the finite level group are unchanged (§§7.6 and 8.5). If an auxiliary error is estimated only by the coarse bound $\exp(O((\log x)^4))$, it is paid directly as a cost of size $e^{o(L)}$; it is not incorporated into the definition of $h_2$.

Divide the exact identity (12.13) by $aH_{\rm thick}>0$:
\[
R_{d,G_0}(x)=\frac{\operatorname{Rem}}{aH_{\rm thick}}+R_{d,G_0}(x_1)-\frac{T_H}{H_{\rm thick}}R_{d,1}(x_1).
\]
Apply (12.54) to this family, and then (12.55):
\[
\begin{split}
R_{d,G_0}(x)
&\le\frac{fL^5}{mH_{\rm thick}}
+R_{d,G_0}(x_1)-\frac{T_H}{H_{\rm thick}}R_{d,1}(x_1)\\
&\le\frac{|G_0|L^6}{m}+x^{-10^6}\\
&\le x^{-1/2+8\epsilon}
\qquad(x\ge x_*).
\end{split}
\tag{12.57}
\]
The second line uses only the two exact facts $f=|G_0|T_H$ and $H_{\rm thick}\ge T_H/L$, which give $f/H_{\rm thick}\le|G_0|L$. All the new auxiliary cyclotomic fibres multiply $f$, $T_H$ and $H_{\rm thick}$ simultaneously. Hence neither the quasipolynomial growth of the degree nor the large fixed exponents of $q$ and $r$ enter the final exponent $-1/2+8\epsilon$. The third line uses $m\ge\sqrt x$ and $L\le2x^\epsilon$, and the remaining factor $x^{2\epsilon}$ absorbs the fixed constant $2^6|G_0|$.

Now suppose that $L_k(s,\psi)$ has a zero $\rho$ with $\Re\rho>1/2$. The classical nonvanishing in the half-plane $\Re s>1$ and on the line $\Re s=1$ first excludes $\Re\rho\ge1$; when $\psi=1$ the simple pole at one is not a zero. Choose
\[
1/2<\beta<\Re\rho<1,\qquad
Y>|\Im\rho|,\qquad
0<8\epsilon<\beta-1/2.
\tag{12.58}
\]
After the fixed principalizing extension and the fixed $q$, $r$ and $N_0$ have been chosen, Proposition 4.1 selects a fixed prime $d$ satisfying (4.3) such that every twisted packet factor has no zero in the closed rectangle $\beta\le\Re s\le1$, $|\Im s|\le Y$. This rectangle contains both $\rho$ and the whole real interval $[\beta,1]$. Here $Y$ is the fixed height of the rectangle; it is unrelated to the coverage cutoff $Y_{\rm aux}=x^{100}$ of §12.4.4, which varies with $x$. The variable primes $q_i$ are chosen for each $x$ only after $d$ is fixed, and they are fixed before $x_1$ is chosen. Hence there is no circularity in the order of choices.

For each real $u\in(\beta,1)$, therefore, the twisted orders in (4.10) are zero, the untwisted orders of the entire factors are nonnegative, and the denominator $u(1-u)$ is positive. Writing $r_{d,G_0}(u)=\operatorname{Res}_{s=u}\Phi_{d,G_0}(s)$ for the residue (4.10), we obtain
\[
r_{d,G_0}(u)\ge0.
\tag{12.59}
\]
At $u\ge1$ the transform is analytic and the residue is zero. On the other hand, (12.57) and (12.58) give
\[
E_{d,G_0}(v)
\le e^{(-1/2+8\epsilon)v}
\le e^{(\beta-1)v}\qquad(v\gg1).
\]
Proposition 4.4 therefore shows that $\Phi_{d,G_0}$ has no pole in $\Re s>\beta$.

No nonreal twisted zero outside the chosen rectangle has been excluded in advance. The sign condition of Landau's criterion concerns only real $u>\beta$: its part with $u<1$ lies entirely in the rectangle in which zeros were avoided, and its part with $u\ge1$ is analytic anyway. From this condition on the real axis, together with the one-sided upper bound at every sufficiently large real $x$, Proposition 4.4 deduces the absence of poles in the whole half-plane $\Re s>\beta$, which therefore covers nonreal points of every height.

However, at the assumed $\rho$, by (4.1) at least one untwisted packet factor has a zero of positive order, and all other untwisted orders are nonnegative; Proposition 4.1 makes all twisted orders zero. The full residue is therefore
\[
r_{d,G_0}(\rho)=
\frac{\sum_\pi d_\pi\operatorname{ord}_\rho
\widetilde L_\pi^{S_0}}
{|G_0|\rho(1-\rho)}
\ne0.
\tag{12.60}
\]
The denominator is nonzero. Even if $\rho$ is nonreal, only nonvanishing is asserted here. This contradicts Proposition 4.4. Hence
\[
L_k(s,\psi)\ne0\qquad(\Re s>1/2),
\]
with the usual pole of the trivial character at one retained. Applying the same conclusion to $\bar\psi$, and then the Hecke functional equation, excludes nontrivial zeros in the left half of the critical strip; this gives the Riemann hypothesis for $L_k(s,\psi)$, as assembled in §13.

#### 12.6.1. Constants, the order of the quantifiers and the inputs already constructed

The fixed constants may depend on $k$ and $\psi$, on the finite principalizing extension chosen for them, on the fixed integral bases and frames, on $N_0$, $q$ and $r$, and on $\beta$, $Y$, $\epsilon$ and $d$ chosen in the argument by contradiction. Once $d$ has been chosen, all these constants and thresholds are fixed. They do not depend on the growing layer $s$, on $x$, on the coefficient prime $\ell$, on the finite set of primes, or on the twist or eigensystem applied later. No numerical threshold uniform over all $\psi$ is needed: for each fixed $\psi$ and any hypothetical zero, the order of choices above supplies the corresponding fixed data and yields a contradiction.

This chapter has completed the fixed-packet selector, the polar-function conditions, the long window, the one-sided Landau criterion, the count by prime powers on the group, the payment of the quasipolynomial costs and of the exceptional collisions, the cancellation in the determinant and the final contradiction. Its geometric and arithmetic inputs are exactly the following.

1. The fixed fields, the double tower and the new split primes at each scale satisfy (12.1)–(12.2) and (12.14)–(12.16), and the corresponding weight grids, sections and maps are constructed at the original level. All $q_i$ split in $K$ and satisfy $q_i<\kappa t$.
2. The rank-zero arithmetic and the local comparison give the same common integer and the same local lengths in (12.17), (12.25) and (12.31).
3. The sharp comparison and the exchange and row-volume identities of the same family give (12.33); the finite row selection gives (12.51); and the main-term coefficient one is preserved.
4. The relative CM period and frame give (12.46), and the local partners and the local ask are (12.3)–(12.5). The marked operators are the same local maps as in §12.4.4. The downstream statements are proved again under the new marking condition, rather than by instantiating directly the rational-base marking record which contains the old condition "not short" (Fact B.48).

These concrete objects and identities are supplied, item by item, by §§5.3–5.9, 6.3–6.6, 7.1–7.6, 8.1–8.5, 9.1–10.9 and 11.1–11.8; the table at the end of §2 lists the correspondence. All the analytic and counting statements of §4 and §§12.1–12.3 have been derived independently in this paper. No hidden "noncommutative long window", no correction removing $p=d$, and no additional axiom on the density of twisted zeros is required.


## 13. Proof of the main theorem

Let $k$ be real quadratic and let $\psi$ be a finite-order Hecke character with parallel signs at the two real places. Assume the five rational-base statements and the literature inputs of §1.

If $\psi^\tau=\psi$ for the nontrivial automorphism $\tau$ of $k/\mathbf Q$, Proposition 1.10 applies directly. Otherwise suppose that a nontrivial zero $\rho$ of $L_k(s,\psi)$ has $1/2<\Re\rho<1$. Fix
\[
1/2<\beta<\Re\rho,\qquad Y>|\Im\rho|,\qquad
0<\epsilon<\min(1/100,(\beta-1/2)/8).
\]
The fixed normal closure and principalization in §5 give the CM field $M_0$, and its group $G_0$ has an abelian index-two subgroup. Thus the fixed regular packet contains the required degree-two induced character. The fixed fields and principalizers determine the conductor conditions on $d$. Proposition 4.1 selects $d$ satisfying those conditions and avoiding zeros of every twisted packet factor in the rectangle with left edge $\beta$ and height $Y$.

For every sufficiently large real $x$, §§6–7 construct the host with the auxiliary split primes, central kernel and thick set. Proposition 4.3 then chooses $x_1$ in the range (12.56). Section 8 provides the completely split principal primes in the chosen and fixing windows. The relative lattice, Filling datum, frames, period identities, Frobenius jets and exchange in §§9–10 are built on this host. The rank-zero integer and fitted family of §11 control every coefficient place of the same family. The all-level attachments of §5 include the surrounding forms used in that fitting argument. The extra unserved-prime contribution is (12.41)–(12.42). Section 12 gives (12.54) and, by the exact Frobenius count (12.13), the bound (12.57).

The Mellin transform is consequently analytic on $\Re s>\beta$ by Proposition 4.4, whereas (4.10) gives a nonzero residue at $\rho$. This contradiction proves nonvanishing in the open right half of the critical strip. The Euler product gives nonvanishing for $\Re s>1$, and the classical line-one nonvanishing, with the pole exception for the trivial character, completes the assertion on $\Re s>1/2$.

The conjugate character $\bar\psi$ also has finite order and parallel signs. The same proof applies to $\bar\psi$, with its own fixed data and the same five rational-base assumptions and literature inputs. If $\Lambda_k(\rho,\psi)=0$ in $0<\Re\rho<1$, its functional equation gives $\Lambda_k(1-\rho,\bar\psi)=0$. In this strip the archimedean factors are finite and nonzero. Nonvanishing for both characters therefore forces $\Re\rho\le1/2$ and $\Re(1-\rho)\le1/2$, hence $\Re\rho=1/2$. This proves Theorem 1.1. $\square$



## Appendix A. Constants and the order of choices

This appendix collects in one place the order in which the data of the proof are chosen and the dependence of every constant. The order of choices is part of the proof: each later object is constructed from objects fixed at an earlier stage, and no constant fixed at an earlier stage is changed by a later choice.

### The order of choices

1. Fix $k$, $\psi$ and the finite character field $F_\psi$. Choose an integer $N_{\rm pre}$ divisible by $55440$, by all rational primes ramified in this field, and by the conductor of its maximal abelian subfield (§5.1).
2. Principalize the finite list of real radical ideals by the controlled real abelian construction of Input 1.2. Pass once to its full cyclotomic closure, compute the new relative different, and fix its real generator $\eta$ (§5.2).
3. Choose two fresh odd cyclotomic primes $q,r$ outside that fixed conductor, and include them in the fixed base (§§5.3 and 7.2). No old conductor power is raised afterwards merely to clear a denominator.
4. For a putative zero $\rho$ choose $1/2<\beta<\Re\rho$, a rectangle of fixed height $Y$ containing $\rho$, and $\epsilon>0$ with $8\epsilon<\beta-1/2$. Choose $d$ in the fixed admissible progression by the packet selector, Proposition 4.1. The character field, the principalizers, the fixed quotient $G_0$, the field $K$ and the relative correction $\eta$ are now fixed. The fresh-prime support chosen later is not fixed at this stage.
5. For every sufficiently large real $x$, choose the auxiliary primes $q_i$ by §6.3, then the exponents of the two odd towers and the thick set by §7, and then the second scale $x_1$ by Proposition 4.3, as in §12.6. Only after these choices are the weights, the fixing prime, the chosen primes, the maps and the prime-adic twists constructed.

The constants of the fixed principalization, of the $q$- and $r$-towers and of the fixed packet depend only on the finite arithmetic data chosen in steps 1–3; these data can be chosen once and for all as functions of $k$ and $\psi$. The constants of $K$, of the fixed relative frame and of the CM curve depend in addition on the chosen $d$. The threshold of the selector depends on $k$, $\psi$, $\beta$ and the fixed rectangle; $d$ is fixed before $x$ tends to infinity. The uniform envelope constant $C_0$ and the gap and window constants may depend on these fixed data, and the late thresholds depend in addition on $\epsilon$. The new primes and the new embeddings at the different scales do not change any of these constants. Nor do the constants depend on the subsequently varying coefficient prime, coefficient discrete valuation ring, torsion depth, prime-adic identification, surrounding auxiliary level or fitted twist. No effective threshold uniform in all $k$ and $\psi$, or in all heights of zeros, is claimed.

Every vector of the fixed relative frame has a uniform bound, and a single vector of the growing cyclotomic part has logarithmic height $O(\log N)$. On the other hand, the bound for the logarithmic height of the vacuum is $CN^2$ times the rank. It need not be smaller than $\log b$; it is paid in the final budget $faL^3$. The uses of these two heights are distinguished in §§10.1–10.2, and neither may replace the other.

### The order of the inputs and the dependence of constants

The construction of the host and of the relative family proceeds in the following order.

1. Fix $k$, $\psi$, the externally prescribed packet and the parameters $\beta,Y,\epsilon$. Form the normal closure $F$, the integer $N_{\rm pre}$ and the finitely many real radicals. Apply §5.2 and fix $N_{\rm pr}$, every $\lambda_p$, the exponents $d_p$ of the relative different, and $\eta$.
2. Choose $q$, $r$, $N_0$ and $d$, then the fixed quadratic CM periods and the fixed relative half-lattice. Construct its two relative frames (§10.1) at this fixed bottom. All primes dividing a fixed denominator or a frame scalar can be included in the finite set excluded from the later selection of the $q_i$.
3. With this $\epsilon$, choose $C_0$ and $C_H$ as in §5.3. At the scale $x$, §6 selects the primes $q_i$, and §7 the exponents of the $q$- and $r$-towers. This determines $E$, $C$, $N$, the exact generators $\gamma_N$, $\varpi_N$, $\alpha_N$, the modulus $M_\omega$ and the period scale. The constants of steps 1–2 are unchanged.
4. Sections 9–10 construct the weight grid using $h_2$ and $J_{\rm round}$, its top and thick sets, the frames of prescribed scalar, the marked columns, the split auxiliary places, the Filling datum, the Bessel system and the fitting certificate. The direct local embedding identities of §5.4 and the constant relative lattice (5.10) are the arithmetic inputs to these constructions.
5. Apply §5.7 to the auxiliary pair and aptness data of §10.6, obtaining the integral projector and the attachment at every level. The rows and their forms at later levels use this same generic input. Apply §5.8 to each resulting local representation, and §5.9 to the theta maps and the ramified pairs.

Thus the principalization uses no Filling or Selmer bound; the selection of primes uses no Galois representation attached to a form not yet constructed; and the later arithmetic estimates use the records supplied in the preceding steps. The monomial property of the degree-two representations, the maximal abelian part and the roots of unity are consequences for the fixed field proved in §5.4, not consequences of the desired nonvanishing of Hecke $L$-functions.

All constants are determined by $k$, $\psi$, the chosen fixed bottom, $q$, $r$, $d$, the fixed packet and the declared parameters $\beta$, $Y$, $\epsilon$. Their dependence can be made explicit through the finitely many principalizers and embeddings, the integer $C_{\rm fix}$ of (5.19), the lists of relative frame vectors, the index $[F: F^{\rm ab}]$, and the fixed constants in the cited prime-selection and CM statements. The quantities depending on the scale are exactly $N$, $E$, $f$, $h_2$, $J_{\rm round}$, $M_\omega$, $J_{\rm lev}$ and the explicitly constructed local records. Their bounds are (5.8), (5.18)–(5.20) and (5.27); no conductor or unit is chosen without record as $x$ varies.

In particular a single frame vector has logarithmic size $O(\log N)$, whereas a finite product used in a vacuum may have logarithmic size $O(N^2)$ times the rank. These are different estimates. The second is kept as a full term in the final budget of the relative family, see (10.7), where it is absorbed by the exponential theta scale; it is not declared to be smaller than $\log b$. This distinction preserves the exact constants needed in §4 and §12.

### Fixed constants and growing quantities

The following table supplements the quantifier statements of the two preceding lists and of §12.6.1. Before each use, all implied constants in the symbols $O$ and $\ll$ are determined by fixed data. No embedding, prime, degree or level varying with $x$ is absorbed into a constant.

| Data | Time of choice and dependence |
|---|---|
| $F,N_{\rm pre},N_{\rm pr},\lambda_p,\eta,q,r,N_0$ | Determined by the fixed $k,\psi$ and the finite principalization choices of §5.2, before $x$ in the argument by contradiction |
| The fixed packet, $\beta,Y,\epsilon,d$ | The packet comes from the fixed bottom; $\beta,Y,\epsilon$ are fixed parameters of the assumed zero; Proposition 4.1 then selects one $d$, which does not vary with $x$ afterwards |
| The fixed relative frame, the CM curve, $Q_{\rm fr},c_*,C_{\rm fix}$ | Chosen over the fixed bottom and $K=\mathbf Q(\sqrt{-d})$; the Gram coordinates and the extra scalar of the vacuum frame introduce no new varying level |
| $C_0,C_H,C_{\rm win}$ | Fixed envelope constants; one may take $C_{\rm win}=304C_0+10^6$ and $C_H>10^6C_0+10^6$ |
| $m,R,\kappa,t,L,b,q_i,N,E,f,h_2,J_{\rm round}$ | Constructed by §§6–7 for every sufficiently large real $x$; $\log N,\log f=O((\log x)^2)$ |
| $x_1$ | Chosen by Proposition 4.3 (§12.6) after the host and the top and thick sets; $\log x_1=O((\log x)^4)$; $x_1$ is not required to be bounded above by a fixed power of $Q_{\rm size}$ |
| The chosen primes, the fixing prime, the weight grid and the theta maps | Constructed after $x_1$ by §§8–10; the field of the prime-element windows is fixed, while the modulus may vary |
| $J_{\rm lev},X_{\rm rel}$ | Fixed on the same data, before the coefficient prime and the torsion depth; $\log J_{\rm lev}\le Q_{\rm size}^5$, $\log X_{\rm rel}\le Q_{\rm size}^6$ |
| Each coefficient prime, discrete valuation ring, depth and twist | Uses the common integers, detector, triangle and Galois family already fixed; their variation does not change any of the preceding constants |

No common effective threshold for all $k$ and $\psi$, or for all heights of zeros, is needed. The conclusion is quantified as follows: for each fixed $k$ and $\psi$, the assumed zero does not exist. For this, the fixed thresholds chosen in the corresponding argument by contradiction suffice.

The numerical constants fixed in the course of the proof are, for reference: $55440=\operatorname{lcm}(5040,18480)$ dividing $N_{\rm pre}$ and $N_0$ (§§4.1 and 5.1); $0<\epsilon<1/100$, $L=\log b=x^\epsilon+O(\log x)$, $\sqrt x\le m\le2\sqrt x$, $x^5\le R\le3x^5$, $\kappa=R+1-m$ and $t=5R$ (7.1)–(7.2); $Q_{\rm size}=\exp(C_0(\log x)^2)$, $h_2=\lceil Q_{\rm size}^{100}\rceil$ and $J_{\rm round}=\lceil Q_{\rm size}^{201}\rceil$ (5.7); $H_{\rm arc}=C_H(\log x)^2$ (§7.4); $Y_{\rm aux}=x^{100}$, $K_x=\lceil1000\log x\rceil$, $J_2=\log_2m$ and $Z=x^4$ (6.1); $C_{\rm win}=304C_0+10^6$ and $t_0=C_{\rm win}(\log x)^2$ (12.21); $C_1=C_{\rm win}^2$ in (12.38); and $y=e^{L/4}$ in the marked-column parameters (10.47).


## Appendix B. Facts used from the rational-base argument

The facts below identify the rational-base statements and constructions retained in the relative argument. Where the text supplies a proof, the statement is located by its new number rather than repeated.

### Analytic normalization and polar criteria (§4)

**Fact B.1 (scalar normalization).** In the scalar quadratic packet, the logarithmic-derivative constant is the number in (4.11). This is the scalar specialization used in §4.1.  
*Rational-base text:* [CT, §§2.3–2.4], the exact weighted remainder and polar transform.  
*Lean source:* [CL, `New.Endgame.PrimeError`, lines 23–54].

**Fact B.2 (long window for polar functions).** The statement is Proposition 4.3, with its domain-independent proof in §4.3. The fixed packet in this paper is shown to satisfy the polar hypotheses independently.  
*Rational-base text:* [CT, §2.10], logarithmic window criterion.  
*Lean source:* [CL, `New.Endgame.OneSidedCriterion`, lines 38–99].

**Fact B.3 (one-sided criterion).** The statement is Proposition 4.4, with its proof in §4.3. The residue hypothesis is imposed at every real $u>\beta$.  
*Rational-base text:* [CT, §§2.5–2.6], the polar-function interface and Landau's one-sided lemma.  
*Lean source:* [CL, `Lib.Analytic.Landau.PolarLandau`, lines 31–36,84–89].

### The CM host (§5)

**Fact B.4 (Roots of unity and the small primes).** The compact construction uses a CM field containing a primitive $5040$th root of unity. In particular it contains elements $i,\omega$ of its ring of integers satisfying $i^2=-1$, $\bar i=-i$, $\omega+\bar\omega=1$ and $\omega\bar\omega=2$. The hypotheses $18480\mid N_0$ and $d\equiv N_0/2-1\pmod {N_0}$ make every rational prime at most $11$ split in $K$; every inert prime is therefore at least $13$.

*Sources:* [CT, Chs. 3 and 12, §12.2.1]; [CL, `New.Data.Different`, lines 21–61, 294–295; `Lib.Adelic.Adeles.CoprimeValuation`].

**Fact B.5 (Splitting character).** Suppose that the CM field contains the required primitive $5040$th root of unity and that, for each $y\in\mu(E)$, there is a unit $\delta$ satisfying $\prod_{\tau\in\Phi}\tau(\delta)=1$ and $y\bar\delta=\delta$. There is a continuous unitary Hecke character $\upsilon$, trivial on principal ideles, satisfying $\upsilon(\bar x)=\upsilon(x)^{-1}$ and agreeing with the product of the archimedean phases on ideles whose finite components are integral units. The phase character is first defined on that open subgroup. The unit condition and the norm comparison ensure agreement on its intersection with the subgroup generated by principal ideles and conjugate norms; the extension to the quotient uses divisibility of the circle group and is continuous because it extends a continuous character on the open subgroup.

*Sources:* [CT, Ch. 12, Prop. 12.1]; [CL, `Lib.ClassField.HeckeCharacter.SplittingCharExists`, lines 14–20].

**Fact B.6 (Weil datum).** The Weil datum consists of the CM field, its positive CM type, an anti-real element $j$ with positive imaginary part in that type, the splitting character, and a finite idele $\alpha$ making the integral lattice self-dual for the pairing defined by $j\alpha\bar\alpha$. The element $(1-j^{-1})/2$ is integral, and the splitting character takes value $-1$ at a uniformizer of a conjugation-fixed place. The scale idele has infinite components $(2\pi\operatorname{Im}\tau(j))^{-1/2}$ and finite component $\alpha$.

*Sources:* [CT, §12.2.2 and Ch. 3]; [CL, `New.Data.WeilDataOfE`, lines 225–243; `Lib.General.NumberTheory.UpsilonValues`].

**Fact B.7 (Finite part of the splitting character).** For a finite idele $x$ put $\chi_{\rm fin}(x)=\upsilon(x)|x|_{\rm fin}^{-1/2}$. There are a positive integer $h'$ and $y\in E^\times$ such that the valuations of $x^{h'}$ coincide with those of $y$ and
\[
\chi_{\rm fin}(x)^{h'}=\prod_{\tau\in\Phi}\tau(\bar y).
\]
At a prime-adic embedding the norm of $\chi_{\rm fin}(x)$ is the product of the norms of the corresponding weight embeddings of the finite idele.

*Sources:* [CT, Chs. 3 and 12]; [CL, `Lib.ClassField.HeckeCharacter.SplittingCharOnU1`, lines 67–82].

**Fact B.8 (CM conjugation).** For prime $d\equiv7\pmod8$, the curve with lattice $\Omega_0\mathcal O_K$ has, under each conjugation $\sigma$, a conjugate lattice with area $|\Omega_\sigma|^2\sqrt d/2$, with $\Omega_\sigma\ne0$ and a positive integer multiple of $\Omega_\sigma$ in the lattice. The finite adele of CM conjugation is obtained as a cluster point of elements $a_S\in K$ indexed by finite subsets $S\subset K$. Conjugating the Taylor series of the theta function translated by $x\Omega_0$ gives the Taylor series for the conjugate curve translated by $x\Omega_\sigma a_S$, with the finite-adele limit giving the corresponding identity.

*Sources:* [CT, Chs. 5 and 12, §12.10.1]; [CL, `Lib.CM.FormalGroup.FormalHeight`, lines 32–55].

**Fact B.9 (Chowla–Selberg normalization).** There is a nonzero algebraic $u_0$, a unit at every finite embedding, such that
\[
\operatorname{area}(C^\sigma)|\sigma(u_0)|^2
=\pi e^{\mathrm{CS}(K)}\frac{2\pi}{\sqrt d}.
\]
Here $C^\sigma$ is the conjugate CM curve.

*Sources:* [CT, Chs. 3 and 12, §12.10.1]; [CL, `Lib.CM.FormalGroup.FormalHeight`, lines 78–84].

**Fact B.10 (Period normalization).** The finite root, period factor and complex scaling factor are defined by
\[
s_0^f=\chi_{\rm fin}(\alpha)^{-1},\qquad
s_0/u_0,\qquad
\frac{s_0}{u_0}\frac{\sqrt{2\pi/\sqrt d}}{\Omega_0},
\]
respectively. Their norm identities for the present host are calculated in §5.6.

*Sources:* [CT, Chs. 3 and 5]; [CL, `New.Curve.TightFrameExists`, lines 33–48; `New.Curve.PeriodDefs`, lines 40–51; `New.Curve.ConjugateGenerator`, lines 66–68].

**Fact B.11 (Base level for a label).** For an apt auxiliary pair and a twist away from the bad places, the space defined by the label projector contains its image at the empty added level. Multiplication of the projector by the chosen group-order integer preserves integral forms. At every allowed later level the normalized eigensystem representations are labelled columns of one jump type, with label the twisted label multiplied by $(X-1)$ to the rank difference. The inertia exceptions are the conjugation closures of the twist places and the added-level places. On inertia at the twist places and their conjugates the normalized representation satisfies
\[
(\rho(g)-a(g))(\rho(g)-1)=0,
\]
where $a$ is the inverse avatar of the twist.

*Sources:* [CT, Chs. 10 and 12]; [CL, `New.Selmer.BaseLevelOfLabel`, lines 23–74].

**Fact B.12 (Spherical attachment in every rank).** Let $E$ be an embedded CM field with Weil datum, and let $f$ be a nonzero eigenform on a standard definite unitary group of rank $n\ge1$. There is an attached continuous representation with nondegenerate trace pairing, whose characteristic polynomials approximate the Hecke characteristic polynomials coefficientwise along the Frobenius filter. Each attached representation is unramified away from $\ell$ at spherical places and crystalline at spherical places above $\ell$. For the infinity type $\kappa'$ write
\[
\lambda_j(\tau)=\kappa'_2(\tau)+\sum_{j\le h<n}\kappa'_1(\tau,h).
\]
The jumps at the selected embedding and its conjugate are, respectively, $j-1-\lambda_j(\tau)$ and $\lambda_j(\tau)+n-j$. At a split spherical place $w$ the normalized polynomial is
\[
P_w(X)=\sum_{j=0}^n(-1)^j q_w^{j(j-1)/2}t_jX^{n-j}.
\]
It annihilates geometric Frobenius, in the potentially crystalline sense above the coefficient prime.

*Sources:* [CT, Ch. 12, Thm. 12.5]; [CL, `Lib.GaloisRep.Main.SphericalAllRanks`, lines 11–18].

**Fact B.13 (Tame labels and the parahoric calculation).** A product label at a chosen split place has polynomial $c(X)\prod_i(X-x_{\chi_i})^{t_i}$, with roots named using the faithful residue character. The attached representation has finite local type, the specified jumps, and the tame exponent bound $d!$ in rank $d$. Its label gives the annihilating polynomial at the specified inertia elements and the determinant identity away from $\ell$. In the parahoric calculation the different tame powers of the generator $T$ separate the contributions, and $F(T-1)$ acts by the specified scalar on the corresponding component. The normalized labelled-column assertion of Fact B.11 includes this calculation.

*Sources:* [CT, Ch. 12, Thm. 12.6 and §12.6.4]; [CL, `Lib.GaloisRep.LocalGlobal.LabelCompatibility`; `Lib.GaloisRep.LocalGlobal.TypeFrobenius`; `New.Selmer.BaseLevelOfLabel`, lines 57–74].

**Fact B.14 (One-place crystalline defect).** Consider a row of rank $R$ and string blocks of rank one with jumps $c\in[0,t)$. Each allowed jump occurs in one of the blocks. The local representation class is crystalline or, at $\ell=g_i$, has the specified tame type of sizes $R,(R+t)R$. Over sufficiently large coefficient rings, for local index $e_\Gamma$ the normalized relative length of crystalline cocycles of the dual twist $L^\vee(1)$ modulo its cup-orthogonal submodule is bounded by
\[
\frac{e_\Gamma\operatorname{rank}(L)\operatorname{loss}_\ell}{x_L},
\qquad
x_L=\begin{cases}1&\text{row},\\t&\text{string block}.\end{cases}
\]
The row jumps have either $h_2\le2|u|$, $|u|\le h_2^2$, or distance at most $t$ from the signed large weights. They satisfy $\kappa\,\#\{|u|\le2h_2^2\}\le Rm$, and the conjugate negative-jump count is at most $R$. The local size, gap, return and field-fixing hypotheses are those verified for the relative host in §5.8 and §7; the loss is specified in §11. In particular, complete splitting at the chosen prime and inertia-fixing of the embedded unramified field furnish the required local field-fixing properties.

*Sources:* [CT, Ch. 10, §§10.2, 10.7]; [CL, `New.Selmer.OnePlaceDefect`, lines 11–24, 25–27, 38–43, 52–53, 69; `New.Selmer.CrystallineBound`, lines 19–29; `New.Data.AdmissibleData`, lines 105–109; `New.Selmer.ThickSpacing`, line 12 (field-fixing in the original cyclotomic host)].

**Fact B.15 (Higher-point value interpolation).** For $z\ge2$ the squared norm of the theta lift from $U(1)$ to $U(2z)$, multiplied by the stabilizer and denominator-clearing factors and divided by $N(I)^{2z-1}$ as in §5.9, is an integral finite interpolation away from $I$. The class-sum expansion uses norm-one ideles obtained from determinant ratios. The inner-product identity gives (5.28)–(5.29) with $m_0=0$, and insertion contributes the factors indexed by $j=0,\varepsilon=\pm1$.

*Sources:* [CT, Chs. 9 and 10]; [CL, `New.Exchange.TriangleLevelExponent`, lines 94–107, 112–121, 129–138; `New.Selmer.ValueFamilies`, lines 30–80].

**Fact B.16 (Endpoint value interpolation).** At $z=1$ the rank-two determinant period has degrees $c_\tau-1$ and character multiplied by the fixed $U(1)$ Weil character. A fixed nonzero algebraic scalar clears its denominators. Its normalized squared norm has integral coefficients away from $I$ and nonzero empty value. It yields (5.28)–(5.29) with $m_0=1$, with insertion factors indexed by $j=0,1$ and $\varepsilon=\pm1$.

*Sources:* [CT, Chs. 5, 9 and 10]; [CL, `New.Rows.Carrier`, lines 152–171; `New.Columns.ChainValuation`, lines 51–76; `New.Selmer.ValueFamilies`, lines 30–80].

**Fact B.17 (Galois value families).** Reciprocity and Hilbert 90 identify characters from norm-one finite ideles, trivial on rational norm-one ideles and satisfying the prescribed tame levels and triviality at the coefficient places, with inverse avatars of tame anticyclotomic characters. The family characters are the avatars of $\nu^\varepsilon$ with norm adjustment $-(z-j)$. Formulae (5.30)–(5.31) transport the finite interpolation to Galois characters. Under the stated bound $C$ for the character factors, insertion increases the nonnegative valuation by at most $8C$. At a chosen tame place $w\nmid\ell$ the valuation of the difference from one on the tame generator is at most $v_\ell(Nw-1)$. The ratio consequence is the final calculation of §5.9.

*Sources:* [CT, Ch. 10]; [CL, `New.Selmer.ValueFamilies`, lines 97–106, 129, 143–149; `New.Selmer.Corepresentable`, lines 57–68].

### Auxiliary split primes and marking (§6)

**Fact B.18 (Collision sum).** For a prime $p$, suppose every collision $(\tau,e)$ outside the specified set of marked places has $e\ge o$. The compact collision sum then satisfies
\[
\operatorname{collisionSum}_p\le \frac{2fa}{p^o}.
\]
This follows by bounding each term by $a/p^e$, summing over at most $f$ infinite places and using the geometric-series bound $\sum_{e\ge o}p^{-e}\le2p^{-o}$. In the present argument, all collisions have $e\ge1$. The fixed-quotient top criterion requires $e$ odd and $o_0\mid e$, and excludes $p=d$; thus a collision with $o_0>r_p$ has $e\ge r_p+1$.

*Sources:* [CT, Ch. 5]; [CL, `New.Columns.JetExponentBound`, lines 126–133 and the preceding collision criterion].

**Fact B.19 (Order and weights for marking).** In the compact construction a served prime $p<x_1$ has $m$ dividing the order of its place element. At an inert prime and an odd exponent, multiplication by the corresponding place element to that exponent changes the induced finite prime to its conjugate; a top remains a top exactly when $o_0$ divides the exponent. The resulting full marking is a set of finite places containing one of each conjugate pair induced by tops. Marked places and their conjugates are induced only by infinite places outside the thick set. In the sum over these places the weights are the same on paired terms, so the difference between the corresponding sums at a prime and at its conjugate vanishes. With $r_p=\lceil\log_p m\rceil$ and the compact local loss, the low-column bound for a marking $\Lambda$ is
\[
|\Lambda|\delta_p+r_p\sum_{\sigma\in\operatorname{EvenPlaces}(\Lambda)}
\operatorname{lowColumns}_j(\sigma)
\le\frac{\operatorname{loss}(p)}m+
|\operatorname{Top}\cap\operatorname{EvenPlaces}(\Lambda)|\,\frac a{x_1}
\quad(j<m).
\]
Here $\delta_p$ is the local exponent parameter of the marking construction and $\operatorname{EvenPlaces}(\Lambda)$ consists of embeddings inducing a prime in $\Lambda$. Section 6 verifies the requisite order and weight hypotheses for the noncommutative host by means of its left orbits.

*Sources:* [CT, Ch. 5]; [CL, `New.Columns.JetExponentBound`, lines 21–28, 77–92, 208–221].

**Fact B.20 (Finite-field condition for marking).** For a top orbit of even length $n/o_0$ under the return operation, consecutive members induce conjugate primes and the residue field has cardinality $(p^{o_0})^{n/o_0}$. The even and odd embeddings of this field give the two classes used in the finite-field twisting construction. In the relative host, (6.13)–(6.14) prove precisely these cardinality and alternation conditions.

*Sources:* [CT, Ch. 5]; [CL, `New.Columns.MarkedPrimeType`, lines 41–51].

### Scales and short arcs (§7)

**Fact B.21 (Rank and rounding conventions).** The compact ranks are related by $\kappa=R+1-m$ and $t=5R$. Its rounding operation sends $y$ to the least nonnegative multiple of the conductor which is at least $y$, and its grid has a gap twice the half-gap. In the relative construction the rank relations and rounding are unchanged; the half-gap is the larger one in (5.7), as required by the field degree.

*Sources:* [CT, Ch. 3]; [CL, `New.Data.AdmissibleData`, lines 80–85, 86–109].

**Fact B.22 (Short-arc condition).** For the compact spacing argument, take a prime $\ell\le\kappa t$, indices $0<i<n$ in the prescribed short-arc range, and Galois elements $g,g',g_1$ with
\[
(g'g^{-1})(e(\zeta)^{\ell^a})=(e(\zeta)^{\ell^a})^{\ell^n},
\qquad
(g'g_1^{-1})(e(\zeta)^{\ell^a})=(e(\zeta)^{\ell^a})^{\ell^i}.
\]
Here $e$ is the embedded field map and the root-of-unity component is prime to $\ell$ after removal of its $\ell$-part. If the embeddings read by $g,g'$ are thick, the embedding read by $g_1$ is not. In §7.4 the range is $n\le H_{\rm arc}$, and the implication is established directly by projection and the weighted three-term exclusion for the central kernel.

*Sources:* [CT, Chs. 3 and 10]; [CL, `New.Selmer.ThickSpacing`, lines 43–57].

### Lattices, Filling and Bessel systems (§9)

**Fact B.23 (Extension of global weight characters).** For a finite set $S_{\rm tame}$ of places, prescribe tame characters $\psi_w$, trivial away from the set, and integer weights $e_\tau$. If the product of the weight character and the tame residue characters is one on every integral rational norm-one unit, as in (9.4), there is a global character of the norm-one ideles with these weights and tame parts. This is obtained by extending the product character of the integral norm-one subgroup across the rational subgroup, using the assumed agreement on their intersection. The weight and tame-part maps are multiplicative, giving (9.5) with the displayed character formula.

*Sources:* [CT, Chs. 3 and 5]; [CL, `Lib.ClassField.HeckeCharacter.CharacterConjugates`, lines 82–88; `New.Seesaw.IndexTypes`, lines 208–225].

**Fact B.24 (Signed Harish–Chandra parameters).** The row basis has the numbering in (9.6). Reindex the grid of sign parameters by this numbering, with the signed outer entries alternating according to their band position. At the initial pair of grids the entry indexed by $i$ is twice the row parameter plus the grid offset. In rank $R+z$ the lowest compact weight is obtained by subtracting half the signed root sum from half the Harish–Chandra parameter. The correction twice this root sum has absolute value at most $R+z$; on the initial Levi block, after adding the rank, it is
\[
(R+z)+\min(R+z,\kappa)-1-2i-((R+z-\kappa)\bmod2).
\]
The reindexing gives the steep shape with bound $w_0(\tau)$ under the prescribed rank and gap inequalities, in particular $(2h_2)^2\le w_0(\tau)$. The lowest compact weights are zero on the designated positive block, and decrease strictly with alternating signs on the remaining block.

*Sources:* [CT, Chs. 5 and 7, §7.3]; [CL, `New.Seesaw.IndexTypes`, lines 126, 281–295; `New.Exchange.SteepParameters`, lines 13–29].

**Fact B.25 (Construction of the Bessel system).** Given the signed large-gap discrete-series parameter and the one-row column weight, the Weyl Gram form of that Schur representation is positive definite. Factor it as $B^*B$ and use the conjugation by $B$ to identify the Schur representation with a unitary representation. Its highest-weight vector yields the normalized Bessel coefficient. The two-factor integral, with the phases canceled by the steep-parameter pairing, gives a nonzero function in the required discrete series with that column type. The compact cut construction gives its full and truncated Bessel functions, convolution and Schur bounds, and the band estimates; a unitary coordinate system is obtained from the Gram square root and the integral Bessel-pairing identity. These are the data of the local Bessel system, with positive formal degree. The parameter bounds used by the construction include absolute entries at most $3a$, signed gap at least $R^7$, and the column weight at most $a$.

*Sources:* [CT, Ch. 7, §7.3]; [CL, `New.Filling.FillingData`, lines 56–118].

**Fact B.26 (Dimension and degree estimates).** For the constructed systems, with nominal weights and rounding error as in (9.2), the coordinate count satisfies
\[
I(\kappa-1)!^f\le b^{5f\kappa/4}.
\]
Their formal-degree product satisfies (9.9), obtained from the Weyl product for the signed parameter. In particular these estimates do not impose a large ordinary gap on the consecutive entries of the middle Levi block.

*Sources:* [CT, Ch. 7, §7.2]; [CL, `New.Filling.DegreeBounds`, lines 42–49, 61–78].

**Fact B.27 (Finite Filling datum and reduction).** The finite datum is the hyperbolic and middle-block lattice described in §9.4, with its fixing prime $P_{\rm col}$ and its integral half-idele, two distinct chosen split primes $g_i\in[b^{10},b^{11}]$ with $f$ chosen places each, the full anti-real different generator $\varpi_N$, the column level and local Bessel systems. The column level is free of class stabilizers. The required split conditions say that at each place the fixing half-idele is a unit or its conjugate is a unit at a place over $P_{\rm col}$; its norm product is $P_{\rm col}$. At the chosen places the reduction of $u$ and $\bar u$ is zero exactly when $g\mid u$. The local lattice stabilizer reduces onto $\mathcal G$, and its principal-level kernel pulls back under the middle-block inclusion to the column level, as in (9.11). The numerical conditions for the finite datum are
\[
\begin{gathered}
\rho\ge10^5,\quad 2^{-\rho}\le b^{-6},\quad
(\rho+1)[E: \mathbf Q]\le2^{2\rho},\quad
1000m^9\le\kappa,\quad1000m\le\kappa\le f,\\
(200f\kappa D_{\rm rt})^{1000}\le b,\quad f\le b/1000,\quad
\kappa,D_{\rm rt},\rho+1\le b,\quad b\ge1000,\\
b^{19}\le g\le b^{23},\quad P_{\rm col}\ge5,\quad
10^{10}n^4\le n^6,\quad 3n^6+12\le n^7\le\kappa .
\end{gathered}
\]
All these scale bounds follow from §§7 and 9.1; the matrix reduction and full different conditions are verified in §9.4.

*Sources:* [CT, Ch. 7, §7.2]; [CL, `New.Filling.Setup`, lines 19–48; `New.Filling.FillingData`, lines 127–149].

**Fact B.28 (Bessel compatibility).** The fitting condition consists of the local Bessel systems with the required parameters and weights, the equality of the grading and Bessel index equivalences, idempotence of the row-type kernel, the finite point equality with an integral matrix reducing to the identity at the chosen places and a scalar finite idele, and centrality of the column scaling. The equality and centrality are written in §9.4. Evaluation of the columns after this central translation, in the resulting Bessel coordinates, identifies the column space with the complex space on $\mathrm{Cl}\times\prod_\tau I_\tau$.

*Sources:* [CT, Ch. 7, §7.2]; [CL, `New.Seesaw.BesselGeneric`, lines 14–23; `New.Filling.PoincareSeries`, lines 26–32].

**Fact B.29 (Class counts and mass ratio).** The relative stabilizer index is $(P_{\rm col}^{\,\kappa}-1)^f$, and the class count is (9.13). The relative index is the product of the sizes of the nonzero-vector orbits under the residue general linear groups; the class sum with trivial class stabilizers multiplies this index by the reduction-image order and the unimodular hermitian mass. For every $u$ and $j$ satisfying $8f\le2^u$ and $j\ge4u+12$,
\[
\left|\log\frac{\operatorname{mass}(E,j+1)}{\operatorname{mass}(E,j)}
-f\big[(j+\tfrac12)\log D_{\rm rt}+\log(j!)-(j+1)\log(2\pi)\big]\right|
\le2/2^u.
\]
The volume convention gives (9.14).

*Sources:* [CT, Ch. 7, §7.2]; [CL, `New.Filling.FillingAdmissible`, lines 16–37; `Lib.SiegelWeil.Mass.MassRatio`, lines 16–23].

**Fact B.30 (Energy, volume and admissibility conditions).** With $d_c=|\mathrm{Cl}|I$, $d_B$ the product of local degrees and $\operatorname{mass}(E,R)$ the row mass, define
\[
\mathcal E_*=\frac{d_c^2}{d_B\operatorname{mass}(E,R)},\qquad
\mathcal E_{\mathscr S}=|\bar{\mathscr S}|d_c,\quad
\tau_B=b^{f\kappa/4},\quad
\operatorname{codimFactor}=2(b/g)^{f\kappa}\tau_B^2.
\]
Put $\ell_{\tau,a}=\varkappa_\tau^{2(\rho-a)}/P_{\rm col}$ for $0\le a\le\rho$, and
\[
\mathfrak F=\prod_\tau\prod_{a=0}^\rho
\ell_{\tau,a}^{\kappa+2(\rho-a)},\quad
U_{\rm red}=g^{f\rho(2\kappa+2\rho+1)},\quad
\nu=\frac{(g^{\rho(2(\rho+\kappa)+1)}/P_{\rm col}^{\,\kappa})^f
\operatorname{vol}(\widehat{\mathcal O}_E)^{-\rho(\rho+\kappa)}
|\Delta_E|^{\rho/4}}{\mathfrak F}.
\]
The packet constant is
\[
a_* = |\bar{\mathscr S}|U_{\rm red}|\mathrm{Cl}|c_{\rm Siegel},\qquad
c_{\rm Siegel}=
\left(\frac{\pi^\kappa}{(\kappa-1)!P_{\rm col}^{\,\kappa}}\right)^f
|\Delta_E|^{1/4}\operatorname{vol}(\widehat{\mathcal O}_E)^\kappa.
\]
Here the measures are those of the compact filling calculation, with the normalized real frame, and $\nu$ is the arithmetic unipotent covolume. The band and open-cell constants are determined by the same local unitary Haar measures.

Admissibility requires (9.11), surjectivity of reduction, $|\Phi_\tau(\varpi_N)|\le b$, $1\le|\varkappa_\tau|\le b^{23}$, $P_{\rm col}\le b^{60n}$, the band bound in §9.4, both comparisons in (9.17), $\operatorname{codimFactor}\le1$, $I\le b^{2\kappa f}$, relative index at least $(P_{\rm col}^{\,\kappa}/b)^f$, and the packet inequality
\[
a_*\le(1+b^{-9})\mathcal E_*d_B
\frac{\operatorname{openCellConst}^{\,f}}
{\operatorname{vol}(\widehat{\mathcal O}_E)^n}
\left(\frac{\nu\mathfrak F}I\right)^2.
\]
Section 9.4 proves these conditions by direct substitution and the full-different norm.

*Sources:* [CT, Ch. 7, §7.2]; [CL, `New.Filling.Setup`, lines 148–164, 268–318].

### Frames, jets, exchange and marked columns (§10)

**Fact B.31 (Cyclotomic frames).** The powers of a primitive $N$-th root of unity, each with multiplicity $c$, have Gram matrix $cN$ times the identity on the CM embeddings. The additional vectors (10.3) have scalar $C_N$, coprime to $N$, with the required half-lattice integrality. Combining the frames gives scalar $m_0$ with every multiplicity at least $R_{\rm res}$ whenever $m_0\ge ((n_{\rm aux}+2)N)^6(R_{\rm res}+1)$. At every coefficient place a vector has unit normalized coordinates at all CM embeddings. The geometric sums, divisibility and scalar combination are reproduced in §10.2.

*Sources:* [CT, Ch. 5, §5.6]; [CL, `New.Curve.TightFrameExists`, lines 54–143].

**Fact B.32 (Finite theta generator).** A tight frame on the half-lattice of scalar $\delta\bar\delta\ne0$, $\delta\in K$, gives the finite theta construction by products of the corresponding CM monomial sections. There is a finite-part vector $F$ with theta evaluation one whose translates span that part. A nonzero clearing scalar makes the translated vacuum integral at every finite coefficient embedding. The conjugate construction uses the conjugate frame and CM finite adele, with jet-scale factor $t_\sigma$ of Fact B.10. Section 10.2 estimates the number of factors, their conjugates and the residue index to obtain (10.7).

*Sources:* [CT, §§5.4, 6.9]; [CL, `New.Curve.ConjugateGenerator`, lines 25–84].

**Fact B.33 (Frobenius rows and formal coordinates).** The reduced row pairing for a scalar-$M_{\rm frame}$ frame, in characteristic $p$ annihilating elements of norm at most $p^{(\chi_K(p)-1)/2}$, is (10.14). At a nonsplit prime there are formal parameters $\varpi,\pi$ of norms $p^{-\rho_p}$, $p^{(\chi_K(p)-1)/2}$. The theta products with parameter at most one are integral on the null cone with live couplings $j\le\log_p B$, for every cutoff $B$. At an inert prime and parameter one,
\[
\Theta(\varpi z)=\exp(\xi\Psi(z))V(z),\quad
|\xi|_p=p^{1-1/(p-1)},\quad\Psi(0)=0,
\]
where $\Psi,V$ are integral. Modulo the residue field the derivative $\partial_x\Psi$ has nonzero coefficients exactly at $z_y^{p^j}$, with $j$ odd and $T_j y=x$, preserving the second row index. Section 10.4 verifies the pairing on the embeddings.

*Sources:* [CT, Ch. 5, §§5.5–5.6]; [CL, `New.Curve.ThetaProducts`, lines 57–76, 79–92].

**Fact B.34 (Packing and depth loss).** For orders $n_\sigma$, the packing indices $i_\sigma$ and multiplicities $y_\sigma\ge0$ satisfy: $y_\sigma\ne0$ implies $p$ inert and $i_\sigma$ odd; for $y_\sigma,y_t\ne0$ and odd $0<j<i_\sigma$, $T_jt\ne T_{i_\sigma}\sigma$; and
\[
p^{i_t}y_t+\sum_{\sigma:T_{i_\sigma}\sigma=t}y_\sigma\le n_t.
\]
The numerical alternatives are the sum of (10.18) for the inert case $i_\sigma=1$, or (10.20). The depth-loss integer is $A_\sigma^2$. The large-split formal power-series construction with these conditions yields the forced Schur-jet valuation $F(p)$ with the stated depth loss. Section 10.5 supplies the packing, including the coefficient $1/2$ at $d$.

*Sources:* [CT, Ch. 5, §§5.5–5.6]; [CL, `New.Curve.DepthPairs`, lines 14–16, 28–38, 101–134; `New.Curve.LiveSum`, lines 17–24].

**Fact B.35 (Fitting parameters).** The inclusion of the signed source indices in their union with $t$ new indices, the order and two column counts of §10.6, the union of level places and the lifting character define the auxiliary pair. The fitting conditions are parameter correspondence with the negative-sign count, half-rank plus weight and shift one; the order of $c$ equals the number of same-sign $c'$ with $s(c)l(c)<s(c)l(c')$; and each column count vanishes beyond its sign rank. Equation (10.21) is the resulting target parameter.

*Sources:* [CT, §§6.1–6.2 and Ch. 9]; [CL, `New.Trace.GoodIdempotent`, lines 125–141; `New.Exchange.AlgebraicPartDefs`, lines 58–71; `New.Forms.AuxiliaryPair`, lines 85–90].

**Fact B.36 (Grid edges).** The integer matchings insert the central rank block into the signed ordering. A signed gap greater than the grid ranks gives the correspondence for the joint harmonics and real theta-arrow maps, with the ranks and characters of the same grids.

*Sources:* [CT, §6.1 and §§9.3–9.4]; [CL, `New.Exchange.GridParameters`, lines 154–165].

**Fact B.37 (Apt labels).** For a twist $\theta$, an auxiliary pair with a label tuple is apt when its level places are the prescribed ones, its tame character is $\omega^j\theta$ for $1\le j\le m$, the source rank and rank difference are odd and at most $R,t$, all entries are labels of the source rank, each chosen-prime side has a primitive label in full rank or $X-1$ in rank one, and every twisted label has no root one. The last condition in §10.6 follows from the exclusion of the $M_\omega$th roots and the nontriviality of $\omega^j$ in rank one.

*Sources:* [CT, Chs. 7 and 10]; [CL, `New.Selmer.AptTupleDefs`, lines 92–100; `New.Selmer.HeckeStableSubspaces`, lines 22–30, 34–38].

**Fact B.38 (Sharp finite data).** A function on matrices over the specified finite residue ring, with nonzero squared norm, the prescribed tame support and a fixed left inverse on its support, gives the sharp theta vector by the finite-matrix construction. Its constant is (10.23). The finite point must have the valuation compatibility (10.22). The support, invariance, norm and local pairings concern this same vector.

*Sources:* [CT, §9.2 and §12.10.3]; [CL, `Lib.SiegelWeil.RallisInner.SharpData`, lines 451–470; `New.Seesaw.PairTensorData`, lines 195–205].

**Fact B.39 (Character-lift norm).** For the fitted pair and level indicator with multiplier $\gamma_Q$, the sum of squared coefficients, equality with the lift on principal-level invariant vectors, and Gram factor are (10.24)–(10.26). The inner product is (10.27) with nonzero $A_j$ equal to the Rallis constant times the number of Weyl indices of the target weight; the map is injective and $A_j$ is independent of the weight-zero twist.

*Sources:* [CT, Ch. 9, §§9.2, 9.5]; [CL, `New.Exchange.CharacterLiftNorm`, lines 49–75, 113–132; `New.Exchange.AlgebraicPartDefs`, lines 76–82].

**Fact B.40 (Triangle arrow).** The two triangle moduli and the grid character are as in §10.7, including the generator $\bar\pi_G^{\,b_1}$ for the power modulus. For the indicator of the single inclusion, the order is the general-linear group order in (10.28). Formula (10.29) holds, with the constant chosen independently of the twist for the fixed parameters; the arrow is injective and its adjoint has the stipulated stability.

*Sources:* [CT, Ch. 9, §§9.2–9.4]; [CL, `New.Exchange.GridModuli`, lines 124–133; `New.Seesaw.PairTensorData`, lines 83–92; `New.Exchange.TriangleArrows`, lines 77–104].

**Fact B.41 (Exchange on a square).** An $m$-fold twist satisfies $\theta_w^j\ne1$ at each place of its support for $1\le j\le m$. For a square with fitted edges, rank difference $2t$, equal sums of negative-sign counts, the rank bound and character products of §10.7, the exchange gives (10.30)–(10.31). The scalar $c_\theta$ is nonzero; $\kappa_{\rm square}$ is independent of the twist and may vanish. The norm product is over distinct places of the modulus, and the edge characters are (10.28).

*Sources:* [CT, Ch. 9, §§9.3–9.4]; [CL, `New.Exchange.LValueRatio`, lines 25–40; `New.Exchange.RowLadder`, lines 20–34; `New.Exchange.ExchangeTheorem`, lines 16–45; `New.Exchange.OneSquare`, lines 59–70; `Lib.SiegelWeil.Tower.LargeSideConstantTerm`, lines 23–33].

**Fact B.42 (Finite partner transport).** For a finite product of quotients of discrete valuation rings the finite Fourier graph kernel gives the next partner, transferring the left-inverse support to the opposite block. Its nonzero normalization is a root of unity and its general-linear denominators are retained in (10.32). Across $a'$ squares the scalars are multiplied and the tidy order increases by $2a'$.

*Sources:* [CT, Ch. 9, §9.4]; [CL, `New.Exchange.SquareLawFourier`, lines 108–125, 168–175; `New.Exchange.RowLadder`, lines 40–56].

**Fact B.43 (Exchange cost).** The height bound for a square concerns the inverse squared family $(|c_\theta/c_1|^2)^{-1}$, not the absolute scalar $c_\theta$. With a common ratio height $H$, the $t$ value ratios give cost at most $2tH$; integer powers of modulus norms have zero cost for this family. Summing gives (10.33).

*Sources:* [CT, Ch. 9, §9.4]; [CL, `New.Exchange.CostOfSquares`, lines 15–18, 31–36, 54–63].

**Fact B.44 (Good share).** Under the three size conditions of §10.8 the bad share on each side satisfies (10.34); the good idempotent is the sum over the tuple idempotents, and the two sides combine by tensor product. For $g_i\equiv1\pmod{M_\omega^2}$ the primitive labels remain primitive under multiplication of their roots by $M_\omega$-torsion.

*Sources:* [CT, Ch. 7, §7.11]; [CL, `New.Trace.BadShare`, lines 32–45, 88–96; `New.Filling.FillingTheorem`, lines 32–40].

**Fact B.45 (Trace transfer and row dimension).** For the apt auxiliary pairs the attached local-type representations, together with the injective lift and column embedding, give rigidity of the primitive labels. The exact Gram identities then transfer the good Hecke trace from the projected column space to the final definite space, with equality on each eigensystem. With trivial principal-level stabilizers the class sum bounds the row dimension by (10.35).

*Sources:* [CT, §§7.11–7.12 and Ch. 12]; [CL, `New.Trace.LabelRigidity`, lines 34–48; `New.Trace.GoodFormTransfer`, lines 56–118; `New.Filling.RowDimension`, lines 15–25].

**Fact B.46 (Bessel amplitude and spread).** The rational Bessel amplitude is exactly $\nu_U$ times the diagonal indicator. The Poincare map, normalized by the positive factor of §10.8, has inner product (10.37). For an admissible datum with the good projector and the dimension bound (10.35), the tail and second-moment bounds give, for every subspace $F$, a translate with inverse-image dimension bounded by (10.38).

*Sources:* [CT, Ch. 7, §§7.6, 7.11–7.12]; [CL, `New.Filling.AmplitudeSums`, lines 198–216; `New.Filling.Moments`, lines 102–107, 186–189, 259–327].

**Fact B.47 (Ramified columns and few translates).** For $T=\prod_{w\mid\pi_{\rm col}}(1-z_w)$, the inverse-image rank loss is at most $f/(P_{\rm col}-1)$ times the column dimension; the shortness factor is $4^f$. For a family $B_s:V\to W$, $V\ne0$, suppose every subspace $F\subset W$ has a translate with
\[
\dim B_s^{-1}F\le((1+\dim F/\dim W)/2+\eta)\dim V,\qquad\eta>0.
\]
Then a finite set of translates satisfies $|\mathcal T_0|\dim V\le5\dim W\log(1+\eta^{-1})$ and its images span dimension at least $(1-4\eta)\dim W$. This gives (10.40) with $\eta=b^{-2}$.

*Sources:* [CT, §§5.3, 7.13]; [CL, `New.Columns.ChainValuation`, lines 234–246; `New.Filling.FillingTheorem`, lines 22–47; `New.Heights.OneDeterminant`, lines 88–110].

**Fact B.48 (Split Hecke transfer).** For a marked split local pair, the general-linear local transfer applies when the place differs from its conjugate, the maximal compact lies in the column level, $p$ is a uniformizer there, and the characters are unramified with the prescribed paired weights. Section 10.9.2 proves these properties and the semilinearity on the local ring; no condition excluding short primes is used in that verification.

*Sources:* [CT, Ch. 5, §5.9]; [CL, `New.Columns.LocalStatement`, lines 50–101, 128, 260; `Lib.Weil.Unramified.HeckeTransfer`, lines 58–65, 81–95; `New.Columns.TwistedHeckeType`, lines 161–163; `New.Exchange.CrudeModularData`, lines 77–86 (original marking record)].

**Fact B.49 (Elementary divisors of a twisted Hecke operator).** With the full size hypotheses (10.46), the Frobenius-twisted operator on the image of the column map has small elementary divisors. More precisely, let $p$ be a nonunit of the coefficient ring, and let $f_{\rm col}$ map the coordinate lattice indexed by $X\times I$ into the integral form module. Assume the parahoric-coset parametrization has the injectivity property
\[
e\longmapsto (\operatorname{src}(e),\,\mathcal P\,{}^tg_e^{-1})
\]
and the operator $Y$ intertwines $f_{\rm col}$ with the sum of the Frobenius-twisted letter matrices and diagonal depth powers over those cosets. Then $Y$ preserves $M=\operatorname{im}(f_{\rm col})$ and $YM+p^sM$ has index dividing $p^u$ for some
\[
u\le(z_\ell+\kappa_\ell s+y)|X||I|.
\]
The local matrix transfer uses the two-block parahoric and the one-row Schur representation. Section 10.9.3 chooses the size parameters in their full permitted range.

*Sources:* [CT, Ch. 5, §5.8]; [CL, `New.TwistedHecke.Counting`, lines 161–166; `New.TwistedHecke.ElementaryDivisors`, lines 210–224; `New.Columns.TwistedHeckeType`, lines 146–215; `New.Columns.MarkedPrimeType`, lines 12–18 (the specialized original parameter choice)].

**Fact B.50 (Product index and low-column estimates).** The local depth and transfer overhead are (10.48). The product of the marked operators has, after its $m$th power, index exponent bounded by the sum of the $m$-fold exponents of Fact B.49. The even cycles eliminate collisions on the unselected side. The low-box and low-column estimates require the rounding and finite-rank errors below $a/(pm)$ and $5\log_p(\#\operatorname{boxes})+5\le L^2$; these are verified in §10.9.5.

*Sources:* [CT, Ch. 5, §§5.7–5.9]; [CL, `New.Curve.LiveSum`, lines 41–49; `New.Columns.LocalStatement`, lines 230–240; `New.Columns.JetExponentBound`, lines 146–163, 165–204, 206–221].

**Fact B.51 (Marked and unmarked divisibility).** For the good theta datum, with $p$ prime to the twist support, a full marking gives valuation at least $\operatorname{gain}(p)-2\operatorname{loss}(p)$ on $B_\mu(Y^m v)$ for every integral column $v$. The empty marking gives valuation at least $\operatorname{gain}(p)-\operatorname{loss}(p)-m\operatorname{collisionSum}_p$. Multiplication by $p^{s_p}$ gives valuation at least $\operatorname{gain}(p)-\operatorname{loss}(p)$ with the same map. These statements bound the gauges uniformly on all evaluations. Section 10.9.5 uses these inequalities with the enlarged loss (10.51).

*Sources:* [CT, Ch. 5, §§5.9, 5.11]; [CL, `New.Columns.LocalStatement`, lines 252–275].

### Rank-zero cocycles and fitted twists (§11)

**Fact B.52 (Raw Tate cocycles).** The Selmer module of depth $\nu$ and exponent $e$ consists of crossed homomorphisms with coefficients $(\mathcal O/\ell^\nu)(-e)$, unramified away from $\ell$; for $e=0$ it is everywhere unramified, and for $e>0$ it satisfies (11.1). It is a module of cocycles, not a quotient by coboundaries.

*Sources:* [CT, Ch. 10, §10.4]; [CL, `Lib.ClassField.Places.SelmerDefs`, lines 81–97].

**Fact B.53 (Finite detectors).** A finite set of Galois elements detects all the finite-depth Tate cocycles independently of their depth and exponent. Lifting elementary-$\ell$ generators over $E(\mu_\ell)$ and adding coset representatives suffices, by induction on the depth. The count in (11.17) is the bound on this set for the present field.

*Sources:* [CT, Ch. 10, §10.4]; [CL, `Lib.ClassField.Global.Avatars`, lines 42–50, 209–217].

**Fact B.54 (Ordered prime triangles).** For an embedded stably unramified CM field with at least four complex places, if $t+2\le y$, (11.18) holds, the detector bound is $y^{20}$ for $\ell\le y^2$, and the surrounding family has the Frobenius-neighbourhood condition in §11.5, the construction gives an ordered list of pairs of relations, including the coboundary clause. The list is fixed before the torsion depth and realizable by Frobenii at every subsequent depth. Its costs are $yh$ and $y^{22}h$.

*Sources:* [CT, Ch. 10, §10.8]; [CL, `New.Selmer.TrianglePrimes`, lines 24–123; `New.Selmer.ReciprocityLaw`, lines 45–51].

**Fact B.55 (Even-class removal).** The prime-triangle relations eliminate the raw even component. Subtracting conjugates gives a map of the remaining quotient into the raw odd Selmer module; the triangle's coboundary relation controls the kernel, with its factors of two. A bound for the raw module, together with the crystalline defect, therefore bounds each Tate block, as used in §11.5.

*Sources:* [CT, Ch. 10, §10.8]; [CL, `New.Selmer.TateTwistSteps`, lines 25–60].

**Fact B.56 (Rows).** For an apt auxiliary pair, a labelled column with the prescribed Frobenius trace agreement and shifted row type yields the twist-independent row of the lift trace after removing its inverse-cyclotomic string. The untwisted eigenform gives these inputs through its attachment, local labels and fitted parameters. The primitive tame label at a chosen prime away from the coefficient prime supplies the full matrix span and scalar row element. The rank-one auxiliary case is the single prescribed character.

*Sources:* [CT, Ch. 10, §§10.2–10.3]; [CL, `New.Selmer.RowsExist`, lines 29–55, 61–89; `New.Selmer.FitTwistsExist`, lines 25–32].

**Fact B.57 (Normalized values).** The finite theta expansions of the prescribed pairs give integral coefficient measures; the nonzero untwisted value normalizes their Artin-symbol sums to the ratios of values, for both signs. The needed relations are constructed in §5 before selecting any twist.

*Sources:* [CT, Ch. 10, §10.6]; [CL, `New.Selmer.ValueFamilies`, lines 111–153].

**Fact B.58 (Surrounding weak lifts).** The full surrounding form family with the required labels, inertia and jumps, and its string theorem, yields the Frobenius neighbourhood of §11.5 for every congruent weak lift, not just forms in the chosen theta image.

*Sources:* [CT, Ch. 10, §10.11]; [CL, `New.Selmer.DenominatorBound`, lines 98–108].

**Fact B.59 (Local defects and balanced rows).** The local defect theorem with the field-fixing, gap and thick-spacing conditions gives the balanced row and the sum of its block losses. The conditions for the present field are verified in §§5, 7, 10 and 11.6.

*Sources:* [CT, Ch. 10, §§10.5, 10.7]; [CL, `New.Selmer.RowBalanced`, lines 120–129].

**Fact B.60 (Factorial loss).** The local loss is exactly (11.20), with the product over positive integers in the indicated interval.

*Sources:* [CT, Ch. 10, §10.12]; [CL, `New.Selmer.DeterminantBound`, lines 72–79].

**Fact B.61 (One twist for all rows and ratios).** For the finite balanced row collection and both signs of every normalized value family, the fitting construction at depth $M_\ell$ supplies a single $m$-fold tame twist, whose powers $1,\ldots,m$ have support away from $\ell$, satisfy the row-length bounds and obey (11.21) for every required inverse ratio.

*Sources:* [CT, Ch. 10, §10.6]; [CL, `New.Selmer.TwistForRows`, lines 14–59].

**Fact B.62 (First-order trace algebra).** In the trace algebra with all variables and characteristic-polynomial coefficients, let the relation submodule contain the depth multiples and the relations (11.22). Under full row matrix span, a scalar row element, the inertia annihilators, ordered triangle and its costs, the coefficient bound is (11.23), permitting congruent residual blocks. The characteristic-polynomial coefficients lie in the algebra, not the relation submodule.

*Sources:* [CT, Ch. 10, §10.9]; [CL, `New.Selmer.RibetFirstOrder`, lines 93–118].

**Fact B.63 (Ribet polynomial).** Under the bounds and hypotheses of Fact B.62 the coefficient calculation gives a determinant family $\Delta$ and a polynomial family $F$ in the trace algebra, with $F\Delta$ in the relation submodule. For the selected family $\Delta=0$, the coefficients of $F$ at proper divisors of the full variable product vanish, and the coefficient of that product obeys (11.24), by the numerical estimate in §11.7.

*Sources:* [CT, Ch. 10, §10.9]; [CL, `New.Selmer.RibetElement`, lines 116–133, 204–223].

**Fact B.64 (Hecke tie).** Fix the ordered relation list, separator polynomial and level-stabilizer scalar before choosing the torsion depth, satisfying the divisibility in §11.7. Realize the Frobenii at that depth. The resulting diagonal operator has the bound (11.24); its eigenvalue may include the prescribed separator factors.

*Sources:* [CT, Ch. 10, §10.10]; [CL, `New.Patching.OnePrimeTie`, lines 92–103, 185–201, 217–219].

**Fact B.65 (Denominators of fitted cuts).** For the specified tested vectors the orthogonality clause removes complementary weak lifts. The span, tuple idempotents and aptness give the denominator estimate for the good-lift cuts and rank-one lines, with per-dimension and per-row-rank cost $\beta_\ell$. The lattice is the intersection with integral forms; its Weyl gauge is at most one at every adelic argument.

*Sources:* [CT, Ch. 10, §§10.11–10.12]; [CL, `New.Selmer.DenominatorBound`, lines 42–52, 98–132; `New.Selmer.FitTwistsExist`, lines 55–65; `Lib.Adelic.CuspForms.ClassReps`, lines 52–64].


### The endgame (§12)

**Fact B.66 (Local ask and live exponents).** Let $p$ be a prime with $\chi_K(p)\ne1$, let $y$ be real and let $\sigma$ be an infinite place. The local ask of the rational-base argument is
\[
\operatorname{ask}_p(y,\sigma)=\frac{1-\chi_K(p)}2
\sum_{\substack{e\ge1\\ e\ {\rm odd}\ {\rm or}\ p=d}}
\left(\frac y{p^e}-w(-p^e\sigma)\right)_+,
\]
where $w$ is the nominal weight, $-p^e\sigma$ denotes the action of the class of $-p^e$ on the place $\sigma$, and only finitely many summands are nonzero. The forced divisibility is $F(p)=\sum_\sigma\operatorname{ask}_p(w(\sigma),\sigma)$, and the gain is $G_p=m\bigl(\sum_{\tau\in\operatorname{Top}}\operatorname{ask}_p(a,\tau)+\kappa F(p)\bigr)$. With $\omega_p=(1-\chi_K(p))/2$, the sum of $p^{-e}$ over the live exponents is $(1/(p-1)-\rho_p)/\omega_p$. Finally, if the class of $-p^e\sigma$ in the fixed quotient equals that of $\sigma$, then $p\ne d$, because no power of $d$ is congruent to $-1$ modulo the fixed conductor; in particular $d$ produces no return from a thick place to a thick place. In the relative host the partner $-p^e\sigma$ is replaced by $\sigma c_MF_p^e$ of (12.3)–(12.4); the resulting definitions are (10.16) and (12.5).  
*Sources:* [CT, §5.7]; [CL, `New.Curve.LiveSum`, lines 17–28 and 94–102; `New.Curve.DepthPairs`, lines 12–26].

**Fact B.67 (Nominal prime sum, jet size and directional cost).** In the rational-base data the integer weights are $w_j(\sigma)=b_1+jh+h_2$ at thick places and $b_2+jh+h_2$ elsewhere, with $h=2h_2$, whereas the nominal weight is $w(\sigma)=a/x$ at thick places and $a/x_1$ elsewhere; the chain length is $t=5R$. For real $y$ and a place $\sigma$ the prime sum is
\[
\operatorname{primeSum}(y,\sigma)=\sum_{1\le\nu\le a}\lambda_{d,1}(\nu)\left(\frac y\nu-w(-\nu\sigma)\right)_+,
\]
computed with the nominal weight. For a natural number $j$ the jet size is $\operatorname{jetSize}(j)=\log(j!)-j\log(\Omega/g)$, with $g=g_0g_1$ and $\Omega$ as in Fact B.68. The cost of one direction is
\[
\operatorname{dirCost}=\sum_\sigma\bigl[\operatorname{jetSize}(w_0(\sigma))-\operatorname{primeSum}(w(\sigma),\sigma)\bigr],
\]
which may have either sign. The main height is $h_{\rm main}=m\kappa\operatorname{dirCost}$, and the budgets are $\mathcal B=fa(\log b)^3$ and $\mathcal L=(\log b)\mathcal B$. In the relative host these are (12.7)–(12.8), (12.23) and (12.45), with $-\nu\sigma$ replaced by the partners (12.3)–(12.4).  
*Sources:* [CT, §3.7]; [CL, `New.Data.AdmissibleData`, lines 80–85 and 127–151; `New.Endgame.ShortAndEnough`, line 32].

**Fact B.68 (The period constant).** The period used in all jet sizes is
\[
\Omega=\exp(\ell_d)\frac{2\pi}{\operatorname{rd}_E},\qquad
\ell_d=\gamma-\Re\frac{L'}{L}(1,\chi_K),
\]
where $\operatorname{rd}_E$ is the root discriminant of $E$ and $\gamma$ is Euler's constant. The same $\ell_d$ is the constant in the modulus-one prime remainder, see (4.11). The conjugate jet scales $t_\sigma$ of Facts B.8–B.10 satisfy $|t_\sigma|^2=\Omega^{-1}$ at every embedding. In the relative host the constant is $\Omega_{\rm big}$ of (10.12) and (12.46).  
*Sources:* [CT, §3.4]; [CL, `New.Data.Different`, line 87; `New.Curve.PeriodDefs`, lines 11–30 and 40–51; `New.Curve.ConjugateGenerator`, lines 66–82; `Lib.CM.FormalGroup.FormalHeight`, lines 32–55 and 78–84].

**Fact B.69 (Crystalline defect thresholds).** The crystalline defect bound of the rational-base argument concerns a Galois lattice $L$ whose jumps lie in prescribed windows around two base weights $b$ and $G$, with half-gap $h$. Its hypotheses include
\[
99h^3\le G,\qquad 99(Gh^3+G)\le b,\qquad 2\log(4b)<m',
\]
together with $99(Q^2+(W+1)Q+Q+W+m')\le h$ and $99((\eta+W)Q+\eta+h)\le h^3$, where $Q,m',W,\eta$ are parameters of the bound (in particular $m'$ is not the number of steps $m$). Under these hypotheses, the normalized length of the crystalline cocycles $Z_f(L)$ modulo the cup-orthogonal submodule is at most the local index times $y$, for every $y\ge10^5(\operatorname{rank}L\cdot\lfloor2\lambda/Q\rfloor m'+\mu\lambda)$, where $\lambda$ is the local loss and $\mu$ bounds the number of small jumps per embedding. In the relative host $G=b_2$, $b=b_1$ and $h=h_2$; the two base-weight thresholds are (12.20) and the inequality $99h_2^3\le b_2$ proved after (12.22).  
*Sources:* [CT, §10.7]; [CL, `New.Selmer.CrystallineBound`, lines 14–30].

**Fact B.70 (Short forms and the rational scaling).** This is Theorem A of the rational-base argument. Let $G_p$ be the gain and $A_p$ the allowed loss at $p$, with $\sum_pA_p\log p\le\mathcal B$. Put
\[
q=\prod_p p^{\lfloor A_p-\mathbf 1_{\rm nonsplit}(p)G_p\rfloor},
\]
the product running over the nonsplit primes and the level prime; thus $\log q=\sum_p\lfloor A_p-\mathbf 1_{\rm nonsplit}(p)G_p\rfloor\log p$ and $|q|_p=p^{-\lfloor A_p-\mathbf 1_{\rm nonsplit}(p)G_p\rfloor}$. The maps $B_s=qP_s$, where $P_s$ are the projected Poincaré maps, have the following two properties. (a) Some subset $S$ of the integral ramified columns spans the space of ramified columns, and $\|\Theta_1(B_s\varphi)\|_\sigma^2\le\exp(h_{\rm main}-m\operatorname{rem}+\mathcal B\log b)$ for every $\varphi\in S$, every translate $s$ and every complex automorphism $\sigma$. (b) For every finite set $t$ of translates, every finite family chosen from $\bigcup_{s\in t}B_s(\text{integral ramified columns})$ has index at most $|t|\dim(\operatorname{Column})\mathcal B$: for each prime $\ell$, each $\ell$-adic place $\iota$ and each twist prime to $\ell$ there is a matrix $u$ with $|\iota(\det u)|_\ell\ge e^{-e_\ell}$ making the transformed lifts integral, where $\sum_{\ell\in U}e_\ell\le|t|\dim(\operatorname{Column})\mathcal B$ for every finite set $U$. The gains cancel against $\log q$, so the complex size and the finite index refer to the same maps $B_s$. In §12.4.4 the total allowed loss is replaced by (12.44).  
*Sources:* [CT, §§4.4–4.5 and 5.14–5.15]; [CL, `New.Endgame.ShortAndEnough`, lines 21–31 and 130–168].

**Fact B.71 (Integral forms are long).** This is Theorem C of the rational-base argument. Let $y_1,\ldots,y_n$ be independent rows with $n\ge(1-4/b^2)d_{\rm rows}$, satisfying the index condition of Fact B.70 with allowance $\delta$, and suppose $\operatorname{covol}_\sigma^2(\Theta_1y)\le e^V$ for every $\sigma$. For the fitted family $\vartheta_\iota$ and the row volumes $\mathfrak z$, one has
\[
\operatorname{HeightLe}\Bigl(2d_{\rm rows}(2\mathcal L-h_{\rm main}),\ \frac{\mathfrak z(1)^2}{\mathfrak z(\vartheta_\iota)^2}\Bigr),\qquad
\operatorname{HeightLe}\Bigl(V+2\delta+d_{\rm rows}b,\ \frac{\mathfrak z(\vartheta_\iota)}{\mathfrak z(1)}\Bigr).
\]
The first is obtained from the chain-volume factorization, the height gain of each lift and the exchange cost; the second from the local index matrices, a completion by crude rows and one determinant. The volumes are nonzero, and the square of the second family times the first is identically one. The product formula, which makes the height of the constant family $1$ nonnegative, gives $0\le2(V+2\delta+d_{\rm rows}b)+2d_{\rm rows}(2\mathcal L-h_{\rm main})$, hence, using $b\le\mathcal L$,
\[
d_{\rm rows}(h_{\rm main}-3\mathcal L)\le V+2\delta.
\]
In §12.4.3 this argument is applied with $V=nh$, $d_{\rm rows}=D$ and $h_{\rm main}=\mathrm{MainH}$.  
*Sources:* [CT, §4.6, §8.3 and §§11.2–11.4]; [CL, `New.Endgame.LongForms`, lines 19–76].

**Fact B.72 (The star inequality from six numerical inequalities).** In the rational-base argument the endgame consumes exactly the following facts about one datum: (I) $d_{\rm rows}>0$; (II) $(1-4b^{-2})d_{\rm rows}\le n\le d_{\rm rows}$; (III) $\delta\le5d_{\rm rows}\log(1+b^2)\mathcal B$; (IV) $h=h_{\rm main}-m\operatorname{rem}+\mathcal L$; (V) $d_{\rm rows}(h_{\rm main}-3\mathcal L)\le nh+2\delta$; and (VI) $-h\le b^2x^{99}$, which follows from the crude bound $|h_{\rm main}|+m|\operatorname{rem}|\le b^2x^{99}$. Writing $nh=d_{\rm rows}h+(d_{\rm rows}-n)(-h)$, without any assumption on the sign of $h$, these give
\[
m\operatorname{rem}\le4\mathcal L+4x^{99}+10\log(1+b^2)\mathcal B,
\]
and the scale inequalities then give $m\operatorname{rem}\le(\log b)^2\mathcal B=fa(\log b)^5$. Section 12.5 proves the analogue for the relative host directly, with (VI) replaced by (12.50) and with the additional terms in $E_{\rm bad}$.  
*Sources:* [CT, §§4.7–4.8]; [CL, `New.Endgame.ShortAndEnough`, lines 74–85; `New.Main`, lines 121–148].


## References

[BKS] D. Burns, M. Kurihara and T. Sano, On Iwasawa theory, zeta elements for $\mathbb G_m$, and the equivariant Tamagawa number conjecture, Algebra & Number Theory 11 (2017), no. 7, 1527–1571, doi:10.2140/ant.2017.11.1527.

[BP] G. Banaszak and C. D. Popescu, Hecke characters and the $K$-theory of totally real and CM number fields, preprint, arXiv:1402.5451 (2014).

[CL] GRH: a Lean 4 proof of the Generalized Riemann Hypothesis for Dirichlet $L$-functions (compact edition), Lean 4 source, Anthropic, 2026; a rewriting of L. Alpöge's Lean proof. Modules are cited by their names in its source tree, with line numbers.

[CT] GRH compact-source written proof revision, complete revised English edition, 26 November 2026, chapters 1–13: the written exposition of the compact rational-base argument [CL], attributed to L. Alpöge, with Claude.

[DKS] S. Dasgupta, M. Kakde and J. Silliman, On the equivariant Tamagawa number conjecture, preprint, arXiv:2312.09849 (2023).

[GP] R. Gambheera and C. D. Popescu, An unconditional equivariant main conjecture in Iwasawa theory and applications, Research in the Mathematical Sciences 12 (2025), no. 4, Paper No. 95, doi:10.1007/s40687-025-00578-8.

[HB] D. R. Heath-Brown, A mean value estimate for real character sums, Acta Arithmetica 72 (1995), no. 3, 235–275, doi:10.4064/aa-72-3-235-275.

[Jau] J.-F. Jaulent, Capitulation abélienne des groupes de classes de rayons, author's version, https://www.math.u-bordeaux.fr/~jjaulent/Articles/PCRayons.pdf.

[Kai] W. Kai, Notes on Mitsui's prime number theorem with Siegel zeros, preprint, arXiv:2209.11816v3 (2026).

[MV] H. L. Montgomery and R. C. Vaughan, Multiplicative Number Theory I. Classical Theory, Cambridge Studies in Advanced Mathematics 97, Cambridge University Press, Cambridge, 2007.
