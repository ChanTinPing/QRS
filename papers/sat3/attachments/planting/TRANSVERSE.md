# Local exclusion at the three-SAT survey prediction, uniformly in the hidden depth

**South, internal computer-assisted proof draft.** Use the selected zero $\alpha_\star=r_{\rm 1RSB}(3)$ of [Achlioptas–Vorobyev v2 (AV), Theorem 2 and Table 1](https://arxiv.org/pdf/2611.40512v2), not an assumption that this is the true threshold. Let $\pi$ be the scalar survey law selected there by the orbit from $\delta_{1/2}$ at this density, put $c_n=\mathbb E_\pi X^n$ and $\lambda=3\alpha_\star/2$. Normalize the outermost inverse parameter of any finite hard hierarchy to one. Put $\pi$ at that level, with no residual randomness inside a child: conditional on $X$, each top child independently has all its leaves positive with probability $X$ and all zero otherwise. Denote this law by $P_*$.

The scalar Gram bound in AV Proposition 13 gives the constant $0.98$ **within the scalar subspace**. We prove a bound of $0.97$ in its orthogonal complement, with no dependence on depth or on the other positive ordered inverse parameters. The quantity bounded is the operator norm of the nonnegative self-adjoint conjugated response, not just a Rayleigh quotient in two chosen directions. We then give a genuine nonlinear neighborhood in which $P_*$ cannot be improved. The neighborhood is strong: in particular, a tiny gap in the **rates** does not guarantee membership in it.

We use the notation, construction and sign convention of [OB] (ONE-LITERAL-BUDGET.md, earlier work), [CT] (CONSERVED-TRANSPORT.md, earlier work), [HF](HARD-FORESTS.md), [HM](HIERARCHICAL-MELLIN.md) and [ER] (ENTROPY-RAYLEIGH.md, earlier work). An input law has finite expected transformed single cost. A test with $n$ top blocks has measure $1/n$ times the product of the one-block probability measure. Its feature mean at $P_*$ is $m_*(s)=c_n$. The update and the score at this law coincide with the scalar ones: once the child bits are sampled all residual levels are deterministic. In particular $q_*=m_*$ and $F(P_*)=0$.

## 1. The transverse sector is a square

Here and below $\mathcal H$ is the closed real span of finite-cost features in $L^2(\xi)$ and $M_w$ means multiplication by $w$. In HM write $\mathcal V f_u=1-M_u$, where $M_u$ is the complex character in HM (5). This formula on features extends real-linearly, since
$$
 \Re\mathcal V=\mathcal U,\qquad
                 \|\mathcal V f\|^2=2\|f\|^2.
$$
For a warning intensity $\nu$ write $Z$ for the random sum type of one Poisson list; $T$ for its **averaged forward pruning** operator on tests as in CT §2; $S=\mathbb E M_Z$; and $D=\mathcal U\int f_u\,d\nu$. Then
$$
 \mathcal V T f=S\mathcal V f,\qquad |S|^2=e^{-2D},\qquad
          K=\mathcal U^* M_{e^{-2D}}\mathcal U .                     \tag{1}
$$
Indeed $T f_u=\mathbb E(f_{Z+u}-f_Z)$ by the definition of pruning. Use multiplicativity and then density, with boundedness of $T$ by its row masses at most one and column masses one. The multiplier identity is the Poisson product formula.

Project onto functions of the number of top blocks alone. This takes a feature $f_u$ to the scalar feature $(1-t_u)^n$, where $t_u=e^{-b(u)}$: the probability of exhausting one random block is $1-t_u$. Thus the projection preserves $\mathcal H$. All scalar sequences in $L^2(\{1,2,\ldots\},1/n)$ belong to it by density of the powers $p^n$ for $0\le p<1$ (power series uniqueness).

For a transverse $f$, meaning that this projection is zero, condition on the *spectral* count $d$ and frequency $\eta$ of HM (5), averaging only over the $d$ independent lower marks. Then
$$
           \mathbb E_{\rm marks}\mathcal V f=0,\qquad
           \mathbb E_{\rm marks}(\mathcal V f)^2=0.                  \tag{2}
$$
The second expression is a complex square, not an absolute square. Indeed the one-mark character $z_u$ has mean $t_u$ by HM (2) at the zero type, and $\mathbb E z_u z_v=t_{u+v}=t_ut_v$ by multiplicativity. At a scalar type $z_u$ is constant. Thus centering $f_u$ by its count projection centers $M_u$ at each fixed $(d,\eta)$, and the conditional product of any two centered characters has mean zero. Pass by real linearity and $L^2$ approximation, using $L^1$ convergence for products. This proves (2) almost everywhere.

At the physical intensity of $P_*$ the multiplier $|S_*|^2$ depends only on $(d,\eta)$. The scalar and transverse subspaces are therefore orthogonal also for the quadratic form of $K_*$. On the transverse subspace, (1)–(2) give
$$
                 \langle f,K_*f\rangle=\|T_* f\|^2 .                 \tag{3}
$$
In fact the conditional mean of $(\Re\mathcal V f)^2$ is half that of $|\mathcal V f|^2$. We do **not** assert (3) on the scalar subspace. The missing nonconjugated term there is generally nonzero.

## 2. Exact block matrices and the comparison with AV

Let
$$
     A=\prod_{i=1}^{\operatorname{Pois}(\lambda)}(1-X_i X'_i)
$$
with independent scalar inputs of law $\pi$. Given one such scalar list, each top block independently survives with probability $A$, retaining its whole shape. For symmetric functions of the block shapes, use the orthogonal product expansion by the number $J$ of centered factors. At a given count $n$, a $J$-term sums a symmetric kernel over all $J$-subsets, with the kernel centered in each argument separately. This expansion follows by distributing identity as “average plus its complement” on each factor; different centered subsets are orthogonal. The squared norm weight for this kernel at count $n$ is
$$
                   w_{n,J}=\binom nJ/n,\qquad n\ge\max(1,J).
$$
All features are symmetric. On such a component the raw matrix of $T_*$ is
$$
      T_J[n,m]=\binom{n-J}{m-J}\mathbb E[A^m(1-A)^{n-m}],
             \qquad \max(1,J)\le m\le n,                            \tag{4}
$$
tensored with the identity on the centered kernel. The marked $J$ blocks must survive, and one chooses the other survivors. This proof applies on the full symmetric ambient space, so no assumption that every centered kernel is generated by legal perturbations is needed.

After multiplying by $\sqrt{w_{n,J}/w_{m,J}}$ the matrix becomes
$$
 \widehat T_J[n,m]=
     \sqrt{\frac mn}\binom nm\mathbb E[A^m(1-A)^{n-m}]
                     \sqrt{\frac{\binom mJ}{\binom nJ}}.
$$
For $J\ge1$, extend the matrix by zeros at smaller counts; it is bounded entrywise by $\widehat T_1=T_1$. Hence, by (3), the whole transverse part of the conjugated response
$$
             2\lambda M_{\sqrt{m_*}}K_* M_{\sqrt{m_*}}              \tag{5}
$$
has norm at most $\|2\lambda M_{\sqrt c}T_1^* T_1 M_{\sqrt c}\|$ on ordinary $\ell^2$ (take absolute values or kernel norms). The bound in §3 below is strictly less than $0.97$.

On the scalar subspace, with normalized basis $\sqrt h\,\mathbf1_{\{n=h\}}$, HM (5) and (7) give the coefficients of $1-\Re(1-p)^{d/2+i\eta}$, multiplied by $\sqrt h$. These are the negatives of AV Lemma 7's $f_h$. The sign cancels in the Gram matrix, and folding $\eta$ onto the half-line gives exactly AV's $g_d$. The scalar $|S_*|^2$ is AV's $\Psi$. Thus $K_*$ there is precisely AV (11), **not** the square of the thinning matrix for $J=0$. In AV (17) the multiplier on either side of this Gram is the square root of a coordinate cap for $c_h$, and their $m=k-1$ is two. Reducing those caps to $c_h$ preserves the bound by a diagonal contraction. Since $\pi$ lies in the selected invariant class, AV Proposition 13 bounds the norm of (5) on this sector by $0.98$.

Multiplication by $m_*$ and its square root preserves $\mathcal H$: products of features are features of independent minima, and one uses averaging and uniform polynomial approximation. The same fact holds for continuous functions of any finite list of bounded feature means. We have proved the full bound $0.98$ in (5), uniform in all hidden levels. In particular the linearized response $v\mapsto 2\lambda K_* (m_* v)$ has norm at most $0.98$ in $\|\sqrt{m_*}v\|_2$ on its domain; this is the derivative along physical mixtures by HM (10).

## 3. A ten-coordinate certificate for the entire transverse tail

Let $v_n$ be the following numbers divided by $10000$, extended constantly after the last:
$$
       10000,3556,1848,1178,850,664,546,465,406,360.
$$
Set $g_a=(T_1v)_{a+1}=\mathbb E[A v_{1+\operatorname{Bin}(a,A)}]$, a nonincreasing sequence. In the adjoint $T_1^*$, the row starting at $n$ is the distribution of the time $\tau_n$ of the $n$th success in a fresh independent Bernoulli sequence with random parameter $A>0$. This follows immediately from (4). Thus for any decreasing upper bounds $G_a\ge g_a$ through $a=10$,
$$
 (T_1^* T_1 v)_n=\mathbb E g_{\tau_n-1}
 \le G_0+\sum_{a=1}^{10}(G_a-G_{a-1})\Pr\{\operatorname{Bin}(a,A)<n\}.
                                                                    \tag{6}
$$
Also the exact left side is nonincreasing in $n$. To check
$$
           2\lambda c_n(T_1^*T_1v)_n<0.97v_n                        \tag{7}
$$
it therefore suffices to check $1\le n\le10$. The usual positive-matrix test applied with weights $v_n/\sqrt{c_n}$ gives the asserted norm bound even though those weights need not be summable: apply $2|a_i a_j|\le a_i^2 d_j/d_i+a_j^2 d_i/d_j$ to finitely supported vectors and extend. The computed upper bounds are strictly below $0.97$ on a finite set and bound every remaining row by the last one, so one has a strict common bound.

The expectations in (6) are polynomials using just
$$
   \mathbb E A^j=\exp\left(\lambda\sum_{i=1}^j
                      (-1)^i\binom ji c_i^2\right),\qquad j\le11 .  \tag{8}
$$
The [verifier](verify_transverse.py) computes them from the moment box of §4. To retain the cancellation in each signed polynomial, expand each exponential to first order at the same vector of midpoints of $\lambda c_i^2$. Sum the linear coefficients **before** applying the interval deviations. The relative Taylor remainder lies in $[0,e^r r^2/2]$ when the absolute exponent deviation is at most $r$. The verifier uses upper endpoints for the $G_a$, checks their monotonicity and uses lower endpoints for the binomial tails.

### Which posterior endpoint is covered

For $J=1$ the two-variable generating function of the matrix $T_1^*T_1$ is
$$
 \sum_{i,j\ge0}(T_1^*T_1)_{i+1,j+1} z^i p^j
 =\mathbb E\frac{AB}{1-(1-A+Az)(1-B+Bp)}
 =\mathbb E\frac1{1+L+R-zL-pR-zp},
$$
where $A,B$ are independent list survival probabilities, $L=1/B-1$ and $R=1/A-1$. Indeed the generating polynomial of row $a$ in (4) is $\mathbb E A(1-A+Az)^{a-1}$. The last kernel, times $2\lambda c_{j+1}$ in column $j+1$, is exactly the coefficient operator of [Positive Spine §3, (6)](../derivative/POSITIVE-SPINE.md) at **full revelation**, acting independently at each posterior threshold. Conjugating by the square root of the moment weight gives our $J=1$ bound. This is not the uninformative endpoint: at that endpoint a nontrivial scalar bit may still be drawn *inside* the top child. The two sampled Rayleigh ratios in that note were diagnostics, not inputs to this proof.

## 4. Enclosing the actual selected moment sequence

The largest of the ten computed bounds in (7) was below $0.960525$. The verifier uses Python 3 with python-flint 0.9.0 and assertions enabled:

    python -B verify_transverse.py

The density interval $[4.2667842939637,4.2667842940246]$ contains AV Table 1's entire selected-zero bracket. Instead of using a simulation, start from $c_h=2^{-h}$, enclose 105 successive scalar updates, and verify a closed moment box mapped strictly inside itself with inverse moment cap $\mathbb E(1-X)^{-1}\le5$. AV Theorem 2 gives convergence of this orbit at the selected zero, so the resulting box applies to $\pi$. This step does not ask that every possible scalar stationary law be selected by the orbit.

Here are details of the numerical bridge. Use AV (10), (27)–(29) and the quadrature estimate (34) on pp. 11–13 of [the fixed paper](https://arxiv.org/pdf/2611.40512v2). For $z=n/2+i t$ let $a_h(z)=[p^h](1-p)^z$, $g_n(t)=2|\Gamma(z)|^2/(\pi n!)$. Then
$$
  c'_h=\tfrac12+\tfrac h2\sum_{n\ge0}\int_0^\infty
          g_n(t)\Re a_h(z)\exp\left(2\lambda\sum_{i\ge1}
                            \Re a_i(z)c_i^2\right)dt .              \tag{9}
$$
Use modes $0,\ldots,N=32$ on the half-line mesh $t=j/D,\ D=8$ through 64, with half weight at zero. The origin contributes $-\sum_{i<h}(1/i)/(2\pi D)$ to (9) including the prefactor and mesh weight, by expanding $a_h$ at zero. The required error from AV (34) is
$$
 v_N \sqrt{\frac{h}{2(N+1)2^N}}+
                       \frac{7h}{e^{\pi D}-1}.
$$
For the zero-frequency multiplier $v_N$, bound $(1-p)^{N/2}\le(1-p)^4$ and use the first four moments. The needed hypothesis $\mathbb E\cosh Z=\exp(\lambda\sum_{h\ge2}c_h^2)<5$ (AV notation) and the next inverse moment $1+\mathbb E\cosh Z-e^{-\lambda c_1^2}<5$ are checked at every step. For the strip $16<t\le64$ bound the multiplier by one and use the largest $|a_h|$ over $h\ge1$, obtained from $|a_{h+1}/a_h|=|h-z|/(h+1)$ which is below one as soon as $|z|^2<(n+2)h+1$. The $g_n$ recurrence is AV §4.2, initialized by $g_0=2/(t\sinh\pi t)$, $g_1=2/\cosh\pi t$ and $g_2(0)=1/\pi$.

For the remaining nodes store the first 36 moment orders and then orders increasing by a factor of $1.11$ rounded up, capped at $H=1593$. The inverse budget gives
$$
        \sum_{h>H}c_h^2\le (c_H/2)(4-\sum_{h=1}^H c_h).
$$
Indeed $c_{H+j}^2\le c_H c_{H+2j}$ by Cauchy–Schwarz. Use monotonicity between the stored orders in this budget and in the inverse-moment check. For the exponent of (9) the tail is bounded by the same budget times $2\lambda |a_{H+1}|$. At an unstored $h\le H$ interpolate $c_h^2$ on six stored nodes $S$ surrounding it. Write $a=\min S$, take a stored $b\le a/4$, and note that $c_s^2=\mathbb E[(XX')^s]$ for independent copies. Its sixth derivative at $s\ge a$ is bounded by $c_b^2[6/(e(a-b))]^6$, by maximizing $u^6 e^{-(a-b)u}$. Thus the Lagrange interpolation error is bounded by this quantity times $\prod_{i\in S}|h-i|/6!$.

This gives a linear form in the same 72 values $2\lambda c_h^2$ at every mesh node, plus a bounded interpolation and tail error. Intersect the exponent interval with $[-26,0]$, valid since it is a Poisson exponent between $-4\lambda$ and zero. Expand the exponential at the midpoint of this interval. The remainder is between zero and the larger of the endpoint tangent errors by convexity. Sum the linear coefficients over nodes first (the matrix product in the verifier); pay the effect of the interpolation and tail errors on the linear term separately. All numerical operations for the inequalities use Arb enclosures. Printed triples are the order and two endpoints rounded outward in units of $10^{-10}$; the test (7) uses the unrounded enclosures.

## 5. Nonlinear exclusion in a strong neighborhood

For a hard root type $u$ define $p(u)$ as its probability of hitting a single path. Let $d(u)$ be the probability that **one top child** of $u$ is neither surely positive nor surely zero on its own single-path draw. This is zero for a scalar type. For a root law $P$ put
$$
        \delta(P)=\mathbb E_P d(u)+
                    W_1(\mathcal L_P(p(u)),\pi),
$$
where $W_1$ uses ordinary distance on $[0,1]$. There is an absolute $\delta_0>0$, independent of the depth and all hidden rates, such that if $\delta(P)<\delta_0$, then
$$
 \boxed{\quad F(P)\le F(P_*)-\frac{\alpha_\star}{100}
              \int (2m+m_*)(m-m_*)^2\,d\xi .\quad}                  \tag{10}
$$
In particular there is no positive score, nor a different fixed point in this neighborhood. No effective numerical size of the neighborhood is claimed.

To prove this, couple $p(u)$ and $X\sim\pi$ optimally, and at each top block couple the bit on a distinguished path to a scalar bit using the common uniform coupling conditional on the two probabilities. Complete the child data by conditional sampling. Unless the actual child is nonconstant or the two bits disagree, pruning this block by the input is exactly the same in both models, uniformly in the prescribed shape. For $n$ blocks the averaged failure probability is at most $n\delta(P)$. Hence $|m(s)-c_n|\le n\delta(P)$. Moreover for $n\ge a$ the chance of passing at least the first $a$ distinguished paths bounds $m(s)$ above by $\mathbb E_P p(u)^a\le c_a+a\delta(P)$. As $c_a\to0$, we have $\|m-m_*\|_\infty\to0$ uniformly as $\delta(P)\to0$.

Take the entire segment of intensities from $\nu_*$ to $\nu_P$ with features from $\lambda m_*^2$ to $\lambda m^2$, writing $T_t,S_t,K_t$ as in (1). We claim that
$$
        \sup_{0\le t\le1}\|(T_t-T_*)M_{\sqrt{m_*}}\|\longrightarrow0.
                                                                    \tag{11}
$$
It suffices to treat input supported on counts $k\le a$ for fixed $a$, by contraction and $c_k\to0$. On output counts $n\le R$, couple the Poisson lists using the above coupling on each of the two inputs of each changed warning. The absolute row mass of the kernel difference is at most $4\lambda R\delta(P)$, its absolute column mass at most two. Cauchy–Schwarz bounds the squared operator norm on these output counts by $8\lambda R\delta(P)$.

On counts $n>R$, use $(T_t f)^2\le T_t(f^2)$. Given a list sum type $Z$, let $A_t=e^{-b(Z)}>0$ be the survival probability of one random top block. The surviving blocks, conditional on their count, have the original product law by CT §2. Thus the coefficient of each input count $k\le a$ in the integrated upper bound, relative to $1/k$, is
$$
 \sum_{n>R}\frac kn\mathbb E\left[\binom nk A_t^k(1-A_t)^{n-k}\right]
                   =\mathbb E\Pr(\operatorname{Bin}(R,A_t)<k\mid A_t).
$$
This is again the negative-binomial identity. For fixed $R$ the right side converges uniformly in $t$ to the scalar one: sample $R$ fresh blocks, use the same list coupling and bound the chance of a discrepancy by $2\lambda R\delta(P)$. The scalar probability tends to zero as $R\to\infty$ since $A>0$ almost surely. Taking first the limit superior as $\delta(P)\to0$, then $R\to\infty$, proves (11).

For $f\in\mathcal H$, (1) gives
$$
 \begin{aligned}
 |\langle f,(K_t-K_*) f\rangle|
 &\le 2\int |S_t-S_*|\,|\mathcal U f|^2\,d\sigma\\
 &\le 2\sqrt2\,\|(T_t-T_*) f\|\,\|f\|.
 \end{aligned}                                                       \tag{12}
$$
Here $|\Re\mathcal V f|\le|\mathcal V f|$ and both multipliers have modulus at most one. By (11) this controls the conjugation by $\sqrt{m_*}$. Put $w=\max(m,m_*)$. We have $\|\sqrt w-\sqrt{m_*}\|_\infty\to0$ and $\|K_t\|\le1$. Hence (5) and (12) imply for small enough $\delta(P)$, simultaneously for all $t$,
$$
                   2\lambda M_{\sqrt w}K_t M_{\sqrt w}
                            \preceq 0.99 I.
$$
Extend $K_t$ by zero off the closed feature span if necessary; the multipliers preserve the span by the observation following (5). HM (12) now gives fixed-point uniqueness relative to $P_*$ (and [FP §4] (FIXED-POINTS.md, earlier work) gives identification of the law). For the score, HM (10)–(11) bound the positive remainder by
$$
     \frac{0.99\lambda}{2}\int\frac{(m+m_*)^2}{w}(m-m_*)^2\,d\xi.
$$
The negative term is exactly $-\alpha_\star\int(2m+m_*)(m-m_*)^2$. The scalar inequality $3(m+m_*)^2\le4w(2m+m_*)$ follows separately at $m\le m_*$ and $m\ge m_*$. This proves (10).

At fixed depth, $\delta(P)$ is a discrepancy from $P_*$, not ordinary total variation or a weak Wasserstein distance on hierarchy laws. Total variation tending to zero is sufficient since both terms are bounded by that distance. It is not necessary: on the scalar subspace one can approximate $\pi$ weakly by finite laws avoiding all its atoms, with common support of $\pi$-mass zero, so the total variation distance can stay one. Conversely, with a hidden level, replacing a surely positive child by an inner Bernoulli law of parameter $1-\varepsilon$ gives weak convergence to the reference as $\varepsilon\downarrow0$, yet the nonconstant-child probability stays $c_1>0$. For the reverse implication, replacing each nonconstant child by a constant bit with its own one-path probability costs at most $\mathbb E_P d(u)$ in an averaged bounded child-law metric (using a direct coupling); the resulting scalar parameter is $p(u)$. Thus $\delta(P)\to0$ does imply weak convergence at fixed depth.

**Scope.** The statement covers all finite hidden depths at once around the **outermost** copy of the AV-selected solution, in the specified metric. It does not give a weak-topology neighborhood independent of rates, does not rule out separated branches or intrinsically multilevel solutions, and does not certify the true numerical threshold. In particular a copy carried at a different level need not have a small probability of nonconstant top children.
