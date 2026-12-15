# Which spectral blocks can escape damping in a one-cut posterior?

**3-SAT sign III.** This makes the one-sided energy of [I](ONE-SIDED.md) spectral without an implicit hierarchy limit. The two spectral coordinates correspond to (i) posterior survival and (ii) prior survival. At the selected scalar point, only the joint lowest discrete mode can have curvature multiplier above $.267$; for a non-full stationary channel with nonnegative score, both discrete modal tails are strictly subcritical in the sense of §3. The proof of the high posterior-mode estimate uses a new restriction on the atom at **zero**, not just the hard-one bound of [II](STATIONARY-GAP.md). This is not a sign determination, a practical finite-dimensional reduction, or a threshold result.

## 1. Direct two-variable transform

Take a survival report $0\le A\le1$ with prior $a>0$, $E[A\mid a]=a$. Initially work pointwise in $A,a$, and define a vector and a complex character difference
$$
 v(A,a)_{s,t}=\big[(1-A)-(1-A)^s\big](1-a)^t,\quad
 C(A,a)=a^{(k-1)/2+i\eta}\left(A^{(j+1)/2+i\xi}-A\right).
$$
Here $s\ge2,\ t\ge0$, and the lattice norm is the one in I, of mass $1/[s(s-1)]$ per site. Spectrally $j,k\ge0$, $\xi,\eta\in\mathbb R$. Use the product measure
$$
 d\omega=\frac{|\Gamma((j-1)/2+i\xi)|^2}{2\pi j!}d\xi\,
          \frac{|\Gamma((k+1)/2+i\eta)|^2}{2\pi k!}d\eta,           \tag{1}
$$
summed over $j,k$. Positive-real-part powers of zero vanish. The pole at $j=1,\xi=0$ is paired with a vanishing difference.

For independent arguments the **conjugated** complex Gram of $C$ is exactly the lattice Gram of $v$. The **unconjugated** integral vanishes, even at fixed outer $k,\eta$. Thus $v\mapsto C$ is an isometry on the real span, as is $v\mapsto\sqrt2\Re C$.

Here are details including the subtractions. For $x,y>0$ put $W=x+y-xy$. On the outer factor the $k$th conjugated integral in $\eta$ gives $(ab)^k/(a+b)^{k+1}$ for two priors $a,b$, summing to $1/(a+b-ab)$. On the inner factor we claim
$$
 \int C(x,1)\overline{C(y,1)}\,d\omega_{\rm in}
     =W\log W-(1-y)x\log x-(1-x)y\log y.                            \tag{2}
$$
This is exactly the sum over $s$ by $\sum_{s\ge2}z^s/[s(s-1)]=z+(1-z)\log(1-z)$.

For verification use the Parseval identities of [HM §§1–2](../planting/HIERARCHICAL-MELLIN.md). The unsubtracted conjugated integral at $j=0$ is
$(x+y)\log(x+y)-x\log x-y\log y$: apply Parseval to $1-e^{-xv}$ with weight $v^{-2}dv$ and integrate by parts. At $j=1$ use the regularized value $-xy\log\cosh(\log(x/y)/2)$, subtracting the constant $xy$ **inside** the integral and taking the symmetric real part. This subtraction cancels upon centering in both arguments. The sum at $j\ge2$ is
$$
 \sum_{j\ge2}\frac{(xy)^j}{j(j-1)(x+y)^{j-1}}
     =xy+W\log(W/(x+y)).
$$
Call the sum of the three expressions $D(x,y)$. Substitution gives
$D(x,y)-xD(1,y)-yD(x,1)+xyD(1,1)$ equal to (2). For the unconjugated integral the arguments enter as $xy,1$ instead, so it is $D(xy,1)-x D(y,1)-y D(x,1)+xy D(1,1)=0$, since $D(z,1)-zD(1,1)=-z\log z/2$. The centered products are absolutely integrable by the diagonal and Cauchy–Schwarz. Zero arguments give the zero vector directly.

Expectations can be taken on both sides of the isometry when $E\|v\|<\infty$; a sufficient condition is $E(1/a)<\infty$ by (2). This holds both for a pair and for its Poisson product under the inverse-moment input of I. At a pair $A=1-P_1P_2,\ a=1-X_1X_2$, its mean vector is $R=c^2-m^2$ as in II. Put
$$
 M=E[a^{(k-1)/2+i\eta}A^{(j+1)/2+i\xi}],\quad
 M_F=E[a^{(k+1)/2+i\eta}],\quad C=M-M_F.
$$
Here $M_F$ is for the full report, binary given the same prior. For the interpolated Poisson product the transformed vector of $r_u$ in II is exactly
$$
                 e^{\lambda(M_F-1)}(e^{\lambda u C}-1) .
$$
This follows by multiplication and the Poisson generating function, since for either report the second term in the character difference averages to the same $M_F$ per factor. Consequently
$$
 \begin{split}
 \|R\|^2 &=\int |C|^2\,d\omega=2\int(\Re C)^2\,d\omega,\\
 g(u)&=\int w_F |e^{\lambda u C}-1|^2\,d\omega\\
     &=\int w_F\left(e^{2\lambda u\Re C}-1-2\lambda u\Re C\right)\,d\omega,
 \qquad w_F=e^{2\lambda(\Re M_F-1)} .                               \tag{3}
 \end{split}
$$
To verify the second equality, at fixed outer indices the transforms of $r_u$ and the pair $R$ are each in the isotropic subspace of the inner transform (meaning their nonconjugated pairings vanish). Their powers of $C$ can also be dealt with directly: $C^h$ for $h\ge1$ is a finite linear combination with outer coefficients of transforms of independent product survivals, by expanding the difference and subtracting the survival at each product. Thus $\int C^h\,d\omega_{\rm in}=0$ for $h\ge2$ by pairing $C$ and $C^{h-1}$. Since $|C|\le2$ and $C\in L^2$, the exponential remainder can be integrated termwise. In particular
$$
 \frac{g''(u)}{2\lambda^2}=\int 2(\Re C)^2
       \underbrace{e^{-2\lambda(1-\Re((1-u)M_F+uM))}}_{w_u}\,d\omega. \tag{4}
$$
This is an explicit version of II's curvature, valid without posterior stationarity.

## 2. All but the central block

Write $\mu=EX$, $c_i=E X^i$. Since $E[A\mid a]=a$, Jensen at $j=0$ and $A^{(j+1)/2}\le A$ at $j\ge1$ give
$$
             |M|\le E a^{(k+\min(j,1))/2},\qquad
             |M_F|\le E a^{(k+1)/2}.
$$
Thus $0<w_u\le1$, and at the selected scalar parameters,
$$
 w_u<.267\quad(j+k\ge1),\qquad w_u<.095\quad(k\ge2\text{ or }j,k\ge1). \tag{5}
$$
Indeed $1-E\sqrt a\ge\mu^2/2+c_2^2/8+c_3^2/16>.1032$, $1-Ea=\mu^2$, and use II's boxes. Both inequalities hold for the entire segment. At the null cut $P=X$, $M=1$ at $j=k=0,\ \eta+\xi=0$, so a global bound below one is not obtained by this argument.

## 3. A second atom gap controls the remaining high modes

Suppose now the channel is stationary, not full, and $\Phi\ge F_0$. Define
$$
     h=\Pr(P=1),\qquad q=\Pr(P>0).
$$
By II, $h<\mu-.067$. We claim
$$
 q-\mu\ge(1-\mu-h)\left[1-e^{-\lambda(q^2-\mu^2)}\right],
 \qquad q-\mu>.075.                                                \tag{6}
$$
In particular more than $.142$ of the posterior law is strictly between the endpoints. This is not a claim that this mass stays a stated distance away from both endpoints.

Use two independent lists, with products $A,B$ and priors $a,b$ now denoting the **whole** lists, $w=a+b-ab$. Given all the priors, let $C_0$ be the probability that the positive list has no pair of strictly positive posteriors, and let $D_1$ be the probability that the negative list has no pair with both posteriors equal to one. Thus
$$
 C_0=\prod_+(1-\sigma(X_i)\sigma(X_j)),\quad
 D_1=\prod_-(1-\tau(X_i)\tau(X_j)),\quad
 \sigma(x)=\Pr(P>0\mid X=x),\quad \tau(x)=\Pr(P=1\mid X=x).
$$
Use the output $(1-A)B/(A+B-AB)$ and its WS tilt. A forced opposite hit $B=0$ has tilted probability $h$ by sign symmetry and implies output zero. Otherwise the output is zero exactly when $A=1$, which makes the tilt $1/w$. Hence
$$
            1-q-h=E[C_0D_1/w],\qquad 1-\mu-h=E[aD_1/w].
$$
The second equality follows since the tilted output complement has numerator $A$, and on $B=0$ the tilt has numerator $A$ as well. Replace in $C_0$ each hit probability by $X_iX_j+u(\sigma(X_i)\sigma(X_j)-X_iX_j)$. Call the resulting expectation $H(u)$. Differentiating the product and marking a positive pair, the other factors retain the old law and inserting that pair only decreases the denominator $w$. Thus $-H'(u)\ge\lambda(q^2-\mu^2)H(u)$; the differentiation is dominated by the pair count times $1/w$ with finite expectation since $w\ge b$. This proves the first part of (6). Since $q>\mu$ and $1-\mu-h> .2085$, the second follows by strict concavity of the right-hand side as a function of $q-\mu$ on $[0,.075]$ and direct substitution at $.075$. For this concavity use $2\lambda\mu^2>1$.

Return to pair notation. At any $k$,
$$
 \begin{split}
 \limsup_{j\to\infty}\sup_{\xi,\eta}|M|
 &\le E[a^{-1/2}\mathbf1_{\{A=1\}}]\\
 &\le E\sqrt a-E[A-\mathbf1_{\{A=1\}}]
       = E\sqrt a-(q^2-\mu^2).
 \end{split}
$$
This bound is uniform over $k$, by dropping $a^{k/2}$. Hence at this stationary channel $\limsup_{j\to\infty}\sup_{k,\xi,\eta} w_1<.111$ by (6) and $1-E\sqrt a>.1032$. The associated contribution of any sufficiently high posterior-mode tail to the conjugated quadratic response has norm strictly below one: the raw multiplier is eventually at most $.112$, the isometry in (4) compresses it, and multiplication on both sides by $\sqrt m$ with factor $2\lambda$ costs at most $2\lambda\mu<5.5$. Explicitly, this bounds the form $2\lambda\int_{\rm tail} w_1(\sqrt2\,\Re\,\mathcal V(\sqrt m f))^2d\omega$ wherever the transform $\mathcal V:v\mapsto C$ is defined (equivalently extend by zero on its orthogonal complement). It does **not** bound the sum of the tail and the remaining modes by one, nor identify the norm of a restriction to a subspace of original lattice coordinates. The starting index here can depend on the law; see the separate effective estimate below.

## 4. An explicit uniform bound, not a practical cutoff

For completeness one can make the last starting index independent of the channel if one accepts a weaker constant. We get
$$
           w_1<.164\qquad (j\ge10^{94001},\ \text{all } k,\xi,\eta).   \tag{7}
$$
The point here is controlling soft reports that can approach an atom, not keeping the cutoff small. The proof uses [the Hellinger estimate VII](../derivative/SOFT-NEAR-FULL.md), in particular $E[P(1-P)]>3.6\cdot10^{-10}$ and the underlying scalar input $E[1/(1-X)]\le5$.

**Finite hard-one test.** Set $S=10^{25}$. In fact $E P^S<\mu-.067$. Otherwise for all $2\le s\le S$ we have $d_{s,t}\le\mu-E P^S\le.067$ in II. Each such $s$ contributes at most $-9\cdot10^{-5} d_{s,0}^2/[s(s-1)]$ to II (4), by the same prefix sums through 36. Just $s=2$ already contributes less than $-5\cdot10^{-24}$. All $s>S$ together contribute at most $4/S$, since the verified $Q_n$ are below one, $H(Q_n,x)\le1$ for $x\in[0,1]$, and $\sum c_n\le4$. This contradicts nonnegative score.

**Smoothed recursion.** Define $q_d=E[1-(1-P)^d]$, and $x_d=q_d-\mu$. Take whole-list notation as in (6), $W=A+B-AB$. For any positive integers $r,t$ and $s\ge2$,
$$
 \left(\frac A W\right)^{s-1}\le
 (1-B)^t+[1-(1-B)^t]A^r+\frac{rt}{s-1}.
$$
Indeed with $z=A/W$ and $u=(1-A^r)(1-(1-B)^t)$, the excess over $1-u$ is at most $u z^{s-1}$, bounded using $u\le rt B(1-A)\le rt(1-z)$. Only $W>0$ contributes below. Multiply by $A/w$ and average. The first term gives $h_t=E[A(1-B)^t/w]$. For $t=10^{34}$ this satisfies
$$
 h_t\le E P^S+S E[1/w]/t <\mu-.067+.0001 .
$$
Indeed replace $(1-B)^t$ by $(1-B)^S(A/W)^{S-1}$, whose weighted expectation is $E P^S$ by stationarity. The excess is bounded using $A[1-(A/W)^{S-1}]\le S B$ and $B(1-B)^t\le1/t$. Also $E[1/w]\le E[1/a]=\exp(\lambda\sum c_i^2)\le e^{4\lambda\mu}<10^5$ with sum starting at $i=1$.

For the second term the conditional product of positive no-hit probabilities given the priors is now $E[A^{r+1}\mid\text{priors}]$. The same interpolation as in (6) bounds its weighted contribution by
$(1-\mu-h_t)\exp[-\lambda(E[1-(1-P_1P_2)^{r+1}]-\mu^2)]$:
on the negative side simply use the independent weight $E[1-(1-B)^t\mid\text{priors}]$. For $r=2d$ we have
$$
 E[1-(1-P_1P_2)^{r+1}]\ge 2\mu q_d-\mu^2.
$$
For fixed $x,y$ the probability of at least one successful pair among $2d-1$ independent pairs with marginal parameters $x,y$ is at least $x[1-(1-y)^d]+y[1-(1-x)^d]-xy$. Indeed use two independent sets of $d$ Bernoulli draws each, and pair the first draw on each side with every draw on the other. The right side is the union probability for this collection. Its failures are decreasing, so their intersection has probability at least the independent product by Harris' inequality. Averaging and increasing the pair count gives the claim.

Consequently for $s=10^{47}d$,
$$
                 x_s\ge .2084(1-e^{-2\lambda\mu x_d})-3\cdot10^{-13}.
$$
As $x_2>3.6\cdot10^{-10}$ and the $x_d$ are nondecreasing, the right side is at least $1.01 x_d$ while $x_d\le.045$, using concavity and the ratio at $.045$ (greater than $1.014$ before the error). Thus after 2000 steps $d=2\cdot10^{94000}$ has $x_d>.045$. When $j\ge10^{94001}$, $(j+1)/2\ge2d-1$. Repeating the pair inequality in the estimate of $|M|$ gives
$1-|M|\ge .1032+2\mu\cdot .045$, which proves (7). In particular $2\lambda\mu\cdot .164<.902$.

None of (5)–(7) discards the continuum frequencies within the remaining discrete modes, and the bound (7) is far too large an index for direct enumeration. The need for a comparison on the low modes survives.
