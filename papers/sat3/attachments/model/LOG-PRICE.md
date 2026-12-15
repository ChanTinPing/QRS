# A calibrated query has one logarithmic budget

An acceptance probability near zero can make the two sums used to
calculate information individually infinite. The remedy is to center
**each coordinate** at full disclosure, not to subtract two totals.
For a calibrated query the same prior budget controls the resulting
series and, with slot counts, every marked derivative.

This is an alternative to the inverse-moment domination in
[posterior Gram](../../../shared/posterior-gram.md) for stationarity,
not a change to the assumptions
used in the numerical sign certificates.

## 1. The price and its two decompositions

Write $u$ for the prior probability of rejection and $z$ for that
probability after seeing a report. Assume $0\le u<1$, $0\le z\le1$,
and $E[z\mid\mathcal F]=u$, where $\mathcal F$ contains the priors.
Put
$$
 L=\frac{1-z}{1-u},\qquad \ell(x)=x\log x,\quad \ell(0)=0,\qquad
 B=E[-\log(1-u)] .
$$
The likelihood tilt preserves the entire prior law:
$E[L\mid\mathcal F]=1$. In particular $L[-\log(1-u)]$ has
expectation $B$, even in the extended sense. Suppose $B<\infty$.
Pointwise,
$$
 -\frac{\ell(1-z)}{1-u}=L[-\log(1-u)]-\ell(L)\ge0 .
$$
The right side is bounded above by $L[-\log(1-u)]+1$ because
$\ell(L)\ge L-1$. Both terms are integrable. Write $J=E\ell(L)$,
$b_s=1/[s(s-1)]$ and sum over $s\ge2,\ t\ge0$. Then
$$
 \begin{aligned}
 B-J &=\sum_{s,t} b_s E[(z-z^s)u^t],\\
 J   &=\sum_{s,t} b_s \big(E[z^su^t]-E[u^{s+t}]\big).
 \end{aligned}                                                   \tag{1}
$$
Indeed $-\ell(1-z)=\sum_s b_s(z-z^s)$ including both endpoints,
so the first line follows by the geometric series and Tonelli.
Apply it also to the null report $z=u$. Subtract termwise using
calibration. Both series are nonnegative, the second by conditional
Jensen. More precisely their two summands at every index add to
$$
                 b_s E[u^{t+1}-u^{s+t}].                         \tag{2}
$$
The sum of (2) is $B$. For **any** set of omitted indices this
majorant gives the sharp uniform tail of either series among all
calibrated scalar reports with this prior: the null report attains
it in the first line and a binary report of conditional mean $u$ in
the second. No inverse prior moment is used. For example a uniform
$u$ on $[0,1]$ has $B=1$ but infinite mean reciprocal survival.

In a signed comparison one may therefore expand **centered**
coordinates and then factor the difference, even if neither
uncentered array is summable. For a SAT clause use $z=P_1P_2P_3$,
$u=X_1X_2X_3$ with independent calibrated input pairs $(X_i,P_i)$;
for ER use $z=P_1\cdot P_2$, $u=X_1\cdot X_2$. A difference of
channels with a common prior cancels the second term of the second
line of (1). Two such differences give exactly the scalar and tensor
Gram forms of [§1 there](../../../shared/posterior-gram.md#1-a-common-two-input-kernel).
The strictness argument by mixed moments is unchanged.

## 2. Marking a query

Here is the general regularity principle. Draw a prior environment,
including a finite random number $M$ of independent report slots.
Conditional on the environment, suppose that every choice of the two
endpoint channels in each slot gives a calibrated rejection probability
with the same $u$. Independently choose the second channel in each
slot with probability $h$. For a fixed choice of slots the conditional
expected entropy lies in $[0,-\log(1-u)]$. Differentiate the resulting
multiaffine polynomial along the diagonal: the $j$th derivative marks
$j$ ordered distinct slots and takes an alternating difference over
their $2^j$ choices. Thus for $j\ge1$,
$$
 \sup_{0\le h\le1}|J^{(j)}(h)|
 \ \le\ 2^{j-1} E[(M)_j\,(-\log(1-u))],                          \tag{3}
$$
where $(M)_j$ is a falling factorial. The displayed bound and $B$
finite justify the exchanges through order $j$ by domination, taking
only **right derivatives at zero and left derivatives at one**.
The same proof works coordinate by coordinate using (2) conditionally.
The bound for the sum of absolute derivative tails is (3) with the
conditional price replaced by its omitted sum in (2).

If $E[a^M(-\log(1-u))]<\infty$ for every $a\ge1$, the averaged
polynomials even extend to an entire function: the absolute sum at
a complex $h$ is bounded by the price times $(|h|+|1-h|)^M$, locally
uniformly integrable. Only the real probability segment has a channel
interpretation.

## 3. Actual SAT stars

Let $X\in[0,1)$ be a scalar prior. Write
$B_2=E[-\log(1-X_1X_2)]$ for two independent copies and assume
$B_2<\infty$. An arm uses $N\sim\mathrm{Pois}(\lambda)$ independent
pairs of sites of channel $\nu$, with prior and posterior survivals
$a=\prod(1-X_iX_i')$ and $A=\prod(1-P_iP_i')$. Take an independent
second arm $(b,D)$. The star survives with probabilities
$w=a+b-ab$, $W=A+D-AD$. Its price is at most $\lambda B_2$ since
$w\ge a$. The clause price is at most $B_2$. With the two list
lengths fixed at $n,m$ the mean star price is at most $nB_2$ and
there are $2(n+m)$ slots. This verifies even the entire-function
condition in §2 at any finite $\lambda$.

For a shorter first-derivative bound let $H_j=E(1-a)^j$ and
$F_{s,t}=E[(1-A)^s(1-a)^t]$. The site entropy satisfies
$$
 J=\sum_{s,t} b_s(F_{s,t}^2-H_{s+t}^2),\qquad
 H_{s+t}\le F_{s,t}\le H_{t+1}.                                  \tag{4}
$$
The squares refer to the two independent arms. The gaps in (4)
are nonnegative; **do not** split the sum. Superscript $+$ means
one extra pair on the first arm, with channels $\nu_h,\nu_i$ for
$\nu_h=(1-h)\nu_0+h\nu_1$ and $i=0,1$. The prior $H^+$ is independent
of $h,i$. The finite binomial calculation of
[Deriv](../../../../lean/lean-4.34.1/Response/SAT/Deriv.lean) gives
$$
 F'=2\lambda(F_1^+-F_0^+),\qquad
 |(F^2)'|\le4\lambda(H^+_{t+1}-H^+_{s+t}).
$$
Indeed both marked moments lie in the same displayed interval for the
marked prior. With weights $b_s$ this common majorant sums to
$4\lambda(\lambda+1)B_2$ by (2) on the augmented arm. It dominates
all secant slopes too. The inserted entropies are
$J_i^+=\sum b_s(FF_i^+-H_{s+t}H^+_{s+t})$. Therefore
$$
                     J'=4\lambda(J_1^+-J_0^+).                    \tag{5}
$$

For clarity, to split the likelihood after insertion put
$V(p,v,v')=1-pvv'$ and use the old outgoing probability
$R=A(1-D)/W$ on this orientation (arbitrary when $W=0$);
$R_0=a(1-b)/w$. The new likelihood is $LQ$ where $L=W/w$ and
$Q=V(R,P,P')/V(R_0,X,X')$ on the fresh pair. In
$\ell(LQ)=Q\ell(L)+L\ell(Q)$ the expectation of the first term cancels
in the difference (5): fresh calibration makes its conditional mean
independent of which channel occupies the mark. The second is absolutely
integrable under the old tilt because the outgoing pair is calibrated
by separate affinity of $W,WR$ and the new log price is bounded by
$-\log(1-XX')$ in expectation, with negative part of $\ell$ at most
$1/e$. The first term is then integrable by subtraction.

When the prior is stationary, the tilted output $\mathscr T\nu$ has the
prescribed prior. For $m_{s,t}=E[P^s X^t]$, $q_{s,t}=m_{s,t}(\mathscr
T\nu)$ the score $\Phi=J-(4\lambda/3)D_{\rm clause}$ has right
derivative toward $\mathscr T\nu$
$$
            4\lambda\sum_{s,t} b_s m_{s,t}(q_{s,t}-m_{s,t})^2 .
$$
This is (1) on the edge after (5) and the likelihood split. Positive
intensity and $EX>0$ imply strictness unless the channel is fixed:
$m_{s,t}\ge EX^{s+t}>0$ and the missing moments of orders zero and one
are fixed by calibration. At $\lambda=0$ the derivative does not give
strictness. For stationary priors qualitative inverse integrability
can in fact be recovered [independently](ARM-LOG-PRICE.md#3-qualitative-regularity-needs-no-moment-box).
The gain here is that the information comparison does not need it.

## 4. Verification boundary

[Observation/LogPrice](../../../../lean/lean-4.34.1/Response/Observation/LogPrice.lean)
proves the tilt test, integrability of the likelihood entropy and the
first line of (1), including nonnegativity of each gap term.
[SAT/LogPrice](../../../../lean/lean-4.34.1/Response/SAT/LogPrice.lean) derives calibration
for two actual independent calibrated arms and factors that line as
$\sum b_s(F_{1,t}F'_{1,t}-F_{s,t}F'_{s,t})$, where primes here label
the *other* arm, not a derivative. Its only integrability input is
the prior price of the joint site; the prior survival must be positive
almost surely. The weaker-assumption marked derivatives and the
stationarity argument in §§2–3 are mathematical statements here;
the existing Lean endpoint for stationarity uses the original bounds.
