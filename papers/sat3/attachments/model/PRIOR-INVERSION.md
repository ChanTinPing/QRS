# Inverting the star without knowing the input prior

Observe the **joint** tilted law of the prior and posterior response
of a two-arm star, at known per-arm Poisson rate $\lambda>0$. This
determines the full input warning law even if its prior is unknown.
There is no moment or integrability assumption, just a prior rejection
probability strictly below one almost surely.

The two stages use the same reflection principle. First read the
unweighted prior through the kernel $-\log(1-xy)$. Then, with the
prior identified, use the calibrated likelihood kernel of
[the fixed-prior theorem](FIRM-RESPONSE.md). These give separate
stability estimates. We do not infer a joint Lipschitz estimate
across changing priors.

## 1. Prior response and metric

For any law $\mu$ of $X\in[0,1)$, form two independent products $a,b$
of $1-X$ over independent Poisson lists of mean $\lambda$. Write
$$
 T_\lambda\mu=\operatorname{Law}(U),\qquad
 U=\frac{(1-a)b}{a+b-ab}.
$$
For two input laws $\mu_0,\mu_1$ write
$$
 d_s=\Delta E[X^s],\qquad e_s=\Delta E[U^s],\qquad
 \langle d,e\rangle_0=\sum_{s\ge1}d_s e_s/s ,
$$
where $\Delta$ takes law one minus law zero. Norms may initially be
infinite.

**Theorem.** The input and output distances are finite simultaneously.
When finite, with $q=e^{-4\lambda}$,
$$
 \langle e-\lambda q d,\lambda d-e\rangle_0\ge0,\qquad
 \lambda q\|d\|_0\le\|e\|_0\le\lambda\|d\|_0.                     \tag{1}
$$
The constants in the two norm inequalities are
[optimal over input laws](REFLECTED-BACKGROUND.md#5-optimal-constants-for-the-actual-two-arm-stars).
In particular equality of output laws forces equality of input laws:
all input moments agree, and polynomials determine laws on $[0,1]$.

In the calibrated star the tilt has conditional mean one given all
priors. Its observable prior marginal is therefore exactly
$T_\lambda\mu$. Apply this theorem, then the fixed-prior theorem,
to recover identifiability of the joint input law. At zero rate this
fails: the output is always zero.

## 2. The same marks for a raw logarithm

First suppose both input laws are supported in $[0,r]$, $r<1$.
Interpolate $\mu_h=(1-h)\mu_0+h\mu_1$. Use the site cost
$-\log w$, $w=a+b-ab$. An extra warning of value $x$ on the
second side changes $w$ to $w(1-Ux)$; the other side gives the
same law by symmetry. For a signed difference of warning laws $F$
write $f_s=\int x^s\,dF(x)$. For the first and second insertions
$J_F,H_{FG}$, including the respective factors $2\lambda,(2\lambda)^2$,
$$
 J_F(h)=2\lambda\sum_{s\ge1} E_{\mu_h}[U^s] f_s/s,\qquad
 J_F'(h)=H_{DF}(h),\quad D=\mu_1-\mu_0.                          \tag{2}
$$
The old cost cancels by zero signed mass. Expand the residual
$-\log(1-Ux)$ geometrically in powers with coefficient $1/s$.
Differentiating the Poisson mixture marks a further uniform slot.
For the two directions used below, the input laws and their outputs,
these operations are absolutely integrable: $-\log w\le-\log a$
and $-\log(1-U)\le-\log a$, so even with extra marks the conditional
mean costs grow at most linearly in the old counts. For an output
mark one may condition also on the counts producing that mark.

Here is the reflection check for this new cost. Fix background counts
and place each warning on a uniform side. Split them into two lists,
each with one independent signed mark of uniform side. Denote the
resulting half-arm survivals by $(a,b),(c,d)$, reversing the second
pair when merging. The combined survival is
$$
 ad+bc-abcd=\frac{(a+b)(c+d)}2(1-v\cdot v'),\qquad
 v=\frac{(a-b,\sqrt2\,ab)}{a+b},
$$
where $v'$ uses $c,d$. Since $a,b>0$, $\|v\|<1$.
The negative log of the prefactor splits into one-sided terms killed
by the opposite mark. What remains is the sum of tensor Gram forms
$\sum_{j\ge1}(v\cdot v')^j/j$. With all counts fixed, including those
creating any output marks, the input cutoff bounds all survivals
away from zero; equivalently first truncate the auxiliary counts in
**both** measures of each output difference to a common bound and
normalize. The finite Gram inequalities pass to the limit by the
linear cost estimate above. More explicitly, each auxiliary count
law is Poisson, conditioning it to lie below the cutoff multiplies
its density by a bounded factor tending to one, and after fixing
the cutoff both signs still have mass one. This proves zero-base
count reflection for any finite list of marks.

At empty background only opposite positions contribute, giving
$\langle f,g\rangle_0/2$. The absolute diagonal budgets are linear.
Thus [the count comparison (4)](REFLECTED-BACKGROUND.md#3-fixed-counts-positive-exponential-sums-with-a-uniform-error)
applies without any change:
$$
 2\lambda^2q\|f\|_0^2\le H_{FF}(h)\le2\lambda^2\|f\|_0^2.
$$
Feed the fixed output difference $E=T_\lambda\mu_1-T_\lambda\mu_0$
back as a second mark. On the span of $D,E$, the form
$B(F,G)=\int_0^1 H_{FG}(h)\,dh/(2\lambda^2)-q\langle f,g\rangle_0$
is between zero and $(1-q)I$. By (2),
$B(D,F)=\langle e/\lambda-qd,f\rangle_0$. Test its positivity
on $(E/\lambda-qD)-(1-q)D$ as in
[the calibrated proof](FIRM-RESPONSE.md#2-use-the-output-as-the-second-mark)
to obtain (1).

For general $X<1$ with $\|d\|_0<\infty$, multiply both inputs by
$r\uparrow1$. The differences $r^s d_s$ converge strongly to $d$.
Outputs converge coordinatewise by bounded convergence because
each list is finite and $w>0$ almost surely. The upper norm bound
gives weak convergence of the output differences and lower
semicontinuity of squared norm, so (1) passes to the limit in the
expanded form
$\|e\|_0^2+\lambda^2q\|d\|_0^2\le\lambda(1+q)\langle e,d\rangle_0$.
This direction is enough for inputs with finite pair energy
$E[-\log(1-X_1X_2)]$ for iid copies under each law, even if
$E[-\log(1-X)]$ is infinite. We still need to exclude an infinite
input distance collapsing to a finite output distance.

## 3. Three tests of finite distance

For two laws of a finite nonnegative random variable $L$, set
$$
 h(v)=\Delta\Pr(L>v),\qquad c(t)=\Delta E[\cos(tL)] .
$$
The following three quantities are finite simultaneously:
$$
 D=\sum_{s\ge1}\frac{(\Delta E[(1-e^{-L})^s])^2}{s},\qquad
 A=\int_0^\infty h(v)^2\,dv,\qquad
 C=\int_0^\infty c(t)^2\,\frac{dt}{t^2}.                           \tag{3}
$$

**Moment and tail tests.** We have $D\le A\le D+2\log 2$.
Indeed for $f_s(v)=(1-e^{-v})^s$, the derivative is a probability
density and $\sum_s f_s'(v)/s=1$ for $v>0$. Therefore
$\Delta E f_s(L)=\int f_s'(v)h(v)\,dv$ gives $D\le A$ by Jensen.
For bounded $L$, $A$ is the signed double integral of $\min(u,v)$
against the law difference. The corresponding kernel for $D$ is
$$
 -\log(1-(1-e^{-u})(1-e^{-v})).
$$
It lies between $\min(u,v)-\log2$ and $\min(u,v)$.
In the signed difference only the two same-law terms can contribute
positively to $A-D$, giving $A\le D+2\log 2$. For general $L$ apply
this to $L_r=-\log(1-r(1-e^{-L}))$. Its moment differences are
$r^s$ times the old ones. For every $v$ the events $L_r>v$
increase to $L>v$, so Fatou gives the claim.

**Tail and cosine tests, without prior square integrability.** Put
$k=\int_0^\infty(1-\cos t)\,dt/t^2\in(0,\infty)$. Scaling and
the product-to-sum identity give
$$
 \int_0^\infty(1-\cos tu)(1-\cos tv)\,\frac{dt}{t^2}
       =k\min(u,v),\qquad u,v\ge0.                               \tag{4}
$$
Let $c_R$ refer to the difference for $L\wedge R$. Integrating (4)
against two capped differences, or just one capped and one uncapped,
gives
$$
 \int c_R(t)^2\,\frac{dt}{t^2}
 = k\int_0^R h(v)^2\,dv
 = \int c_R(t)c(t)\,\frac{dt}{t^2}.
$$
Each unsigned pairing is absolutely justified by (4), since the
minimum is bounded by $R$ with just one capped input. If $C<\infty$,
Cauchy–Schwarz gives $k\int_0^R h^2\le C$. Conversely Fatou as
$R\to\infty$ gives $C\le k A$. No Fourier inversion or pre-existing
tail moment was used.

## 4. Recovering finiteness from the output

Take $L=-\log(1-X)$, and $S,T$ independent Poisson sums of $L$ with
rate $\lambda$ on each side. For $R=-\log(1-U)$ one has
$$
 R=\log(1+(e^S-1)e^{-T}),\qquad
 0\le R-(S-T)^+\le\log2 .                                         \tag{5}
$$
The second estimate follows by sandwiching the argument of the log
between $\max(1,e^{S-T})$ and $1+e^{S-T}$.

Suppose the output distance is finite. By (3), the cosine difference
for $R$ divided by $t$ is in $L^2(0,\infty)$. Replacing $R$ by
$(S-T)^+$ changes the cosine difference by at most
$2\min(t\log2,2)$, which preserves this property. By symmetry
$E\cos(t(S-T))=2E\cos(t(S-T)^+)-1$. For each law the Poisson
identity gives
$$
 E\cos(t(S-T))=\exp\{2\lambda(E\cos(tL)-1)\}\in[e^{-4\lambda},1].
$$
Taking the log on that compact interval is Lipschitz. Thus the
cosine difference for $L$ divided by $t$ is square integrable as
well. By (3) this proves $\|d\|_0<\infty$, closing the argument.

## 5. What is identifiable at a site, and if the rate is unknown?

*Actual SAT sites.* If the warning consists of the products
$(X_1X_2,P_1P_2)$ of two iid site reports, its $s,t$ joint moment
is $(E[X^sP^t])^2$ for all nonnegative integers $s,t$. The nonnegative
square root therefore recovers every site moment. The full star output
at known positive rate identifies the original site law. The same
argument uses the corresponding positive root for any fixed positive
number of iid inputs. This is identifiability, not a uniform Lipschitz
claim for taking those roots.

*Unknown rate.* Exactly one ambiguity remains. Let $\gamma$ be the
joint warning law, $x$ its prior coordinate. Calibration forces $p=0$
at $x=0$. A zero warning changes neither arm. Deleting those warnings
gives the same output with rate $\tau=\lambda\Pr(x>0)$ and warning law
$\gamma(\,\cdot\mid x>0)$ if $\tau>0$. Conversely the observable prior
has
$
                  \Pr(U=0)=e^{-\tau},
$
because $b>0$ and $U=0$ exactly when the first arm contains no positive
warning. This identifies $\tau$, and the known-rate theorem then
identifies the conditional law. If $\tau=0$ the output is zero.
Thus two finite-rate models have the same full output law **if and
only if** their finite measures $\lambda\gamma|_{\{x>0\}}$ agree.

All statements in this note are mathematical proofs. The
[formal count reflection core](../../../../lean/lean-4.34.1/Response/QRS/LazyReflection.lean)
does not by itself formalize the prior response or the finiteness tests.
