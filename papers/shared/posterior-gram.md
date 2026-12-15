# A direct posterior Gram proof of stationarity for SAT and colouring

This gives a shorter proof of stationarity in [the 3-SAT paper, §3](../sat3/README.md). The same argument works for the posterior recursion in [the colouring paper](../er/attachments/CHANNEL.md) **for the analogous entropy functional defined below**. It does not derive that ER functional from the random graph. The main simplification is an add-one identity directly in relative entropy. No list-thinning operator or adjoint is needed to locate the maxima. Those objects still have uses later in the SAT proof.

## 1. A common two-input kernel

A channel $\nu$ is a law of $(x,p)$ with prescribed prior law of $x$ and $E[p\mid x]=x$. Here $p$ is a posterior, not a probability of a graph event. For SAT use scalar $x,p\in[0,1]$, $x<1$ almost surely. For colouring take the $k$ hard coordinates of prior and posterior probability vectors, nonnegative with total at most one. The wildcard is determined by the other entries. The prior hard vector has every entry $(1-U)/k$. Take independent pairs at different inputs.

Use one of the following edge compatibilities, multilinear apart from the constant:
$$
   V_{\rm SAT}(p_1,p_2,p_3)=1-p_1p_2p_3,\qquad
   V_{\rm ER}(p_1,p_2)=1-p_1\cdot p_2 .
$$
Let $r$ be the number of inputs, three or two respectively. Write $\ell(z)=z\log z$ with $\ell(0)=0$, and
$$
 D(\nu_1,\ldots,\nu_r)=E\,\ell(V(p)/V(x)).
$$
We extend by multilinearity to differences of channels in any slot. Assume $E(1-x)^{-1}<\infty$ for SAT, as in the selected prior of the manuscript. In ER $V(x)\ge 1-1/k$. Since $E[V(p)\mid x_1,\ldots,x_r]=V(x)$, each $D$ is bounded by $E[-\log V(x)]$.

**Gram fact.** If $\Delta$ is a difference of channels, then $D(\Delta,\Delta,\nu,\ldots,\nu)\ge0$, with strict inequality except for $\Delta=0$ under the nontrivial scalar SAT prior $\Pr(x>0)>0$ or the specified ER prior.

For SAT define $m_{s,t}(\nu)=E_\nu p^s x^t$. For ER put $M_{s,t}(\nu)=E_\nu[p^{\otimes s}\otimes x^{\otimes t}]$. With $s\ge2,t\ge0$ the exact formulas are
$$
 \begin{aligned}
 D_{\rm SAT}(\Delta,\Delta,\nu)
    &=\sum_{s,t}\frac{m_{s,t}(\nu)m_{s,t}(\Delta)^2}{s(s-1)},\\
 D_{\rm ER}(\Delta,\Delta)
    &=\sum_{s,t}\frac{\|M_{s,t}(\Delta)\|^2}{s(s-1)} .               \tag{1}
 \end{aligned}
$$

**Proof.** Put $z=1-V(p)$ and $u=1-V(x)$. In the expectation of $\ell$ the log denominator term depends only on priors and cancels. Expand the remaining numerator and reciprocal denominator using
$$
      (1-z)\log(1-z)=-z+\sum_{s\ge2}\frac{z^s}{s(s-1)},\qquad
      (1-u)^{-1}=\sum_{t\ge0}u^t .
$$
The linear term cancels by calibration. Each positive term factors over independent inputs, using the Euclidean tensor inner product for ER. Absolute integration follows from the assumed inverse bound, including for differences by expanding them as finite signed sums. For SAT $m_{s,t}(\nu)\ge E x^{s+t}>0$ by Jensen. Orders zero and one in the posterior are already fixed by the prior and calibration. Higher mixed moments identify the joint law on the compact domain by polynomial approximation. This proves strictness.

**Relation to the fractional loss.** The coefficients $1/[s(s-1)]$ are the limits as $a\uparrow1$ of $[z^s](1-(1-z)^a)/(1-a)$ for $s\ge2$. More precisely replace $\ell(L)$ in $D$ by $(1-L^a)/(1-a)$ for $L=V(p)/V(x)$. Its expectation tends to $E\ell(L)$ since $EL=1$. For $a\in[1/2,1)$ the difference quotient $(L-L^a)/(1-a)$ is bounded on $L\le1$ by a constant and on $L\ge1$ by $L\log L$, integrable as above. For each $a$ the same signed comparison is positive by the nonnegative coefficients of $1-(1-z)^a$ and $(1-u)^{-a}$. Thus (1) is an entropy limit of the forward Gram argument.

## 2. Insertion at a star

At a Poisson star let $Z(p)$ denote its compatibility, $R(p)$ the outgoing hard message. The update $\mathcal T\nu$ is the law of $(R(x),R(p))$ under weight $L=Z(p)/Z(x)$. Assume the scalar or vector prior is stationary for this update on the prior alone. For each prior list $E[L\mid\text{priors}]=1$ and $E[LR(p)\mid\text{priors}]=R(x)$ by separate affinity of $Z$ and $ZR$. Hence $\mathcal T\nu$ is admissible. When a specific insertion distinguishes an orientation, $R$ refers to the outgoing message for that orientation.

* SAT has two independent $\operatorname{Pois}(\lambda)$ lists of pairs, $\lambda=3\alpha/2$. With $A,D_-$ their two products of $1-p_i p_j$, take $Z=A+D_--AD_-$. On inserting a pair on the positive side the relevant outgoing scalar is $A(1-D_-)/Z$. For a negative insertion it is $(1-A)D_-/Z$. Their weighted laws agree by exchange of the two lists. The latter is the $g$ of XXXI.
* ER has one $\operatorname{Pois}(d)$ list of individual inputs. The star is compatible if some hard colour is missing. Given compatibility, $R_c$ is the chance that exactly colour $c$ is missing. One extra letter kills the star precisely when it fills the sole missing colour.

Both statements give the pointwise identity for the $r-1$ fresh inputs $v$,
$$
             Z_{\rm new}(p,v)=Z(p)V(R(p),v).                       \tag{2}
$$
If $Z(p)=0$, define the output arbitrarily and give that outcome zero weight.

Let $J(\nu)=E\ell(L)$. Consider the derivative along $\nu_\epsilon=\nu+\epsilon\Delta$, with $\Delta=\nu'-\nu$ between calibrated channels of the same prior. Put $c=4\lambda$ for SAT and $c=d$ for ER. Then
$$
             J'_\nu[\Delta]=c D(\mathcal T\nu,\Delta,\nu,\ldots,\nu).
                                                                    \tag{3}
$$

**Proof.** Differentiate the independent site laws, marking one site. The Poisson identity $j\Pr(N=j)=\lambda\Pr(N=j-1)$ leaves the old star plus one fresh group, with the marked site in the group. There are two lists and two positions per group for SAT, and one of each for ER. The differentiation is integrable: conditional on the prior list the absolute expected value of $\ell(L)$ is at most $-\log Z(x)+2/e$. The extra factor from marking is linear in the number of inputs. In SAT use $Z(x)\ge A(x)$, $1-x_i x_j\ge1-x_i$ and the inverse bound. In ER use $Z(x)\ge(1-1/k)^{\#\text{inputs}}$.

By (2) the new likelihood ratio is $LB$ with $B=V(R(p),v)/V(R(x),v_{\rm prior})$. The identity
$$
                     \ell(LB)=B\ell(L)+L\ell(B)
$$
separates the two contributions. In the first term, averaging the fresh posteriors with their priors fixed eliminates dependence on the chosen fresh channels by calibration and separate affinity. Its signed difference is exactly zero. In the second term $L$ changes the old output distribution to $\mathcal T\nu$, giving (3). For integrability of the split, $L|\ell(B)|$ is integrable by the updated law and the edge bound. The first term is then integrable by subtraction. This cancellation uses the **fresh** marked slot and does not assume independence of the old output and its own weight.

## 3. Stationarity without an adjoint calculation

Use the functional
$$
      \Phi(\nu)=J(\nu)-(c/r)D(\nu,\ldots,\nu).
$$
For SAT $c/r=2\alpha$, exactly XXXI (3). For the ER star the corresponding coefficient is $d/2$. By (3) and symmetry of the edge term,
$$
 \boxed{\quad
 \Phi'_\nu[\mathcal T\nu-\nu]
   =c\,D(\mathcal T\nu-\nu,\mathcal T\nu-\nu,\nu,\ldots,\nu)\ge0 .
 \quad}                                                           \tag{4}
$$
Here the two signed slots leave $r-2$ ordinary slots. At any local maximum along feasible segments the derivative is nonpositive. For positive intensity, strictness in (1) forces $\mathcal T\nu=\nu$. This includes a maximum at the boundary, since only a right derivative was used. For SAT, (4) is exactly the weighted sum of squares in XXXI §3 with $q=m(\mathcal T\nu)$.

Equation (4) also shows that an upper bound $\epsilon$ on this one feasible derivative bounds the displayed squared discrepancy by $\epsilon/c$. A positive directional derivative does not alone imply improvement after an entire undamped update. Locating stationary channels does not settle the sign of the functional there. In particular this proof does not replace XXXI §4, the graph transfer, or the numerical certificates.


## 4. Differentiation through two arms

For SAT there is a convenient way to justify (3) without differentiating a probability law or enumerating the location of a mark. Let $(A_x,A_p)$ be one arm. Define
$$
 F_{s,t}=E(1-A_p)^s(1-A_x)^t,\qquad
 H_{s,t}=E(1-A_x)^t,\qquad b_s=\frac1{s(s-1)}.
$$
Write $F^+_{s,t}(\eta)$ for the same moment after multiplying that arm by the compatibility of a fresh pair of laws $\nu,\eta$. All laws under consideration have the same prior. For independent arms the failure probability is a product, $1-Z=(1-A)(1-D_-)$. The adjusted entropy used in (1) therefore has expectation
$$
                   \sum_{s\ge2,t\ge0} b_s F_{s,t}^2 .
$$
The difference from $J$ is constant along a calibrated segment. Indeed, putting $z=1-Z(p)$ and $u=1-Z(x)$, calibration gives $E[z\mid u]=u$. Subtraction of the adjusted entropy leaves conditional mean $-\log(1-u)-u/(1-u)$. The same correction cancels between two inserted stars with different fresh channels.

For a segment $\nu=(1-h)\nu_0+h\nu_1$ the ordinary arm moments are
$$
 E A_p^i A_x^j
 =\exp\left\{\lambda\left[E_{\nu\otimes\nu}
          (1-p_1p_2)^i(1-x_1x_2)^j-1\right]\right\}.
$$
The bracket is quadratic in $h$. Its derivative marks either of the two inputs. Multiplication by a fresh compatibility multiplies each ordinary moment by the corresponding fresh factor. The finite binomial change of basis now gives
$$
 \frac{d}{dh} F_{s,t}=2\lambda
             [F^+_{s,t}(\nu_1)-F^+_{s,t}(\nu_0)] .
$$
This is [a finite calculation in Lean](../../lean/lean-4.34.1/Response/SAT/Deriv.lean), also at the ends of the segment with the appropriate one-sided convention.

The untouched arm controls the derivative. Since $0\le F\le H$ and $0\le F^+\le1$, each summand and its absolute derivative are bounded by $b_s H_{s,t}$ and $4\lambda b_s H_{s,t}$ respectively. These bounds are uniform over the entire set of calibrated channels. Their common majorant has sum
$$
 \sum_{s,t}b_s H_{s,t} = E A_x^{-1}
 =\exp\{\lambda(E(1-x_1x_2)^{-1}-1)\}<\infty .
$$
[The majorant](../../lean/lean-4.34.1/Response/SAT/Cap.lean) is summable. The square series is continuous by uniform convergence. [The endpoint argument](../../lean/lean-4.34.1/Response/SAT/Slope.lean) applies the same bound to secant slopes by the mean value theorem, then passes the right limit through the sum. [The offset calculation](../../lean/lean-4.34.1/Response/SAT/Fee.lean) identifies the difference from the original entropy at both the ordinary and the inserted stars. The two resulting products $F F^+$ give the adjusted entropies with a single extra pair. Their difference is the raw entropy difference, to which (2) applies. This also explains why no inverse moment of the posterior, or second inverse moment of the prior, is needed.

## Formal scope

[Delta](../../lean/lean-4.34.1/Response/Observation/Delta.lean) splits the entropy increment and cancels the first term under equality of the means of the multiplier. The compact-space version allows arbitrary continuous multipliers, including zeros. [The marked pair](../../lean/lean-4.34.1/Response/SAT/Inserted.lean) instantiates this with two independent posterior draws of prescribed means, holding the two old arms fixed. [Stationarity](../../lean/lean-4.34.1/Response/SAT/Maximum.lean) starts from the derivative series. [Gram](../../lean/lean-4.34.1/Response/SAT/Gram.lean) now derives that series from the actual three-input entropy and proves stationarity given the derivative in (4). [Path](../../lean/lean-4.34.1/Response/SAT/Path.lean) proves continuity and the right derivative of the actual Poisson site entropy in terms of two insertions. [Fresh](../../lean/lean-4.34.1/Response/SAT/Fresh.lean) cancels the mean of the inserted factor at each old star with positive first prior arm. [Join](../../lean/lean-4.34.1/Response/SAT/Join.lean) identifies the extended-arm law, and [Slot](../../lean/lean-4.34.1/Response/SAT/Slot.lean) the clause integral. Finally [Optimize](../../lean/lean-4.34.1/Response/SAT/Optimize.lean) proves (3) and (4) for SAT, including the tilted output and the interchange of expectations. Its theorem `stationary_maximum` assumes a positive rate and a regular, nontrivial stationary scalar prior. It requires no derivative or continuity input. The theorem `no_gain_of_regions` also requires [the five sign estimates](../../lean/lean-4.34.1/Response/SAT/Compact.lean).

For the integration in (1), [the series](../../lean/lean-4.34.1/Response/Observation/Series.lean) includes $z=1$, where it telescopes. [Major](../../lean/lean-4.34.1/Response/Observation/Major.lean) uses $z=1$ and $u$ replaced by the first prior as a summable, integrable majorant. After subtracting $(\ell(1-z)+z)/(1-u)$ from the original entropy, the remainder is
$$
 -\frac{\log(1-u)}{1-u}+ z\,\frac{\log(1-u)-1}{1-u}.
$$
With the first two inputs fixed and interior, this is affine in the third posterior with continuous coefficients in its prior. [Calibration](../../lean/lean-4.34.1/Response/SAT/Affine.lean) therefore eliminates the entire remainder from the signed comparison. To justify the iterated integrals, the square of the likelihood ratio is bounded by $(1-x_1)^{-1}(1-x_2)^{-1}$. Independence gives integrability from a first inverse moment alone.
