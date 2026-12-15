# A direct relative error bound for replacing the two arms

This note supplies the relative estimate used in [the homogeneous box](ONE-BOX-THREE-FACES.md). We start from the actual two oriented kernels in [the channel argument, (6)](../sign/CHANNEL-CORE.md). The comparison below uses just rational functions of one hit and two elementary positive kernels. In particular it needs no Fourier formula for the channel operator and no analytic continuation of an operator on a Hilbert space.

## Claim

Use arrays indexed by $s\ge2,t\ge0$ with weights $1/[s(s-1)]$. The cone is the closed positive hull of
$$
 G_{u,v}(s,t)=s(s-1)(1-u)^{s-2}(1-v)^t,\qquad 0<u,v\le1 .
$$
For a probability law of a hit $p\in[0,1)$, write $\delta$ for the $\ell^2$ distance between its positive-order moments and those of its proposed replacement. At no information the two independent arms are products of the survivals $1-p$. For $g,h$ in this cone, changing one hit in each arm changes the expected real response pairing by at most
$$
                    \frac{172}{9}\,\delta\,\|g\|\|h\| .                 \tag{1}
$$
This estimate is uniform in the other hits. For independent Poisson lists of common mean $\lambda$, changing the hit law throughout costs at most $\lambda$ times (1). One can also replace each entire arm by treating one minus its value as a single hit.

Apply this twice with [the two discrepancies in (5)](NULL-SURROGATE.md), also checked by [the integer calculation](INTEGER-ARM.md). First replace the primitive hits by those of the 29-point site law. Then replace the resulting arms by the 62-point law. Since $\lambda\le6.40018$, the combined coefficient is at most
$$
 \frac{172}{9}\left(6.40018\cdot 9.9\cdot10^{-7}
                          +8.3\cdot10^{-8}\right)<0.000123<0.000136.
$$
This controls the **original** input $Y_{s,t}=(EP^sX^t)^2-(EX^{s+t})^2$. To see cone membership take $z=X_1X_2$, $Z=P_1P_2$ from independent copies. The first-order Taylor term has mean zero by calibration. Thus
$$
 Y=E\int_0^1(1-r)(Z-z)^2 G_{1-z-r(Z-z),\,1-z}\,dr .
$$
Ignore the endpoint $r=1$. Restrict both kernel parameters to $[1/l,1]$ and approximate the integral there by finite positive sums using norm continuity. The restricted arrays increase coordinatewise to $Y$, and $0\le Y_{s,t}\le(EX^{t+1})^2$. Summability of $EX^{t+1}$ follows from the inverse moment assumption. This gives norm convergence. **Use (1) before projecting to a rectangle**, since the projection could leave the cone.

[Lean](../../../../lean/lean-4.34.1/Response/SAT/Analytic.lean) proves the moment comparison for functions analytic on a neighbourhood of the closed disk. This suffices here. In the second negative orientation clear the apparent pole at $p=1$ by multiplying both denominators by the varied arm, as in the derivation of (2) below. All denominators are then nonzero on the closed disk for fixed positive kernel parameters and fixed positive initial arms. [The scalar estimates](../../../../lean/lean-4.34.1/Response/SAT/Disk.lean) apply on the open disk.

## Two real comparisons

In what follows the notation $D^{-3,-1}$ means $D(u,u')^{-3}D(v,v')^{-1}$. Pair the two generators with parameters $(u,v),(u',v')$. Their Gram is $2D^{-3,-1}$ for $D(u,u')=u+u'-uu'$. With arms $a,b\in(0,1]$, the two terms in the response pairing are
$$
 \begin{aligned}
 B_+ &= 2a^2b^2 D_+^{-3,-1}, & D_+(u,u') &= au+bu'-abuu',\\
 B_- &= 2k^2 D_-^{-3,-1}, & D_-(u,u') &=1+kuu',\qquad k=a(1-b)/b .
 \end{aligned}                                                       \tag{2}
$$
Indeed the old posterior equals the prior. The tilt is one. Substituting the two fractional linear maps of (6) in the generator Gram cancels four powers of $a+b-ab$. For the positive orientation the remaining denominator is $au+bu'-abuu'$. For the negative orientation it is $b+a(1-b)uu'$ before dividing out $b$.

For finite positive sums the following bounds hold, with the same symbols denoting the extended pairings.

* $B_+\le\|g\|\|h\|$. This is the Gram after sending the two generators to $a^2G_{au,av}$ and $b^2G_{bu',bv'}$. Each transformed norm is at most the original one, by $au+au'-a^2uu'\ge a(u+u'-uu')$ and positivity of the coefficients.
* $B_-\le\|g\|\|h\|$ for **any** real $k\ge0$. For $k>0$ use the auxiliary Gram $2D_0^{-3,-1}$ on positive parameters, $D_0(u,u')=u+u'$. Its positive semidefiniteness follows from the geometric series for each reciprocal. With $x=(1-u)/(1+u)$ and $x'=(1-u')/(1+u')$ we have $(u+u')^{-1}=2/[(1+u)(1+u')(1-xx')]$. Each term amounts to multiplying the two coefficients in a quadratic form by the corresponding single-variable factors. [Kernel](../../../../lean/lean-4.34.1/Response/SAT/Kernel.lean) proves this directly for finite sums. Replace $(u',v')$ by $(1/(ku'),1/(kv'))$ and multiply that vector by $1/(k^2u'^3v')$. The cross Gram is exactly $B_-$, and the new self Gram is unchanged, including all cross terms on the second side. Cauchy–Schwarz gives the result since the auxiliary Gram is bounded entrywise by the original on the original parameters. At $k=0$ the pairing is zero. In the actual application $g=h$, so the [forward](../../../../lean/lean-4.34.1/Response/SAT/Scale.lean) and [reverse](../../../../lean/lean-4.34.1/Response/SAT/Back.lean) calculations in Lean use twice the cross pairing bounded by the sum of the two squared norms. The common factor of two in the kernels is omitted there.
* A constant kernel $2$ is also bounded by the original Gram entrywise.

## One complex variable

Multiply either arm by $\ell=1-p$ and allow $|p|<1$. Write $L=|\ell|$. Then $\Re\ell\ge L^2/2$ and $L\le2$. At fixed positive parameters each expression in (2) is rational and holomorphic in this disk. All estimates below compare absolute values entrywise before summing with positive coefficients.

**Positive orientation, either arm.** Each denominator becomes $r+t\ell$ for $r,t\ge0$. We have
$$
 |r+t\ell|^2\ \ge\ \frac{2+L}{4}(r+tL)^2
$$
by expansion and $4rtL\le(r+tL)^2$. For $L\le1$ compare to the real arm scaled by $L$. For $L\ge1$ use $r+tL\ge r+t$ and keep the original real arm. Including the numerator, the comparison factors are at most $16/(2+L)^2$ and $16L^2/(2+L)^2$ respectively. Both are at most $4$.

**Negative orientation, first arm.** Here $k$ is multiplied by $\ell$. Since the real comparison holds for every nonnegative $k$, use $|1+k\ell w|^2\ge(1+kLw)^2/2$ for $w\in[0,1]$. The factor is at most $4$.

**Negative orientation, second arm.** Now $k=a(1/(b\ell)-1)$, so $\Re k\ge-1/2$. Put $q=|k|$. For $w\in[0,1]$,
$$
 |1+kw|^2 \ge 1-w+q^2w^2 .
$$
For $q\le2$ the left side is at least $3q/8$:
when $q\le1/2$ use $(1-q)^2$, when $1/2\le q\le 1/\sqrt2$ the quadratic is minimized at $1$ and gives $q^2$, when $1/\sqrt2\le q\le1$ it gives at least $1/2$, and when $1\le q\le2$ at least $3/4$. Thus use the constant kernel with factor $64/9$. For $q\ge2$ the same quadratic is at least $3(1+qw)^2/8$, by $w\le qw/2$ and $(1-qw)^2\ge0$. Use the real comparison at parameter $q$, again with factor $64/9$.

## Passing to the moment error

For a fixed finite pair of positive sums the analytic function of $p$ has disk bound $8\|g\|\|h\|$ when changing the first arm and $(4+64/9)\|g\|\|h\|$ when changing the second. The sum of these two constants is $172/9$. The squared Taylor coefficients sum to at most the squared disk bound: integrate the squared modulus on a circle of radius less than one, then increase the radius to one. To compare expectations first evaluate at $rp$ for $0<r<1$. The series converges uniformly and the constant term cancels. Cauchy–Schwarz against the moment discrepancies gives the bound. Let $r$ increase to one by bounded convergence.

[The one-hit proof](../../../../lean/lean-4.34.1/Response/SAT/Hit.lean) now proves both constants for the quadratic form of an arbitrary finite positive mixture. [Wing](../../../../lean/lean-4.34.1/Response/SAT/Wing.lean) clears the apparent pole, and [Mass](../../../../lean/lean-4.34.1/Response/SAT/Mass.lean) proves the disk estimates for the entire sum before applying the moment bound.

Condition on both list lengths and all other hits and telescope one replacement at a time. The expected number of terms for each orientation of the replaced arm is $\lambda$. Finally take limits of finite positive sums, using continuity of the real response operators on the lattice as in [the channel argument](../sign/CHANNEL-CORE.md). The comparison uses positivity of the mixture throughout. It makes no claim for arbitrary signed directions.

## Formal statement

[Replacement](../../../../lean/lean-4.34.1/Response/SAT/Compare.lean) handles two genuine independent compound Poisson arms, followed by replacement of the compound law by a proxy. It takes the two input moment errors as hypotheses, uniformly over every finite positive mixture, and bounds the difference of the expected quadratic responses. [Walk](../../../../lean/lean-4.34.1/Response/SAT/Walk.lean) charges the actual Poisson mean, using a telescoping inequality stable under multiplication by another independent live factor. The finite-mixture statement omits the same factor of two from each side. Passing from finite mixtures to the true posterior moment array and proving the numerical moment discrepancies still require separate formal arguments.
