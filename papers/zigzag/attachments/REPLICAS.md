# Exposing one shared coordinate at a time

This note gives a finite alternative to the interpolation in [II](SHARED-ENVIRONMENTS.md). It also simplifies the deletion used for the lower bound on the number of matchings in [I](MATCHING-COUNTS.md). The two copies share a deterministic set of slots. This lets us work entirely with the overlap of the chosen indices.

## Finite variance inequality

Let $X,Y$ be independent uniform random functions from $[T]$ to a finite nonempty alphabet. For $S\subseteq[T]$ let $Y^S$ equal $X$ on $S$ and $Y$ elsewhere. Write $Z(X)=\sum_I w_X(I)$, $F(X)=\log Z(X)$, for nonnegative weights with a positive empty term, with $w_X(I)$ determined by the coordinates in $I$. Given the two functions, draw independent $I,J$ with probabilities proportional to $w_X(I)$ and $w_{Y^S}(J)$ respectively. Suppose

* deleting terms with a specified coordinate decreases $F$ by at most $L$ in every environment,
* for a nonnegative integer $r$ and every $S$ with $|S|\le T-r$ one has $\mathbb E |S\cap I\cap J|\le r$.

Then for $T\ge1$,
$$
 \operatorname{Var}(F)\le(1+L)^2 r (2+\log T).                    \tag{1}
$$

**Proof.** Let $F_{-i}$ be the log without terms containing $i$, and $g_i=F-F_{-i}\ge0$. For $i\in S$, swapping the $i$th coordinates of $X$ and $Y$ leaves $F_{-i}(X)$ unchanged and interchanges $Y^S$ and $Y^{S\setminus\{i\}}$. Consequently, for $C(S)=\mathbb E[F(X)(F(Y^S)-F(Y))]$,
$$
 C(S)-C(S\setminus\{i\})
 =\mathbb E[g_i(X)(g_i(Y^S)-g_i(Y^{S\setminus\{i\}}))]
 \le\mathbb E[g_i(X)g_i(Y^S)].
$$
The conditional probability of using $i$ equals $1-e^{-g_i}$. Since $1+g_i\le e^{g_i}$, we have $g_i\le(1+L)(1-e^{-g_i})$. Average the displayed bound over $i\in S$. The resulting bound is $(1+L)^2\mathbb E|S\cap I\cap J|/|S|$. In the final $r$ layers use just $|S\cap I\cap J|\le |S|$. Sum the bounds over the layers from the empty set to the full set, using $\sum_{j=1}^T 1/j\le1+\log T$. This proves (1). The formal statement [Replica.System.spread](../../../lean/lean-4.34.1/Response/Zigzag/Replica.lean) uses the equivalent second moment of a difference of independent copies.

## Restrict the number of extensions in I

Use the notation and hypotheses of I. For the size $s$ in its proof approaching $w_*$, put $a=\lceil n^{1-\phi}\rceil$. Retain each matching having at most $a$ unused labels disjoint from it. Conditional on a fixed set of $s$ indices forming a matching, the expected number of extensions is $(T-s)q_s\le n^{1-\phi-\kappa}$ for a fixed $\kappa>0$ by I (3), possibly after reducing $\kappa$. Markov's inequality keeps a $1-o(1)$ fraction of the mean. Thus the contribution to the normalized second moment outside the near-coincidence range is bounded by $(1+o(1))$ times the ordinary estimate there. This needs neither a second uncovered set nor conditioning on maximality.

In the near-coincidence range put $t=s-j$. At least $(t-a)_+$ exclusive labels of the second arm must hit the $bt$ exclusive vertices of the first. For a specified subfamily expose these labels first. The probability that they all hit is bounded by $(Cb^2t/n)^{(t-a)_+}$ as in I (11). Including the choices of subfamily costs at most $2^t$. For $t>0$, replacing $(t-a)_+$ by $t$ costs at most $\exp(a\log n)$, since $Cb^2t/n\ge1/n$. For $t=0$ no correction is needed. This loss is absorbed by $f(s)\ge c L n^{1-\phi+\eta/4}$ in I (10), even after summing over all $t$. The remaining proof of I (7) and its application to (5) are unchanged.

## A deterministic set of shared slots in II

Use the following refinement of (1). Reserve the final $k$ layers instead of the final $r$, where $0<2k\le T$. If all positive-weight sets have at most $s_*$ terms, then $|S\cap I\cap J|\le s_*$. The last $k$ layers therefore cost at most $2ks_*/T$ before the factor $(1+L)^2$. When $2ks_*\le rT$ the very same bound (1) holds under the overlap hypothesis only for $|S|\le T-k$.

Take $r=\lceil n^{1-\phi+\epsilon}\rceil$, $k=\lceil n^{1+\epsilon/2}\rceil$ with $0<\epsilon<\phi$, $s_*\le n$ and $L$ in (1) of order $\log n$, as allowed by I (4). Thus $2ks_*/(rT)\to0$. For the overlap estimate apply I (5) separately to each entire environment, and bound the maximum feasible size by $s_+$ in each. The price (5) of II still applies, with any fixed $0<\eta<\epsilon/4$. Put $D=1-|S|/T\ge n^{-\phi+\epsilon/2+o(1)}$. We only need the terms with $j=|S\cap I\cap J|>r/2$ since the rest contribute at most $r/2$ to the expectation.

For two uniform index sets of sizes $s,t$, nominate a common $j$-set in $S$. The expected number of nominations is
$$
 \frac{\binom{|S|}j}{\binom Tj}
 \frac{\binom sj\binom tj}{\binom Tj}
 \le (1-D)^j\frac{\binom sj\binom tj}{\binom Tj}.
$$
For an exact nomination the probability that both are matchings is $P_sP_t/P_j$, so II (6) holds with $1-D$ in place of the sharing probability. When $r/2<j\le n/(\log n)^2$ its bound is $\exp(-\Omega(\epsilon j\log n))$ by the small-intersection estimate in I. For the middle range II §2 applies directly.

In II (8) the only adjustment is to replace $D$ inside the parentheses by $2D$. Indeed after requiring the nominated $j$ slots, the remaining $h=t-j$ indices of the second matching are a uniform sample without replacement outside those $j$ positions. For any $k$ designated slots the fraction of choices with all $k$ private is at most $((T-|S|)/(T-j))^k\le(2D)^k$. In counting exact nominations, first bound the required hits for each eligible pair of index sets, then drop the exclusion of additional common shared indices when summing this upper bound over positions. The hit probability is uniform in those positions. This ordering preserves the exact conditional law of the matching arms. The two cases following II (8) absorb the constant factor and the denominator cost. All exceptional contributions are therefore negligible even multiplied by $T$. This proves the required overlap bound, hence (1) gives $n^{1-\phi+\epsilon+o(1)}$ for the variance. Letting $\epsilon$ decrease gives the upper window of II. The count randomization and the comparison in III are unchanged.

## Exact finite matching estimates

[Indexed](../../../lean/lean-4.34.1/Response/Zigzag/Indexed.lean) uses $T$ uniform independent slots with values in the $b$-sets. For all $s$ with $2(sb+b)\le n$ and all integers $a\ge0$, let $H_s$ count the retained matchings in the truncation above. Put
$$
 c_t=\frac{2b^2(t+1)}n,\qquad
 R_t=\min\left\{1,\binom{t}{(t-a)_+}c_t^{(t-a)_+}\right\}.
$$
Then `Indexed.mean` and `Indexed.square` prove
$$
 \begin{aligned}
 \mathbb E H_s&\ge \binom Ts P_s\left(1-\frac{(T-s)_+q_s}{a+1}\right),\\
 \mathbb E H_s^2&\le\binom Ts P_s^2\sum_{j=0}^s
     \binom sj\binom{T-s}{s-j}R_{s-j}/P_j\qquad(s\le T).
 \end{aligned}
$$
These follow by exposing each constrained slot via a permutation exchanging it with an auxiliary uniform label. `Indexed.joint` proves the exact unfiltered two-matching formula. `Indexed.impacts_bound` charges only a specified subfamily and leaves the other slots unrestricted. The condition $2(sb+b)\le n$ suffices at the cutoff used in III. The finite overlap and moment bounds still require numerical estimates to deduce the whole upper window.

## From the retained count to the unfiltered logarithm

For $X$ uniform on a finite product with iid coordinates, put $M(t)=\mathbb E e^{tF(X)}$. Suppose the deletion contributions $g_i$ satisfy $|t|g_i\le1$ and $\sum_i g_i^2\le V$ pointwise. Then
$$
 \log M(t)\le t\mathbb E F+2t^2V.
$$
Here is a proof by finite sums and halving. For $W=e^{tF}$ let $W_S(x)$ be its average when only coordinates in $S$ are kept from $x$. For $i\in S$ put $d=W_S/W_{S\setminus\{i\}}$ and $B=e^{tF_{-i}}$. Swapping coordinate $i$ with a fresh copy gives $\mathbb E[Bd]=\mathbb E B$. Apply
$$
 W\log d\le W\log(W/B)+B-W+Bd-B,
$$
which follows from $\log u\le u-1$ for $u=Bd/W$. The first three terms on the right total $W(e^{-tg_i}-1+tg_i)\le Wt^2g_i^2$. Sum expectations while deleting the coordinates one at a time. Thus $\mathbb E[W\log W]-M(t)\log M(t)\le M(t)t^2V$.

For the opposite bound compare $W$ with $B'=M(t)e^{tF/2}/M(t/2)$. Since both have the same expectation, $\mathbb E[W\log(W/B')]\ge0$. This gives
$\log M(t)\le2\log M(t/2)+t^2V$.
Iterate down to $u=t/2^k$ and use $\log M(u)\le u\mathbb E F+u^2\max|F|^2$ for $|u|\max|F|\le1$. This proves the bound without differentiating a tilted probability.

Apply it at both signs of $t\ge0$. If $\mathbb EH_s\ge2m>0$ then Cauchy–Schwarz gives $\Pr(H_s\ge m)\ge m^2/\mathbb E H_s^2$. For positive size-$s$ weight $w_s$ the event implies $F\ge\log(w_sm)$. Consequently
$$
 m^2\Pr(F\le\log(w_sm)-d)
 \le \mathbb E H_s^2 \exp(4t^2V-td).
$$
Indeed multiply the two individual exponential Markov bounds and use $M(t)M(-t)\le e^{4t^2V}$. With weights vanishing beyond size $r$ and $w_{j+1}\le cw_j$, use $L=\log(1+c)$ and $V=(1+L)^2r$ by the conditional probabilities in (1). The [formal proof](../../../lean/lean-4.34.1/Response/Zigzag/Entropy.lean) ends in `Indexed.left_tail`, inserting the explicit moment bounds from the preceding section.

## Finite cost of the overlap

[Strong](../../../lean/lean-4.34.1/Response/Zigzag/Strong.lean) proves the final-layer refinement in `System.wide`. For reference, the following gives the numerical inputs of `Indexed.Budget.variance`. Write $p$ for the upper bound on the maximum feasible matching size, $L_0$ for the lower bound on $Z$ on the good event, and $D_0$ for the exceptional price of this lower bound from `Indexed.left_tail`. The probability of exceeding $p$ is at most $\binom T{p+1}P_{p+1}$ by `Indexed.exceed`.

For $l=|S|$, an ordered pair of matchings with sizes $s,t\le p$, overlap $j$ on shared indices and $q$ private slots in the second matching has a four-part code. Record the $j$ common shared slots, the remaining $s-j$ first slots, the $q$ private second slots and the $t-j-q$ remaining second slots. Thus there are at most
$$
 A=\binom lj\binom T{s-j}\binom{T-l}q\binom l{t-j-q}
$$
codes. Using $T$ unrestricted positions for the first arm in place of $T-j$ costs a factor at most $\exp(O(n^2/T))$ at our sizes. This is absorbed by the slack in the exceptional contributions. Retaining $l$ positions in the last factor permits summing over $q$ by Vandermonde's identity without losing a binomial coefficient.

Write $h=t-j-q$ and $m=(s+h-p)_+$. At least $m$ of those last $h$ slots hit the first exclusive vertices. Otherwise too many can be added simultaneously to the first matching. In the joint product of the two functions, embed the first matching in the first copy of the slot set and the second matching in the first or second copy according to membership in $S$. The two images share exactly $j$ coordinates. The same exposure proof as for `Indexed.impacts_bound` now applies. Define
$$
 C_{stjq}=A\frac{w_sw_t}{L_0^2}\frac{P_sP_t}{P_j}
          \min\left(1,\binom hm c_{s-j}^m\right).
$$
Use a common bound $C$ for these numbers whenever $l+k\le T$, $s,t\le p$, $j\le\min(s,l)$, $j+q\le t$, $q\le T-l$ and $j>r_0$. On the good event each of the at most $(p+1)^4$ exceptional types then costs at most $C$ before multiplication by the worst-case overlap $T$. On the remaining types the normalized Gibbs probability is used directly. Hence the overlap hypothesis with bound $r$ follows from
$$
 r_0+T\left((p+1)^4C+2\left[\binom T{p+1}P_{p+1}+D_0\right]\right)\le r.
$$
The Lean statement combines all these estimates for arbitrary size weights satisfying the stated inequalities. The remaining inputs are scalar. It concerns indexed iid labels, prior to randomizing the number of slots and transferring to the graph.

## Scalar verification without locating a limiting packing density

The two estimates on the moments admit a common elementary proof. This dispenses with the asymptotic location $w_*$ of the packing boundary for the upper window. We give constants to explain how much slack each use of the bound consumes.

Write $\ell=\log n$, $\rho=\log(T/n)$ and take
$$
 g\ge1000,\quad 1000g\le\rho,\quad 5\rho\le2\ell,\quad
 1000\ell\le e^g,\quad b\le e^g.
$$
Write $B_i=e^{\ell-\rho+ig}$ and $G_i=e^{\ell-2\rho+ig}$. Let $M_j=\binom Tj P_j$ and take $p\le n$ with $2(pb+b)\le n$ and $M_p\ge e^{-20\ell}$. These are the parameters of the [scalar estimates](../../../lean/lean-4.34.1/Response/Zigzag/Chord.lean).

A useful exact inequality is
$$
 q_u q_v\ge q_{u+v},\qquad P_j^2\ge q_j^j .
$$
For the first inequality compare the factors of the falling factorials for the four remaining sizes $n,n-bu,n-bv,n-bu-bv$, allowing truncation at zero. For the second multiply the inequalities $q_i q_{j-1-i}\ge q_j$ over $0\le i<j$. Thus the following two cases suffice.

* If $q_j\ge e^{40g-2\rho}$ and $B_{10}\le j\le\min(s,t)$, then $\binom sj\binom tj/M_j\le e^{-5gj}$ for $s,t\le p$. Indeed $M_j\ge e^{20gj}$ by $\binom Tj\ge(T/j)^j$. For $j\ge ne^{-5g}$ each numerator costs at most $e^{(1+5g)j}$. For smaller $j$ use $q_j\ge1-(j+1)b^2/n\ge e^{-1}$ and $M_j\ge(T/j)^j e^{-j}$ against $(en/j)^{2j}$.
* If $q_j\le e^{40g-2\rho}$, then $j\ge ne^{-5g}$. The one-step identity $M_{i+1}/M_i=(T-i)q_i/(i+1)$ for $j\le i<p$ gives
$$
 M_j\ge\exp\{(p-j)(\rho-45g)-20\ell\}.
$$
Each numerator with $d=s-j$ or $t-j$ is at most $\exp(ne^{-z}+dz)$ for any $z\ge0$, by the binomial theorem.

For the retained-count estimate take $p-s\ge B_{80}$ and $a=\lceil 2Tq_s\rceil$. For $j\le B_{10}$ one has $P_j\ge e^{-G_{25}}$ by multiplying the simple bounds $q_i\ge e^{-2(j+1)b^2/n}$. When $j>B_{10}$ the first case above is immediate. In the second case $a\ell\le B_{80}$. Write $u=p-j$, $d=s-j$ and choose $z=\log(n/u)\le\rho-80g$. Then $c_d\le e^{4g-z}$. Thus $\binom sj^2R_d/M_j\le1$ by applying the second case and using
$$
 \log R_d\le gd+(d-a)_+(4g-z).
$$
Indeed $2dz-(d-a)_+z\le uz+a\ell$. In the hypergeometric row each term divided by $\binom T s$ is at most $\binom sj^2 R_d/M_j$ by $\binom{T-s}{s-j}\le\binom{T-j}{s-j}$. We obtain the row estimate $\binom T s(s+1)e^{G_{25}}$.

For the shared-slot bound assume $w_sM_s/L_0\le e^{B_{150}}$ for every $s\le p$ and take $j>B_{170}$, $T-l\ge ne^{200g}$. Put $D=(T-l)/T$. The choice of the $j$ common slots costs a factor at most $e^{-Dj}$ relative to $\binom Tj$. The conversion $\binom Tj\binom T{s-j}\le e^{2B_0}\binom Ts\binom sj$ follows by bounding the change of the second factor on replacing its top by $T-j$. In the first case use $\binom{T-l}q\binom l{t-j-q}\le\binom T{t-j}$, and the bound on $C_{stjq}$ follows at once.

In the second case let $u=p-j$, $x=\max\{u,nDe^{-10g}\}$ and $z=\log(n/x)$. Now $Dj\ge B_{195}$, $x\le u+Dj/10$, $x\ge B_{190}$ and $0\le z\le\rho-190g$. Bound
$$
 \binom{T-l}q\binom l{t-j-q}
 \le\binom T{t-j}\exp\{2B_0+g(t-j)+q(10g-z)\}.
$$
This follows by replacing the first upper index by $T$ at price $D^q$ and the second by $T$, and using the conversion above at size $t-j$. With $h=t-j-q$, $m=(s+h-p)_+$ the hit factor contributes at most $\exp(gh+m(4g-z))$. Since $s-j+t-j-m-q\le u$, the net logarithmic cost including the two arm binomials and division by $M_j$ is at most
$$
 6B_0+2B_{150}-Dj+2x+u(z+61g-\rho)+20\ell\le-B_{160}.
$$
This proves $C_{stjq}\le e^{-B_{160}}$ in both cases. See `Params.envelope_ok` and `Params.row_upper`.

## Closing the iid variance estimate

[Independent](../../../lean/lean-4.34.1/Response/Zigzag/Independent.lean) proves `Indexed.Outer.finite`. Write $\ell=\log n$ and $\rho=\log(T/n)$. Assume
$$
 g\ge1000,\qquad 1000g\le\rho\le2\ell/5,\qquad
 5\ell/2\le b\le n,\qquad \max(b,1000\ell)\le e^g .
$$
Let $w_s\ge0$ be supported on $0\le s\le n$, with $w_0>0$ and $w_{s+1}\le c w_s$ for $c\ge0$, $\log(1+c)\le e^g$. For independent copies $X,Y$ of the uniform slot array, the conclusion is
$$
 \mathbb E (F(X)-F(Y))^2 \le B_{220}.
$$

Here is how the auxiliary parameters disappear. Take the first $p$ with $M_{p+1}\le e^{-20\ell}$. Testing $s=\lfloor 2n/(5b)\rfloor+1$ suffices by $P_s\le\exp(-b^2s(s-1)/(2n))$ and the binomial bound. The lower bound on $P_s$ for small $s$ gives $p\ge\lceil B_{80}\rceil$. Maximize $w_sM_s$ over $s\le p-\lceil B_{80}\rceil$. Moving right by one multiplies the product by at most $cT$. Thus taking
$$
 L_0=\tfrac14 w_sM_s \exp(-B_{110})
$$
gives the required uniform price through $p$. In the retained-count lower tail use $a=\lceil 2Tq_s\rceil$ and tilt $e^{100g-\rho}$. The tilt times the log deficit is $G_{210}$, which dominates both the energy cost and the logarithmic second moment cost. In the shared-slot bound take the intersection cutoff $\lceil B_{170}\rceil$ and reserve the last $\lceil ne^{200g}\rceil$ layers. Substitution gives `Params.validated` and the remaining prefactors are absorbed in `Outer.price`. This argument needs only the one-sided bound on successive weights.


## Cost of transferring a smooth test to the graph

Write $\mu=\binom nb2^{-\binom b2}=n^{a+o(1)}$, $1\le a\le4/3$, and $b\sim 2\log n/\log 2$. The [off-diagonal sum](../../../lean/lean-4.34.1/Response/Zigzag/OffDiagonal.lean) of covariances of the visibility indicators is bounded by $n^{2a-2+o(1)}$. In the row for $s$ group the other labels $t$ by $j=|s\cap t|$. The slices $j=0,1$ make no contribution. For $j=2$ the price relative to the number of labels is at most $(2b^2/(n+1-b))^2$. For $3\le j\le b/5$ use $(b^{2}2^{b/10}/(n+1-b))^3$. For $j\ge b/5$ divide instead by $2^{\binom b2}$. The bound for $b-j\ge5$ is $(bn/2^{3b/5-1/2})^5$, and for $1\le b-j\le5$ it is $bn/2^{b-3}$. Thus the ordered sum costs at most $b(\mu n^{-1+o(1)}+\mu^2n^{-2+o(1)})$.

[Ceiling](../../../lean/lean-4.34.1/Response/Zigzag/Ceiling.lean) gives an explicit upper ratio for the truncated critical weights throughout the bracket. At a critical point $y$ the tilted variable $i\in[1,b-1]$ has mean at most $b-2$. Hence $\Pr[i\le b-2]\ge1/b$. Summing $p_i e^y=(i+1)2^i p_{i+1}$ up to $b-2$ shows $e^y\le b^{2}2^{b-1}$, so the extrapolated term $p_b$ is at most $b$. Evaluate the new free energy at the old minimizer, and use the endpoint derivatives of $x\log x-x$ to get
$$
 \frac{w_{s+1}}{w_s}
 \le (K-s)p_b\frac{d_b}{(n-(s+1)b)^b}
 \le nb\frac{d_b}{n^b}(20/19)^b=:C.
$$
This applies whenever both terms are in the cutoff. The one-sided inequality extends across the cutoff. Adding one label increases the log partition by at most $C$. Its square times the covariance bound has exponent $2\tau$, where $\tau=2\log(20/19)/\log 2$ and $2\tau<1/3$. Thus `graph_compare` costs at most $(M+L)n^{2\tau+o(1)}$ for any test with derivative bounded by $M$ and Lipschitz constant $L$ for the derivative.


## Returning to the graph

For every $1<a\le4/3$, every deterministic sequence $K$ in the bracket, and any $W=n^{q+o(1)}$ with $q>1-a/2$, [Sampling](../../../lean/lean-4.34.1/Response/Zigzag/Sampling.lean) proves `Sampling.window`,
$$
 \Pr\bigl(|F(G)-c|\ge W\bigr)\to 0.
$$
Here $F$ uses the actual independent $b$-sets of $G(n,1/2)$ and the truncated critical weights. The deterministic $c$ is the mean in the iid model with $\lceil\mu\rceil$ slots. No comparison to the chromatic number enters this statement.

Use the [test function](../../../lean/lean-4.34.1/Response/Zigzag/Test.lean) $\psi(x)=1-(1+((x-c)/W)^2)^{-1}$. It dominates half the tail indicator and is bounded above both by one and by $(x-c)^2/W^2$. The derivative and its Lipschitz constant are bounded by $2/W$ and $6/W^2$, respectively.

An important point is that the [centers](../../../lean/lean-4.34.1/Response/Zigzag/Center.lean) $c_k$ for different slot counts need to agree to the required precision. Deleting any slot from the uniform array leaves the uniform array of size one less. Summing deletion costs and using that at most $n$ slots are occupied gives
$$
 (k+1)|c_{k+1}-c_k|\le (1+\log(1+C))n.
$$
For $\mu/2\le k\le 2\mu$ put $D=2(1+\log(1+C))n/\mu$. Then $|c_k-c|^2\le2(\mu+(k-\mu)^2)D^2$ for $\mu\ge1$.

Choose $g=\delta\log n$, $B=e^{-g}$ with $\delta>0$ small enough that $1+1000\delta<a$ and $2+221\delta-a<2q$. For these $k$ use $\rho=\log(k/n)$ in the iid variance estimate. Eventually $2B_{220}\le BW^2$, $4\mu D^2\le BW^2$ and $4\le B\mu$. The iid test expectation is at most
$$
 2B(1+(k-\mu)^2/\mu).
$$
A uniform $k$-subset of labels costs at most another factor two. Indeed, each subset has $k!$ injective orderings and the chance of an injection is at least $1/2$ by $2k^2\le\binom nb$. The indexed sum on an injective array agrees with the subset sum by taking images of matchings. Outside this range of $k$ the bound already exceeds one. Averaging the resulting majorant over the independent Bernoulli labels costs at most $8B$ by the exact binomial second moment. Finally the graph tail is bounded by
$$
 16B+n^{2\tau+o(1)}(2/W+6/W^2)=o(1).
$$


## The second size and the median

[MixedWindow](../../../lean/lean-4.34.1/Response/Zigzag/MixedWindow.lean) handles the two-size partition with a cutoff $m^2\le n$ on the number of $(b+1)$-sets. In the narrow bracket the remaining parameters after deleting $t$ such sets are still admissible. Evaluate the residual free energy at the original minimizer. The tangent estimates, $y\le4+2b$ and $|\log Z_b(y)-\log(K-s)|\le S$ with $S=b(4+2b)+48+\log n$, charge at most $t(S+(b+1)(4+2b))$ on the log scale. Keeping the empty second layer and summing the upper bound over all its possible subsets gives
$$
 0\le F_{\rm mix}(G,K)-F(G,K)
 \le X_{b+1}(G)\bigl(\log 2+S+(b+1)(4+2b)\bigr).
$$
The expectation of this upper bound is $n^{a-1+o(1)}$ whenever $\mu_{b+1}=n^{a-1+o(1)}$. Thus `Mixed.window` gives the same unconditional graph window at every $1<a\le4/3$, including the transition.

To transfer the result assume the comparison in `Tilt.MixedComparison`. We record the argument because the comparison point may depend on the graph. The single-layer log sum increases by at least $L-K$ from $K$ to $L\ge K$. Indeed, at the minimizer for $L$ one of the last 24 terms has mass at least $1/48$, implying $e^y\ge2^{b-25}/48\ge en$ eventually. Thus $Z_b(y)\ge e^y$ and $\log Z_b(y)-\log(L-s)\ge1$. Evaluating at this minimizer for both weights and using the tangent inequality proves the claim term by term.

Fix a median $M$ of $\chi$ and evaluate the window only at $M$ projected to the narrow bracket. Outside the three exceptional events for the comparison, the second size and the single-layer window, take graphs $G,H$ with $\chi(G)\le M\le\chi(H)$. If the comparison tolerance is $r$, the two comparison points are on their respective sides of the projected median up to an error $r$. The lower slope estimate, with the upper Lipschitz bound $S$ for the possible overshoot, gives
$$
 \chi(H)-\chi(G)\le4W+r(4+2S).
$$
When the total exceptional probability is less than $1/2$, there is a good graph on each side. This bounds the distance of every good graph from the median. Combined with the lower side and the elementary endpoint estimate, `Mixed.low_phase` gives `LocalWindow` for limiting phase $0\le\phi\le1/3$ under precisely the stated mixed comparison and cutoff. Verifying that comparison remains separate.
