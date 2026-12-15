# From deleted outputs to a finite remainder bound

[uniform_star](../../../lean/lean-4.34.1/Response/Regular/UniformStar.lean) applies the [finite slot expansion](SLOT-EXPANSION.md) to the actual normalized capped test in [POINTWISE](POINTWISE.md). Its conclusion bounds the local logarithmic remainder by a nonnegative finite expression. Estimating the size of that expression for regular labels, and controlling the exceptional labels separately, remain open.

## The exact conditional product

Use $d=n+1$ for the number of slots. Given a centre $a$ in one copy, let $l_a=1-p$ for a hard colour and $l_*=1$. The kernel times the independent incoming marginal is the planted letter law restricted to permitted inputs and divided by $l_a$. With a hard centre use the hard rule with both required and switchable sets equal to all other hard colours. With a wildcard use the soft rule on the full hard palette.

[StarRule](../../../lean/lean-4.34.1/Response/Regular/StarRule.lean) verifies the resulting event. On the hard event deleting a slot changes the outgoing letter precisely when that input is a hard singleton. On the wildcard event deletion leaves at least two missing colours. Thus [StarMark](../../../lean/lean-4.34.1/Response/Regular/StarMark.lean) identifies the actual outgoing letter with the masked centre in both cases.

Now let $a,b$ be paired labels. Denote by $\mu^0$ the independent centre law and by $\mu$ the independent port law. With $J$ the tensor kernel put
$$
 P_a(b)=J_{ab}\mu_b,\qquad
 L_a=\frac{(l_{a_1}l_{a_2})^d}{Z(p,k,d)^2\mu^0_a}.
$$
The exact product is $G_a(z)=L_a$ times the paired moment for the two rules above using the weights
$$
 f_i(b,s,t;z)=P_a(b)+zP_a(b)\big(T_{a^{s,t},b}-1\big).
$$
Here $a^{s,t}$ is the centre with the flagged entries replaced by wildcards. The proof in [SourceWeight](../../../lean/lean-4.34.1/Response/Regular/SourceWeight.lean), [PairWeight](../../../lean/lean-4.34.1/Response/Regular/PairWeight.lean), [StarTestFactor](../../../lean/lean-4.34.1/Response/Regular/StarTestFactor.lean) and [StarPinMoment](../../../lean/lean-4.34.1/Response/Regular/StarPinMoment.lean) includes the passage from valid planted words to all input words. In particular the unperturbed factor is $P_a(b)$ even at a switched position.

## A concrete upper bound

On every centre with positive empirical mass there is a positive-weight empirical word. Every used port has positive table mass, so every test entry on that word is positive. Its planted weight is positive as well. Consequently $G_a(0)=1$ and $G_a(1)>0$ by [TestedEndpoints](../../../lean/lean-4.34.1/Response/Regular/TestedEndpoints.lean).

Let $s(a)$ count wildcard coordinates. The bounds $kZ(p,k,d)\ge1/2$, $k^2(1-p)^d\le2$ and $\mu^0_a\ge1/(32k^2)$ give $L_a\le512k^{2s(a)}$ by [PinScaleBound](../../../lean/lean-4.34.1/Response/Regular/PinScaleBound.lean). For codes $u,v$ and affine slot sums $A_i+zB_i$ define
$$
 C_a(z)=\sum_{u,v}\left|w_uw_v\sum_{i\ne j}
 B_i B_j\prod_{h\ne i,j}(A_h+zB_h)\right|.
$$
This is [pinCost](../../../lean/lean-4.34.1/Response/Regular/PinCost.lean). At some common $0<z<1$, the exact Taylor identity and $\log x\le x-1$ imply
$$
 \log G_a(1)-G'_a(0)\le256 k^{2s(a)} C_a(z).
$$
[StarBounds](../../../lean/lean-4.34.1/Response/Regular/StarBounds.lean) and [UniformStar](../../../lean/lean-4.34.1/Response/Regular/UniformStar.lean) verify all the input conditions uniformly for every coupling with symmetric port table in the fixed-point window. This step requires neither the low-overlap cutoff nor the entropy feasibility assumption. Both remain available when proving (Q).