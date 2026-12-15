# XXV. A posterior on a planted warning socket forgets the reverse label

**South, internal proof draft.** This is the main transmission issue for the planted approach. The two directed half-tree labels at a matched socket are not merely independent decorations of the pair of warning bits. They affect the conditional sampling of an entire word. We prove a one-sided reporting statement for **every** solution of the channel recursion in [XXIV](TYPED-PLANTING.md), before optimizing its value.

## 1. The marked tree, its truncations and the statement

Use the AV-selected scalar zero $\alpha_\star$, $\lambda=3\alpha_\star/2$, $\pi$ from [XVI](TRANSVERSE.md), and the marked tree of [North II §1](../estimates/SOFT-COVER.md). The **bare** factor tree includes orders and signs. A variable has $\operatorname{Pois}(2\lambda)$ slots with independent fair signs. A clause has three slots. In the edge law the two halves are independent before the bits are added; the incoming position in each root is uniform and the variable degree is $1+\operatorname{Pois}(2\lambda)$. These rules use variable density one and clause density $\alpha_\star$; the common slot density is $2\lambda$. The sign is on the variable slot. There is no weighting of the bare tree by compatibility.

Each half has an outgoing bit and a cavity probability $X$ for it, measurable in that bare half by [XXI](ENDOGENY.md). At a clause the bit is the product of the two other incoming bits, with field the product of their fields. At a variable the bit is one if another slot of opposite sign has an incoming hit. In its cavity, with the parent deleted, condition independent incoming bits on no hits of both signs. Put
$$
 A=\prod_{\rm opposite}(1-X_i X_i'),\quad D=\prod_{\rm same}(1-X_i X_i'),
 \qquad W=A+D-AD,\quad
 U=(1-A)D/W,\quad V=(1-D)A/W,\quad C=AD/W .
$$
Here $X_i,X_i'$ are the other variable fields in each child clause. The outgoing field is $U\sim\pi$. Conditional on the bare tree the two bits $i,j$ at an edge of half-fields $X,Y$ have probability
$$
             \frac{b_i(X)b_j(Y)\mathbf1_{\{ij=0\}}}{1-XY},
     \qquad b_1(x)=x,\quad b_0(x)=1-x .                                \tag{1}
$$
Equivalently at a vertex condition the independent incident inputs on legality (no opposed hits, or no all-one clause), then form all outputs. Removing one slot factors the normalization into the cavity normalization and $1-XY$. Given the two edge bits, the sides can be continued independently, each by its cavity law conditional on its own outgoing bit. Indeed legality with the returning input requires only $ij=0$ in addition to cavity legality. This verifies consistency of the specifications and exactly the marginal used in North II. The moments $E(1-X)^{-a}$ are finite at each fixed $a>0$ on both sides: start with XVI's inverse first moment and double orders using $1-xx'\ge\sqrt{(1-x)(1-x')}$, $1-U=A/W\ge A$ and the Poisson product formula.

For an integer $d\ge1$ truncate each **bare** half-tree to $d$ generations of centres (depth zero is empty). A centre includes its type, its distinguished slot and the subtrees on the other slots; thus its truncation is a deterministic function of that data and the incoming truncations of order $d-1$. The common symbol of XXIV is the pair of directed truncations and their two bits, in a fixed order by sides. Take the exact single-vertex word marginals of the preceding tree as $\pi_t$, where the public variable type is its degree and sign vector, and the clause has one public type. These obey (1) of XXIV by edge bias. Their alphabets are countable; here we merely study channels satisfying that recursion, not claim the finite theorem for infinite alphabets.

On either orientation, write $(T,i)$ for the outgoing half and $(U_0,j)$ for the reverse half, with $T,U_0$ the $d$-truncations. Let $R_a(dq\mid T,i,U_0,j)$ denote the XXIV report law, conditional on the edge symbol. Its observation is the posterior vector $q$. Write $R_a^\circ(dq\mid T,i)$ for the same conditional law averaged over the reverse side **in the edge law**.

**Theorem.** At every channel fixed point the report determines $T$. Uniformly in such fixed points,
$$
       E\|R_a(\cdot\mid T,i,U_0,j)-R_a^\circ(\cdot\mid T,i)\|_{\rm TV}
                         \longrightarrow0\qquad(d\to\infty).           \tag{2}
$$
The average uses (1), not the cavity bit law. In particular the posterior need not be a function of the prior probability $X$ alone.

To see the first assertion use the generative form of XXIV's recursion. A random edge on side $a$ comes from a size-biased type and a uniform position there. Draw the full word, and at the other positions use conditionally independent opposite reports. Given the type, position and those reports, output the posterior of the symbol on the distinguished edge. Repeating to a finite depth is exact at a fixed point, including conditional on the initial symbol, by the elementary posterior formula. The word transitions in this sampling are the **one-edge Markovization** of the true marked tree. The report knows the type and position since it has posterior support only on compatible symbols. Inductively it knows the next generation of the outgoing bare half if each incoming report knows the preceding generation. Hence it knows all $d$. We must still rule out information about the other half.

## 2. A square-summable cost of changing one remote bare branch

Use squared Hellinger distance without a factor of one-half:
$$
        d_H(x,z)^2=\sum_{i=0}^1(\sqrt{b_i(x)}-\sqrt{b_i(z)})^2 .
$$
In an independent bare half-tree, for each directed descendant path of length $r$ replace the half **at its end** by an independent half and recompute the resulting field at the start, denoted $Y^{(p)}$. We claim
$$
          \sum_{r\ge0} E\sum_{p:\,|p|=r}
                         d_H(Y,Y^{(p)})^2 <\infty.                    \tag{3}
$$
Paths do not use the distinguished incoming slot. Each summand is for a separate one-branch change.

For a pair of generations starting at a variable the two possible maps from one varied descendant field $x$ have the form
$$
       F_+(x)=(U+xb C)/(1-xbV),\qquad
       F_-(x)=(1-xb)V/(1-xbV).
$$
Here $b\sim\pi$ is the sibling and $(U,V,C)$ the independent off-path star (choose the target sign accordingly). The squared derivative kernel
$$
             S f(x)=2\lambda E\sum_\pm F_\pm'(x)^2 f(F_\pm(x))
$$
has $S h\le .974 h$, $h(x)=1/(1-x)$ by [Abstraction IV](../derivative/NULL-CERTIFICATE.md) with the input table of XVI. The coefficient $2\lambda$ for **each** sign is Poisson marking times the two possible child positions. For a zero field constant in $x$, take its contribution to a derivative norm to be zero.

We also have $S h_*\le .98 h_*$ on $0<x<1$ with $h_*=h+\eta/x$ for a sufficiently small constant $\eta>0$. In fact
$$
 \lim_{x\downarrow0}x S(1/z)(x)=2\lambda E[b(1-V)\mathbf1_{\{U=0\}}]<.2 .
$$
For the positive map the derivative is $b(1-U)(1-V)/(1-xbV)^2$ and $U+xb C\ge xb(1-V)$; the negative map has absolute derivative $bV(1-V)/(1-xbV)^2$. These give dominated convergence at zero, and a uniform finite bound for $S(1/z)$ away from zero using the inverse moments of $1-b$. For the numerical inequality $s=\Pr(U>0)=1-e^{-\lambda s^2}$ and $s\ge E U>.42$ imply $s>.99$ by iterating the right hand side from $.42$. This proves the asserted perturbation by first restricting near zero and then making $\eta$ small.

Composition along a path now proves (3). In both parities and starting sides the expected sum of squared path derivatives at starting argument $x$, times $h_*$ of the resulting field, is at most
$C_0(.98)^{\lfloor r/2\rfloor}h_*(x)$. For even variable paths this is $S^{r/2}$ by successive Poisson marking. Any unmatched single generations at either end cost a bounded operator on the same majorant (absorb one lost factor $.98$ into $C_0$). A clause multiplies by $b$, so this follows using $b^2/(xb)\le1/x$. A variable with one incoming **clause** argument uses the displayed maps with $b=1$. For the positive sign $1-F_+(x)=(1-U)(1-x)/(1-xV)$, and for the negative sign $1-F_-(x)=(1-V)/(1-xV)$; the same zero estimates and the inverse moments of $1-U,1-V$ give the bound.

For clarity, a path map $G$ takes $x$ at its remote end to the start. Bound the difference of its two square-root probabilities by integrating their derivatives over the entire interval $0<x<1$. Their squared derivative sum is at most $C_1 G'(x)^2 h_*(G(x))$. Minkowski in the expected counting measure of paths bounds the square root of the $r$th sum by $C_2(.98)^{\lfloor r/2\rfloor/2}\int_0^1\sqrt{h_*(x)}dx$. The latter integral is finite, including changes from the atom at zero. This proves (3).

## 3. What the exact transition can read about the reverse truncation

Here and below the variables in (1) include fresh real fields consistent with their finite truncations when needed. Let $P_c$ be the one-step **cavity** sampling rule on the forward half conditional on $T,i$: start with its ordinary bare half, sample the child incoming bits by their cavity probabilities conditioned on local cavity validity, and condition on its outgoing bit $i$. Retain the type and position, the incoming child labels to depth $d$, the incoming bits and, as auxiliary data, the exact forward field $X$. Write $\mu$ for the ordinary conditional law of the reverse field $Y$ given $U_0$, and $\mu^j=b_j\,\mu/\mu b_j$. Then the actual transition on this data given $T,i,U_0,j$ is
$$
         \frac{g_\mu(X)}{P_c g_\mu}\,dP_c,\qquad
         g_\mu(x)=\int\frac{\mu^j(dy)}{1-xy}.                         \tag{4}
$$
The other outgoing labels and bits are determined from the type, the incoming data and the reverse symbol. Formula (4) follows from (1) and conditional continuation: only the reciprocal compatibility remains after the two individual bit factors. The auxiliary field need not be retained between transitions. In particular the process used here does not assume independence of the finite truncated branches under a posterior.

Now conceal a specified descendant half in $U_0$ at distance $r<d$ (at $r=0$ conceal the entire reverse half). Let $\nu$ be the law conditional on just the remaining truncation. For a coupling of $\mu,\nu$, put $\mathcal D=E d_H(Y,Y')^2$. We have, with $W_1$ on $[0,1]$,
$$
                  \sum_j \mu b_j\, W_1(\mu^j,\nu^j)^2
                            \le C_3\mathcal D .                     \tag{5}
$$
Indeed, first tilt the coupling by $b_j(Y)/\mu b_j$; the squared displacement cost is bounded by $E|Y-Y'|^2/\mu b_j$. Changing the tilt to $b_j(Y')/\nu b_j$ costs total variation at most twice the $L^2$ difference of the unnormalized square roots divided by $\sqrt{\mu b_j}$, by normalization in $L^2$. This proves (5) since $|Y-Y'|\le 2d_H(Y,Y')$. Zero conditional masses on unused branches can be assigned arbitrarily.

For fixed $T,i$ put $X,X'$ iid under $P_c$ and $B=\max((1-X)^{-1},(1-X')^{-1})$. The relative entropy of the transition (4) against the one using $\nu$, **multiplied by $P_c g_\mu$**, is at most
$$
       C_4(P_c(1-X)^{-1})\, E_{P_c^{\otimes2}}[B^8 (X-X')^2]\,
                              W_1(\mu^j,\nu^j)^2 .                   \tag{6}
$$
One can increase the power $8$ to $12$ throughout without change to the argument. To see this, use the chi-square bound on entropy. The resulting expression is
$$
 \frac{P_c g_\nu}{P_c g_\mu}
       \inf_a P_c\!\left[\frac{(g_\mu-a g_\nu)^2}{g_\nu}\right].
$$
Use $a=g_\mu(X')/g_\nu(X')$. All $g\ge1$; on the interval in question $g\le B$, $|g'|\le B^2$, $|g_\mu-g_\nu|\le B^2 W_1$ and $|g'_\mu-g'_\nu|\le 2 B^3 W_1$ by differentiating in both variables. Thus the numerator before squaring is bounded by $3 B^4 |X-X'|W_1$, as claimed.

Under the single edge law, the joint mass of $(T,i,U_0,j)$ is the product of the two bare truncation masses times
$$
          E[b_i(X)\mid T]\;(\mu b_j)\;\mathbf1_{\{ij=0\}}\;P_c g_\mu .
$$
Consequently (6) has a vanishing **forward** factor after integration: under the ordinary cavity law of $T,i$,
$$
     E\!\left[(P_c(1-X)^{-1})
           E_{P_c^{\otimes2}}B^8(X-X')^2\right]=o_d(1).              \tag{7}
$$
The conditional variance of $X$ given $T,i$ tends to zero by measurability on the entire bare half; all the powers multiplying it are uniformly integrable by §1 and Hölder. There is no conditioning on the size of the *reverse* neighbourhood in (7).

## 4. Following all the branches at once

Generate the report at the starting socket by the exact channel recursion unrolled $d$ steps, with original reports at its frontier. Hold the starting reverse bit $j$ fixed. In a comparison sampling procedure **do not look at the initial reverse truncation**. At every step $r<d$ replace (4) by its version with the ancestral half concealed, that is, use $\nu$ of §3 at the path of length $r$ going back to the starting edge. The required remaining truncation uses only the exposed types and the off-path labels. Reverse bits are still computed exactly from the initial $j$ and the other inputs. By step $d$ the initial reverse label has been shifted out altogether. The same posterior evaluation functions of the child reports, type and position are applied in both procedures (use any fixed values if undefined). Thus the comparison report law does not use $U_0$.

The chain rule for relative entropy bounds the cost by the sum of the step costs under the **original** sampling, including the auxiliary fields. At step $r$ an expectation over all descendant edges, starting with a random edge of one fixed orientation, equals an expectation at the corresponding final edge law summed over reverse paths of length $r$. This is the usual path reversal, here directly from (1) of XXIV: in each step multiply the conditional probability of the next word by the current edge mass, cancelling the single-edge denominator; summing over distinct incoming and outgoing positions of that word is invariant under their interchange. The same argument iterated gives the path identity. For $r<d$ all these reverse paths are read from the reverse truncation itself. This is why the forward $o_d(1)$ in (7) is not multiplied by a bare expected population.

For each reverse path couple the full and concealed conditional fields by retaining the actual full half and resampling only the designated descendant from its unconditioned bare law. Given the full truncation this couples $\mu$ and $\nu$: the other half-tree extensions are independent, and the path above the replacement is already specified. Integrating (5) now costs at most the $r$th term of (3) times a constant. In detail multiply (6) by the edge masses just displayed, drop $\mathbf1_{\{ij=0\}}$, sum first over $i$ on the forward side and $j$ on the reverse side, and then sum over the reverse paths. Thus the **whole** expected entropy cost is at most a constant times (7) times (3), tending to zero. This also works with random finite degrees by the nonnegative chain rule, or by stopping the exploration before any prescribed total number of vertices and then increasing that number.

Pinsker and the triangle inequality, averaging the comparison report over $U_0$ conditionally, give
$$
 E\|R_a(\cdot\mid T,i,U_0,j)-R_a(\cdot\mid T,i,j)\|_{\rm TV}=o(1).   \tag{8}
$$
In particular no argument here requires that the boundary channel be insensitive to a small numerical change of a tree label. It is permitted to read that label exactly.

## 5. The remaining reverse bit

We first record a finite-window fact used twice here. At every fixed radius, the discrete word process of §1 tends, as $d\to\infty$, to the genuine marked-tree law on bare types and bits. In particular this assertion uses the **unbiased** edge-rooted law if viewed from a socket. To verify it, condition on a directed edge symbol. In the true law the two forward and reverse experiments are independent given the complete bare halves and the two bits. Conditional probabilities of any fixed finite half-window given the two truncated labels and bits converge in $L^1$ to the corresponding full-data conditional probabilities by the martingale theorem. Induct on window radius: after the first word, replace the conditional probabilities at each child by their full-data limits under the true tree. The averaged error goes to zero, since the single-word law with its incident edge symbols is exact. For precision, a bounded error tending to zero in $L^1$ at a random directed edge also has vanishing integral summed over the children at the first step: truncate the first degree, use the edge marginal and the bound by the truncated degree, then remove the truncation using its integrable size-biased tail. The product of the full-data continuation probabilities is the true conditional probability given that word and complete bare data. Averaging back to the starting truncated data closes the induction. This argument applies to a fixed cylinder, then to the countable discrete finite windows by tightness, and to vertex roots by one more step.

Only $i=0$ admits both values of $j$. We may compare them with a **common** reverse truncation. On the forward side use the unnormalized law $\Pr(T) E[1-X\mid T]$; on the reverse side use the probability proportional to $\Pr(U_0) E[Y(1-Y)\mid U_0]$. Their product is bounded by a constant times each of the two edge sublaws with $(i,j)=(0,0),(0,1)$, by (1); the reverse normalization is strictly positive. Conversely the forward marginal summed over both $j$ at $i=0$ is at most $E(1-Y)^{-1}$ times the indicated forward law. Thus (8) reduces the comparison of the two averaged channels to a comparison at this common starting pair.

Unroll the two channels to a **fixed** distance $R$ for now. Replace all transitions there by $P_c$ in (4), retaining the actual reverse bits and the deterministic label shifts. The averaged error in total variation tends to zero. Indeed (6) with comparison function identically one has the same bound with the last factor replaced by one; (7), the path reversal and the finite expected number of reverse paths at fixed distance suffice. The domination just proved transfers this estimate to the common starting pair. Now the two experiments use identical random incoming data throughout that window. Their continuation reports can be coupled identically unless the change of the initial reverse bit travels all the way to the frontier. The labels themselves are identical. By the preceding finite-window fact and the same domination, the limiting probability of travel is bounded by a constant times that in the true marked tree with the original output zero. This event can be tested by the finite window, applying the deterministic Boolean rules with the initial incoming bit changed. The true edge law at output zero is in turn dominated on the forward half by $E(1-Y)^{-1}$ times its cavity law with output zero.

Here is the bound for travel in the latter law. With a distinguished parent at a variable, a change through it can reach a child clause only on the opposite sign and only when **all** hits are absent. Indeed output zero towards the parent excludes all opposite hits, and any other same-sign hit masks the change. At a clause the other variable sibling must send a one and the variable reached must send a zero. A changed bit always meets a reverse zero on a transmitting edge. This is the same transfer as the initial two-clause part of North II.

For a forward variable half $\mathcal T$ let $G_n(\mathcal T)$ be the conditional cavity mass of output zero and travel through at least $n$ variable–clause steps to another variable; $G_0=1-X$. By Poisson marking, for a nonnegative test $H$,
$$
 E[H(X)G_{n+1}]\le E[G_n\,(\mathcal K H)(X)],\qquad
 \mathcal K H(x)=2\lambda E\!\left[
       \frac{C b}{1-x b V} H\!\left(\frac{U+xb C}{1-x b V}\right)\right]. \tag{9}
$$
Indeed mark the opposite clause and the continuing variable in it. Without the marked clause the event requires a soft centre, of mass $C$, and in the marked clause the continuing mass $G_n$ and sibling mass $b$ already ensure a miss. Inserting the clause changes the normalizer by $1-x b V$ and the field by the indicated map. This proves (9) without assuming independence after conditioning. The witness $1\le H(x)\le(1-x)^{-1}$ of [North II §4](../estimates/SOFT-COVER.md), using [XVI](TRANSVERSE.md), gives $\mathcal K H\le .97 H$ (take no assignments yet). Hence $E G_n\le .97^n$. Starting at a clause instead costs at most two possible first continuations into variables.

Letting first $d\to\infty$ and then $R\to\infty$ proves that the two $j$-channels in (8) differ by vanishing average total variation on the forward law at $i=0$. This proves (2).

**Use.** The real-field squared derivative bound controls the **reverse bare structure**, while the full-revelation bound controls the **reverse Boolean message**. Either in isolation would leave an extra channel in the graph entropy calculation. The next step is to pass the observed entropy bound to a scalar posterior experiment, without an error proportional to the entropy of the growing bare labels.
