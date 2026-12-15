# The exact warning transition

Write $d=n+2$ throughout this note. Thus there are $n$ unmarked inputs after two slots are fixed. Put $\theta_i=p$ for a hard colour and $\theta_*=\alpha=1-kp$. Let $Z_s$ and $Y_s$ be the probabilities that at least one and at least two colours respectively are absent from $s$ independent inputs. Use the fixed point $Y_{n+1}=\alpha Z_{n+1}$, with positive letter masses and positive $Z_{n+1}$. Write $R_s$ for the probability that exactly **one specified** colour is absent and $T_s$ for the probability that the set of absent colours is **a specified pair**.

## A transition with two distinguished slots

On an active state $(b,a)$ take a fresh input $y$ and an independent vector $x$ of $n$ inputs, all with law $\theta$. Let $G(y,x)$ be the signal of these inputs. It is defined only when at least one colour is missing. A singleton missing set yields its unique colour and any larger missing set yields the wildcard. The action of the [port transition](SLOT.md) is
$$
 (Kv)(b,a)=\frac{\mathbb E[\mathbf1_{\{G(y,x)=a\}}v(G(b,x),y)]}{Z_{n+1}\theta_a}.
$$
The indicator requires a defined signal. Its event together with compatibility of $b,a$ ensures that $G(b,x)$ is defined too. [Channel.action](../../../lean/lean-4.34.1/Response/Regular/ChannelRest.lean) proves this formula from the two-slot law. The row at each forbidden state vanishes, and every active row sums to one and gives no mass to forbidden states.

Set $D=T_n/Z_{n+1}$. Use the observables of [the replica calculation](REPLICA.md). Subtracting the stationary projection changes none of the differences on active rows.

* Compare $(i,j)$ and $(*,j)$ with $i\ne j$ hard. If $x$ misses just $j$, the added $i$ has no effect. If $x$ misses two colours they must be $j$ and $y$. Only $y=i$ changes the output. The numerator difference is $pT_n h_{ji}$, hence the hard update is $Dh_{ji}$.
* Assume the hard differences vanish. In comparing $(i,*)$ and $(*,*)$ a hard $y$ contributes nothing. When $y=*$ the output changes precisely on missing sets $\{i,j\}$ with $j\ne i$, giving the soft update $D\sum_{j\ne i}u_j$.
* When the soft differences vanish too, $v$ depends only on the second coordinate on the active states. The conditional probability of $y=i$ in the row $(*,j)$ is zero for $i=j$ and $b=(R_n+T_n)/Z_{n+1}$ otherwise. The probability in row $(*,*)$ is $\gamma=p(Y_n-(k-1)T_n)/(\alpha Z_{n+1})$. Thus the base update is $(b-\gamma)\sum_i w_i-bw_j$. The projected action at $(*,*)$ kills functions constant on all active states.

See [Channel.laws](../../../lean/lean-4.34.1/Response/Regular/ChannelLaws.lean) for the combined result.

## Finite estimates without asymptotic expansions

Adding one letter to $n$ inputs gives
$$
 R_{n+1}=(1-p)R_n+(k-1)pT_n,\qquad
 Y_{n+1}=Y_n-k(k-1)pT_n.
$$
Since $R_{n+1}=p Z_{n+1}$, the two nontrivial row probabilities reduce to
$$
 b=\frac{p+\alpha D}{1-p},\qquad \gamma=p(1-(k-1)D).
$$
The inclusion $\binom{k}{2}T_n\le Y_n$ now gives $k(k-1)(1/2-p)D\le\alpha$. If $k\ge20$ and $k\alpha\le1$, we have $0\le kD\le4/k^2$, $0\le b\le2/k$ and
$$
 |k(b-\gamma)-b|
 =\left|\frac{(k-1)(1-kp^2)D-\alpha p}{1-p}\right|
 \le20/k^2 .
$$
Consequently $20(d-1)<k^2$ suffices for both spectral tests. The lower endpoint $p\ge(1-3/(5(k-1)))/k$ implies $k\alpha\le1$.

## Sharp consequences

[Channel.ratio and Channel.traces](../../../lean/lean-4.34.1/Response/Regular/ChannelSpectrum.lean) prove the ratio and trace identities for the concrete spectrum, with $d-1$ replacing the branching factor in [the replica calculation](REPLICA.md). With $d-1\ge2k$, [Channel.first_limit](../../../lean/lean-4.34.1/Response/Regular/ChannelSharp.lean) gives the central first-moment asymptotic. Under the low-overlap bound at $5\delta$, Channel.second_limit gives the upper bound with sharp constant for the entire low-pair count. These conclusions require no further matrix positivity or spectral hypothesis. Tilted cycle restrictions and the conversion to high probability are separate steps.