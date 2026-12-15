# The count-ratio calculation on finite sockets

We give the exact normalization for the local-limit input in [Marked Pairings, §2](MARKED-PAIRINGS.md) and [Warning I, §3](WARNING-REDUCTION.md). In the Lean proofs [Pairings](../../../lean/lean-4.34.1/Response/Regular/Pairings.lean) and [WarningRatio](../../../lean/lean-4.34.1/Response/Regular/WarningRatio.lean) all sums are finite.

Take a finite alphabet $\mathcal A$ and a set of sockets $I=E\times\{0,1\}$, with $|E|=dn/2$. A uniform permutation $\sigma$ puts the sockets into the ordered pairs $(\sigma(e,0),\sigma(e,1))$. Each unordered matching has $2^{|E|}|E|!$ preimages. Write $C(w)$ for the histogram of a word $w\in\mathcal A^I$. For every positive vector $p$ on $\mathcal A$ and every table $\mu$ write
$$
 P_0(c)=\sum_{C(v)=c}\prod_i p(v_i),\qquad
 P_e(c)=\sum_{C(v)=c}\prod_e\mu(v_{e,0},v_{e,1}).
$$
They are probability masses when $p,\mu$ are probability laws. The algebra does not require normalization.

The identity [port_ratio](../../../lean/lean-4.34.1/Response/Regular/Pairings.lean) reads
$$
 \mathbb E_\sigma\prod_e
 \frac{\mu(w_{\sigma(e,0)},w_{\sigma(e,1)})}
 {p(w_{\sigma(e,0)})p(w_{\sigma(e,1)})}
 =\frac{P_e(C(w))}{P_0(C(w))}.
$$
To prove it, choose for each letter a bijection between the corresponding fibres of any two words of the same histogram. Their union is a socket permutation. Thus the permutation average on the left is constant on that histogram. Multiply by $P_0(C(w))$, distribute the sum over words and interchange the sums. For each permutation reindex the word by it. The factors of $p$ cancel, leaving $P_e(C(w))$.

For the warning specialization let $\bar a$ be the reversal, $\theta(a)$ the mass of the incoming letter and $q p(a)=\theta(a)\theta(\bar a)$. Take $\mu(a,b)=p(a){\bf1}_{\bar a=b}$. Let $\mathcal X$ be any finite family of candidate star assignments, with port word $w_x$ in assignment $x$. If $Y$ counts those compatible with the random pairing, [warning_ratio](../../../lean/lean-4.34.1/Response/Regular/WarningRatio.lean) yields
$$
 q^{|E|}\mathbb E Y=\sum_{x\in\mathcal X}
 \left(\prod_i\theta(w_{x,i})\right)
 \frac{P_e(C(w_x))}{P_0(C(w_x))}.
$$
Indeed a matched pair contributes $q$ after multiplying by its incoming weights, and an unmatched pair contributes zero. Divide both sides by $Z_d^n$. On the right this is exactly independent sampling of valid stars, restricted to $\mathcal X$. On the left the factor becomes $\exp(-n\Sigma)$. The same identity on the product alphabet gives the second moment with two separate restrictions. The Gaussian evaluation of the remaining count ratio and the short-cycle tilt still require §§3–5 of Marked Pairings.