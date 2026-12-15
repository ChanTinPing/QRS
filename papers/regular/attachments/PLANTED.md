# The planted port law from the word measure

Fix a finite set of $k$ colours. Let $\vartheta$ give mass $p$ to each colour and $1-kp$ to the wildcard. A word has the product weight. The planted law on words of length $d+1$ restricts to words missing a colour and divides by $Z_{d+1}$. Here $d$ is the number of **other** inputs at a selected port. The graph degree in this note is $d+1$.

## Occupancy and output

For a designated colour set $S$ with $r$ members, prefixing the word by a letter $b$ replaces $S$ by $S\setminus\{b\}$ in any test on the number of missing colours. The total weight of the cases $b\in S$ is $rp$. This proves the one-step recursion for the actual finite product measure. The initial conditions identify the probabilities of at least one or two missing colours with $Z(p,r,d)$ and $Y(p,r,d)$ in [Words](../../../lean/lean-4.34.1/Response/Regular/Words.lean).

On a valid word the signal is its unique missing colour, or a wildcard if there is more than one. A specified colour $c$ is the only missing one exactly when there is a missing colour among all $k$, but none among the other $k-1$. Its weight is $Z(p,k,d)-Z(p,k-1,d)$. At the fixed point this equals $pZ_d$. The wildcard has weight $Y_d=(1-kp)Z_d$. Thus for each output $a$ the unnormalized mass is $Z_d\vartheta_a$, as shown in [Letter](../../../lean/lean-4.34.1/Response/Regular/Letter.lean).

## Selecting a position

For any one position $i$, decompose a word into the letter $b$ there and the ordered list of the other $d$ letters. This is a bijection preserving the product weights. If the other inputs give signal $a$, the entire word is valid precisely when $a,b$ are compatible, meaning that they are not the same hard colour. Since $Z_{d+1}=qZ_d$, $q=1-kp^2$, the port law is
$$
 H_{ab}=\frac{\vartheta_a\vartheta_b}{q}\mathbf1_{a\sim b}.
$$
It is symmetric. Its marginal is $\mu_a=\vartheta_a l_a/q$, where $l_*=1$ and $l_c=1-p$. Equivalently,
$$
 H_{ab}=\mu_a J_{ab}\mu_b,\qquad \sum_b J_{ab}\mu_b=1 .
$$
See [HeadTable](../../../lean/lean-4.34.1/Response/Regular/HeadTable.lean) for the head-position calculation and [StarLaw](../../../lean/lean-4.34.1/Response/Regular/StarLaw.lean) for arbitrary $i$ and the identity summed over all positions. No sampling of a random coordinate is needed for the first assertion.

For two independent stars, [ProductStars](../../../lean/lean-4.34.1/Response/Regular/ProductStars.lean) proves the analogous averaged port law with kernel $J\otimes J$ and marginal $\mu\otimes\mu$. [Planted](../../../lean/lean-4.34.1/Response/Regular/Planted.lean) uses these factors in the weighted excess-mass estimate under the prescribed row and column constraints.

## Singleton changes

Deleting a letter adds at most that letter to the missing set. On a valid word a change in signal must therefore replace a hard colour by a wildcard, with the deleted letter hard and occurring only once. [Signal](../../../lean/lean-4.34.1/Response/Regular/Signal.lean) proves the implication for every position. [Changes](../../../lean/lean-4.34.1/Response/Regular/Changes.lean) identifies the mask on two replicas and applies [the factorial moment bounds](SITES.md) directly to the actual planted word law. Invalid words are assigned zero mass. None of these identities by itself gives the asymptotic distribution of the sums of port counts.